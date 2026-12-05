import OMAReductions.R_opg_pentagon_problem_R1

/-!
# The pentagon problem via a Petersen vertex homomorphism

Credit: @i-qedaudit. The intermediate Petersen question is recorded at
https://www.openproblemgarden.org/op/pentagon_problem.

A cut with fewer than one third of the girth in monochromatic-edge endpoints
already suffices. On the remaining cubic graphs the two steps separate finding
a Petersen labeling from recoloring it so that deleting one fiber leaves
bipartite components and components of bounded radius. The latter components
are bipartite at girth greater than twice that radius plus one.
-/

open SimpleGraph

namespace OMA.R_opg_pentagon_problem_R1_H1_R1

private theorem of_transversal {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hN : G.IsIndepSet (({v | ∃ w ∈ S, G.Adj w v} : Set V)))
    (hB : (G.induce Sᶜ).Colorable 2) : Nonempty (G →g (cycleGraph 5)) := by
  classical
  let middle (c : Fin 2) (edge : Bool) : Fin 5 :=
    if c = 0 then (if edge then 1 else 3) else (if edge then 4 else 2)
  have zero_middle : ∀ c : Fin 2, (cycleGraph 5).Adj 0 (middle c true) := by decide
  have middle_adj : ∀ c d : Fin 2, ∀ b t : Bool, c ≠ d →
      ¬ (b = true ∧ t = true) → (cycleGraph 5).Adj (middle c b) (middle d t) := by decide
  obtain ⟨f⟩ := hB
  let paint := fun v : V =>
    if h : v ∈ S then (0 : Fin 5)
    else middle (f ⟨v,h⟩) (decide (v ∈ ({v | ∃ w ∈ S, G.Adj w v} : Set V)))
  refine ⟨⟨paint, ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact (G.isIndepSet_iff.mp hS hx hy hxy.ne hxy).elim
    · have hyN : y ∈ ({v | ∃ w ∈ S, G.Adj w v} : Set V) := ⟨x,hx,hxy⟩
      simpa only [paint, dif_pos hx, dif_neg hy, decide_eq_true hyN] using
        zero_middle (f ⟨y,hy⟩)
  · by_cases hy : y ∈ S
    · have hxN : x ∈ ({v | ∃ w ∈ S, G.Adj w v} : Set V) := ⟨y,hy,hxy.symm⟩
      simpa only [paint, dif_neg hx, dif_pos hy, decide_eq_true hxN] using
        (zero_middle (f ⟨x,hx⟩)).symm
    · simp only [paint, dif_neg hx, dif_neg hy]
      apply middle_adj
      · exact f.valid (show (G.induce Sᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
      · simp only [decide_eq_true_eq]
        rintro ⟨hxN,hyN⟩
        exact G.isIndepSet_iff.mp hN hxN hyN hxy.ne hxy

private theorem cut_repeat {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : Odd p.length) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hspan : j - i < p.length) (he : p.getVert i = p.getVert j) :
    ∃ u : V, ∃ q : G.Walk u u, Odd q.length ∧ q.length < p.length := by
  have hend : ((p.drop i).getVert (j - i)) = p.getVert i := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij.le, he]
  let a : G.Walk (p.getVert i) (p.getVert i) :=
    ((p.drop i).take (j - i)).copy rfl hend
  let b : G.Walk v v := (p.take i).append ((p.drop j).copy he.symm rfl)
  have ha : a.length = j - i := by
    simp only [a, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hb : b.length = i + (p.length - j) := by
    simp only [b, Walk.length_append, Walk.take_length, Walk.length_copy,
      Walk.drop_length]
    omega
  rcases hp with ⟨k,hk⟩
  by_cases h : Odd a.length
  · exact ⟨_, a, h, by omega⟩
  · refine ⟨_, b, ?_, by omega⟩
    rw [Nat.odd_iff] at h ⊢
    omega

private theorem odd_cycle_of_odd_walk {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : Odd p.length) :
    ∃ u : V, ∃ q : G.Walk u u, q.IsCycle ∧ Odd q.length ∧ q.length ≤ p.length := by
  classical
  let P := fun n : ℕ => ∃ u : V, ∃ q : G.Walk u u, Odd q.length ∧ q.length = n
  have existsP : ∃ n, P n := ⟨_, v, p, hp, rfl⟩
  obtain ⟨u,q,hq,hn⟩ := Nat.find_spec existsP
  have hmin (w : V) (r : G.Walk w w) (hr : Odd r.length) : q.length ≤ r.length := by
    rw [hn]
    exact Nat.find_min' existsP ⟨w,r,hr,rfl⟩
  have hne : q.length ≠ 1 := fun h => (q.adj_of_length_eq_one h).ne rfl
  have hthree : 3 ≤ q.length := by obtain ⟨k,hk⟩ := hq; omega
  have unique {i j : ℕ} (hi : 0 < i) (hj : j ≤ q.length) (hij : i < j)
      (hh : q.getVert i = q.getVert j) : False := by
    obtain ⟨w,r,hr,hlt⟩ := cut_repeat q hq hij hj (by omega) hh
    exact (hmin w r hr).not_gt hlt
  refine ⟨u,q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,hthree⟩, hq,
    hmin v p hp⟩
  apply (Walk.IsPath.getVert_injOn_iff _).mp
  intro i hi j hj hh
  change i ≤ q.tail.length at hi
  change j ≤ q.tail.length at hj
  rw [Walk.length_tail] at hi hj
  simp only [Walk.getVert_tail] at hh
  rcases lt_trichotomy i j with h | h | h
  · exact (unique (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega) hh).elim
  · exact h
  · exact (unique (i := j + 1) (j := i + 1) (by omega) (by omega) (by omega) hh.symm).elim

private theorem egirth_le_of_odd_walk {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : Odd p.length) : G.egirth ≤ p.length := by
  obtain ⟨_,q,hc,_,hlen⟩ := odd_cycle_of_odd_walk p hp
  exact (SimpleGraph.egirth_le_length hc).trans (by exact_mod_cast hlen)

private theorem short_odd_cycle_of_not_two_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : ¬ G.Colorable 2) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ Odd p.length ∧ p.length ≤ Fintype.card V := by
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨v,p,hp⟩ := h
  obtain ⟨w,q,hc,hq,_⟩ := odd_cycle_of_odd_walk p (by simpa using hp)
  refine ⟨w,q,hc,hq,?_⟩
  have hbound := hc.isPath_tail.length_lt
  have hthree := hc.three_le_length
  rw [Walk.length_tail] at hbound
  omega

private theorem expand_three {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (label : W → V) (he : ∀ {x y}, J.Adj x y →
      ∃ a b, G.Adj (label x) a ∧ G.Adj a b ∧ G.Adj b (label y))
    {u v : W} (p : J.Walk u v) : ∃ q : G.Walk (label u) (label v), q.length = 3 * p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | cons h r ih =>
    obtain ⟨a,b,h₁,h₂,h₃⟩ := he h
    obtain ⟨q,hq⟩ := ih
    exact ⟨.cons h₁ (.cons h₂ (.cons h₃ q)), by simp only [Walk.length_cons]; omega⟩

/-- An odd closed walk of length three between identical endpoints is a local obstruction.
In the absence of such loops, two-color the three-step graph on all cut errors. -/
private theorem sparse_cut {V : Type*} {G : SimpleGraph V} (c : V → Fin 2)
    (T : Set V) [Fintype T] (hbad : ∀ {x y}, G.Adj x y → c x = c y → x ∈ T ∧ y ∈ T)
    (hlarge : ((3 * Fintype.card T : ℕ) : ℕ∞) < G.egirth) : Nonempty (G →g cycleGraph 5) := by
  classical
  let three := fun x y : V => ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y
  let J : SimpleGraph T := {
    Adj := fun u v => u ≠ v ∧ three u.val v.val
    symm := ⟨by rintro x y ⟨hne,a,b,h₁,h₂,h₃⟩; exact ⟨hne.symm,b,a,h₃.symm,h₂.symm,h₁.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hlo (x : V) (hx : x ∈ T) : ¬ three x x := by
    rintro ⟨a,b,h₁,h₂,h₃⟩
    let p : G.Walk x x := .cons h₁ (.cons h₂ (.cons h₃ .nil))
    have hp : p.length = 3 := rfl
    have hg := egirth_le_of_odd_walk p (by rw [hp]; decide)
    have hpos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    apply hlarge.not_ge (hg.trans _)
    exact_mod_cast (show p.length ≤ 3 * Fintype.card T by omega)
  have hcolor : J.Colorable 2 := by
    by_contra hn
    obtain ⟨v,p,_,hodd,hlen⟩ := short_odd_cycle_of_not_two_colorable J hn
    obtain ⟨q,hq⟩ := expand_three (G := G) (J := J) Subtype.val (fun h => h.2) p
    have hg := egirth_le_of_odd_walk q (by rw [hq]; exact (by decide : Odd 3).mul hodd)
    apply hlarge.not_ge (hg.trans _)
    exact_mod_cast (show q.length ≤ 3 * Fintype.card T by omega)
  obtain ⟨f⟩ := hcolor
  let S : Set V := {v | ∃ hv : v ∈ T, f ⟨v,hv⟩ = 0}
  have sep {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : three u v) : False := by
    obtain ⟨hut,hu0⟩ := hu
    obtain ⟨hvt,hv0⟩ := hv
    by_cases eq : u = v
    · subst v
      exact hlo u hut h
    · have he : J.Adj ⟨u,hut⟩ ⟨v,hvt⟩ := ⟨fun e => eq (congrArg Subtype.val e),h⟩
      exact f.valid he (hu0.trans hv0.symm)
  apply of_transversal (S := S)
  · apply G.isIndepSet_iff.mpr
    exact fun x hx y hy _ h => sep hx hy ⟨y,x,h,h.symm,h⟩
  · apply G.isIndepSet_iff.mpr
    rintro x ⟨u,hu,hux⟩ y ⟨v,hv,hvy⟩ _ hxy
    exact sep hu hv ⟨x,y,hux,hxy,hvy.symm⟩
  · refine ⟨Coloring.mk (fun v => c v.val) ?_⟩
    intro x y he heq
    obtain ⟨hxt,hyt⟩ := hbad he heq
    have h' : J.Adj ⟨x.val,hxt⟩ ⟨y.val,hyt⟩ :=
      ⟨fun eq => (show G.Adj x.val y.val from he).ne (congrArg (fun t : T => t.val) eq),
        y.val,x.val,he,he.symm,he⟩
    have hx0 : f ⟨x.val,hxt⟩ ≠ 0 := fun hx => x.property ⟨hxt,hx⟩
    have hy0 : f ⟨y.val,hyt⟩ ≠ 0 := fun hy => y.property ⟨hyt,hy⟩
    exact f.valid h' (by omega)

private theorem two_ports {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (v : V) (hh : (G.neighborSet v).ncard ≤ 2) :
    ∃ a b : V, a ≠ v ∧ b ≠ v ∧ ∀ w, G.Adj v w → w = a ∨ w = b := by
  by_cases htwo : (G.neighborSet v).ncard = 2
  · obtain ⟨a,b,_,hs⟩ := Set.ncard_eq_two.mp htwo
    have ha : a ∈ G.neighborSet v := hs ▸ (by simp)
    have hb : b ∈ G.neighborSet v := hs ▸ (by simp)
    refine ⟨a,b,(show G.Adj v a from ha).ne.symm,(show G.Adj v b from hb).ne.symm,?_⟩
    intro w hw
    have h : w ∈ G.neighborSet v := hw
    simpa only [hs,Set.mem_insert_iff,Set.mem_singleton_iff] using h
  · by_cases hex : (G.neighborSet v).Nonempty
    · obtain ⟨a,ha⟩ := hex
      refine ⟨a,a,(show G.Adj v a from ha).ne.symm,(show G.Adj v a from ha).ne.symm,?_⟩
      intro w hw
      exact Or.inl ((Set.ncard_le_one_iff_subsingleton.mp (by omega : (G.neighborSet v).ncard ≤ 1)) hw ha)
    · obtain ⟨a,ha⟩ := exists_ne v
      exact ⟨a,a,ha,ha,fun w h => (hex ⟨w,h⟩).elim⟩

/-- Breadth-first parity gives a two-coloring of a bounded-radius component:
an edge joining equal parities would give an odd closed walk of length at most 2D+1. -/
private theorem color_of_radius {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (f : K →g G) (hconn : K.Connected) (r : W) (D : ℕ)
    (hr : ∀ w, K.dist r w ≤ D) (hg : ((2 * D + 1 : ℕ) : ℕ∞) < G.egirth) :
    K.Colorable 2 := by
  refine ⟨Coloring.mk (fun w => Fin.ofNat 2 (K.dist r w)) ?_⟩
  intro u v he eq
  have heq := congrArg Fin.val eq
  change K.dist r u % 2 = K.dist r v % 2 at heq
  obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist r u
  obtain ⟨q,hq⟩ := hconn.exists_walk_length_eq_dist r v
  let w := ((p.concat he).append q.reverse).map f
  have hlen : w.length = K.dist r u + 1 + K.dist r v := by
    simp only [w,Walk.length_map,Walk.length_append,Walk.length_concat,Walk.length_reverse,hp,hq]
  have hodd : Odd w.length := by rw [Nat.odd_iff,hlen]; omega
  apply hg.not_ge ((egirth_le_of_odd_walk w hodd).trans _)
  have hu := hr u
  have hv := hr v
  exact_mod_cast (show w.length ≤ 2 * D + 1 by omega)

private theorem pair_not_disjoint (a : {a : Finset (Fin 5) // a.card = 2}) :
    ¬ Disjoint a.val a.val := by
  intro h
  have hcard := a.property
  rw [disjoint_self.mp h] at hcard
  simp at hcard

private theorem pair_neighbors_independent :
    ∀ a b c : {a : Finset (Fin 5) // a.card = 2}, Disjoint a.val b.val → Disjoint a.val c.val →
      ¬ Disjoint b.val c.val := by decide

/-- The Petersen vertex-homomorphism problem on the cubic graphs left by the cut bound.
Petersen vertices are pairs from a five-set, with disjoint pairs adjacent. -/
def H1 : Prop := ∃ γ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → (∀ a b : V, ¬ G.IsBridge s(a,b)) →
    (∀ v : V, (G.neighborSet v).ncard = 3) → (γ : ℕ∞) ≤ G.egirth →
    (∀ c : V → Fin 2, G.egirth ≤
      ((3 * Set.ncard {v : V | ∃ w, G.Adj v w ∧ c v = c w} : ℕ) : ℕ∞)) →
    ∃ f : V → {a : Finset (Fin 5) // a.card = 2}, ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (f u).val (f v).val

/-- Within the Petersen-colorable class, find a labeling and a fiber whose deletion
leaves only bipartite components and components of uniformly bounded radius. -/
def H2 : Prop := ∃ γ D : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → (∀ a b : V, ¬ G.IsBridge s(a,b)) →
    (∀ v : V, (G.neighborSet v).ncard = 3) → (γ : ℕ∞) ≤ G.egirth →
    (∀ c : V → Fin 2, G.egirth ≤
      ((3 * Set.ncard {v : V | ∃ w, G.Adj v w ∧ c v = c w} : ℕ) : ℕ∞)) →
    (∃ f : V → {a : Finset (Fin 5) // a.card = 2}, ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (f u).val (f v).val) →
    ∃ (f : V → {a : Finset (Fin 5) // a.card = 2}) (t : {a : Finset (Fin 5) // a.card = 2}),
      (∀ ⦃u v : V⦄, G.Adj u v → Disjoint (f u).val (f v).val) ∧
      ∀ C : (G.induce {v : V | f v ≠ t}).ConnectedComponent,
        C.toSimpleGraph.Colorable 2 ∨ ∃ r : C, ∀ v : C, C.toSimpleGraph.dist r v ≤ D

theorem main : H1 → H2 → OMA.R_opg_pentagon_problem_R1.H1 := by
  classical
  rintro ⟨g₁,h₁⟩ ⟨g₂,D,h₂⟩
  let γ := max g₁ (max g₂ (2 * D + 2))
  refine ⟨γ,?_⟩
  intro V _ G hc hbridge hsep _ hdeg hg
  by_cases hnon : Nontrivial V
  · let : Nontrivial V := hnon
    have hreg (v : V) : (G.neighborSet v).ncard = 3 := by
      by_contra h
      obtain ⟨a,b,ha,hb,ports⟩ := two_ports (G := G) v (by have := hdeg v; omega)
      apply hsep
      let S : Set V := {v}
      have hav : a ∈ Sᶜ := ha
      have hbv : b ∈ Sᶜ := hb
      refine ⟨S,⟨v,rfl⟩,⟨a,hav⟩,⟨v,rfl⟩,⟨v,rfl⟩,⟨a,hav⟩,⟨b,hbv⟩,?_⟩
      intro x y he
      have hx : x.val = v := x.property
      rcases ports y.val (hx ▸ he) with e | e
      · exact Or.inl ⟨Subtype.ext hx,Subtype.ext e⟩
      · exact Or.inr ⟨Subtype.ext hx,Subtype.ext e⟩
    by_cases dense : ∀ c : V → Fin 2, G.egirth ≤
        ((3 * Set.ncard {v : V | ∃ w, G.Adj v w ∧ c v = c w} : ℕ) : ℕ∞)
    · have hg₁ : (g₁ : ℕ∞) ≤ G.egirth := le_trans (by exact_mod_cast (le_max_left g₁ (max g₂ (2 * D + 2)))) hg
      have hg₂ : (g₂ : ℕ∞) ≤ G.egirth := le_trans (by exact_mod_cast (show g₂ ≤ γ by dsimp [γ]; omega)) hg
      have hrad : ((2 * D + 1 : ℕ) : ℕ∞) < G.egirth :=
        lt_of_lt_of_le (by exact_mod_cast (show 2 * D + 1 < γ by dsimp [γ]; omega)) hg
      obtain ⟨f,t,hf,hparts⟩ := h₂ V G hc hbridge hreg hg₂ dense (h₁ V G hc hbridge hreg hg₁ dense)
      let S : Set V := {v | f v = t}
      apply of_transversal (S := S)
      · apply G.isIndepSet_iff.mpr
        intro u hu v hv _ he
        change f u = t at hu
        change f v = t at hv
        have hh := hf he
        rw [hu,hv] at hh
        exact pair_not_disjoint _ hh
      · apply G.isIndepSet_iff.mpr
        rintro x ⟨u,hu,hux⟩ y ⟨v,hv,hvy⟩ _ hxy
        change f u = t at hu
        change f v = t at hv
        exact pair_neighbors_independent t (f x) (f y) (hu ▸ hf hux) (hv ▸ hf hvy) (hf hxy)
      · apply colorable_iff_forall_connectedComponent.mpr
        intro C
        obtain h | ⟨r,hr⟩ := hparts C
        · exact h
        · exact color_of_radius (((Embedding.induce Sᶜ).toHom).comp C.toSimpleGraph_hom)
            C.connected_toSimpleGraph r D hr hrad
    · push Not at dense
      obtain ⟨c,hc'⟩ := dense
      let T : Set V := {v | ∃ w, G.Adj v w ∧ c v = c w}
      apply sparse_cut c T
      · intro x y he eq
        exact ⟨⟨y,he,eq⟩,⟨x,he.symm,eq.symm⟩⟩
      · simpa only [Set.fintypeCard_eq_ncard,T] using hc'
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnon
    exact ⟨⟨fun _ => 0,fun {x y} h => (h.ne (Subsingleton.elim x y)).elim⟩⟩

end OMA.R_opg_pentagon_problem_R1_H1_R1
