import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1
/-!
# Finite ranges for the higher-degree Caccetta–Häggkvist conjecture

We formalize Shen's large-order theorem (Discrete Mathematics 211 (2000),
167–181; doi:10.1016/S0012-365X(99)00323-4). A minimum-outdegree-r
counterexample with r≥6 has at most r(2r−6) vertices after three additional ball-counting arguments. At the fourth budget the sole possible exceptional order is r(2r−6). This makes each fixed-degree
question finite. The remaining steps distinguish degrees four, five,
six, and at least seven and retain the structural restrictions from the parent.

The proof uses the weaker deficit invariant n + Σ (r − d⁺(v))₊ ≥ rK+1
for graphs of positive minimum outdegree with no cycle of length ≤K,
when K ≥ 2(r−1). Clone a full-degree successor of a deficient vertex
to obtain a defect-free extremizer, then apply the invariant to
forward balls with their root removed. Thin consecutive layers s,t
satisfy (s−1)t ≤ (r−1)². Double-counting balls of complementary radii
forces the desired cycle. For K=2r−3 a second growth threshold from degree r−1 implies complementary balls cover every pair of vertices in any full-degree optimizer. An optimal graph with positive deficit would produce full-degree out-twins after the final clone, contrary to this covering. The resulting strict minimum for proper balls raises the growth threshold by one and finishes the additional budget. For K=2r−4 every half-radius ball has size at least (r−1)^2−1. A putative equality ball contains a smaller positive-degree graph whose completion has more ordered pairs of full-degree out-twins than the complementary-ball count permits. This raises the ball bound by one. For K=2r−5, cloning all copies for each deficient vertex in one batch gives a quadratic lower bound on persistent twin pairs. Tight complementary balls then give a symmetric boundary relation. Counting incoming arcs into that boundary contradicts average indegree. The degree-deficit approach follows Chapter 8 of
Shen's thesis. Several BFS and induced-degree lemmas are adapted from
Carter Leffen's merged degree-three proof (PR 60089). The closed-walk lemma
and parent structural reduction come from the earlier merged reductions (PR 33895).
-/

-- Credit: @patrickhompe
-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open scoped BigOperators
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
theorem fourthFinite : ∀ (u0 : Fin 34) (j0 : Fin 4) (t0 : Fin (u0.val+6)) (q0 : Fin 7),
  let u : ℕ := u0.val
  let j : ℕ := j0.val
  let t : ℕ := t0.val
  let q : ℕ := q0.val
  let r := u+6
  let N := r*(2*u+6)
  let M := if j < 2 then N-2 else N
  let m := N-3+q
  let s := if j=3 then r else 2*r-1-j-t
  let h := if j=3 then r*(u+2) else r*(u+2+j)-1-j-t
  let l := (m-h)/s+1
  (s ≤ 2*u+6 ∨ h+s*t ≤ N) ∧
    (j=3 ∧ q=6 ∨ m+1 < M ∨ h+s*t < m ∨
    m*(m+1-M)+l*(l-1)*s < 2*l*(m-h)) := by decide +kernel

set_option maxHeartbeats 48000000 in
theorem budget_deficits :
    (∀ (r K : ℕ), 1 ≤ r → (2*(r-1) ≤ K ∨ (3 ≤ r ∧ K=2*r-3) ∨ (4 ≤ r ∧ K=2*r-4) ∨ (6 ≤ r ∧ K=2*r-5)) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ x, ¬G.Adj x x) → (∀ x, 1 ≤ outdegree G x) → (¬∃ l ≤ K, HasDirectedCycleOfLength G l) →
    r*K+1 ≤ Fintype.card V + ∑ x, (r-outdegree G x)) ∧
    (∀ (u : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ x, ¬G.Adj x x) → (∀ x, 1 ≤ outdegree G x) → (¬∃ l ≤ 2*u+6, HasDirectedCycleOfLength G l) →
    (u+6)*(2*u+6) ≤ Fintype.card V + ∑ x, (u+6-outdegree G x)) := by
  let Free {V : Type} (G : Digraph V) (K : ℕ) := ¬∃ l, l ≤ K ∧ HasDirectedCycleOfLength G l

  have free_hom {V W : Type} {G : Digraph V} {Q : Digraph W}
      (p : V → W) (edges : ∀ x y, G.Adj x y → Q.Adj (p x) (p y)) (hl : ∀ x, ¬Q.Adj x x)
      {K : ℕ} (hn : Free Q K) : Free G K := by
    rintro ⟨t,ht,ht2,c,_,step⟩
    have tn : 0 < t := by omega
    let : NeZero t := ⟨by omega⟩
    let ix (a : ℕ) : Fin t := ⟨a % t,Nat.mod_lt _ tn⟩
    have suc (a : ℕ) : ix (a+1) = finRotate t (ix a) := by
      apply Fin.ext
      simp [ix,finRotate_apply,Fin.val_add,Nat.add_mod]
    let f (a : ℕ) := p (c (ix a))
    have close : f t = f 0 := by simp [f,ix]
    have steps (a : ℕ) (_ : a < t) : Q.Adj (f a) (f (a+1)) := by
      dsimp only [f]
      rw [suc]
      exact edges _ _ (step _)
    obtain ⟨l,ll,hc⟩ := cycle_of_closed_walk Q hl t f tn close steps
    exact hn ⟨l,ll.trans ht,hc⟩

  let deficit {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :=
    ∑ x, (r - outdegree G x)

  have clone_with_twins {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (r K : ℕ) (u v : V) (arc : G.Adj u v) (du : outdegree G u < r)
      (dv : r ≤ outdegree G v) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x)
      (hn : Free G K) :
      ∃ (D : Digraph (Option V)) (inst : DecidableRel D.Adj),
      (∀ x, ¬D.Adj x x) ∧ (∀ x, 1 ≤ @outdegree _ _ D inst x) ∧ Free D K ∧
      @deficit _ _ D inst r + 1 = deficit G r ∧ (∀ z, D.Adj none z ↔ D.Adj (some v) z) := by
    classical
    let D : Digraph (Option V) := ⟨fun x y => match x,y with
      | some a,some b => G.Adj a b
      | some a,none => a=u
      | none,some b => G.Adj v b
      | none,none => False⟩
    let dec : DecidableRel D.Adj := Classical.decRel _
    letI : DecidableRel D.Adj := dec
    let p (x : Option V) := x.getD v
    have maps (x y) (h : D.Adj x y) : G.Adj (p x) (p y) := by
      cases x <;> cases y <;> simp_all [D,p]
    have des (a : V) : outdegree D (some a) = outdegree G a + (if a=u then 1 else 0) := by
      simp only [outdegree,card_filter,Fintype.sum_option]
      rw [add_comm]
      congr 1
      · apply sum_congr rfl
        intro b _
        by_cases adj : G.Adj a b <;> simp [D,adj]
      · by_cases eq : a=u <;> simp [D,eq]
    have den : outdegree D none = outdegree G v := by
      simp only [outdegree,card_filter,Fintype.sum_option]
      rw [if_neg (show ¬D.Adj none none from id),zero_add]
      apply sum_congr rfl
      intro b _
      by_cases adj : G.Adj v b <;> simp [D,adj]
    refine ⟨D,dec,fun x h => hl _ (maps x x h),?_,free_hom p maps hl hn,?_,?_⟩
    · intro x
      cases x with
      | none => simpa only [den] using hd v
      | some a => rw [des]; exact (hd a).trans (Nat.le_add_right _ _)
    · have per (a : V) : r-outdegree D (some a) + (if a=u then 1 else 0) = r-outdegree G a := by
        rw [des]
        by_cases eq : a=u <;> simp [eq] <;> omega
      have sum := sum_congr (s₁ := (univ : Finset V)) rfl (fun a _ => per a)
      simp only [sum_add_distrib, sum_ite_eq',mem_univ,if_true] at sum
      simpa [deficit,Fintype.sum_option,den, Nat.sub_eq_zero_of_le dv] using sum
    · intro z
      have hne : v≠u := fun eq => hl u (eq ▸ arc)
      cases z <;> simp [D,hne]

  have small_frontier_product {r s t : ℕ} (hr : 1 ≤ r) (h : t + (s-r) < r) :
      (s-1)*t ≤ (r-1)^2 := by
    by_cases zero : s=0
    · simp [zero]
    have tot : s-1+t ≤ 2*(r-1) := by omega
    have sq := Nat.mul_self_le_mul_self tot
    have amgm : 4*((s-1)*t) ≤ (s-1+t)^2 := by
      zify
      nlinarith [sq_nonneg (((s-1 : ℕ) : ℤ) - t)]
    nlinarith

  have half_sizes {r K n : ℕ} (hr : 2 ≤ r) (hK : 2*(r-1) ≤ K)
      (lower : (r-1)*K + 1 ≤ n) (upper : n ≤ r*K) :
      n+2 ≤ min (n+1-(r-1)^2) (1+r*(K/2)) + min (n+1-(r-1)^2) (1+r*(K-K/2)) := by
    have aa : r-1 ≤ K/2 := by omega
    have ab : K/2 ≤ K-K/2 := by omega
    have prod := Nat.mul_le_mul_left (r-1) hK
    have ff : 2*(r-1)^2 ≤ n := by nlinarith [prod]
    have cap : (n+1-(r-1)^2) + (r-1)^2 = n+1 := Nat.sub_add_cancel (by omega)
    have mb := Nat.mul_le_mul_left r ab
    have inc : r-1 ≤ r := by omega
    have qa := Nat.mul_le_mul inc aa
    have quo : K/2+(K-K/2)=K := by omega
    have split := congrArg (fun x => r*x) quo
    rw [Nat.mul_add] at split
    have qa' : (r-1)^2 ≤ r*(K/2) := by simpa [pow_two] using qa
    cases min_cases (n+1-(r-1)^2) (1+r*(K/2)) with
    | inl h => rw [h.1]; cases min_cases (n+1-(r-1)^2) (1+r*(K-K/2)) with
              | inl h' => rw [h'.1]; omega
              | inr h' => rw [h'.1]; omega
    | inr h => rw [h.1]; cases min_cases (n+1-(r-1)^2) (1+r*(K-K/2)) with
              | inl h' => rw [h'.1]; omega
              | inr h' => rw [h'.1]; omega

  -- BFS helper lemmas adapted from @carterleffen, open-math-agents PR 60089.

  let nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (A : Finset V) : Finset V :=
    Finset.univ.filter (fun y => y ∉ A ∧ ∃ x ∈ A, G.Adj x y)

  let ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset V := Nat.rec {v} (fun _ B => B ∪ nextLayer G B) k

  let layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) : ℕ → Finset V
    | 0 => {v}
    | k + 1 => nextLayer G (ball G v k)

  have mem_nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (A : Finset V) (y : V) :
      y ∈ nextLayer G A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := by
    simp [nextLayer]

  have disjoint_ball_layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) (k : ℕ) :
      Disjoint (ball G v k) (layer G v (k + 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hyB hyL
    exact ((mem_nextLayer G (ball G v k) y).mp hyL).1 hyB

  have card_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) (k : ℕ) :
      (ball G v (k + 1)).card = (ball G v k).card + (layer G v (k + 1)).card := by
    change (ball G v k ∪ layer G v (k + 1)).card = _
    exact Finset.card_union_of_disjoint (disjoint_ball_layer G v k)

  have ball_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) : Monotone (ball G v) := by
    apply monotone_nat_of_le_succ
    intro k
    exact Finset.subset_union_left

  have self_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) (k : ℕ) : v ∈ ball G v k :=
    ball_mono G v (Nat.zero_le k) (Finset.mem_singleton_self v)

  have adj_mem_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) (k : ℕ) {x y : V} (hx : x ∈ ball G v k) (hxy : G.Adj x y) :
      y ∈ ball G v (k + 1) := by
    classical
    apply Classical.byCases (p := y ∈ ball G v k)
    · intro hy
      exact Finset.mem_union_left _ hy
    · intro hy
      exact Finset.mem_union_right _ ((mem_nextLayer G (ball G v k) y).mpr ⟨hy, x, hx, hxy⟩)

  have walk_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (v : V) (k : ℕ) {x : V} (hx : x ∈ ball G v k) :
      ∃ m ≤ k, ∃ f : ℕ → V, f 0 = v ∧ f m = x ∧ ∀ i < m, G.Adj (f i) (f (i + 1)) := by
    induction k generalizing x with
    | zero =>
      have hxv : x = v := Finset.mem_singleton.mp hx
      exact ⟨0, le_rfl, fun _ => v, rfl, hxv.symm, by simp⟩
    | succ k ih =>
      rcases Finset.mem_union.mp hx with hxB | hxL
      · obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hxB
        exact ⟨m, by omega, f, h0, hm', hstep⟩
      · obtain ⟨_, y, hyB, hyx⟩ := (mem_nextLayer G (ball G v k) x).mp hxL
        obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hyB
        let g : ℕ → V := fun i => if i = m + 1 then x else f i
        refine ⟨m + 1, by omega, g, ?_, ?_, ?_⟩
        · simp [g, h0]
        · simp [g]
        · intro i hi
          by_cases him : i = m
          · subst i
            simpa [g, hm'] using hyx
          · have hi1 : i ≠ m + 1 := by omega
            simpa [g, him, hi1] using hstep i (by omega)

  have not_adj_root_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) {K : ℕ}
      (hno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength G l)
      (v : V) {j : ℕ} (hj : j + 1 ≤ K) {x : V} (hx : x ∈ ball G v j) :
      ¬ G.Adj x v := by
    intro hxv
    obtain ⟨m, hm, f, h0, hm', hstep⟩ := walk_of_mem_ball G v j hx
    let g : ℕ → V := fun i => if i = m + 1 then v else f i
    have hg0 : g 0 = v := by simp [g, h0]
    have hgm : g (m + 1) = g 0 := by simp [g, hg0]
    have hgstep : ∀ i < m + 1, G.Adj (g i) (g (i + 1)) := by
      intro i hi
      by_cases him : i = m
      · subst i
        simpa [g, hm'] using hxv
      · have hi1 : i ≠ m + 1 := by omega
        simpa [g, him, hi1] using hstep i (by omega)
    obtain ⟨l, hl, hcyc⟩ := cycle_of_closed_walk G hloop (m + 1) g (by omega) hgm hgstep
    exact hno ⟨l, by omega, hcyc⟩

  have layer_one_eq_outNeighbors {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (v : V) :
      layer G v 1 = Finset.univ.filter (G.Adj v) := by
    ext y
    simp only [layer, mem_nextLayer, ball, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, x, rfl, hxy⟩
      exact hxy
    · intro hvy
      exact ⟨fun h => hloop v (h ▸ hvy), v, rfl, hvy⟩

  have outdegree_induced_eq_of_subset {V : Type} [Fintype V] (G : Digraph V)
      [DecidableRel G.Adj] (S : Finset V) (x : S)
      (hx : ∀ y, G.Adj x.1 y → y ∈ S) :
      @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x =
        outdegree G x.1 := by
    unfold outdegree
    apply Finset.card_bij (fun y _ => y.1)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      exact ⟨⟨y, hx y hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

  have outdegree_le_induced_add_outside {V : Type} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (S E : Finset V) (x : S)
      (hx : ∀ y, G.Adj x.1 y → y ∈ S ∨ y ∈ E) :
      outdegree G x.1 ≤
        @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x +
          E.card := by
    let D : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
    let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
    let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : Finset.univ.filter (G.Adj x.1) ⊆
        (Finset.univ.filter (D.Adj x)).map e ∪ E := by
      intro y hy
      have hxy := (Finset.mem_filter.mp hy).2
      rcases hx y hxy with hyS | hyE
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
      · exact Finset.mem_union_right _ hyE
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa only [Finset.card_map, outdegree] using hle

  have frontier_dichotomy {V : Type} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hr : 2 ≤ r)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (minimal : ∀ (W : Type) [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj],
        (∀ w, ¬Q.Adj w w) → (∀ w, 1 ≤ outdegree Q w) → Free Q K →
        Fintype.card V ≤ Fintype.card W + deficit Q r)
      (v : V) (j : ℕ) (hj : j+2 ≤ K) :
      Fintype.card V + 1 - (r-1)^2 ≤ (ball G v (j+2)).card ∨
      r ≤ (layer G v (j+2)).card + ((layer G v (j+1)).card-r) := by
    classical
    by_cases grow : r ≤ (layer G v (j+2)).card + ((layer G v (j+1)).card-r)
    · exact Or.inr grow
    left
    let B := ball G v (j+1)
    let S := B.erase v
    let L := layer G v (j+1)
    let E := layer G v (j+2)
    let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
    letI : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have eqB : (ball G v (j+2)).card = B.card + E.card := card_ball_succ G v (j+1)
    have hvB : v ∈ B := self_mem_ball G v (j+1)
    have cardS : S.card+1=B.card := card_erase_add_one hvB
    have Lsub : L ⊆ S := by
      intro x hx
      apply mem_erase.mpr
      exact ⟨fun h => disjoint_left.mp (disjoint_ball_layer G v j) (self_mem_ball G v j) (show v ∈ L from h ▸ hx),mem_union_right _ hx⟩
    have neS : Nonempty S := by
      obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (degrees v))
      have vw : G.Adj v w := (mem_filter.mp hw).2
      exact ⟨⟨w,mem_erase.mpr ⟨fun e => hl v (e ▸ vw), ball_mono G v (by omega : 1 ≤ j+1)
        (adj_mem_ball_succ G v 0 (mem_singleton_self v) vw)⟩⟩⟩
    letI := neS
    have small : E.card < r := by dsimp [E]; omega
    have bounds (x : S) : outdegree G x.1 ≤ outdegree Q x + (if x.val ∈ L then E.card else 0) := by
      have fx := (mem_erase.mp x.property).2
      have away {y} (hxy : G.Adj x.val y) : y ≠ v := by
        intro e
        exact not_adj_root_of_mem_ball G hl hn v (by omega : j+1 < K) fx (e ▸ hxy)
      by_cases front : x.val ∈ L
      · rw [if_pos front]
        apply outdegree_le_induced_add_outside G S E x
        intro y xy
        have hy := adj_mem_ball_succ G v (j+1) fx xy
        rcases mem_union.mp hy with inside | external
        · exact Or.inl (mem_erase.mpr ⟨away xy,inside⟩)
        · exact Or.inr external
      · rw [if_neg front,add_zero]
        apply le_of_eq
        apply Eq.symm
        apply outdegree_induced_eq_of_subset G S x
        intro y xy
        have xi : x.val ∈ ball G v j := (mem_union.mp fx).resolve_right front
        exact mem_erase.mpr ⟨away xy,adj_mem_ball_succ G v j xi xy⟩
    have pos (x : S) : 1 ≤ outdegree Q x := by
      have b := bounds x
      have d := degrees x.val
      split at b <;> omega
    have cost : deficit Q r ≤ L.card*E.card := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          omega
        _ = ∑ x ∈ S, if x ∈ L then E.card else 0 := (sum_coe_sort S (fun x => if x ∈ L then E.card else 0))
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    have major := minimal S Q (fun x => hl x.val) pos (free_hom Subtype.val (fun _ _ h => h) hl hn)
    have m : Fintype.card V ≤ S.card+L.card*E.card := by simpa using major.trans (Nat.add_le_add_left cost _)
    have prod := small_frontier_product (s:=L.card) (t:=E.card) (by omega : 1 ≤ r) (by exact Nat.lt_of_not_ge grow)
    by_cases nz : L.card=0
    · simp [nz] at m; omega
    · have expand : L.card*E.card=(L.card-1)*E.card+E.card := by
        have e : L.card=L.card-1+1 := by omega
        conv_lhs => rw [e,Nat.add_mul,one_mul]
      omega

  have no_two_balls {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      {a b K : ℕ} (budget : a+b ≤ K) (hl : ∀ x, ¬G.Adj x x) (hn : Free G K) (v x : V)
      (fwd : x ∈ ball G v a) (ret : v ∈ ball G x b) : x = v := by
    by_contra diff
    obtain ⟨m,hm,f,f0,fm,steps⟩ := walk_of_mem_ball G v a fwd
    obtain ⟨l,hl',g,g0,gl,gsteps⟩ := walk_of_mem_ball G x b ret
    have mpos : 0 < m := by
      by_contra! zero
      have e : m=0 := by omega
      exact diff (fm.symm.trans (e ▸ f0))
    let z (i : ℕ) := if i < m then f i else g (i-m)
    have endpt : z (m+l) = z 0 := by simp [z,mpos,g0,gl,f0]
    have walk (i : ℕ) (hi : i < m+l) : G.Adj (z i) (z (i+1)) := by
      by_cases h : i+1 < m
      · simpa [z,h,show i < m by omega] using steps i (by omega)
      by_cases e : i+1=m
      · have link : f (i+1) = g 0 := by rw [e,fm,g0]
        simpa [z,h,show i < m by omega,show i+1-m=0 by omega,←link] using steps i (by omega)
      · have id : i+1-m=i-m+1 := by omega
        simp only [z,if_neg (by omega : ¬i < m),if_neg h,id]
        exact gsteps _ (by omega)
    obtain ⟨t,ht,cy⟩ := cycle_of_closed_walk G hl (m+l) z (by omega) endpt walk
    exact hn ⟨t,by omega,cy⟩

  have balls_count {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {a b K F H : ℕ} (budget : a+b ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
      (first : ∀ v, F ≤ (ball G v a).card) (last : ∀ v, H ≤ (ball G v b).card) :
      F+H ≤ Fintype.card V + 1 := by
    classical
    let I (v : V) : Finset V := @Finset.filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
    have cap (v : V) : (ball G v a).card + (I v).card ≤ Fintype.card V+1 := by
      have inside : ball G v a ∩ I v ⊆ {v} := by
        intro x hx
        exact mem_singleton.mpr (no_two_balls G budget hl hn v x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
      have overlap :=  card_le_card inside
      have union := card_le_univ (ball G v a ∪ I v)
      have incl := card_union_add_card_inter (ball G v a) (I v)
      simp only [card_singleton] at overlap
      omega
    have exchange : ∑ v, (I v).card = ∑ x, (ball G x b).card := by
      unfold I
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      let z : Finset V := ball G x b
      letI decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
      have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
      have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
      simpa only [idx,Nat.cast_id] using formula
    have lo := sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.add_le_add (first v) (last v))
    have hi := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,exchange] at lo hi
    by_contra! bad
    have cp := Fintype.card_pos (α := V)
    nlinarith

  have regular_bound {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hr : 2 ≤ r) (hK : 2*(r-1) ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (lower : (r-1)*K+1 ≤ Fintype.card V)
      (minimal : ∀ (W : Type) [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj],
        (∀ w, ¬Q.Adj w w) → (∀ w, 1 ≤ outdegree Q w) → Free Q K →
        Fintype.card V ≤ Fintype.card W + deficit Q r) : r*K+1 ≤ Fintype.card V := by
    classical
    by_contra! bad
    let F := Fintype.card V+1-(r-1)^2
    have growth (v : V) (i : ℕ) (hi : i+1 ≤ K) :
        min F (1+r*(i+1)+((layer G v (i+1)).card-r)) ≤ (ball G v (i+1)).card := by
      induction i with
      | zero =>
        have de : (layer G v 1).card = outdegree G v := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
        have eq := card_ball_succ G v 0
        have one : (ball G v 0).card=1 := card_singleton v
        apply le_trans (min_le_right _ _)
        simp only [zero_add,mul_one] at *
        have := degrees v
        omega
      | succ i ih =>
        have old := ih (by omega)
        obtain cap | expand := frontier_dichotomy G r K hr hl degrees hn minimal v i (by omega)
        · exact (min_le_left _ _).trans cap
        · change r ≤ (layer G v (i+1+1)).card + ((layer G v (i+1)).card-r) at expand
          have cnt := card_ball_succ G v (i+1)
          by_cases large : F ≤ (ball G v (i+1)).card
          · exact (min_le_left _ _).trans (large.trans (by omega))
          · have prev : 1+r*(i+1)+((layer G v (i+1)).card-r) ≤ (ball G v (i+1)).card := by omega
            apply le_trans (min_le_right _ _)
            rw [Nat.mul_succ]
            omega
    let a := K/2
    let b := K-a
    have ha : 1 ≤ a := by dsimp [a]; omega
    have hab : a+b = K := by dsimp [a,b]; omega
    have hb : 1 ≤ b := by dsimp [a,b]; omega
    have simpler (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ K) (v : V) :
      min F (1+r*t) ≤ (ball G v t).card := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      exact (min_le_min_left F (Nat.le_add_right _ _)).trans (growth v i ht')
    have upper := balls_count G hab.le hl hn (simpler a ha (by omega)) (simpler b hb (by omega))
    have low := half_sizes hr hK lower (by omega)
    change Fintype.card V+2 ≤ min F (1+r*a)+min F (1+r*b) at low
    omega

  let Bound (r K : ℕ) := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
      (∀ x, ¬G.Adj x x) → (∀ x, 1 ≤ outdegree G x) → Free G K → r*K+1 ≤ Fintype.card V+deficit G r

  have cardinal_of_free {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
      (K : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x) (hn : Free G K) :
      K+1 ≤ Fintype.card V := by
    obtain ⟨t,ht,cy⟩ := cycle_of_min_outdegree_pos G hl hd
    by_contra! bad
    exact hn ⟨t,by omega,cy⟩

  let Witness (r K cost d : ℕ) : Prop :=
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V) (_ : DecidableRel G.Adj),
        (∀ x, ¬G.Adj x x) ∧ (∀ x, 1 ≤ outdegree G x) ∧ Free G K ∧
        Fintype.card V+deficit G r=cost ∧ deficit G r=d

  have deficient_closed_cost {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hr : 2 ≤ r) (ind : Bound (r-1) K)
      (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x) (hn : Free G K)
      (deficient : ∃ x, outdegree G x < r)
      (closed : ∀ x y, outdegree G x < r → G.Adj x y → outdegree G y < r) :
      r*K+1 ≤ Fintype.card V + deficit G r := by
    classical
    let S := univ.filter (fun x => outdegree G x < r)
    obtain ⟨x,hx⟩ := deficient
    letI : Nonempty S := ⟨⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩⟩
    let Q : Digraph S := ⟨fun a b => G.Adj a.val b.val⟩
    letI : DecidableRel Q.Adj := fun a b => ‹DecidableRel G.Adj› a.val b.val
    have stay (x : S) : outdegree Q x = outdegree G x.val := by
      apply outdegree_induced_eq_of_subset
      intro y adj
      exact mem_filter.mpr ⟨mem_univ _,closed _ _ (mem_filter.mp x.property).2 adj⟩
    have qd (x : S) : 1 ≤ outdegree Q x := (hd x.val).trans_eq (stay x).symm
    have ql (x : S) : ¬Q.Adj x x := hl x.val
    have qn := free_hom (G:=Q) Subtype.val (fun _ _ h => h) hl hn
    have low := ind S Q ql qd qn
    have order := cardinal_of_free Q K ql qd qn
    have piece (x : S) : r-outdegree G x.val = 1+((r-1)-outdegree Q x) := by
      have := (mem_filter.mp x.property).2
      rw [stay]
      omega
    have costs : Fintype.card S + deficit Q (r-1) ≤ deficit G r := by
      calc
        _ = ∑ x : S, (1+((r-1)-outdegree Q x)) := by simp [deficit,sum_add_distrib]
        _ = ∑ x : S, (r-outdegree G x.val) := sum_congr rfl (fun x _ => (piece x).symm)
        _ = ∑ x ∈ S, (r-outdegree G x) := sum_coe_sort S (fun x => r-outdegree G x)
        _ ≤ _ := sum_le_sum_of_subset (subset_univ S)
    have card : Fintype.card S ≤ Fintype.card V := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have linear : (r-1)*K+K=r*K := by rw [←Nat.succ_mul]; congr 1; omega
    omega

  have step_bound (r K : ℕ) (hr : 2 ≤ r) (hK : 2*(r-1) ≤ K) (ind : Bound (r-1) K) :
      Bound r K := by
    classical
    intro W _ _ G _ hl hd hn
    have initial : ∃ m, ∃ d, Witness r K m d :=
      ⟨_,_,W,inferInstance,inferInstance,G,inferInstance,hl,hd,hn,rfl,rfl⟩
    let m := Nat.find initial
    have pick : ∃ d, Witness r K m d := Nat.find_spec initial
    let d := Nat.find pick
    have minimal {a b} (h : Witness r K a b) : m ≤ a := Nat.find_min' initial ⟨b,h⟩
    have minD {b} (h : Witness r K m b) : d ≤ b := Nat.find_min' pick h
    have top : m ≤ Fintype.card W+deficit G r :=
      minimal (b:=deficit G r) ⟨W,inferInstance,inferInstance,G,inferInstance,hl,hd,hn,rfl,rfl⟩
    apply le_trans _ top
    obtain ⟨V,fi,ne,D,dc,loops,pos,free,cost,debt⟩ := Nat.find_spec pick
    letI : Fintype V := fi
    letI : Nonempty V := ne
    letI : DecidableRel D.Adj := dc
    by_cases someLow : ∃ u, outdegree D u < r
    · by_cases edge : ∃ u v, outdegree D u < r ∧ D.Adj u v ∧ r ≤ outdegree D v
      · obtain ⟨u,v,du,arc,dv⟩ := edge
        obtain ⟨T,inst,tl,tp,tn,less,_⟩ := clone_with_twins D r K u v arc du dv loops pos free
        letI : DecidableRel T.Adj := inst
        have count : Fintype.card (Option V)+deficit T r=m := by rw [Fintype.card_option]; omega
        have := minD (b:=deficit T r) ⟨Option V,inferInstance,inferInstance,T,inst,tl,tp,tn,count,rfl⟩
        omega
      · rw [←cost]
        apply deficient_closed_cost D r K hr ind loops pos free someLow
        intro x y deficient adj
        by_contra! high
        exact edge ⟨x,y,deficient,adj,high⟩
    · push_neg at someLow
      have dz : deficit D r=0 := sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (someLow i))
      have dz' : deficit D (r-1)=0 :=
        sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le ((Nat.sub_le r 1).trans (someLow i)))
      have low := ind V D loops pos free
      rw [dz',add_zero] at low
      rw [dz,add_zero] at cost
      rw [←cost]
      apply regular_bound D r K hr hK loops someLow free low
      intro U _ _ Q _ ql qd qn
      rw [cost]
      exact minimal (b:=deficit Q r) ⟨U,inferInstance,inferInstance,Q,inferInstance,ql,qd,qn,rfl,rfl⟩

  have large_order_deficit (r K : ℕ) (hr : 1 ≤ r) (hK : 2*(r-1) ≤ K) : Bound r K := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : r=0
      · subst r
        intro V _ _ G _ hl hd hn
        simpa using (cardinal_of_free G K hl hd hn).trans (Nat.le_add_right _ (deficit G 1))
      · apply step_bound (r+1) K (by omega) hK
        apply ih (by omega)
        omega


  have twin_far {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      {K j : ℕ} (hj : j ≤ K) (hl : ∀ x, ¬G.Adj x x) (hn : Free G K) (x y : V)
      (ne : x≠y) (same : ∀ z, G.Adj x z ↔ G.Adj y z) : y ∉ ball G x j := by
    intro inside
    obtain ⟨m,hm,f,h0,he,step⟩ := walk_of_mem_ball G x j inside
    have pos : 0 < m := by
      by_contra! hh
      exact ne (h0.symm.trans ((show m=0 by omega) ▸ he))
    let g (i : ℕ) := if i=0 then y else f i
    have cl : g m=g 0 := by simp [g,Nat.ne_of_gt pos,he]
    have st (i : ℕ) (hi : i < m) : G.Adj (g i) (g (i+1)) := by
      by_cases iz : i=0
      · subst i
        simpa [g] using (same (f 1)).mp (h0 ▸ step 0 pos)
      · simpa [g,iz] using step i hi
    obtain ⟨t,ht,ct⟩ := cycle_of_closed_walk G hl m g pos cl st
    exact hn ⟨t,by omega,ct⟩

  have twin_gap {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {a b K P Q : ℕ} (budget : a+b ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
      (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card)
      (x y : V) (ne : x≠y) (same : ∀ z, G.Adj x z ↔ G.Adj y z) :
      P+Q ≤ Fintype.card V := by
    classical
    let I (v : V) : Finset V := @Finset.filter V (fun z : V => v ∈ ball G z b) (fun _ => Classical.propDecidable _) univ
    have cap (v : V) : (ball G v a).card + (I v).card ≤ Fintype.card V+1 := by
      have common : ball G v a ∩ I v ⊆ {v} := by
        intro z hz
        exact mem_singleton.mpr (no_two_balls G budget hl hn v z (mem_inter.mp hz).1 ((@Finset.mem_filter V (fun z : V => v ∈ ball G z b) (fun _ => Classical.propDecidable _) univ z).mp (mem_inter.mp hz).2).2)
      have ov := card_le_card common
      have total := card_le_univ (ball G v a ∪ I v)
      have incl := card_union_add_card_inter (ball G v a) (I v)
      simp only [card_singleton] at ov
      omega
    have one : (ball G x a).card+(I x).card<Fintype.card V+1 := by
      have absent : y ∉ ball G x a ∪ I x := by
        intro h
        rcases mem_union.mp h with h|h
        · exact twin_far G (by omega) hl hn x y ne same h
        · exact twin_far G (by omega) hl hn y x ne.symm (fun z => (same z).symm) ((@Finset.mem_filter V (fun w : V => x ∈ ball G w b) (fun _ => Classical.propDecidable _) univ y).mp h).2
      have common : ball G x a ∩ I x ⊆ {x} := by
        intro z hz
        exact mem_singleton.mpr (no_two_balls G budget hl hn x z (mem_inter.mp hz).1 ((@Finset.mem_filter V (fun z : V => x ∈ ball G z b) (fun _ => Classical.propDecidable _) univ z).mp (mem_inter.mp hz).2).2)
      have ov := card_le_card common
      have proper : ball G x a ∪ I x ⊂ univ := ssubset_univ_iff.mpr (fun eq => absent (eq ▸ mem_univ y))
      have total := card_lt_card proper
      have incl := card_union_add_card_inter (ball G x a) (I x)
      simp only [card_singleton,card_univ] at ov total
      omega
    have exchange : ∑ v, (I v).card = ∑ x, (ball G x b).card := by
      unfold I
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      let z : Finset V := ball G x b
      letI decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
      have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
      have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
      simpa only [idx,Nat.cast_id] using formula
    have lo := sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.add_le_add (first v) (last v))
    have hi := sum_lt_sum (s := (univ : Finset V)) (fun v _ => cap v) ⟨x,mem_univ _,one⟩
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,exchange] at lo hi
    by_contra! bad
    have mul := Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V+1 ≤ P+Q by omega)
    nlinarith

  have near_product {r s t : ℕ} (hr : 3 ≤ r) (thin : t + (s-r)<r)
      (hs : 1 ≤ s) (ht : 1 ≤ t) : (s-1)*(t-1) ≤ (r-1)*(r-2) := by
    obtain ⟨u,ru⟩ : ∃ u, r=u+3 := ⟨r-3,by omega⟩
    subst r
    have tot : (s-1)+(t-1) ≤ 2*u+3 := by omega
    have sq := Nat.mul_self_le_mul_self tot
    have prod : 4*((s-1)*(t-1)) ≤ ((s-1)+(t-1))^2 := by
      zify
      nlinarith [sq_nonneg ((((s-1:ℕ):ℤ))-(t-1:ℕ))]
    have aa : u+3-1=u+2 := by omega
    have bb : u+3-2=u+1 := by omega
    rw [aa,bb]
    nlinarith

  have thin_lower {r K s t z : ℕ} (hr : 3 ≤ r) (hk : K=2*r-3)
      (thin : t+(s-r)<r) (cost : (r-1)*K+1 ≤ z+s*(t-1)) : (r-1)^2 ≤ z+1+t := by
    obtain ⟨u,ru⟩ : ∃ u, r=u+3 := ⟨r-3,by omega⟩
    have kval : K=2*u+3 := by omega
    have rm : r-1=u+2 := by omega
    have rm2 : r-2=u+1 := by omega
    by_cases zero : t=0 ∨ s=0
    · rcases zero with h|h <;> simp [h,kval,rm] at cost ⊢ <;> nlinarith
    have small := near_product hr thin (by omega : 1 ≤ s) (by omega : 1 ≤ t)
    rw [rm,rm2] at small
    rw [rm,kval] at cost
    rw [rm]
    have se : s=(s-1)+1 := by omega
    have te : t=(t-1)+1 := by omega
    nlinarith [congrArg (fun k => k*(t-1)) se]

  have half_near {r K n d : ℕ} (hr : 3 ≤ r) (hk : K=2*r-3) (upper : n ≤ r*K)
      (dle : d ≤ 1) :
      let A := (r-1)^2
      let F := max A (n+d+1-A)
      n+d+1 ≤ min F (1+r*(r-2)) + min F (1+r*(r-1)) := by
    dsimp
    obtain ⟨u,ru⟩ : ∃ u, r=u+3 := ⟨r-3,by omega⟩
    have kval : K=2*u+3 := by omega
    have rm : r-1=u+2 := by omega
    have rm2 : r-2=u+1 := by omega
    rw [ru,kval] at upper
    have aa : 1+r*(r-2)=(r-1)^2 := by rw [rm,rm2,ru]; ring
    have ab : (r-1)^2+(1+r*(r-1))=(u+3)*(2*u+3)+2 := by rw [rm,ru]; ring
    have a_le_b : (r-1)^2 ≤ 1+r*(r-1) := by rw [rm,ru]; nlinarith
    rw [aa]
    omega


  have slice_frontier {V : Type} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K d : ℕ) (hr : 3 ≤ r) (hk : K=2*r-3) (ind : Bound (r-1) K)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (minimal : ∀ (W : Type) [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj],
        (∀ w, ¬Q.Adj w w) → (∀ w, 1 ≤ outdegree Q w) → Free Q K →
        Fintype.card W < Fintype.card V → Fintype.card V+d ≤ Fintype.card W + deficit Q r)
      (v : V) (j : ℕ) (hj : j+2 ≤ K) :
      max ((r-1)^2) (Fintype.card V+d+1-(r-1)^2) ≤ (ball G v (j+2)).card ∨
      r ≤ (layer G v (j+2)).card + ((layer G v (j+1)).card-r) := by
    classical
    by_cases grow : r ≤ (layer G v (j+2)).card + ((layer G v (j+1)).card-r)
    · exact Or.inr grow
    left
    let B := ball G v (j+1)
    let S := B.erase v
    let L := layer G v (j+1)
    let E := layer G v (j+2)
    let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
    letI : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have eqB : (ball G v (j+2)).card = B.card + E.card := card_ball_succ G v (j+1)
    have hvB : v ∈ B := self_mem_ball G v (j+1)
    have cardS : S.card+1=B.card := card_erase_add_one hvB
    have Lsub : L ⊆ S := by
      intro x hx
      apply mem_erase.mpr
      exact ⟨fun h => disjoint_left.mp (disjoint_ball_layer G v j) (self_mem_ball G v j) (show v ∈ L by simpa only [← h] using (show x ∈ L from hx)),mem_union_right _ hx⟩
    have neS : Nonempty S := by
      obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (degrees v))
      have vw : G.Adj v w := (mem_filter.mp hw).2
      exact ⟨⟨w,mem_erase.mpr ⟨fun e => hl v (e ▸ vw), ball_mono G v (by omega : 1 ≤ j+1)
        (adj_mem_ball_succ G v 0 (mem_singleton_self v) vw)⟩⟩⟩
    letI := neS
    have small : E.card < r := by dsimp [E]; omega
    have bounds (x : S) : outdegree G x.1 ≤ outdegree Q x + (if x.val ∈ L then E.card else 0) := by
      have fx := (mem_erase.mp x.property).2
      have away {y} (hxy : G.Adj x.val y) : y ≠ v := by
        intro e
        exact not_adj_root_of_mem_ball G hl hn v (by omega : j+1 < K) fx (e ▸ hxy)
      by_cases front : x.val ∈ L
      · rw [if_pos front]
        apply outdegree_le_induced_add_outside G S E x
        intro y xy
        have hy := adj_mem_ball_succ G v (j+1) fx xy
        rcases mem_union.mp hy with inside | external
        · exact Or.inl (mem_erase.mpr ⟨away xy,inside⟩)
        · exact Or.inr external
      · rw [if_neg front,add_zero]
        apply le_of_eq
        apply Eq.symm
        apply outdegree_induced_eq_of_subset G S x
        intro y xy
        have xi : x.val ∈ ball G v j := (mem_union.mp fx).resolve_right front
        exact mem_erase.mpr ⟨away xy,adj_mem_ball_succ G v j xi xy⟩
    have pos (x : S) : 1 ≤ outdegree Q x := by
      have b := bounds x
      have d := degrees x.val
      split at b <;> omega
    have cost : deficit Q r ≤ L.card*E.card := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          omega
        _ = ∑ x ∈ S, if x ∈ L then E.card else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card else 0)
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    have cost2 : deficit Q (r-1) ≤ L.card*(E.card-1) := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card-1 else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          by_cases inL : x.val ∈ L <;> simp only [inL,if_true,if_false] at b ⊢ <;> omega
        _ = ∑ x ∈ S, if x ∈ L then E.card-1 else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card-1 else 0)
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    have lower := ind S Q (fun x => hl x.val) pos (free_hom Subtype.val (fun _ _ h => h) hl hn)
    rw [Fintype.card_coe] at lower
    have lm := thin_lower hr hk (s:=L.card) (t:=E.card) (z:=S.card)
      (Nat.lt_of_not_ge grow) (lower.trans (Nat.add_le_add_left cost2 _))
    apply max_le
    · omega
    have proper : Fintype.card S < Fintype.card V := by
      rw [Fintype.card_coe]
      have size := card_le_univ B
      omega
    have major := minimal S Q (fun x => hl x.val) pos (free_hom Subtype.val (fun _ _ h => h) hl hn) proper
    have m : Fintype.card V+d ≤ S.card+L.card*E.card := by simpa using major.trans (Nat.add_le_add_left cost _)
    have prod := small_frontier_product (s:=L.card) (t:=E.card) (by omega : 1 ≤ r) (by exact Nat.lt_of_not_ge grow)
    by_cases nz : L.card=0
    · simp [nz] at m; omega
    · have expand : L.card*E.card=(L.card-1)*E.card+E.card := by
        have e : L.card=L.card-1+1 := by omega
        conv_lhs => rw [e,Nat.add_mul,one_mul]
      omega

  have slice_balls {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K d : ℕ) (hr : 3 ≤ r) (hk : K=2*r-3)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (ind : Bound (r-1) K)
      (minimal : ∀ (W : Type) [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj],
        (∀ w, ¬Q.Adj w w) → (∀ w, 1 ≤ outdegree Q w) → Free Q K → Fintype.card W < Fintype.card V →
        Fintype.card V+d ≤ Fintype.card W + deficit Q r) (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ K) (v : V) :
      min (max ((r-1)^2) (Fintype.card V+d+1-(r-1)^2)) (1+r*t) ≤ (ball G v t).card := by
    classical
    let F := max ((r-1)^2) (Fintype.card V+d+1-(r-1)^2)
    have growth (v : V) (i : ℕ) (hi : i+1 ≤ K) :
        min F (1+r*(i+1)+((layer G v (i+1)).card-r)) ≤ (ball G v (i+1)).card := by
      induction i with
      | zero =>
        have de : (layer G v 1).card = outdegree G v := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
        have eq := card_ball_succ G v 0
        have one : (ball G v 0).card=1 := card_singleton v
        apply le_trans (min_le_right _ _)
        simp only [zero_add,mul_one] at *
        have := degrees v
        omega
      | succ i ih =>
        have old := ih (by omega)
        obtain cap | expand := slice_frontier G r K d hr hk ind hl degrees hn minimal v i (by omega)
        · exact (min_le_left _ _).trans cap
        · have cnt := card_ball_succ G v (i+1)
          by_cases large : F ≤ (ball G v (i+1)).card
          · exact (min_le_left _ _).trans (large.trans (by omega))
          · have prev : 1+r*(i+1)+((layer G v (i+1)).card-r) ≤ (ball G v (i+1)).card := by omega
            apply le_trans (min_le_right _ _)
            rw [Nat.mul_succ]
            change r ≤ (layer G v (i+1+1)).card + ((layer G v (i+1)).card-r) at expand
            omega
    have simpler (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ K) (v : V) :
      min F (1+r*t) ≤ (ball G v t).card := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      exact (min_le_min_left F (Nat.le_add_right _ _)).trans (growth v i ht')
    exact simpler t ht ht' v

  let LeastCost (r K m : ℕ) := ∀ {n d}, Witness r K n d → m ≤ n

  have no_optimal_twins {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {r K m : ℕ} (hr : 3 ≤ r) (hk : K=2*r-3)
      (upper : m ≤ r*K) (mc : Fintype.card V=m) (least : LeastCost r K m)
      (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (ind : Bound (r-1) K) (x y : V) (ne : x≠y) (same : ∀ z, G.Adj x z ↔ G.Adj y z) : False := by
    classical
    subst m
    have growth := slice_balls G r K 0 hr hk hl hd hn ind (by
      intro W _ _ Q _ ql qd qn _
      simpa using least (d:=deficit Q r) ⟨W,inferInstance,inferInstance,Q,inferInstance,ql,qd,qn,rfl,rfl⟩)
    have hi := twin_gap G (a:=r-2) (b:=r-1) (by omega : r-2+(r-1) ≤ K) hl hn
      (growth (r-2) (by omega) (by omega)) (growth (r-1) (by omega) (by omega)) x y ne same
    have lo := half_near hr hk upper (d:=0) (by decide)
    dsimp only at lo
    omega

  have optimal_debt_zero {r K m : ℕ} (hr : 3 ≤ r) (hk : K=2*r-3) (upper : m ≤ r*K)
      (least : LeastCost r K m) (ind : Bound (r-1) K) :
      ∀ d, Witness r K m d → d=0 := by
    classical
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rintro ⟨V,fi,ne,G,dc,hl,hd,hn,cost,debt⟩
      letI : Fintype V := fi
      letI : Nonempty V := ne
      letI : DecidableRel G.Adj := dc
      have deficient : ∃ x, outdegree G x<r := by
        by_contra! all
        have zero : deficit G r=0 := sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (all i))
        omega
      by_cases edge : ∃ u v, outdegree G u<r ∧ G.Adj u v ∧ r≤outdegree G v
      · obtain ⟨u,v,du,arc,dv⟩ := edge
        obtain ⟨T,it,tl,tp,tn,drop,same⟩ := clone_with_twins G r K u v arc du dv hl hd hn
        letI : DecidableRel T.Adj := it
        have count : Fintype.card (Option V)+deficit T r=m := by rw [Fintype.card_option]; omega
        have dz := ih ⟨Option V,inferInstance,inferInstance,T,it,tl,tp,tn,count,by omega⟩
        have zero : deficit T r=0 := by omega
        have reg (x : Option V) : r ≤ outdegree T x := by
          have bound : r-outdegree T x ≤ deficit T r := single_le_sum (f:=fun z => r-outdegree T z)
            (fun _ _ => Nat.zero_le _) (mem_univ x)
          omega
        exact False.elim (no_optimal_twins T hr hk upper (by omega) least tl reg tn ind none (some v) (by simp) same)
      · have bound := deficient_closed_cost G r K (by omega) ind hl hd hn deficient (by
          intro x y dx xy
          by_contra! high
          exact edge ⟨x,y,dx,xy,high⟩)
        omega

  have near_deficit (r K : ℕ) (hr : 3 ≤ r) (hk : K=2*r-3) : Bound r K := by
    classical
    have ind := large_order_deficit (r-1) K (by omega) (by omega)
    intro W _ _ G _ hl hd hn
    have witnesses : ∃ m, ∃ d, Witness r K m d :=
      ⟨_,_,W,inferInstance,inferInstance,G,inferInstance,hl,hd,hn,rfl,rfl⟩
    let m := Nat.find witnesses
    have least : LeastCost r K m := fun {n d} w => Nat.find_min' witnesses ⟨d,w⟩
    have initial := least (d:=deficit G r) ⟨W,inferInstance,inferInstance,G,inferInstance,hl,hd,hn,rfl,rfl⟩
    apply le_trans _ initial
    by_contra! bad
    obtain ⟨d,mem⟩ : ∃ d, Witness r K m d := Nat.find_spec witnesses
    have all := optimal_debt_zero hr hk (show m ≤ r*K by omega) least ind
    have dz := all d mem
    obtain ⟨V,fi,ne,D,dc,loops,pos,free,cost,debt⟩ := mem
    letI : Fintype V := fi
    letI : Nonempty V := ne
    letI : DecidableRel D.Adj := dc
    have order : Fintype.card V=m := by omega
    have full (x : V) : r ≤ outdegree D x := by
      have le : r-outdegree D x ≤ deficit D r := single_le_sum (f:=fun z => r-outdegree D z)
        (fun _ _ => Nat.zero_le _) (mem_univ x)
      omega
    have growth := slice_balls D r K 1 hr hk loops full free ind (by
      intro U _ _ Q _ ql qd qn lt
      have least' := least (d:=deficit Q r) ⟨U,inferInstance,inferInstance,Q,inferInstance,ql,qd,qn,rfl,rfl⟩
      by_contra! fail
      have eq : Fintype.card U+deficit Q r=m := by omega
      have := all (deficit Q r) ⟨U,inferInstance,inferInstance,Q,inferInstance,ql,qd,qn,eq,rfl⟩
      omega)
    have hi := balls_count D (a:=r-2) (b:=r-1) (by omega : r-2+(r-1) ≤ K) loops free
      (growth (r-2) (by omega) (by omega)) (growth (r-1) (by omega) (by omega))
    have lo := half_near hr hk (show Fintype.card V ≤ r*K by omega) (d:=1) (by decide)
    dsimp only at lo
    omega


  let twinsOf {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
      (r : ℕ) (x : V) : Finset V :=
    @Finset.filter V (fun y : V => x≠y ∧ r ≤ outdegree G x ∧ r ≤ outdegree G y ∧ ∀ z, G.Adj x z ↔ G.Adj y z) (fun _ => Classical.propDecidable _) univ

  let twinCount {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
      (r : ℕ) : ℕ := ∑ x, (twinsOf G r x).card


  have mem_twins {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) (x y : V) :
      y ∈ twinsOf G r x ↔ x≠y ∧ r ≤ outdegree G x ∧ r ≤ outdegree G y ∧ ∀ z, G.Adj x z ↔ G.Adj y z := by
    classical
    simp only [twinsOf,mem_filter,mem_univ,true_and]

  have clone_more_twins {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
      [DecidableRel G.Adj] (r K : ℕ) (u v : V) (arc : G.Adj u v) (du : outdegree G u < r)
      (dv : r ≤ outdegree G v) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x)
      (hn : Free G K) :
      ∃ (D : Digraph (Option V)) (inst : DecidableRel D.Adj),
      (∀ x, ¬D.Adj x x) ∧ (∀ x, 1 ≤ @outdegree _ _ D inst x) ∧ Free D K ∧
      @deficit _ _ D inst r + 1 = deficit G r ∧ twinCount G r + 2 ≤ @twinCount _ _ D inst r := by
    classical
    let D : Digraph (Option V) := ⟨fun x y => match x,y with
      | some a,some b => G.Adj a b
      | some a,none => a=u
      | none,some b => G.Adj v b
      | none,none => False⟩
    let dec : DecidableRel D.Adj := Classical.decRel _
    letI : DecidableRel D.Adj := dec
    let p (x : Option V) := x.getD v
    have maps (x y) (h : D.Adj x y) : G.Adj (p x) (p y) := by
      cases x with
      | none =>
        cases y with
        | none => exact False.elim h
        | some b => exact h
      | some a =>
        cases y with
        | some b => exact h
        | none =>
          have eq : a=u := h
          subst a
          exact arc
    have des (a : V) : outdegree D (some a) = outdegree G a + (if a=u then 1 else 0) := by
      simp only [outdegree,card_filter,Fintype.sum_option]
      rw [add_comm]
      congr 1
      · apply sum_congr rfl
        intro b _
        by_cases adj : G.Adj a b <;> simp [D,adj]
      · by_cases eq : a=u <;> simp [D,eq]
    have den : outdegree D none = outdegree G v := by
      simp only [outdegree,card_filter,Fintype.sum_option]
      rw [if_neg (show ¬D.Adj none none from id),zero_add]
      apply sum_congr rfl
      intro b _
      by_cases adj : G.Adj v b <;> simp [D,adj]
    refine ⟨D,dec,fun x h => hl _ (maps x x h),?_,free_hom p maps hl hn,?_,?_⟩
    · intro x
      cases x with
      | none => simpa only [den] using hd v
      | some a => rw [des]; exact (hd a).trans (Nat.le_add_right _ _)
    · have per (a : V) : r-outdegree D (some a) + (if a=u then 1 else 0) = r-outdegree G a := by
        rw [des]
        by_cases eq : a=u <;> simp [eq] <;> omega
      have sum := sum_congr (s₁ := (univ : Finset V)) rfl (fun a _ => per a)
      simp only [sum_add_distrib, sum_ite_eq',mem_univ,if_true] at sum
      simpa [deficit,Fintype.sum_option,den, Nat.sub_eq_zero_of_le dv] using sum
    · have vne : v≠u := fun e => hl u (e ▸ arc)
      have follows (a : V) (ha : r ≤ outdegree G a) : r ≤ outdegree D (some a) := by
        rw [des]
        omega
      have old (x y : V) (hy : y ∈ twinsOf G r x) : some y ∈ twinsOf D r (some x) := by
        have mem := (mem_twins G r x y).mp hy
        rcases mem with ⟨ne,dx,dy,same⟩
        apply (mem_twins D r (some x) (some y)).mpr
        refine ⟨fun h => ne (Option.some_injective _ h),follows _ dx,follows _ dy,?_⟩
        intro z
        cases z with
        | some z => exact same z
        | none =>
          have xu : x≠u := fun e => (Nat.not_le_of_lt du) (e ▸ dx)
          have yu : y≠u := fun e => (Nat.not_le_of_lt du) (e ▸ dy)
          simp [D,xu,yu]
      let emb : V ↪ Option V := ⟨some,Option.some_injective _⟩
      have image (x : V) : (twinsOf G r x).map emb ⊆ twinsOf D r (some x) := by
        rintro _ hh
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hh
        exact old x y hy
      have eqN : ∀ z, D.Adj none z ↔ D.Adj (some v) z := by
        intro z
        cases z <;> simp [D,vne]
      have extra : none ∈ twinsOf D r (some v)  := (mem_twins D r (some v) none).mpr ⟨by simp,follows _ dv,
        by simpa [den] using dv,fun z => (eqN z).symm⟩
      have seed : some v ∈ twinsOf D r none  := (mem_twins D r none (some v)).mpr ⟨by simp,
        by simpa [den] using dv,follows _ dv,eqN⟩
      have rows (x : V) : (twinsOf G r x).card + (if x=v then 1 else 0) ≤ (twinsOf D r (some x)).card := by
        by_cases eq : x=v
        · subst x
          have strict : (twinsOf G r v).map emb ⊂ twinsOf D r (some v) := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨image _,fun e => ?_⟩
            obtain ⟨w,_,im⟩ := mem_map.mp (e ▸ extra)
            exact Option.some_ne_none w im
          have lt := card_lt_card strict
          simpa using lt
        · simpa [eq] using card_le_card (image x)
      have sum := sum_le_sum (s:=(univ:Finset V)) (fun x _ => rows x)
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at sum
      have seed' := card_pos.mpr (show (twinsOf D r none).Nonempty from ⟨some v,seed⟩)
      unfold twinCount
      rw [Fintype.sum_option]
      omega


  have fill_deficits (r K : ℕ) (hr : 2 ≤ r) (ind : Bound (r-1) K) :
      ∀ d, ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
      (∀ x, ¬G.Adj x x) → (∀ x, 1 ≤ outdegree G x) → Free G K → deficit G r=d →
      Fintype.card V+d ≤ r*K →
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (Q : Digraph W) (_ : DecidableRel Q.Adj),
      (∀ x, ¬Q.Adj x x) ∧ (∀ x, r ≤ outdegree Q x) ∧ Free Q K ∧
      Fintype.card W=Fintype.card V+d ∧ twinCount G r + 2*d ≤ twinCount Q r := by
    classical
    intro d
    induction d with
    | zero =>
      intro V _ _ G _ hl hd hn cost _
      refine ⟨V,inferInstance,inferInstance,G,inferInstance,hl,?_,hn,by simp,by simp⟩
      intro x
      have le : r-outdegree G x ≤ deficit G r := single_le_sum (f:=fun z => r-outdegree G z)
        (fun _ _ => Nat.zero_le _) (mem_univ x)
      omega
    | succ d ih =>
      intro V _ _ G _ hl hd hn cost order
      have deficient : ∃ x, outdegree G x<r := by
        by_contra! all
        have z : deficit G r=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (all x))
        omega
      by_cases edge : ∃ u v, outdegree G u<r ∧ G.Adj u v ∧ r≤outdegree G v
      · obtain ⟨u,v,du,uv,dv⟩ := edge
        obtain ⟨T,it,tl,tp,tn,drop,more⟩ := clone_more_twins G r K u v uv du dv hl hd hn
        letI : DecidableRel T.Adj := it
        have card := Fintype.card_option (α:=V)
        obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,size,pairs⟩ := ih (Option V) T tl tp tn (by omega) (by omega)
        exact ⟨W,iw,nw,Q,iq,ql,qd,qn,by omega,by omega⟩
      · have bound := deficient_closed_cost G r K hr ind hl hd hn deficient (by
          intro x y dx xy
          by_contra! high
          exact edge ⟨x,y,dx,xy,high⟩)
        omega

  have count_missed {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {a b K P Q r : ℕ} (budget : a+b ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
      (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card) :
      Fintype.card V * (P+Q) + twinCount G r ≤ Fintype.card V*(Fintype.card V+1) := by
    classical
    let I (v : V) : Finset V := @Finset.filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
    have cap (v : V) : (ball G v a).card + (I v).card + (twinsOf G r v).card ≤ Fintype.card V+1 := by
      have common : ball G v a ∩ I v ⊆ {v} := by
        intro z hz
        exact mem_singleton.mpr (no_two_balls G budget hl hn v z (mem_inter.mp hz).1 ((@Finset.mem_filter V (fun w : V => v ∈ ball G w b) (fun _ => Classical.propDecidable _) univ z).mp (mem_inter.mp hz).2).2)
      have away : Disjoint (ball G v a ∪ I v) (twinsOf G r v) := by
        apply disjoint_left.mpr
        intro y hq ht
        obtain ⟨ne,_,_,same⟩ := (mem_twins G r v y).mp ht
        rcases mem_union.mp hq with f|rev
        · exact twin_far G (by omega) hl hn v y ne same f
        · exact twin_far G (by omega) hl hn y v ne.symm (fun z => (same z).symm) ((@Finset.mem_filter V (fun w : V => v ∈ ball G w b) (fun _ => Classical.propDecidable _) univ y).mp rev).2
      have ov := card_le_card common
      have total := card_le_univ ((ball G v a ∪ I v) ∪ twinsOf G r v)
      rw [card_union_of_disjoint away] at total
      have both := card_union_add_card_inter (ball G v a) (I v)
      simp only [card_singleton] at ov
      omega
    have exchange : ∑ v, (I v).card = ∑ x, (ball G x b).card := by
      unfold I
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      let z : Finset V := ball G x b
      letI decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
      have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
      have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
      simpa only [idx,Nat.cast_id] using formula
    have low := sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.add_le_add (first v) (last v))
    have high := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,exchange] at low high
    unfold twinCount
    rw [Nat.mul_add,Nat.mul_succ]
    omega

  have punctured_cost {V : Type} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hr : 1 ≤ r)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (v : V) (j : ℕ) (hj : j+2 ≤ K) (few : (layer G v (j+2)).card<r) :
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (Q : Digraph W) (_ : DecidableRel Q.Adj),
      (∀ x, ¬Q.Adj x x) ∧ (∀ x, 1 ≤ outdegree Q x) ∧ Free Q K ∧
      Fintype.card W+1=(ball G v (j+1)).card ∧
      deficit Q r ≤ (layer G v (j+1)).card*(layer G v (j+2)).card ∧
      deficit Q (r-1) ≤ (layer G v (j+1)).card*((layer G v (j+2)).card-1) := by
    classical
    let B := ball G v (j+1)
    let S := B.erase v
    let L := layer G v (j+1)
    let E := layer G v (j+2)
    let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
    letI : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have eqB : (ball G v (j+2)).card = B.card + E.card := card_ball_succ G v (j+1)
    have hvB : v ∈ B := self_mem_ball G v (j+1)
    have cardS : S.card+1=B.card := card_erase_add_one hvB
    have Lsub : L ⊆ S := by
      intro x hx
      apply mem_erase.mpr
      exact ⟨fun h => disjoint_left.mp (disjoint_ball_layer G v j) (self_mem_ball G v j) (show v ∈ L by simpa only [← h] using (show x ∈ L from hx)),mem_union_right _ hx⟩
    have neS : Nonempty S := by
      obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (degrees v))
      have vw : G.Adj v w := (mem_filter.mp hw).2
      exact ⟨⟨w,mem_erase.mpr ⟨fun e => hl v (e ▸ vw), ball_mono G v (by omega : 1 ≤ j+1)
        (adj_mem_ball_succ G v 0 (mem_singleton_self v) vw)⟩⟩⟩
    letI := neS
    have small : E.card < r := few
    have bounds (x : S) : outdegree G x.1 ≤ outdegree Q x + (if x.val ∈ L then E.card else 0) := by
      have fx := (mem_erase.mp x.property).2
      have away {y} (hxy : G.Adj x.val y) : y ≠ v := by
        intro e
        exact not_adj_root_of_mem_ball G hl hn v (by omega : j+1 < K) fx (e ▸ hxy)
      by_cases front : x.val ∈ L
      · rw [if_pos front]
        apply outdegree_le_induced_add_outside G S E x
        intro y xy
        have hy := adj_mem_ball_succ G v (j+1) fx xy
        rcases mem_union.mp hy with inside | external
        · exact Or.inl (mem_erase.mpr ⟨away xy,inside⟩)
        · exact Or.inr external
      · rw [if_neg front,add_zero]
        apply le_of_eq
        apply Eq.symm
        apply outdegree_induced_eq_of_subset G S x
        intro y xy
        have xi : x.val ∈ ball G v j := (mem_union.mp fx).resolve_right front
        exact mem_erase.mpr ⟨away xy,adj_mem_ball_succ G v j xi xy⟩
    have pos (x : S) : 1 ≤ outdegree Q x := by
      have b := bounds x
      have d := degrees x.val
      split at b <;> omega
    have cost : deficit Q r ≤ L.card*E.card := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          omega
        _ = ∑ x ∈ S, if x ∈ L then E.card else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card else 0)
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    have cost2 : deficit Q (r-1) ≤ L.card*(E.card-1) := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card-1 else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          by_cases inL : x.val ∈ L <;> simp only [inL,if_true,if_false] at b ⊢ <;> omega
        _ = ∑ x ∈ S, if x ∈ L then E.card-1 else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card-1 else 0)
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    exact ⟨S,inferInstance,neS,Q,inferInstance,fun x => hl x.val,pos,
      free_hom Subtype.val (fun _ _ h => h) hl hn,by simpa using cardS,cost,cost2⟩

  have even_number {u s t z : ℕ} (total : s+t ≤ 2*(u+4)-1)
      (cost : (u+3)*(2*u+4)+1 ≤ z+s*(t-1)) : (u+3)^2-(u+4) ≤ z+1+t := by
    by_cases zero : t=0 ∨ s=0
    · rcases zero with h|h <;> simp [h] at cost ⊢ <;> nlinarith
    have thin : t+(s-(u+4)) < u+4 ∨ u+4 ≤ t := by omega
    have tot : (s-1)+(t-1) ≤ 2*u+5 := by omega
    have sq := Nat.mul_self_le_mul_self tot
    have prod : 4*((s-1)*(t-1)) ≤ ((s-1)+(t-1))^2 := by
      zify
      nlinarith [sq_nonneg (((s-1:ℕ):ℤ)-(t-1:ℕ))]
    have prod' : (s-1)*(t-1) ≤ (u+3)*(u+2) := by nlinarith
    have se : s=s-1+1 := by omega
    have te : t=t-1+1 := by omega
    have hi : (u+3)^2 ≤ (z+1+t)+(u+4) := by nlinarith [congrArg (fun k => k*(t-1)) se]
    omega

  have even_strong_number {u s t z : ℕ} (total : s+t ≤ 2*(u+4)-2)
      (cost : (u+3)*(2*u+4)+1 ≤ z+s*(t-1)) : (u+3)^2 ≤ z+1+t := by
    by_cases zero : t=0 ∨ s=0
    · rcases zero with h|h <;> simp [h] at cost ⊢ <;> nlinarith
    have tot : (s-1)+(t-1) ≤ 2*(u+2) := by omega
    have sq := Nat.mul_self_le_mul_self tot
    have prod : 4*((s-1)*(t-1)) ≤ ((s-1)+(t-1))^2 := by
      zify
      nlinarith [sq_nonneg (((s-1:ℕ):ℤ)-(t-1:ℕ))]
    have prod' : (s-1)*(t-1) ≤ (u+2)^2 := by nlinarith
    have se : s=s-1+1 := by omega
    have te : t=t-1+1 := by omega
    nlinarith [congrArg (fun k => k*(t-1)) se]

  have even_preceding {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (u : ℕ)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, u+4 ≤ outdegree G x) (hn : Free G (2*u+4))
      (v : V) (i : ℕ) (hi : i ≤ u+1) : 1+(u+4)*i ≤ (ball G v i).card := by
    classical
    let r := u+4
    let K := 2*u+4
    let F := (u+3)^2-(u+4)
    have ind := large_order_deficit (u+3) K (by omega) (by dsimp [K] <;> omega)
    have growth (j : ℕ) (hj : j+1 ≤ K) :
        min F (1+r*(j+1)+((layer G v (j+1)).card-r)) ≤ (ball G v (j+1)).card := by
      induction j with
      | zero =>
        have de := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
        have eq := card_ball_succ G v 0
        have one : (ball G v 0).card=1 := card_singleton v
        change (layer G v 1).card=outdegree G v at de
        apply le_trans (min_le_right _ _)
        simp only [zero_add,mul_one] at *
        dsimp [r]
        have := degrees v
        omega
      | succ j ih =>
        have old := ih (by omega)
        have cnt := card_ball_succ G v (j+1)
        by_cases grow : r ≤ (layer G v (j+1+1)).card+((layer G v (j+1)).card-r)
        · by_cases large : F ≤ (ball G v (j+1)).card
          · exact (min_le_left _ _).trans (large.trans (by omega))
          · have prev : 1+r*(j+1)+((layer G v (j+1)).card-r) ≤ (ball G v (j+1)).card := by omega
            apply le_trans (min_le_right _ _)
            rw [Nat.mul_succ]
            omega
        · obtain ⟨W,fi,ne,Q,dc,ql,qd,qn,sz,_,cost⟩ := punctured_cost G r K (by dsimp [r] <;> omega) hl degrees hn v j hj (by change (layer G v (j+1+1)).card < r; omega)
          letI : Fintype W := fi
          letI : Nonempty W := ne
          letI : DecidableRel Q.Adj := dc
          have low := ind W Q ql qd qn
          have rm : r-1=u+3 := by dsimp [r] <;> omega
          rw [rm] at cost
          have th := even_number (u:=u) (s:=(layer G v (j+1)).card) (t:=(layer G v (j+1+1)).card)
            (by dsimp [r] at grow <;> omega) (low.trans (Nat.add_le_add_left cost _))
          change Fintype.card W+1=(ball G v (j+1)).card at sz
          change (u+3)^2-(u+4) ≤ Fintype.card W+1+(layer G v (j+1+1)).card at th
          apply le_trans (min_le_left _ _)
          change (u+3)^2-(u+4) ≤ _
          omega
    cases i with
    | zero => simp [ball]
    | succ j =>
      have rad : j+1 ≤ K := by dsimp [K] <;> omega
      have b := growth j rad
      have iBound := Nat.mul_le_mul_left (u+4) hi
      have eq : 1+(u+4)*(u+1)+(u+4)=(u+3)^2 := by ring
      dsimp [r,F] at b
      omega

  have even_half {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (u : ℕ)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, u+4 ≤ outdegree G x) (hn : Free G (2*u+4))
      (v : V) : (u+3)^2-1 ≤ (ball G v (u+2)).card := by
    classical
    let r := u+4
    let K := 2*u+4
    let A := (u+3)^2
    let s := (layer G v (u+1)).card
    let t := (layer G v (u+2)).card
    have m := even_preceding G u hl degrees hn v u (by omega)
    have m' := even_preceding G u hl degrees hn v (u+1) (by omega)
    have n0 := card_ball_succ G v u
    have n1 := card_ball_succ G v (u+1)
    change (ball G v (u+1)).card=(ball G v u).card+s at n0
    change (ball G v (u+2)).card=(ball G v (u+1)).card+t at n1
    have eq : 1+(u+4)*u+2*(u+4)=(u+3)^2 := by ring
    have eq' : 1+(u+4)*(u+1)+(u+4)=(u+3)^2 := by ring
    by_contra! small
    have few : t < r := by dsimp [r] <;> omega
    obtain ⟨W,fi,ne,Q,dc,ql,qd,qn,sz,_,cost⟩ := punctured_cost G r K (by dsimp [r] <;> omega)
      hl degrees hn v u (by dsimp [K] <;> omega) few
    letI : Fintype W := fi
    letI : Nonempty W := ne
    letI : DecidableRel Q.Adj := dc
    have low := large_order_deficit (u+3) K (by omega) (by dsimp [K] <;> omega) W Q ql qd qn
    have rm : r-1=u+3 := by dsimp [r] <;> omega
    rw [rm] at cost
    change deficit Q (u+3) ≤ s*(t-1) at cost
    have cert := even_strong_number (u:=u) (s:=s) (t:=t) (by omega)
      (low.trans (Nat.add_le_add_left cost _))
    omega

  have even_regular {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (u : ℕ)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, u+4 ≤ outdegree G x) (hn : Free G (2*u+4))
      (upper : Fintype.card V ≤ (u+4)*(2*u+4)) : False := by
    classical
    let r := u+4
    let K := 2*u+4
    let A := (u+3)^2
    have ar : 2*A = r*K+2 := by dsimp [A,r,K]; ring
    have rpos : 2 ≤ r := by dsimp [r] <;> omega
    have rm : r-1=u+3 := by dsimp [r] <;> omega
    have ind : Bound (r-1) K := large_order_deficit _ _ (by omega) (by dsimp [K,r] <;> omega)
    have all (v : V) : A ≤ (ball G v (u+2)).card := by
      by_contra! short
      let s := (layer G v (u+1)).card
      let t := (layer G v (u+2)).card
      have m := even_preceding G u hl degrees hn v u (by omega)
      have m' := even_preceding G u hl degrees hn v (u+1) (by omega)
      have n0 := card_ball_succ G v u
      have n1 := card_ball_succ G v (u+1)
      change (ball G v (u+1)).card=(ball G v u).card+s at n0
      change (ball G v (u+2)).card=(ball G v (u+1)).card+t at n1
      have eq : 1+(u+4)*u+2*r=A := by dsimp [A,r]; ring
      have eq' : 1+(u+4)*(u+1)+r=A := by dsimp [A,r]; ring
      have few : t < r := by omega
      obtain ⟨W,fi,ne,Q,dc,ql,qd,qn,sz,cost,_⟩ := punctured_cost G r K (by omega)
        hl degrees hn v u (by dsimp [K] <;> omega) few
      letI : Fintype W := fi
      letI : Nonempty W := ne
      letI : DecidableRel Q.Adj := dc
      change deficit Q r ≤ s*t at cost
      have prod : (s-1)*t ≤ A := by
        have b := small_frontier_product (r:=r) (s:=s) (t:=t) (by omega) (by omega)
        simpa [A,rm] using b
      have lowcost : Fintype.card W+deficit Q r ≤ r*K := by
        by_cases zero : s=0
        · rw [zero,zero_mul] at cost
          omega
        · have e : s=(s-1)+1 := by omega
          have mul : s*t=(s-1)*t+t := by conv_lhs => rw [e,Nat.add_mul,one_mul]
          omega
      obtain ⟨U,iu,nu,D,id,dl,dd,dn,order,pairs⟩ := fill_deficits r K rpos ind (deficit Q r) W Q ql qd qn rfl lowcost
      letI : Fintype U := iu
      letI : Nonempty U := nu
      letI : DecidableRel D.Adj := id
      have grow := even_half D u dl dd dn
      have single := balls_count D (a:=u+2) (b:=u+2) (by dsimp [K] <;> omega : (u+2)+(u+2) ≤ K) dl dn grow grow
      have double := count_missed D (r:=r) (a:=u+2) (b:=u+2)
        (by dsimp [K] <;> omega : (u+2)+(u+2) ≤ K) dl dn grow grow
      change A-1+(A-1) ≤ Fintype.card U+1 at single
      change Fintype.card U*(A-1+(A-1))+twinCount D r ≤ Fintype.card U*(Fintype.card U+1) at double
      have nle : Fintype.card U ≤ A-1+(A-1) := by omega
      have mul := Nat.mul_le_mul_left (Fintype.card U) nle
      rw [Nat.mul_succ] at double
      omega
    have impossible := balls_count G (a:=u+2) (b:=u+2) (by dsimp [K] <;> omega : (u+2)+(u+2) ≤ K) hl hn all all
    change Fintype.card V ≤ r*K at upper
    omega

  have even_deficit (u : ℕ) : Bound (u+4) (2*u+4) := by
    classical
    let r := u+4
    let K := 2*u+4
    have ind : Bound (r-1) K := large_order_deficit _ _ (by dsimp [r] <;> omega) (by dsimp [r,K] <;> omega)
    intro V _ _ G _ hl hd hn
    by_contra! short
    obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,order,_⟩ := fill_deficits r K (by dsimp [r] <;> omega) ind (deficit G r)
      V G hl hd hn rfl (by dsimp [r,K] <;> omega)
    letI : Fintype W := iw
    letI : Nonempty W := nw
    letI : DecidableRel Q.Adj := iq
    exact even_regular Q u ql qd qn (by dsimp [r] at order <;> omega)



  let lowSet {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) : Finset V :=
    @Finset.filter V (fun x : V => outdegree G x < r) (fun x => Nat.decLt (outdegree G x) r) univ


  let squareDebt {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :=
    ∑ x, (r-outdegree G x)*((r-outdegree G x)+1)

  have clone_batch {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (r K : ℕ) (u v : V) (uv : G.Adj u v) (du : outdegree G u<r) (dv : r ≤ outdegree G v)
      (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x) (hn : Free G K) :
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (T : Digraph W) (_ : DecidableRel T.Adj),
      (∀ x, ¬T.Adj x x) ∧ (∀ x, 1 ≤ outdegree T x) ∧ Free T K ∧
      Fintype.card W+deficit T r=Fintype.card V+deficit G r ∧ deficit T r<deficit G r ∧
      twinCount G r+squareDebt G r ≤ twinCount T r+squareDebt T r ∧ (lowSet T r).card ≤ (lowSet G r).card := by
    classical
    let d := r-outdegree G u
    let T : Digraph (V ⊕ Fin d) := ⟨fun a b => match a,b with
      | Sum.inl x,Sum.inl y => G.Adj x y
      | Sum.inl x,Sum.inr _ => x=u
      | Sum.inr _,Sum.inl y => G.Adj v y
      | Sum.inr _,Sum.inr _ => False⟩
    letI dec : DecidableRel T.Adj := Classical.decRel _
    let p : (V ⊕ Fin d) → V := Sum.elim id (fun _ => v)
    have map' (x y : (V ⊕ Fin d)) (arc : T.Adj x y) : G.Adj (p x) (p y) := by
      cases x with
      | inl x =>
        cases y with
        | inl y => exact arc
        | inr y =>
          have eq : x = u := arc
          subst x
          exact uv
      | inr x =>
        cases y with
        | inl y => exact arc
        | inr y => exact False.elim arc
    have de (x : V) : outdegree T (.inl x) = outdegree G x + (if x=u then d else 0) := by
      unfold outdegree
      simp only [card_filter,Fintype.sum_sum_type]
      congr 1
      · apply sum_congr rfl
        intro y _
        by_cases e : G.Adj x y <;> simp [T,e]
      · by_cases h : x=u <;> simp [T,h]
    have dr (w : Fin d) : outdegree T (.inr w) = outdegree G v := by
      unfold outdegree
      simp only [card_filter,Fintype.sum_sum_type]
      have zero : (∑ q : Fin d, if T.Adj (.inr w) (.inr q) then 1 else 0)=0 := by
        apply sum_eq_zero
        intro q _
        rw [if_neg (show ¬T.Adj (.inr w) (.inr q) from id)]
      rw [zero,add_zero]
      apply sum_congr rfl
      intro y _
      by_cases e : G.Adj v y <;> simp [T,e]
    have full (x : V) (h : r ≤ outdegree G x) : r ≤ outdegree T (.inl x) :=
      (h.trans (Nat.le_add_right _ _)).trans_eq (de x).symm
    have vu : v≠u := fun eq => hl u (eq ▸ uv)
    have fe : Fintype.card (V ⊕ Fin d)=Fintype.card V+d := by simp
    have old (x : V) : r-outdegree T (.inl x)=(if x=u then 0 else r-outdegree G x) := by
      rw [de]
      by_cases h : x=u <;> simp [h,d] <;> omega
    have right (w : Fin d) : r-outdegree T (.inr w)=0 := Nat.sub_eq_zero_of_le (dv.trans_eq (dr w).symm)
    have drop : deficit T r+d=deficit G r := by
      unfold deficit
      simp only [Fintype.sum_sum_type,right,sum_const_zero,add_zero]
      have per (x : V) : (r-outdegree T (.inl x))+(if x=u then d else 0)=r-outdegree G x := by
        rw [old]
        by_cases h : x=u <;> simp [h,d]
      have sum := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => per x)
      simpa [sum_add_distrib] using sum
    have drop2 : squareDebt T r+d*(d+1)=squareDebt G r := by
      unfold squareDebt
      simp only [Fintype.sum_sum_type,right,zero_mul,sum_const_zero,add_zero]
      have per (x : V) : (r-outdegree T (.inl x))*(r-outdegree T (.inl x)+1)+(if x=u then d*(d+1) else 0)=
          (r-outdegree G x)*(r-outdegree G x+1) := by
        rw [old]
        by_cases h : x=u <;> simp [h,d]
      have sum := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => per x)
      simpa [sum_add_distrib] using sum
    let left : V ↪ (V ⊕ Fin d) := ⟨Sum.inl,Sum.inl_injective⟩
    let clones : Finset (V ⊕ Fin d) := univ.map (⟨Sum.inr,Sum.inr_injective⟩ : Fin d ↪ (V ⊕ Fin d))
    have cv : Sum.inl v ∉ clones := by simp [clones]
    have cc : clones.card=d := by simp [clones]
    have twins (z : Fin d) (y : (V ⊕ Fin d)) : T.Adj (.inr z) y ↔ T.Adj (.inl v) y := by
      cases y <;> simp [T,vu]
    have oldmap (x : V) : (twinsOf G r x).map left ⊆ twinsOf T r (.inl x) := by
      intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
      obtain ⟨ne,dx,dy,same⟩ := (mem_twins G r x y).mp hy
      apply (mem_twins T r _ _).mpr
      refine ⟨fun e => ne (Sum.inl.inj e),full _ dx,full _ dy,?_⟩
      intro z
      cases z with
      | inl z => exact same z
      | inr z =>
        have xu : x≠u := fun e => (Nat.not_le_of_lt du) (e ▸ dx)
        have yu : y≠u := fun e => (Nat.not_le_of_lt du) (e ▸ dy)
        simp [left,T,xu,yu]
    have cloneV (w : Fin d) : Sum.inr w ∈ twinsOf T r (.inl v) :=
      (mem_twins T r _ _).mpr ⟨by simp,full _ dv,dv.trans_eq (dr w).symm, fun z => (twins w z).symm⟩
    have rows (x : V) : (twinsOf G r x).card+(if x=v then d else 0) ≤ (twinsOf T r (.inl x)).card := by
      by_cases h : x=v
      · subst x
        have dis : Disjoint ((twinsOf G r v).map left) clones := by
          apply disjoint_left.mpr
          rintro _ ha hb
          obtain ⟨w,_,rfl⟩ := mem_map.mp ha
          simpa [clones,left] using hb
        have sub : (twinsOf G r v).map left ∪ clones ⊆ twinsOf T r (.inl v) := by
          apply union_subset (oldmap _)
          intro y hy
          obtain ⟨w,_,rfl⟩ := mem_map.mp hy
          exact cloneV w
        have bound := card_le_card sub
        simpa [card_union_of_disjoint dis,cc] using bound
      · simpa [h] using card_le_card (oldmap x)
    have rightRows (w : Fin d) : d ≤ (twinsOf T r (.inr w)).card := by
      have wc : Sum.inr w ∈ clones := mem_map.mpr ⟨w,mem_univ _,rfl⟩
      let C : Finset (V ⊕ Fin d) := insert (.inl v) clones
      have ww : Sum.inr w ∈ C := mem_insert_of_mem wc
      have sub : C.erase (.inr w) ⊆ twinsOf T r (.inr w) := by
        intro z hz
        obtain ⟨ne,zC⟩ := mem_erase.mp hz
        rcases mem_insert.mp zC with h|h
        · subst z
          exact (mem_twins T r _ _).mpr ⟨ne.symm,dv.trans_eq (dr w).symm,full _ dv,twins w⟩
        · obtain ⟨q,_,rfl⟩ := mem_map.mp h
          exact (mem_twins T r _ _).mpr ⟨ne.symm,dv.trans_eq (dr w).symm,dv.trans_eq (dr q).symm,
            fun z => (twins w z).trans (twins q z).symm⟩
      have bound := card_le_card sub
      have sz := card_erase_add_one ww
      have csz : C.card=d+1 := by simp [C,card_insert_of_notMem cv,cc]
      omega
    have ls := sum_le_sum (s := (univ:Finset V)) (fun x _ => rows x)
    have rs := sum_le_sum (s := (univ:Finset (Fin d))) (fun w _ => rightRows w)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at ls
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at rs
    have add : twinCount G r+d*(d+1) ≤ twinCount T r := by
      unfold twinCount
      rw [Fintype.sum_sum_type,Nat.mul_succ]
      omega
    have lsCard : (lowSet T r).card ≤ (lowSet G r).card := by
      have sub : lowSet T r ⊆ (lowSet G r).map left := by
        intro y hy
        have dy : outdegree T y<r := (mem_filter.mp hy).2
        cases y with
        | inl x =>
          apply mem_map.mpr
          refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
          rw [de] at dy
          omega
        | inr x => exact False.elim ((Nat.not_le_of_lt dy) (dv.trans_eq (dr x).symm))
      simpa using card_le_card sub
    letI : Nonempty (V ⊕ Fin d) := ⟨.inl u⟩
    refine ⟨(V ⊕ Fin d),inferInstance,inferInstance,T,dec,fun x e => hl _ (map' x x e),?_,free_hom p map' hl hn,by omega,?_,by omega,lsCard⟩
    · intro x
      cases x with
      | inl x => rw [de]; exact (hd x).trans (Nat.le_add_right _ _)
      | inr x => exact (hd v).trans_eq (dr x).symm
    · have pos : 0 < d := by dsimp [d]; omega
      omega

  have square_debt_floor {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :
      4*deficit G r ≤ squareDebt G r+2*(lowSet G r).card := by
    classical
    have point (x : V) :
        4*(r-outdegree G x) ≤ (r-outdegree G x)*((r-outdegree G x)+1)+(if outdegree G x < r then 2 else 0) := by
      split_ifs with h
      · let u := r-outdegree G x
        change 4*u ≤ u*(u+1)+2
        by_cases sm : u≤2
        · interval_cases u <;> decide
        · have two := Nat.mul_le_mul_left u (show 3 ≤ u by omega)
          nlinarith
      · have z : r-outdegree G x=0 := by omega
        simp [z]
    have sum := sum_le_sum (s:=(univ:Finset V)) (fun x _ => point x)
    simp only [sum_add_distrib,←mul_sum] at sum
    have ident : (∑ x : V, if outdegree G x < r then 2 else 0)=2*(lowSet G r).card := by
      rw [←sum_filter]
      simp [lowSet,Nat.mul_comm]
    rw [ident] at sum
    exact sum

  have fill_batches (r K : ℕ) (hr : 2 ≤ r) (ind : Bound (r-1) K) :
      ∀ k, ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
      (∀ x, ¬G.Adj x x) → (∀ x, 1 ≤ outdegree G x) → Free G K → deficit G r=k →
      (Fintype.card V+k ≤ r*K ∨ (lowSet G r).card ≤ K) →
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (Q : Digraph W) (_ : DecidableRel Q.Adj),
      (∀ x, ¬Q.Adj x x) ∧ (∀ x, r ≤ outdegree Q x) ∧ Free Q K ∧
      Fintype.card W=Fintype.card V+k ∧ twinCount G r+squareDebt G r ≤ twinCount Q r := by
    classical
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V _ _ G _ hl hd hn cost bound
      by_cases someLow : ∃ x, outdegree G x<r
      · by_cases edge : ∃ u v, outdegree G u<r ∧ G.Adj u v ∧ r≤outdegree G v
        · obtain ⟨u,v,du,uv,dv⟩ := edge
          obtain ⟨T,fi,ne,D,dc,dl,dd,dn,ord,lt,twins,low⟩ := clone_batch G r K u v uv du dv hl hd hn
          letI : Fintype T := fi
          letI : Nonempty T := ne
          letI : DecidableRel D.Adj := dc
          have cond : Fintype.card T+deficit D r ≤ r*K ∨ (lowSet D r).card ≤ K := by
            rcases bound with b|b
            · left; omega
            · right; omega
          obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,card,full⟩ := ih (deficit D r) (by omega) T D dl dd dn rfl cond
          exact ⟨W,iw,nw,Q,iq,ql,qd,qn,by omega,twins.trans full⟩
        · have closed : ∀ x y, outdegree G x<r → G.Adj x y → outdegree G y<r := by
            intro x y dx xy
            by_contra! high
            exact edge ⟨x,y,dx,xy,high⟩
          rcases bound with b|b
          · have large := deficient_closed_cost G r K hr ind hl hd hn someLow closed
            omega
          · let S := lowSet G r
            obtain ⟨u,hu⟩ := someLow
            letI : Nonempty S := ⟨⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩⟩
            let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
            letI : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
            have reg (x : S) : outdegree Q x=outdegree G x.val := by
              apply outdegree_induced_eq_of_subset G S x
              intro y xy
              exact mem_filter.mpr ⟨mem_univ _,closed x.val y (mem_filter.mp x.property).2 xy⟩
            have big := cardinal_of_free Q K (fun x => hl x.val) (fun x => (hd x.val).trans_eq (reg x).symm)
              (free_hom Subtype.val (fun _ _ e => e) hl hn)
            rw [Fintype.card_coe] at big
            change S.card ≤ K at b
            omega
      · push_neg at someLow
        have z : deficit G r=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (someLow x))
        have z2 : squareDebt G r=0 := by simp [squareDebt,fun x => Nat.sub_eq_zero_of_le (someLow x)]
        exact ⟨V,inferInstance,inferInstance,G,inferInstance,hl,someLow,hn,by omega,by omega⟩

  have punctured_profile {V : Type} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hr : 1 ≤ r)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (v : V) (j : ℕ) (hj : j+2 ≤ K) (few : (layer G v (j+2)).card<r) :
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (Q : Digraph W) (_ : DecidableRel Q.Adj),
      (∀ x, ¬Q.Adj x x) ∧ (∀ x, 1 ≤ outdegree Q x) ∧ Free Q K ∧
      Fintype.card W+1=(ball G v (j+1)).card ∧
      deficit Q r ≤ (layer G v (j+1)).card*(layer G v (j+2)).card ∧
      deficit Q (r-1) ≤ (layer G v (j+1)).card*((layer G v (j+2)).card-1) ∧
      (lowSet Q r).card ≤ (layer G v (j+1)).card ∧
      deficit Q r ≤ ∑ y ∈ layer G v (j+2), ((layer G v (j+1)).filter (fun x => G.Adj x y)).card := by
    classical
    let B := ball G v (j+1)
    let S := B.erase v
    let L := layer G v (j+1)
    let E := layer G v (j+2)
    let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
    letI : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have eqB : (ball G v (j+2)).card = B.card + E.card := card_ball_succ G v (j+1)
    have hvB : v ∈ B := self_mem_ball G v (j+1)
    have cardS : S.card+1=B.card := card_erase_add_one hvB
    have Lsub : L ⊆ S := by
      intro x hx
      apply mem_erase.mpr
      exact ⟨fun h => disjoint_left.mp (disjoint_ball_layer G v j) (self_mem_ball G v j) (show v ∈ L by simpa only [← h] using (show x ∈ L from hx)),mem_union_right _ hx⟩
    have neS : Nonempty S := by
      obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (degrees v))
      have vw : G.Adj v w := (mem_filter.mp hw).2
      exact ⟨⟨w,mem_erase.mpr ⟨fun e => hl v (e ▸ vw), ball_mono G v (by omega : 1 ≤ j+1)
        (adj_mem_ball_succ G v 0 (mem_singleton_self v) vw)⟩⟩⟩
    letI := neS
    have small : E.card < r := few
    have bounds (x : S) : outdegree G x.1 ≤ outdegree Q x + (if x.val ∈ L then E.card else 0) := by
      have fx := (mem_erase.mp x.property).2
      have away {y} (hxy : G.Adj x.val y) : y ≠ v := by
        intro e
        exact not_adj_root_of_mem_ball G hl hn v (by omega : j+1 < K) fx (e ▸ hxy)
      by_cases front : x.val ∈ L
      · rw [if_pos front]
        apply outdegree_le_induced_add_outside G S E x
        intro y xy
        have hy := adj_mem_ball_succ G v (j+1) fx xy
        rcases mem_union.mp hy with inside | external
        · exact Or.inl (mem_erase.mpr ⟨away xy,inside⟩)
        · exact Or.inr external
      · rw [if_neg front,add_zero]
        apply le_of_eq
        apply Eq.symm
        apply outdegree_induced_eq_of_subset G S x
        intro y xy
        have xi : x.val ∈ ball G v j := (mem_union.mp fx).resolve_right front
        exact mem_erase.mpr ⟨away xy,adj_mem_ball_succ G v j xi xy⟩
    have pos (x : S) : 1 ≤ outdegree Q x := by
      have b := bounds x
      have d := degrees x.val
      split at b <;> omega
    have cost : deficit Q r ≤ L.card*E.card := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          omega
        _ = ∑ x ∈ S, if x ∈ L then E.card else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card else 0)
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    have cost2 : deficit Q (r-1) ≤ L.card*(E.card-1) := by
      calc
        _ ≤ ∑ x : S, if x.val ∈ L then E.card-1 else 0 := by
          apply sum_le_sum
          intro x _
          have d := degrees x.val
          have b := bounds x
          by_cases inL : x.val ∈ L <;> simp only [inL,if_true,if_false] at b ⊢ <;> omega
        _ = ∑ x ∈ S, if x ∈ L then E.card-1 else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card-1 else 0)
        _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
    have lowCard : (lowSet Q r).card ≤ L.card := by
      apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e => Subtype.ext e)
      intro x hx
      change x.val ∈ L
      by_contra off
      have low : outdegree Q x<r := (mem_filter.mp hx).2
      have bound := bounds x
      rw [if_neg off,add_zero] at bound
      exact (Nat.not_le_of_lt low) ((degrees x.val).trans bound)
    have costArc : deficit Q r ≤ ∑ y ∈ E, (L.filter (fun x => G.Adj x y)).card := by
      calc
        _ ≤ ∑ x : S, if x.val∈L then (E.filter (G.Adj x.val)).card else 0 := by
          apply sum_le_sum
          intro x _
          by_cases front : x.val∈L
          · rw [if_pos front]
            have arcBound := outdegree_le_induced_add_outside G S (E.filter (G.Adj x.val)) x (by
              intro y xy
              have xi := (mem_erase.mp x.property).2
              rcases mem_union.mp (adj_mem_ball_succ G v (j+1) xi xy) with inB|out
              · exact Or.inl (mem_erase.mpr ⟨fun eq => not_adj_root_of_mem_ball G hl hn v (by omega) xi (eq ▸ xy),inB⟩)
              · exact Or.inr (mem_filter.mpr ⟨out,xy⟩))
            change outdegree G x.val ≤ outdegree Q x + (E.filter (G.Adj x.val)).card at arcBound
            have d := degrees x.val
            omega
          · have bound := bounds x
            rw [if_neg front,add_zero] at bound
            rw [if_neg front,Nat.sub_eq_zero_of_le ((degrees x.val).trans bound)]
        _ = ∑ x ∈ S, if x∈L then (E.filter (G.Adj x)).card else 0 :=
          sum_coe_sort S (fun x => if x∈L then (E.filter (G.Adj x)).card else 0)
        _ = ∑ x ∈ L, (E.filter (G.Adj x)).card := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]
        _ = _ := by simp only [card_filter]; rw [sum_comm]
    exact ⟨S,inferInstance,neS,Q,inferInstance,fun x => hl x.val,pos,
      free_hom Subtype.val (fun _ _ h => h) hl hn,by simpa using cardS,cost,cost2,lowCard,costArc⟩



  have third_num {u s t z j : ℕ} (jle : j ≤ 2) (total : s+t+j ≤ 2*(u+6)-1)
      (cost : (u+5)*(2*u+7)+1 ≤ z+s*(t-1)) :
      1+(u+6)*(u+2+j) ≤ z+1+t := by
    by_cases zero : t=0 ∨ s=0
    · rcases zero with h|h <;> simp [h] at cost ⊢ <;> interval_cases j <;> nlinarith
    have tot : s-1+(t-1)+j ≤ 2*u+9 := by omega
    have prod : 4*((s-1)*(t-1)) ≤ ((s-1)+(t-1))^2 := by
      zify
      nlinarith [sq_nonneg (((s-1:ℕ):ℤ)-(t-1:ℕ))]
    have se : s=s-1+1 := by omega
    have te : t=t-1+1 := by omega
    have aux := congrArg (fun k => k*(t-1)) se
    interval_cases j
    · have bound := Nat.mul_self_le_mul_self (show s-1+(t-1) ≤ 2*u+9 by omega)
      nlinarith
    · have bound := Nat.mul_self_le_mul_self (show s-1+(t-1) ≤ 2*u+8 by omega)
      nlinarith
    · have bound := Nat.mul_self_le_mul_self (show s-1+(t-1) ≤ 2*u+7 by omega)
      nlinarith
  have third_preceding {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (u : ℕ)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+7))
      (v : V) (i : ℕ) (hi : i ≤ u+2) : 1+(u+6)*i ≤ (ball G v i).card := by
    classical
    let r := u+6
    let K := 2*u+7
    let F := 1+(u+6)*(u+2)
    have ind := near_deficit (u+5) K (by omega) (by dsimp [K] <;> omega)
    have growth (j : ℕ) (hj : j+1 ≤ K) :
        min F (1+r*(j+1)+((layer G v (j+1)).card-r)) ≤ (ball G v (j+1)).card := by
      induction j with
      | zero =>
        have de := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
        have eq := card_ball_succ G v 0
        have one : (ball G v 0).card=1 := card_singleton v
        change (layer G v 1).card=outdegree G v at de
        apply le_trans (min_le_right _ _)
        simp only [zero_add,mul_one] at *
        dsimp [r]
        have := degrees v
        omega
      | succ j ih =>
        have old := ih (by omega)
        have cnt := card_ball_succ G v (j+1)
        by_cases grow : r ≤ (layer G v (j+1+1)).card+((layer G v (j+1)).card-r)
        · by_cases large : F ≤ (ball G v (j+1)).card
          · exact (min_le_left _ _).trans (large.trans (by omega))
          · have prev : 1+r*(j+1)+((layer G v (j+1)).card-r) ≤ (ball G v (j+1)).card := by omega
            apply le_trans (min_le_right _ _)
            rw [Nat.mul_succ]
            omega
        · obtain ⟨W,fi,ne,Q,dc,ql,qd,qn,sz,_,cost⟩ := punctured_cost G r K (by dsimp [r] <;> omega) hl degrees hn v j hj (by change (layer G v (j+1+1)).card < r; omega)
          letI : Fintype W := fi
          letI : Nonempty W := ne
          letI : DecidableRel Q.Adj := dc
          have low := ind W Q ql qd qn
          have rm : r-1=u+5 := by dsimp [r] <;> omega
          rw [rm] at cost
          have th := third_num (j:=0) (by decide) (u:=u) (s:=(layer G v (j+1)).card) (t:=(layer G v (j+1+1)).card)
            (by dsimp [r] at grow <;> omega) (low.trans (Nat.add_le_add_left cost _))
          change Fintype.card W+1=(ball G v (j+1)).card at sz
          change 1+(u+6)*(u+2) ≤ Fintype.card W+1+(layer G v (j+1+1)).card at th
          apply le_trans (min_le_left _ _)
          change 1+(u+6)*(u+2) ≤ _
          omega
    cases i with
    | zero => simp [ball]
    | succ j =>
      have rad : j+1 ≤ K := by dsimp [K] <;> omega
      have b := growth j rad
      have iBound := Nat.mul_le_mul_left (u+6) hi
    
      dsimp [r,F] at b
      omega

  have cost_sub_one {h s t D : ℕ} (ds : D ≤ s*t) :
      h+D ≤ h+t+(s-1)*t := by
    by_cases z : s=0
    · simp [z] at ds ⊢; omega
    · have eq : s=s-1+1 := by omega
      have formula : s*t=(s-1)*t+t := by conv_lhs => rw [eq,Nat.add_mul,one_mul]
      omega

  have max_product_even {r s t : ℕ} (hr : 3 ≤ r) (bound : s+t ≤ 2*r-2) :
      (s-1)*t ≤ (r-1)*(r-2) := by
    by_cases z : s=0
    · simp [z]
    have le : s-1+t ≤ 2*r-3 := by omega
    have prod : 4*((s-1)*t) ≤ ((s-1)+t)^2 := by
      zify
      nlinarith [sq_nonneg (((s-1:ℕ):ℤ)-t)]
    obtain ⟨u,ru⟩ : ∃ u, r=u+3 := ⟨r-3,by omega⟩
    have hh := Nat.mul_self_le_mul_self (show s-1+t ≤ 2*u+3 by omega)
    have p : r-1=u+2 := by omega
    have q : r-2=u+1 := by omega
    rw [p,q]
    nlinarith

  have third_cap1 (u h s t D : ℕ) (small : h+1+t ≤ (u+6)*(u+3))
      (total : s+t ≤ 2*(u+6)-1) (few : t<u+6) (ds : D ≤ s*t) : h+D ≤ (u+6)*(2*u+7) := by
    have prod := small_frontier_product (r:=u+6) (s:=s) (t:=t) (by omega) (by omega)
    have eq : u+6-1=u+5 := by omega
    rw [eq] at prod
    have m := cost_sub_one (h:=h) ds
    nlinarith

  have third_cap2 (u h s t D : ℕ) (small : h+1+t+1 ≤ (u+6)*(u+4))
      (total : s+t ≤ 2*(u+6)-2) (ds : D ≤ s*t) : h+D ≤ (u+6)*(2*u+7) := by
    have prod := max_product_even (r:=u+6) (s:=s) (t:=t) (by omega) total
    rw [show u+6-1=u+5 by omega,show u+6-2=u+4 by omega] at prod
    have m := cost_sub_one (h:=h) ds
    nlinarith

  have third_dense1 (u h s t D m : ℕ) (cost : m=h+D) (ds : D ≤ s*t)
      (small : h+1+t ≤ (u+6)*(u+3)) (total : s+t ≤ 2*(u+6)-1)
      (large : (u+6)*(2*u+7) ≤ m+2) : 2*h+s < m := by
    by_cases thin : 3*t < u+6
    · have w := Nat.mul_le_mul_left t (show s ≤ 2*(u+6) by omega)
      have q := Nat.mul_le_mul_left (2*(u+6)) (show 3*t ≤ u+5 by omega)
      nlinarith
    · have th : u+6 ≤ 3*t := by omega
      have st : s+t+1 ≤ 2*(u+6) := by omega
      nlinarith

  have third_dense2 (u h s t D m : ℕ) (cost : m=h+D) (ds : D ≤ s*t)
      (small : h+1+t+1 ≤ (u+6)*(u+4)) (total : s+t ≤ 2*(u+6)-2)
      (large : (u+6)*(2*u+7) ≤ m+1) : 2*h < m := by
    by_cases light : 2*t ≤ u+3
    · have w := Nat.mul_le_mul_left t (show s ≤ 2*(u+6) by omega)
      have q := Nat.mul_le_mul_left (u+6) light
      nlinarith
    · nlinarith

  have waste_mass {m M h s d w : ℕ} (cost : m=h+d) (square : 4*d ≤ w+2*s)
      (twice : 2*h+s < m) (allow : m+1 ≤ M+2) (cap : m*M+w ≤ m*(m+1)) : False := by
    have mul := Nat.mul_le_mul_left m allow
    nlinarith

  have third_raw {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+7)) (v : V) :
      (u+6)*(u+3) ≤ (ball G v (u+3)).card ∧ (u+6)*(u+4)-1 ≤ (ball G v (u+4)).card := by
    classical
    let r := u+6
    let K := 2*u+7
    have ind := near_deficit (u+5) K (by omega) (by dsimp [K] <;> omega)
    have root := third_preceding G u hl hd hn v (u+1) (by omega)
    have before := third_preceding G u hl hd hn v (u+2) (by omega)
    have growth (i j : ℕ) (le : i+2 ≤ K) (jle : j ≤ 2) (few : (layer G v (i+2)).card < r)
        (total : (layer G v (i+1)).card+(layer G v (i+2)).card+j ≤ 2*r-1) :
        1+r*(u+2+j) ≤ (ball G v (i+2)).card := by
      obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,h,_,d⟩ := punctured_cost G r K (by dsimp [r]; omega)
        hl hd hn v i le few
      letI : Fintype W := iw
      letI : Nonempty W := nw
      letI : DecidableRel Q.Adj := iq
      have low := ind W Q ql qd qn
      have rm : r-1=u+5 := by dsimp [r] <;> omega
      rw [rm] at d
      have step := third_num (u:=u) jle total (low.trans (Nat.add_le_add_left d _))
      have b := card_ball_succ G v (i+1)
      change (ball G v (i+2)).card=(ball G v (i+1)).card+(layer G v (i+2)).card at b
      exact step.trans (by omega)
    have ar1 : (u+6)*(u+3)=(u+6)*(u+2)+(u+6) := by ring
    have ar2 : (u+6)*(u+2)=(u+6)*(u+1)+(u+6) := by ring
    have ar3 : (u+6)*(u+4)=(u+6)*(u+3)+(u+6) := by ring
    have b1 := card_ball_succ G v (u+1)
    have b2 := card_ball_succ G v (u+2)
    have b3 := card_ball_succ G v (u+3)
    change (ball G v (u+2)).card=(ball G v (u+1)).card+(layer G v (u+2)).card at b1
    change (ball G v (u+3)).card=(ball G v (u+2)).card+(layer G v (u+3)).card at b2
    change (ball G v (u+4)).card=(ball G v (u+3)).card+(layer G v (u+4)).card at b3
    have first : (u+6)*(u+3) ≤ (ball G v (u+3)).card := by
      by_contra! small
      have t := growth (u+1) 1 (by dsimp [K]; omega) (by decide)
        (by change (layer G v (u+3)).card < u+6; omega)
        (by change (layer G v (u+2)).card+(layer G v (u+3)).card+1 ≤ 2*(u+6)-1; omega)
      change 1+(u+6)*(u+3) ≤ (ball G v (u+3)).card at t
      omega
    refine ⟨first,?_⟩
    by_contra! small
    have t := growth (u+2) 2 (by dsimp [K]; omega) (by decide)
      (by change (layer G v (u+4)).card < u+6; omega)
      (by change (layer G v (u+3)).card+(layer G v (u+4)).card+2 ≤ 2*(u+6)-1; omega)
    change 1+(u+6)*(u+4) ≤ (ball G v (u+4)).card at t
    omega


  have third_mass {W : Type} [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj]
      (u P R : ℕ) (ql : ∀ x, ¬Q.Adj x x) (qd : ∀ x, 1 ≤ outdegree Q x) (qn : Free Q (2*u+7))
      (cond : Fintype.card W+deficit Q (u+6) ≤ (u+6)*(2*u+7) ∨ (lowSet Q (u+6)).card ≤ 2*u+7)
      (uniform : ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        (∀ x, ¬G.Adj x x) → (∀ x, u+6 ≤ outdegree G x) → Free G (2*u+7) →
        ∀ x, P ≤ (ball G x (u+3)).card ∧ R ≤ (ball G x (u+4)).card) :
      let m := Fintype.card W+deficit Q (u+6)
      P+R ≤ m+1 ∧ m*(P+R)+squareDebt Q (u+6) ≤ m*(m+1) := by
    classical
    let r := u+6
    let K := 2*u+7
    have ind : Bound (r-1) K := near_deficit _ _ (by dsimp [r]; omega) (by dsimp [r,K]; omega)
    obtain ⟨V,iv,nv,G,ig,hl,hd,hn,size,pairs⟩ :=
      fill_batches r K (by dsimp [r]; omega) ind (deficit Q r) W Q ql qd qn rfl cond
    letI : Fintype V := iv
    letI : Nonempty V := nv
    letI : DecidableRel G.Adj := ig
    have all := uniform V G hl hd hn
    have budget : (u+3)+(u+4) ≤ K := by dsimp [K]; omega
    have upper := balls_count G budget hl hn (fun x => (all x).1) (fun x => (all x).2)
    have sums := count_missed G (r:=r) budget hl hn (fun x => (all x).1) (fun x => (all x).2)
    have smaller : squareDebt Q r ≤ twinCount G r := by omega
    rw [←size]
    exact ⟨upper,(Nat.add_le_add_left smaller _).trans sums⟩

  have third_first {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+7)) (v : V) :
      1+(u+6)*(u+3) ≤ (ball G v (u+3)).card := by
    classical
    let r := u+6
    let K := 2*u+7
    let s := (layer G v (u+2)).card
    let t := (layer G v (u+3)).card
    let P := r*(u+3)
    let R := r*(u+4)-1
    have nform : r*K=P+R+1 := by
      have n : r*K=r*(u+3)+r*(u+4) := by dsimp [r,K]; ring
      have positive : 0 < r*(u+4) := Nat.mul_pos (by dsimp [r]; omega) (by omega)
      dsimp [P,R]; omega
    by_contra! small
    have early := third_preceding G u hl hd hn v (u+1) (by omega)
    have prev := third_preceding G u hl hd hn v (u+2) (by omega)
    have prior := card_ball_succ G v (u+1)
    have last := card_ball_succ G v (u+2)
    change (ball G v (u+2)).card=(ball G v (u+1)).card+s at prior
    change (ball G v (u+3)).card=(ball G v (u+2)).card+t at last
    have eq : (u+6)*(u+3)=(u+6)*(u+2)+r := by dsimp [r]; ring
    have eq' : (u+6)*(u+3)=(u+6)*(u+1)+2*r := by dsimp [r]; ring
    have few : t<r := by omega
    have sum : s+t ≤ 2*r-1 := by omega
    obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,cost,_,low,_⟩ := punctured_profile G r K (by dsimp [r]; omega)
      hl hd hn v (u+1) (by dsimp [K]; omega) few
    letI : Fintype W := iw
    letI : Nonempty W := nw
    letI : DecidableRel Q.Adj := iq
    change Fintype.card W+1=(ball G v (u+2)).card at sz
    change deficit Q r ≤ s*t at cost
    change (lowSet Q r).card ≤ s at low
    let m := Fintype.card W+deficit Q r
    have order : m ≤ r*K := third_cap1 u _ s t _ (by omega) sum few cost
    have mass := third_mass Q u P R ql qd qn (Or.inl order)
      (fun V _ _ _ G _ hl hd hn v => third_raw G u hl hd hn v)
    change P+R ≤ m+1 ∧ m*(P+R)+squareDebt Q r ≤ m*(m+1) at mass
    have h := third_dense1 u _ s t _ m rfl cost (by omega) sum (by change r*K ≤ m+2; omega)
    have ss := square_debt_floor Q r
    exact waste_mass (m:=m) (M:=P+R) (h:=Fintype.card W) (s:=s) (d:=deficit Q r) rfl
      (by omega : 4*deficit Q r ≤ squareDebt Q r+2*s) h (by omega) mass.2

  have third_second {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+7)) (v : V) :
      (u+6)*(u+4) ≤ (ball G v (u+4)).card := by
    classical
    let r := u+6
    let K := 2*u+7
    let s := (layer G v (u+3)).card
    let t := (layer G v (u+4)).card
    let P := 1+r*(u+3)
    let R := r*(u+4)-1
    have nform : r*K=P+R := by
      have n : r*K=r*(u+3)+r*(u+4) := by dsimp [r,K]; ring
      have positive : 0 < r*(u+4) := Nat.mul_pos (by dsimp [r]; omega) (by omega)
      dsimp [P,R]; omega
    by_contra! small
    have early := third_preceding G u hl hd hn v (u+2) (by omega)
    have prev := third_first G u hl hd hn v
    have prior := card_ball_succ G v (u+2)
    have last := card_ball_succ G v (u+3)
    change (ball G v (u+3)).card=(ball G v (u+2)).card+s at prior
    change (ball G v (u+4)).card=(ball G v (u+3)).card+t at last
    have eq : (u+6)*(u+4)=(u+6)*(u+3)+r := by dsimp [r]; ring
    have eq' : (u+6)*(u+4)=(u+6)*(u+2)+2*r := by dsimp [r]; ring
    have few : t<r := by omega
    have sum : s+t ≤ 2*r-2 := by omega
    obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,cost,_,low,_⟩ := punctured_profile G r K (by dsimp [r]; omega)
      hl hd hn v (u+2) (by dsimp [K]; omega) few
    letI : Fintype W := iw
    letI : Nonempty W := nw
    letI : DecidableRel Q.Adj := iq
    change Fintype.card W+1=(ball G v (u+3)).card at sz
    change deficit Q r ≤ s*t at cost
    change (lowSet Q r).card ≤ s at low
    let m := Fintype.card W+deficit Q r
    have order : m ≤ r*K := third_cap2 u _ s t _ (by omega) sum cost
    have mass := third_mass Q u P R ql qd qn (Or.inl order)
      (fun V _ _ _ G _ hl hd hn v => ⟨third_first G u hl hd hn v,(third_raw G u hl hd hn v).2⟩)
    change P+R ≤ m+1 ∧ m*(P+R)+squareDebt Q r ≤ m*(m+1) at mass
    have h := third_dense2 u _ s t _ m rfl cost (by omega) sum (by change r*K ≤ m+1; omega)
    have charge : 2*deficit Q r ≤ squareDebt Q r := by
      unfold deficit squareDebt
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      let d := r-outdegree Q x
      change 2*d ≤ d*(d+1)
      by_cases z : d=0
      · simp [z]
      · nlinarith [Nat.mul_le_mul_left d (show 1 ≤ d by omega)]
    have growth := Nat.mul_le_mul_left m (show m+1 ≤ P+R+1 by omega)
    have cap := mass.2
    have max : squareDebt Q r ≤ m := by nlinarith
    dsimp [m] at h max
    omega

  have tight_ball {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {a b K P Q : ℕ} (budget : a+b ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
      (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card)
      (near : Fintype.card V+1 ≤ P+Q) (v : V) : (ball G v b).card=Q := by
    classical
    let I (u : V) : Finset V := @Finset.filter V (fun x : V => u ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
    have cap (u : V) : (I u).card ≤ Q := by
      have overlap : ball G u a ∩ I u ⊆ {u} := by
        intro x hx
        exact mem_singleton.mpr (no_two_balls G budget hl hn u x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun z : V => u ∈ ball G z b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
      have s := card_le_card overlap
      have t := card_le_univ (ball G u a ∪ I u)
      have card := card_union_add_card_inter (ball G u a) (I u)
      simp only [card_singleton] at s
      have := first u
      omega
    have exchange : ∑ u, (I u).card = ∑ x, (ball G x b).card := by
      unfold I
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      let z : Finset V := ball G x b
      letI decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
      have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
      have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
      simpa only [idx,Nat.cast_id] using formula
    have sumCap := sum_le_sum (s := (univ : Finset V)) (fun x _ => cap x)
    rw [exchange] at sumCap
    by_contra diff
    have strict := sum_lt_sum (s := (univ : Finset V)) (fun x _ => last x)
      ⟨v,mem_univ _,lt_of_le_of_ne (last v) (Ne.symm diff)⟩
    omega

  have all_covered {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {a b K P Q : ℕ} (budget : a+b ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
      (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card)
      (near : Fintype.card V+1 ≤ P+Q) (v x : V) : x∈ball G v a ∨ v∈ball G x b := by
    classical
    let I (u : V) : Finset V := @Finset.filter V (fun x : V => u ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
    have cap (u : V) : (ball G u a).card+(I u).card ≤ Fintype.card V+1 := by
      have overlap : ball G u a ∩ I u ⊆ {u} := by
        intro x hx
        exact mem_singleton.mpr (no_two_balls G budget hl hn u x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun z : V => u ∈ ball G z b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
      have s := card_le_card overlap
      have t := card_le_univ (ball G u a ∪ I u)
      have card := card_union_add_card_inter (ball G u a) (I u)
      simp only [card_singleton] at s
      omega
    by_contra! missed
    have proper : ball G v a ∪ I v ⊂ univ := ssubset_univ_iff.mpr (by
      intro eq
      have hx : x∈ball G v a ∪ I v := eq ▸ mem_univ _
      rcases mem_union.mp hx with h|h
      · exact missed.1 h
      · exact missed.2 ((@Finset.mem_filter V (fun z : V => v ∈ ball G z b) (fun _ => Classical.propDecidable _) univ x).mp h).2)
    have s := card_lt_card proper
    rw [card_univ] at s
    have overlap : ball G v a ∩ I v ⊆ {v} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn v x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun z : V => v ∈ ball G z b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
    have t := card_le_card overlap
    simp only [card_singleton] at t
    have card := card_union_add_card_inter (ball G v a) (I v)
    have strict : (ball G v a).card+(I v).card<Fintype.card V+1 := by omega
    have exchange : ∑ u, (I u).card = ∑ x, (ball G x b).card := by
      unfold I
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      let z : Finset V := ball G x b
      letI decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
      have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
      have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
      simpa only [idx,Nat.cast_id] using formula
    have lower := sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.add_le_add (first v) (last v))
    have upper := sum_lt_sum (s := (univ : Finset V)) (fun v _ => cap v) ⟨v,mem_univ _,strict⟩
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,exchange] at lower upper
    have mul := Nat.mul_le_mul_left (Fintype.card V) near
    nlinarith

  have incomparability {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hl : ∀ x, ¬G.Adj x x)
      (hd : ∀ x, r ≤ outdegree G x) (hn : Free G K)
      (tfree : ∀ (D : Digraph V) [DecidableRel D.Adj], (∀ x, ¬D.Adj x x) →
        (∀ x, r ≤ outdegree D x) → Free D K → ∀ x y, x≠y → ¬(∀ z, D.Adj x z ↔ D.Adj y z))
      {x y : V} (ne : x≠y) : ∃ z, G.Adj z x ∧ ¬G.Adj z y := by
    classical
    by_contra! dom
    let p (z : V) := if z=x then y else z
    let D : Digraph V := ⟨fun a b => G.Adj (p a) (p b)⟩
    letI : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› (p a) (p b)
    have full (w : V) : r ≤ outdegree D w := by
      apply (hd (p w)).trans
      apply card_le_card
      intro z hz
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have e := (mem_filter.mp hz).2
      change G.Adj (p w) (p z)
      by_cases eq : z=x
      · subst z
        simpa [p] using dom (p w) e
      · simpa [p,eq] using e
    have no := tfree D (fun w => hl (p w)) full (free_hom p (fun _ _ h => h) hl hn) x y ne
    apply no
    intro z
    change G.Adj (p x) (p z) ↔ G.Adj (p y) (p z)
    simp [p,ne.symm]

  have symmetric_boundary {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] {a K P Q : ℕ} (budget : a+(a+1) ≤ K)
      (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
      (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v (a+1)).card)
      (near : Fintype.card V+1 ≤ P+Q) (v x : V) : x∈layer G v (a+1) ↔ v∈layer G x (a+1) := by
    have step (v x : V) (inc : x∈layer G v (a+1)) : v∈layer G x (a+1) := by
      have new := ((mem_nextLayer G (ball G v a) x).mp inc).1
      have reach := (all_covered G budget hl hn first last near v x).resolve_left new
      rcases mem_union.mp reach with short|result
      · have e := no_two_balls G budget hl hn x v short (mem_union_right _ inc)
        exact False.elim (new (e ▸ self_mem_ball G v a))
      · exact result
    exact ⟨step v x,step x v⟩

  have extra_predecessors {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (S E : Finset V) (u : ℕ) (sc : S.card ≤ u+6) (ec : E.card=u+5)
      (arcs : (u+6)*(u+4)+3 ≤ ∑ y ∈ E, (S.filter (fun x => G.Adj x y)).card)
      (incomp : ∀ x y : V, x≠y → ∃ w, G.Adj w x ∧ ¬G.Adj w y) :
      (u+6)*(u+5)+2 ≤ ∑ y ∈ E, (univ.filter (fun x => G.Adj x y)).card := by
    classical
    let F := E.filter (fun y => ∀ x ∈ S, G.Adj x y)
    have bound (y : V) (hy : y∈E) :
        (S.filter (fun x => G.Adj x y)).card ≤ (u+5)+(if y∈F then 1 else 0) := by
      by_cases h : y∈F
      · rw [if_pos h]
        have := card_filter_le S (fun x => G.Adj x y)
        omega
      · rw [if_neg h,add_zero]
        have proper : S.filter (fun x => G.Adj x y) ⊂ S := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨filter_subset _ _,fun eq => h (mem_filter.mpr ⟨hy,?_⟩)⟩
          intro x hx
          exact (mem_filter.mp (show x∈S.filter (fun x => G.Adj x y) by rw [eq]; exact hx)).2
        have := card_lt_card proper
        omega
    have sum := sum_le_sum (s:=E) bound
    have ident : (∑ y ∈ E, if y∈F then 1 else 0)=F.card := by
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
      simp [F]
    rw [sum_add_distrib,ident,sum_const,smul_eq_mul,ec] at sum
    have two : 2 ≤ F.card := by nlinarith
    have per (y : V) (_ : y∈E) : (S.filter (fun x => G.Adj x y)).card+1 ≤
        (univ.filter (fun x => G.Adj x y)).card := by
      obtain ⟨z,zf,zy⟩ := exists_mem_notMem_of_card_lt_card
        (show ({y}:Finset V).card < F.card by simp; omega)
      obtain ⟨w,wy,nw⟩ := incomp y z (fun h => zy (mem_singleton.mpr h.symm))
      have off : w ∉ S := fun ws => nw ((mem_filter.mp zf).2 w ws)
      have sub : S.filter (fun x => G.Adj x y) ⊂ univ.filter (fun x => G.Adj x y) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset_filter _ (subset_univ _),fun eq => ?_⟩
        exact off (mem_filter.mp (show w∈S.filter (fun x => G.Adj x y) by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,wy⟩)).1
      exact card_lt_card sub
    have cert := sum_le_sum (s:=E) per
    rw [sum_add_distrib,sum_const,smul_eq_mul,ec] at cert
    nlinarith

  have third_exact {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=u+6) (hn : Free G (2*u+7))
      (small : Fintype.card V ≤ (u+6)*(2*u+7)) : False := by
    classical
    let r := u+6
    let K := 2*u+7
    let a := u+3
    let b := u+4
    let P := 1+r*a
    let R := r*b
    have ar : P+R=r*K+1 := by dsimp [P,R,r,a,b,K]; ring
    have budget : a+b ≤ K := by dsimp [a,b,K]; omega
    have full (x : V) : r ≤ outdegree G x := (hd x).ge
    change Fintype.card V ≤ r*K at small
    have eqsum : Fintype.card V+1 ≤ P+R := by omega
    have first := third_first G u hl full hn
    have last := third_second G u hl full hn
    have eqsum' : Fintype.card V+1 ≤ R+P := by omega
    have size1 (v : V) : (ball G v a).card=P :=
      tight_ball G (by omega : b+a ≤ K) hl hn last first eqsum' v
    have size2 (v : V) : (ball G v b).card=R := tight_ball G budget hl hn first last eqsum v
    let E (v : V) := layer G v b
    have esize (v : V) : (E v).card=u+5 := by
      have h := card_ball_succ G v a
      change (ball G v b).card=(ball G v a).card+(E v).card at h
      rw [size1,size2] at h
      dsimp [P,R,r,a,b] at h
      nlinarith
    have symm (x y : V) : y∈E x ↔ x∈E y :=
      symmetric_boundary G (a:=a) budget hl hn first last eqsum x y
    have incomp (x y : V) (ne : x≠y) : ∃ w, G.Adj w x ∧ ¬G.Adj w y := by
      apply incomparability G r K hl full hn _ ne
      intro D dec dl dd dn p q pq same
      have one := third_first D u dl dd dn
      have two := third_second D u dl dd dn
      have impossible := twin_gap D budget dl dn one two p q pq same
      change P+R ≤ Fintype.card V at impossible
      omega
    let deg (y : V) := (univ.filter (fun x => G.Adj x y)).card
    have rows (v : V) : (u+6)*(u+5)+2 ≤ ∑ y ∈ E v, deg y := by
      let S := layer G v a
      have prev := third_preceding G u hl full hn v (u+2) (by omega)
      have before := card_ball_succ G v (u+2)
      change (ball G v a).card=(ball G v (u+2)).card+S.card at before
      rw [size1] at before
      have eq : P=1+(u+6)*(u+2)+r := by dsimp [P,r,a]; ring
      have sc : S.card ≤ r := by omega
      have few : (E v).card < r := by rw [esize]; dsimp [r]; omega
      obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,_,_,low,cost⟩ := punctured_profile G r K (by dsimp [r]; omega)
        hl full hn v (u+2) (by dsimp [K]; omega) few
      letI : Fintype W := iw
      letI : Nonempty W := nw
      letI : DecidableRel Q.Adj := iq
      change Fintype.card W+1=(ball G v a).card at sz
      rw [size1] at sz
      change (lowSet Q r).card ≤ S.card at low
      change deficit Q r ≤ ∑ y ∈ E v, (S.filter (fun x => G.Adj x y)).card at cost
      let m := Fintype.card W+deficit Q r
      have mass := third_mass Q u P R ql qd qn
        (Or.inr (by change (lowSet Q r).card ≤ 2*u+7; dsimp [r] at sc; omega))
        (fun V _ _ _ D _ dl dd dn w => ⟨third_first D u dl dd dn w,third_second D u dl dd dn w⟩)
      change P+R ≤ m+1 ∧ m*(P+R)+squareDebt Q r ≤ m*(m+1) at mass
      have hscale : 2*Fintype.card W+r=r*K := by
        have h : Fintype.card W=r*a := by dsimp [P] at sz; omega
        rw [h]
        dsimp [r,a,K]
        ring
      have large : r*K+3 ≤ m := by
        by_contra! sm
        by_cases zero : m=r*K
        · have eq' : P+R=m+1 := by omega
          have cap := mass.2
          rw [eq'] at cap
          have base := square_debt_floor Q r
          have positive := Nat.mul_pos (show 0 < r by dsimp [r]; omega) (show 0 < b by dsimp [b]; omega)
          change 0 < R at positive
          dsimp only [m] at zero
          omega
        · have scale : 2*Fintype.card W+S.card < m := by omega
          have floor := square_debt_floor Q r
          exact waste_mass (m:=m) (M:=P+R) (h:=Fintype.card W) (s:=S.card) (d:=deficit Q r) rfl
            (by omega : 4*deficit Q r ≤ squareDebt Q r+2*S.card) scale (by omega) mass.2
      have inc : (u+6)*(u+4)+3 ≤ ∑ y ∈ E v, (S.filter (fun x => G.Adj x y)).card := by
        change R+3 ≤ _
        dsimp only [m] at large
        omega
      exact extra_predecessors G S (E v) u sc (esize v) inc incomp
    have swap : (∑ v, ∑ y ∈ E v, deg y)=(u+5)*∑ y, deg y := by
      calc
        _ = ∑ v : V, ∑ y : V, if y∈E v then deg y else 0 := by simp [←sum_filter]
        _ = ∑ y : V, ∑ v : V, if v∈E y then deg y else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro y _
          apply sum_congr rfl
          intro v _
          by_cases h : y∈E v
          · simp only [if_pos h,if_pos ((symm v y).mp h)]
          · simp only [if_neg h,if_neg (fun rev => h ((symm v y).mpr rev))]
        _ = ∑ y : V, (u+5)*deg y := by
          apply sum_congr rfl
          intro y _
          simp [←sum_filter,esize]
        _ = _ := (mul_sum _ _ _).symm
    have total : ∑ y, deg y=Fintype.card V*r := by
      unfold deg
      simp only [card_filter]
      rw [sum_comm]
      calc
        _ = ∑ x : V, outdegree G x := by simp only [outdegree,card_filter]
        _ = _ := by simp [hd,r]
    have lower := sum_le_sum (s:=(univ:Finset V)) (fun v _ => rows v)
    rw [swap,total,sum_const,card_univ,smul_eq_mul] at lower
    have positive := Fintype.card_pos (α:=V)
    dsimp [r] at lower
    nlinarith

  have third_deficit (u : ℕ) : Bound (u+6) (2*u+7) := by
    classical
    let r := u+6
    let K := 2*u+7
    have ind : Bound (r-1) K := near_deficit _ _ (by dsimp [r]; omega) (by dsimp [r,K]; omega)
    intro V _ _ G _ hl hd hn
    by_contra! small
    obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,size,_⟩ := fill_batches r K (by dsimp [r]; omega) ind (deficit G r)
      V G hl hd hn rfl (Or.inl (by dsimp [r,K]; omega))
    letI : Fintype W := iw
    letI : Nonempty W := nw
    letI : DecidableRel Q.Adj := iq
    choose S sub card using fun x => Finset.exists_subset_card_eq (qd x)
    let D : Digraph W := ⟨fun x y => y∈S x⟩
    letI : DecidableRel D.Adj := fun x y => inferInstanceAs (Decidable (y∈S x))
    have arcs (x y : W) (e : D.Adj x y) : Q.Adj x y := (mem_filter.mp (sub x e)).2
    have reg (x : W) : outdegree D x=u+6 := by simpa [outdegree,D,r] using card x
    exact third_exact D u (fun x e => ql x (arcs _ _ e)) reg (free_hom id arcs ql qn) (by dsimp [r] at size; omega)



  have fourth_num {u s t z j : ℕ} (jle : j ≤ 2) (total : s+t+j ≤ 2*(u+6)-1)
      (cost : (u+5)*(2*u+6)+1 ≤ z+s*(t-1)) :
      1+(u+6)*(u+1+j) ≤ z+1+t := by
    by_cases zero : t=0 ∨ s=0
    · rcases zero with h|h <;> simp [h] at cost ⊢ <;> interval_cases j <;> nlinarith
    have tot : s-1+(t-1)+j ≤ 2*u+9 := by omega
    have prod : 4*((s-1)*(t-1)) ≤ ((s-1)+(t-1))^2 := by
      zify
      nlinarith [sq_nonneg (((s-1:ℕ):ℤ)-(t-1:ℕ))]
    have se : s=s-1+1 := by omega
    have te : t=t-1+1 := by omega
    have aux := congrArg (fun k => k*(t-1)) se
    interval_cases j
    · have bound := Nat.mul_self_le_mul_self (show s-1+(t-1) ≤ 2*u+9 by omega)
      nlinarith
    · have bound := Nat.mul_self_le_mul_self (show s-1+(t-1) ≤ 2*u+8 by omega)
      nlinarith
    · have bound := Nat.mul_self_le_mul_self (show s-1+(t-1) ≤ 2*u+7 by omega)
      nlinarith
  have fourth_preceding {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj] (u : ℕ)
      (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+6))
      (v : V) (i : ℕ) (hi : i ≤ u+1) : 1+(u+6)*i ≤ (ball G v i).card := by
    classical
    let r := u+6
    let K := 2*u+6
    let F := 1+(u+6)*(u+1)
    have ind := (show Bound (u+5) K from by convert even_deficit (u+1) using 1 <;> dsimp [K] <;> omega)
    have growth (j : ℕ) (hj : j+1 ≤ K) :
        min F (1+r*(j+1)+((layer G v (j+1)).card-r)) ≤ (ball G v (j+1)).card := by
      induction j with
      | zero =>
        have de := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
        have eq := card_ball_succ G v 0
        have one : (ball G v 0).card=1 := card_singleton v
        change (layer G v 1).card=outdegree G v at de
        apply le_trans (min_le_right _ _)
        simp only [zero_add,mul_one] at *
        dsimp [r]
        have := degrees v
        omega
      | succ j ih =>
        have old := ih (by omega)
        have cnt := card_ball_succ G v (j+1)
        by_cases grow : r ≤ (layer G v (j+1+1)).card+((layer G v (j+1)).card-r)
        · by_cases large : F ≤ (ball G v (j+1)).card
          · exact (min_le_left _ _).trans (large.trans (by omega))
          · have prev : 1+r*(j+1)+((layer G v (j+1)).card-r) ≤ (ball G v (j+1)).card := by omega
            apply le_trans (min_le_right _ _)
            rw [Nat.mul_succ]
            omega
        · obtain ⟨W,fi,ne,Q,dc,ql,qd,qn,sz,_,cost⟩ := punctured_cost G r K (by dsimp [r] <;> omega) hl degrees hn v j hj (by change (layer G v (j+1+1)).card < r; omega)
          letI : Fintype W := fi
          letI : Nonempty W := ne
          letI : DecidableRel Q.Adj := dc
          have low := ind W Q ql qd qn
          have rm : r-1=u+5 := by dsimp [r] <;> omega
          rw [rm] at cost
          have th := fourth_num (j:=0) (by decide) (u:=u) (s:=(layer G v (j+1)).card) (t:=(layer G v (j+1+1)).card)
            (by dsimp [r] at grow <;> omega) (low.trans (Nat.add_le_add_left cost _))
          change Fintype.card W+1=(ball G v (j+1)).card at sz
          change 1+(u+6)*(u+1) ≤ Fintype.card W+1+(layer G v (j+1+1)).card at th
          apply le_trans (min_le_left _ _)
          change 1+(u+6)*(u+1) ≤ _
          omega
    cases i with
    | zero => simp [ball]
    | succ j =>
      have rad : j+1 ≤ K := by dsimp [K] <;> omega
      have b := growth j rad
      have iBound := Nat.mul_le_mul_left (u+6) hi
    
      dsimp [r,F] at b
      omega
  have fourth_raw {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+6)) (v : V) :
      (u+6)*(u+2) ≤ (ball G v (u+2)).card ∧ (u+6)*(u+3)-1 ≤ (ball G v (u+3)).card := by
    classical
    let r := u+6
    let K := 2*u+6
    have ind := (show Bound (u+5) K from by convert even_deficit (u+1) using 1 <;> dsimp [K] <;> omega)
    have root := fourth_preceding G u hl hd hn v (u) (by omega)
    have before := fourth_preceding G u hl hd hn v (u+1) (by omega)
    have growth (i j : ℕ) (le : i+2 ≤ K) (jle : j ≤ 2) (few : (layer G v (i+2)).card < r)
        (total : (layer G v (i+1)).card+(layer G v (i+2)).card+j ≤ 2*r-1) :
        1+r*(u+1+j) ≤ (ball G v (i+2)).card := by
      obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,h,_,d⟩ := punctured_cost G r K (by dsimp [r]; omega)
        hl hd hn v i le few
      letI : Fintype W := iw
      letI : Nonempty W := nw
      letI : DecidableRel Q.Adj := iq
      have low := ind W Q ql qd qn
      have rm : r-1=u+5 := by dsimp [r] <;> omega
      rw [rm] at d
      have step := fourth_num (u:=u) jle total (low.trans (Nat.add_le_add_left d _))
      have b := card_ball_succ G v (i+1)
      change (ball G v (i+2)).card=(ball G v (i+1)).card+(layer G v (i+2)).card at b
      exact step.trans (by omega)
    have ar1 : (u+6)*(u+2)=(u+6)*(u+1)+(u+6) := by ring
    have ar2 : (u+6)*(u+1)=(u+6)*(u)+(u+6) := by ring
    have ar3 : (u+6)*(u+3)=(u+6)*(u+2)+(u+6) := by ring
    have b1 := card_ball_succ G v (u)
    have b2 := card_ball_succ G v (u+1)
    have b3 := card_ball_succ G v (u+2)
    change (ball G v (u+1)).card=(ball G v (u)).card+(layer G v (u+1)).card at b1
    change (ball G v (u+2)).card=(ball G v (u+1)).card+(layer G v (u+2)).card at b2
    change (ball G v (u+3)).card=(ball G v (u+2)).card+(layer G v (u+3)).card at b3
    have first : (u+6)*(u+2) ≤ (ball G v (u+2)).card := by
      by_contra! small
      have t := growth (u) 1 (by dsimp [K]; omega) (by decide)
        (by change (layer G v (u+2)).card < u+6; omega)
        (by change (layer G v (u+1)).card+(layer G v (u+2)).card+1 ≤ 2*(u+6)-1; omega)
      change 1+(u+6)*(u+2) ≤ (ball G v (u+2)).card at t
      omega
    refine ⟨first,?_⟩
    by_contra! small
    have t := growth (u+1) 2 (by dsimp [K]; omega) (by decide)
      (by change (layer G v (u+3)).card < u+6; omega)
      (by change (layer G v (u+2)).card+(layer G v (u+3)).card+2 ≤ 2*(u+6)-1; omega)
    change 1+(u+6)*(u+3) ≤ (ball G v (u+3)).card at t
    omega

  have square_debt_floor16 {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :
      16*deficit G r ≤ squareDebt G r+56*(lowSet G r).card := by
    classical
    have point (x : V) :
        16*(r-outdegree G x) ≤ (r-outdegree G x)*((r-outdegree G x)+1)+(if outdegree G x < r then 56 else 0) := by
      split_ifs with h
      · let u := r-outdegree G x
        change 16*u ≤ u*(u+1)+56
        by_cases sm : u≤15
        · interval_cases u <;> decide
        · have two := Nat.mul_le_mul_left u (show 15 ≤ u by omega)
          nlinarith
      · have z : r-outdegree G x=0 := by omega
        simp [z]
    have sum := sum_le_sum (s:=(univ:Finset V)) (fun x _ => point x)
    simp only [sum_add_distrib,←mul_sum] at sum
    have ident : (∑ x : V, if outdegree G x < r then 56 else 0)=56*(lowSet G r).card := by
      rw [←sum_filter]
      simp [lowSet,Nat.mul_comm]
    rw [ident] at sum
    exact sum

  have fourth_mass {W : Type} [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj]
      (u P R : ℕ) (ql : ∀ x, ¬Q.Adj x x) (qd : ∀ x, 1 ≤ outdegree Q x) (qn : Free Q (2*u+6))
      (cond : Fintype.card W+deficit Q (u+6) ≤ (u+6)*(2*u+6) ∨ (lowSet Q (u+6)).card ≤ 2*u+6)
      (uniform : ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        (∀ x, ¬G.Adj x x) → (∀ x, u+6 ≤ outdegree G x) → Free G (2*u+6) →
        ∀ x, P ≤ (ball G x (u+3)).card ∧ R ≤ (ball G x (u+3)).card) :
      let m := Fintype.card W+deficit Q (u+6)
      P+R ≤ m+1 ∧ m*(P+R)+squareDebt Q (u+6) ≤ m*(m+1) := by
    classical
    let r := u+6
    let K := 2*u+6
    have ind : Bound (r-1) K := by convert even_deficit (u+1) using 1 <;> dsimp [r,K] <;> omega
    obtain ⟨V,iv,nv,G,ig,hl,hd,hn,size,pairs⟩ :=
      fill_batches r K (by dsimp [r]; omega) ind (deficit Q r) W Q ql qd qn rfl cond
    letI : Fintype V := iv
    letI : Nonempty V := nv
    letI : DecidableRel G.Adj := ig
    have all := uniform V G hl hd hn
    have budget : (u+3)+(u+3) ≤ K := by dsimp [K]; omega
    have upper := balls_count G budget hl hn (fun x => (all x).1) (fun x => (all x).2)
    have sums := count_missed G (r:=r) budget hl hn (fun x => (all x).1) (fun x => (all x).2)
    have smaller : squareDebt Q r ≤ twinCount G r := by omega
    rw [←size]
    exact ⟨upper,(Nat.add_le_add_left smaller _).trans sums⟩


  have fourth_obstruction {W : Type} [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj]
      (u s t : ℕ) (big : 34 ≤ u) (ql : ∀ x, ¬Q.Adj x x) (qd : ∀ x, 1 ≤ outdegree Q x) (qn : Free Q (2*u+6))
      (size : Fintype.card W ≤ (u+6)*(u+4)) (st : s+t ≤ 2*(u+6))
      (lc : (lowSet Q (u+6)).card ≤ s) (de : deficit Q (u+6) ≤ s*t)
      (cap : Fintype.card W+deficit Q (u+6) ≤ (u+6)*(2*u+6)+3) : False := by
    classical
    let r := u+6
    let N := (u+6)*(2*u+6)
    let P := (u+6)*(u+3)-1
    let m := Fintype.card W+deficit Q r
    have twice : N=2*((u+6)*(u+3)) := by dsimp [N]; ring
    have pos : 1 ≤ (u+6)*(u+3) := by exact Nat.mul_pos (by omega) (by omega)
    have sumP : P+P+2=N := by dsimp [P]; omega
    have cond : m ≤ N ∨ (lowSet Q r).card ≤ 2*u+6 := by
      by_cases small : s ≤ 2*u+6
      · exact Or.inr (lc.trans small)
      · have six : t ≤ 6 := by omega
        have prod := Nat.mul_le_mul (show s ≤ 2*(u+6) by omega) six
        left
        dsimp [m,r,N]
        nlinarith [Nat.mul_le_mul_left (u+6) (show 12 ≤ u+2 by omega)]
    have mass := fourth_mass Q u P P ql qd qn cond
      (fun V _ _ _ G _ hl hd hn v => ⟨(fourth_raw G u hl hd hn v).2,(fourth_raw G u hl hd hn v).2⟩)
    change P+P ≤ m+1 ∧ m*(P+P)+squareDebt Q r ≤ m*(m+1) at mass
    have upper : m ≤ N+3 := cap
    have grow := Nat.mul_le_mul_left m (show m+1 ≤ P+P+6 by omega)
    have charge := mass.2
    have small : squareDebt Q r ≤ 6*m := by nlinarith
    have floor := square_debt_floor16 Q r
    have low : (lowSet Q r).card ≤ 2*(u+6) := lc.trans (by omega)
    have large : 10*m ≤ 16*Fintype.card W+56*(2*(u+6)) := by dsimp [m] at *; omega
    have lower : N ≤ m+3 := by omega
    have enough := Nat.mul_le_mul_left (u+6) (show 34 ≤ u by omega)
    dsimp [N] at lower
    nlinarith


  have fourth_cost_cap {u h s t D j : ℕ} (idx : j ≤ 2) (bound : s+t+j ≤ 2*(u+6)-1)
      (sz : h+1+t+j+1 ≤ (u+6)*(u+2+j)+1) (de : D ≤ s*t) :
      h+D ≤ (u+6)*(2*u+6)+3 := by
    by_cases zero : s=0
    · subst s; simp at de; interval_cases j <;> nlinarith
    have sq : 4*((s-1)*t) ≤ ((s-1)+t)^2 := by
      zify
      nlinarith [sq_nonneg (((s-1:ℕ):ℤ)-(t:ℤ))]
    have eq := congrArg (fun z => z*t) (show s=s-1+1 by omega)
    interval_cases j
    · have up := Nat.mul_self_le_mul_self (show s-1+t ≤ 2*u+10 by omega)
      nlinarith
    · have up := Nat.mul_self_le_mul_self (show s-1+t ≤ 2*u+9 by omega)
      nlinarith
    · have up := Nat.mul_self_le_mul_self (show s-1+t ≤ 2*u+8 by omega)
      nlinarith

  have fourth_boost {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (big : 34 ≤ u) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+6))
      (v : V) : 1+(u+6)*(u+2) ≤ (ball G v (u+2)).card ∧
      (u+6)*(u+3) ≤ (ball G v (u+3)).card ∧ (u+6)*(u+4)-1 ≤ (ball G v (u+4)).card := by
    classical
    let r := u+6
    let K := 2*u+6
    have base := fourth_preceding G u hl hd hn v u (by omega)
    have early := fourth_preceding G u hl hd hn v (u+1) (by omega)
    obtain ⟨raw1,raw2⟩ := fourth_raw G u hl hd hn v
    have b0 := card_ball_succ G v u
    have b1 := card_ball_succ G v (u+1)
    have b2 := card_ball_succ G v (u+2)
    have b3 := card_ball_succ G v (u+3)
    change (ball G v (u+1)).card=(ball G v u).card+(layer G v (u+1)).card at b0
    change (ball G v (u+2)).card=(ball G v (u+1)).card+(layer G v (u+2)).card at b1
    change (ball G v (u+3)).card=(ball G v (u+2)).card+(layer G v (u+3)).card at b2
    change (ball G v (u+4)).card=(ball G v (u+3)).card+(layer G v (u+4)).card at b3
    have e0 : (u+6)*(u+1)=(u+6)*u+r := by dsimp [r]; ring
    have e1 : (u+6)*(u+2)=(u+6)*(u+1)+r := by dsimp [r]; ring
    have e2 : (u+6)*(u+3)=(u+6)*(u+2)+r := by dsimp [r]; ring
    have e3 : (u+6)*(u+4)=(u+6)*(u+3)+r := by dsimp [r]; ring
    have gain (j : ℕ) (jle : j ≤ 2) (few : (layer G v (u+j+2)).card < r)
        (sum : (layer G v (u+j+1)).card+(layer G v (u+j+2)).card+j ≤ 2*r-1)
        (small : (ball G v (u+j+2)).card+j+1 ≤ r*(u+2+j)+1) : False := by
      let s := (layer G v (u+j+1)).card
      let t := (layer G v (u+j+2)).card
      obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,de,_,lc,_⟩ := punctured_profile G r K (by dsimp [r]; omega)
        hl hd hn v (u+j) (by dsimp [K]; omega) few
      letI : Fintype W := iw
      letI : Nonempty W := nw
      letI : DecidableRel Q.Adj := iq
      have prev := card_ball_succ G v (u+j+1)
      change Fintype.card W+1=(ball G v (u+j+1)).card at sz
      change (ball G v (u+j+2)).card=(ball G v (u+j+1)).card+t at prev
      change deficit Q r ≤ s*t at de
      change (lowSet Q r).card ≤ s at lc
      change s+t+j ≤ 2*r-1 at sum
      have szlim : Fintype.card W+1+t+j+1 ≤ r*(u+2+j)+1 := by omega
      have cap := fourth_cost_cap (u:=u) jle sum szlim de
      have step := Nat.mul_le_mul_left r (show u+2+j ≤ u+4 by omega)
      exact fourth_obstruction Q u s t big ql qd qn (by change Fintype.card W ≤ r*(u+4); omega) (by change s+t ≤ 2*r; omega) lc de cap
    have first : 1+(u+6)*(u+2) ≤ (ball G v (u+2)).card := by
      by_contra! small
      exact gain 0 (by decide) (by change (layer G v (u+2)).card<r; omega)
        (by change (layer G v (u+1)).card+(layer G v (u+2)).card+0 ≤ 2*r-1; omega)
        (by change (ball G v (u+2)).card+0+1 ≤ (u+6)*(u+2)+1; omega)
    have second : (u+6)*(u+3) ≤ (ball G v (u+3)).card := by
      by_contra! small
      exact gain 1 (by decide) (by change (layer G v (u+3)).card<r; omega)
        (by change (layer G v (u+2)).card+(layer G v (u+3)).card+1 ≤ 2*r-1; omega)
        (by change (ball G v (u+3)).card+1+1 ≤ (u+6)*(u+3)+1; omega)
    refine ⟨first,second,?_⟩
    by_contra! small
    exact gain 2 (by decide) (by change (layer G v (u+4)).card<r; omega)
      (by change (layer G v (u+3)).card+(layer G v (u+4)).card+2 ≤ 2*r-1; omega)
      (by change (ball G v (u+4)).card+2+1 ≤ (u+6)*(u+4)+1; omega)



  have square_debt_tangent {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r l : ℕ) :
      2*l*deficit G r ≤ squareDebt G r+l*(l-1)*(lowSet G r).card := by
    classical
    have point (x : V) : 2*l*(r-outdegree G x) ≤ (r-outdegree G x)*((r-outdegree G x)+1)+
        (if outdegree G x < r then l*(l-1) else 0) := by
      split_ifs with low
      · let d := r-outdegree G x
        change 2*l*d ≤ d*(d+1)+l*(l-1)
        by_cases zero : l=0
        · simp [zero]
        have product := congrArg (fun z => l*z) (show l-1+1=l by omega)
        by_cases le : l ≤ d
        · zify at *
          nlinarith [mul_nonneg (show (0:ℤ) ≤ (d:ℤ)-l by omega) (show (0:ℤ) ≤ (d:ℤ)-l+1 by omega)]
        · zify at *
          nlinarith [mul_nonneg (show (0:ℤ) ≤ (l:ℤ)-d by omega) (show (0:ℤ) ≤ (l:ℤ)-d-1 by omega)]
      · simp [Nat.sub_eq_zero_of_le (by omega : r ≤ outdegree G x)]
    have sum := sum_le_sum (s:=(univ:Finset V)) (fun x _ => point x)
    simp only [sum_add_distrib,←mul_sum] at sum
    have ident : (∑ x : V, if outdegree G x < r then l*(l-1) else 0)=l*(l-1)*(lowSet G r).card := by
      rw [←sum_filter]
      simp [lowSet,Nat.mul_comm]
    rw [ident] at sum
    exact sum

  have finite_obstruction {W : Type} [Fintype W] [Nonempty W] (Q : Digraph W) [DecidableRel Q.Adj]
      (u j t : ℕ) (small : u < 34) (idx : j < 4) (few : t < u+6)
      (ql : ∀ x, ¬Q.Adj x x) (qd : ∀ x, 1 ≤ outdegree Q x) (qn : Free Q (2*u+6))
      (hlim : Fintype.card W ≤ if j=3 then (u+6)*(u+2) else (u+6)*(u+2+j)-1-j-t)
      (slim : (lowSet Q (u+6)).card ≤ if j=3 then u+6 else 2*(u+6)-1-j-t)
      (de : deficit Q (u+6) ≤ (if j=3 then u+6 else 2*(u+6)-1-j-t)*t)
      (cap : Fintype.card W+deficit Q (u+6) ≤ (u+6)*(2*u+6)+(if j=3 then 2 else 3))
      (uniform : ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        (∀ x, ¬G.Adj x x) → (∀ x, u+6 ≤ outdegree G x) → Free G (2*u+6) →
        ∀ x, (u+6)*(u+3)-(if j < 2 then 1 else 0) ≤ (ball G x (u+3)).card) : False := by
    classical
    let r := u+6
    let K := 2*u+6
    let N := (u+6)*(2*u+6)
    let P := r*(u+3)-(if j < 2 then 1 else 0)
    let M := if j < 2 then N-2 else N
    let m := Fintype.card W+deficit Q r
    let s := if j=3 then u+6 else 2*(u+6)-1-j-t
    let h := if j=3 then r*(u+2) else r*(u+2+j)-1-j-t
    have pos : 1 ≤ r*(u+3) := Nat.mul_pos (by dsimp [r]; omega) (by omega)
    have ne : N=2*(r*(u+3)) := by dsimp [N,r]; ring
    have mp : M=P+P := by dsimp [M,P]; split_ifs <;> omega
    change Fintype.card W ≤ h at hlim
    change (lowSet Q r).card ≤ s at slim
    change deficit Q r ≤ s*t at de
    change m ≤ N+(if j=3 then 2 else 3) at cap
    have prof0 := fourthFinite ⟨u,small⟩ ⟨j,idx⟩ ⟨t,few⟩ ⟨0,by decide⟩
    have cond : m ≤ N ∨ (lowSet Q r).card ≤ K := by
      have c : s ≤ K ∨ h+s*t ≤ N := prof0.1
      rcases c with a|a
      · exact Or.inr (slim.trans a)
      · left; dsimp [m]; omega
    have mass := fourth_mass Q u P P ql qd qn cond
      (fun V _ _ _ G _ hl hd hn x => ⟨uniform V G hl hd hn x,uniform V G hl hd hn x⟩)
    change P+P ≤ m+1 ∧ m*(P+P)+squareDebt Q r ≤ m*(m+1) at mass
    have low : N-3 ≤ m := by dsimp [M] at mp; split_ifs at mp <;> omega
    let q := m-(N-3)
    have eq : N-3+q=m := by dsimp [q]; omega
    have qlt : q < 7 := by split_ifs at cap <;> omega
    have pr := fourthFinite ⟨u,small⟩ ⟨j,idx⟩ ⟨t,few⟩ ⟨q,qlt⟩
    let l := (m-h)/s+1
    have clash : j=3 ∧ q=6 ∨ m+1 < M ∨ h+s*t < m ∨
        m*(m+1-M)+l*(l-1)*s < 2*l*(m-h) := by
      change _ ∧ (j=3 ∧ q=6 ∨ N-3+q+1 < M ∨ h+s*t < N-3+q ∨ _) at pr
      have val := pr.2
      change j=3 ∧ q=6 ∨ N-3+q+1 < M ∨ h+s*t < N-3+q ∨
          (N-3+q)*(N-3+q+1-M)+((N-3+q-h)/s+1)*(((N-3+q-h)/s+1)-1)*s < 2*((N-3+q-h)/s+1)*(N-3+q-h) at val
      rw [eq] at val
      exact val
    rcases clash with ⟨three,six⟩|bad|bad|bad
    · simp [three] at cap; omega
    · omega
    · dsimp [m] at bad; omega
    · have tq := square_debt_tangent Q r l
      have mult := Nat.mul_le_mul_left (l*(l-1)) slim
      have d := Nat.mul_le_mul_left (2*l) (show m-h ≤ deficit Q r by dsimp [m]; omega)
      have mx : m+1-M+M=m+1 := by omega
      have cons := congrArg (fun z => m*z) mx
      rw [mp] at cons bad
      nlinarith
  -- Computed range of the ball bounds.
  have fourth_small_phases {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (small : u < 34) (stage : Bool)
      (global : stage=true → ∀ (U : Type) [Fintype U] [Nonempty U] [DecidableEq U] (D : Digraph U) [DecidableRel D.Adj],
        (∀ x, ¬D.Adj x x) → (∀ x, u+6 ≤ outdegree D x) → Free D (2*u+6) → ∀ w, (u+6)*(u+3) ≤ (ball D w (u+3)).card) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+6))
      (v : V) : 1+(u+6)*(u+2) ≤ (ball G v (u+2)).card ∧
      (u+6)*(u+3) ≤ (ball G v (u+3)).card ∧ (stage=true → (u+6)*(u+4)-1 ≤ (ball G v (u+4)).card) := by
    classical
    let r := u+6
    let K := 2*u+6
    have base := fourth_preceding G u hl hd hn v u (by omega)
    have early := fourth_preceding G u hl hd hn v (u+1) (by omega)
    obtain ⟨raw1,raw2⟩ := fourth_raw G u hl hd hn v
    have b0 := card_ball_succ G v u
    have b1 := card_ball_succ G v (u+1)
    have b2 := card_ball_succ G v (u+2)
    have b3 := card_ball_succ G v (u+3)
    change (ball G v (u+1)).card=(ball G v u).card+(layer G v (u+1)).card at b0
    change (ball G v (u+2)).card=(ball G v (u+1)).card+(layer G v (u+2)).card at b1
    change (ball G v (u+3)).card=(ball G v (u+2)).card+(layer G v (u+3)).card at b2
    change (ball G v (u+4)).card=(ball G v (u+3)).card+(layer G v (u+4)).card at b3
    have e0 : (u+6)*(u+1)=(u+6)*u+r := by dsimp [r]; ring
    have e1 : (u+6)*(u+2)=(u+6)*(u+1)+r := by dsimp [r]; ring
    have e2 : (u+6)*(u+3)=(u+6)*(u+2)+r := by dsimp [r]; ring
    have e3 : (u+6)*(u+4)=(u+6)*(u+3)+r := by dsimp [r]; ring
    have usize : u < 34 := small
    have gain (j : ℕ) (univBound : ∀ (U : Type) [Fintype U] [Nonempty U] [DecidableEq U] (D : Digraph U) [DecidableRel D.Adj],
        (∀ x, ¬D.Adj x x) → (∀ x, u+6 ≤ outdegree D x) → Free D K → ∀ w,
        r*(u+3)-(if j < 2 then 1 else 0) ≤ (ball D w (u+3)).card) (jle : j ≤ 2) (few : (layer G v (u+j+2)).card < r)
        (sum : (layer G v (u+j+1)).card+(layer G v (u+j+2)).card+j ≤ 2*r-1)
        (small : (ball G v (u+j+2)).card+j+1 ≤ r*(u+2+j)+1) : False := by
      let s := (layer G v (u+j+1)).card
      let t := (layer G v (u+j+2)).card
      obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,de,_,lc,_⟩ := punctured_profile G r K (by dsimp [r]; omega)
        hl hd hn v (u+j) (by dsimp [K]; omega) few
      letI : Fintype W := iw
      letI : Nonempty W := nw
      letI : DecidableRel Q.Adj := iq
      have prev := card_ball_succ G v (u+j+1)
      change Fintype.card W+1=(ball G v (u+j+1)).card at sz
      change (ball G v (u+j+2)).card=(ball G v (u+j+1)).card+t at prev
      change deficit Q r ≤ s*t at de
      change (lowSet Q r).card ≤ s at lc
      change s+t+j ≤ 2*r-1 at sum
      have szlim : Fintype.card W+1+t+j+1 ≤ r*(u+2+j)+1 := by omega
      have cap := fourth_cost_cap (u:=u) jle sum szlim de
      let sm := 2*r-1-j-t
      have sl : s ≤ sm := by dsimp [sm]; omega
      have prod := Nat.mul_le_mul_right t sl
      refine finite_obstruction Q u j t usize (by omega) few ql qd qn ?_ ?_ ?_ ?_ ?_
      · rw [if_neg (by omega : j≠3)]
        change Fintype.card W ≤ r*(u+2+j)-1-j-t
        omega
      · rw [if_neg (by omega : j≠3)]
        exact lc.trans sl
      · rw [if_neg (by omega : j≠3)]
        exact de.trans prod
      · rw [if_neg (by omega : j≠3)]
        exact cap
      · exact univBound
    have first : 1+(u+6)*(u+2) ≤ (ball G v (u+2)).card := by
      by_contra! small
      exact gain 0 (fun U _ _ _ D _ dl dd dn w => (fourth_raw D u dl dd dn w).2) (by decide) (by change (layer G v (u+2)).card < r; omega)
        (by change (layer G v (u+1)).card+(layer G v (u+2)).card+0 ≤ 2*r-1; omega)
        (by change (ball G v (u+2)).card+0+1 ≤ (u+6)*(u+2)+1; omega)
    have second : (u+6)*(u+3) ≤ (ball G v (u+3)).card := by
      by_contra! small
      exact gain 1 (fun U _ _ _ D _ dl dd dn w => (fourth_raw D u dl dd dn w).2) (by decide) (by change (layer G v (u+3)).card < r; omega)
        (by change (layer G v (u+2)).card+(layer G v (u+3)).card+1 ≤ 2*r-1; omega)
        (by change (ball G v (u+3)).card+1+1 ≤ (u+6)*(u+3)+1; omega)
    refine ⟨first,second,?_⟩
    intro stageYes
    by_contra! small
    exact gain 2 (fun U _ _ _ D _ dl dd dn w => by simpa using global stageYes U D dl dd dn w) (by decide) (by change (layer G v (u+4)).card < r; omega)
      (by change (layer G v (u+3)).card+(layer G v (u+4)).card+2 ≤ 2*r-1; omega)
      (by change (ball G v (u+4)).card+2+1 ≤ (u+6)*(u+4)+1; omega)

  have fourth_all_boost {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, u+6 ≤ outdegree G x) (hn : Free G (2*u+6)) (v : V) :
      1+(u+6)*(u+2) ≤ (ball G v (u+2)).card ∧ (u+6)*(u+3) ≤ (ball G v (u+3)).card ∧
      (u+6)*(u+4)-1 ≤ (ball G v (u+4)).card := by
    by_cases big : 34 ≤ u
    · exact fourth_boost G u big hl hd hn v
    · have small : u < 34 := by omega
      have phase := fourth_small_phases G u small true
        (fun _ U _ _ _ D _ dl dd dn w => (fourth_small_phases D u small false (by intro h; contradiction) dl dd dn w).2.1)
        hl hd hn v
      exact ⟨phase.1,phase.2.1,phase.2.2 rfl⟩

  have fourth_all_exact {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
      (u : ℕ) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=u+6) (hn : Free G (2*u+6))
      (small : Fintype.card V < (u+6)*(2*u+6)) : False := by
    classical
    let r := u+6
    let K := 2*u+6
    let a := u+2
    let b := u+3
    let c := u+4
    let P := 1+r*a
    let R := r*b
    let T := r*c-1
    have tt : T+1=r*c := by
      have pos := Nat.mul_pos (show 0 < r by dsimp [r]; omega) (show 0 < c by dsimp [c]; omega)
      dsimp [T]; omega
    have rr : 2*R=r*K := by dsimp [R,r,b,K]; ring
    have pt : P+T=r*K := by
      have sum : P+r*c=1+r*K := by dsimp [P,r,a,c,K]; ring
      omega
    have bdur : b+b ≤ K := by dsimp [b,K]; omega
    have adur : a+c ≤ K := by dsimp [a,c,K]; omega
    change Fintype.card V < r*K at small
    have full (x : V) : r ≤ outdegree G x := (hd x).ge
    have bound := fourth_all_boost G u hl full hn
    have fa (v : V) : P ≤ (ball G v a).card := (bound v).1
    have fb (v : V) : R ≤ (ball G v b).card := (bound v).2.1
    have fc (v : V) : T ≤ (ball G v c).card := (bound v).2.2
    have sa (v : V) : (ball G v a).card=P := tight_ball G (by omega : c+a ≤ K) hl hn fc fa (by omega) v
    have sb (v : V) : (ball G v b).card=R := tight_ball G bdur hl hn fb fb (by omega) v
    have sc (v : V) : (ball G v c).card=T := tight_ball G adur hl hn fa fc (by omega) v
    let E (v : V) := layer G v b
    let F (v : V) := layer G v c
    have esize (v : V) : (E v).card=u+5 := by
      have h := card_ball_succ G v a
      change (ball G v b).card=(ball G v a).card+(E v).card at h
      rw [sa,sb] at h
      dsimp [R,P,r,a,b] at h
      nlinarith
    have fsize (v : V) : (F v).card=u+5 := by
      have h := card_ball_succ G v b
      change (ball G v c).card=(ball G v b).card+(F v).card at h
      rw [sc,sb] at h
      dsimp [r,c,R,b] at tt h
      nlinarith
    have reverse (v x : V) : x∈E v ↔ v∈F x := by
      constructor
      · intro inc
        have new := ((mem_nextLayer G (ball G v a) x).mp inc).1
        have ret := (all_covered G adur hl hn fa fc (by omega) v x).resolve_left new
        rcases mem_union.mp ret with short|ok
        · have eq := no_two_balls G bdur hl hn x v short (mem_union_right _ inc)
          exact False.elim (new (eq ▸ self_mem_ball G v a))
        · exact ok
      · intro inc
        have new := ((mem_nextLayer G (ball G x b) v).mp inc).1
        have ret := (all_covered G bdur hl hn fb fb (by omega) x v).resolve_left new
        rcases mem_union.mp ret with short|ok
        · have eq := no_two_balls G adur hl hn v x short (mem_union_right _ inc)
          exact False.elim (new (eq ▸ self_mem_ball G x b))
        · exact ok
    have incomp (x y : V) (ne : x≠y) : ∃ w, G.Adj w x ∧ ¬G.Adj w y := by
      apply incomparability G r K hl full hn _ ne
      intro D dec dl dd dn p q pq same
      have lower (v : V) : R ≤ (ball D v b).card := (fourth_all_boost D u dl dd dn v).2.1
      have impossible := twin_gap D bdur dl dn lower lower p q pq same
      omega
    let deg (y : V) := (univ.filter (fun x => G.Adj x y)).card
    have rows (v : V) : (u+6)*(u+5)+2 ≤ ∑ y ∈ E v, deg y := by
      let S := layer G v a
      have prev := fourth_preceding G u hl full hn v (u+1) (by omega)
      have before := card_ball_succ G v (u+1)
      change (ball G v a).card=(ball G v (u+1)).card+S.card at before
      rw [sa] at before
      have eq : P=1+(u+6)*(u+1)+r := by dsimp [P,r,a]; ring
      have source : S.card ≤ r := by omega
      have few : (E v).card < r := by rw [esize]; dsimp [r]; omega
      obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,de,_,low,cost⟩ := punctured_profile G r K (by dsimp [r]; omega)
        hl full hn v (u+1) (by dsimp [K]; omega) few
      letI : Fintype W := iw
      letI : Nonempty W := nw
      letI : DecidableRel Q.Adj := iq
      change Fintype.card W+1=(ball G v a).card at sz
      rw [sa] at sz
      change (lowSet Q r).card ≤ S.card at low
      change deficit Q r ≤ S.card*(E v).card at de
      change deficit Q r ≤ ∑ y ∈ E v, (S.filter (fun x => G.Adj x y)).card at cost
      have h : Fintype.card W=r*a := by dsimp [P] at sz; omega
      have scale : r*a+r*c=r*K := by dsimp [r,a,c,K]; ring
      have large : r*K+3 ≤ Fintype.card W+deficit Q r := by
        by_contra! sm
        by_cases big : 34 ≤ u
        · exact fourth_obstruction Q u S.card (E v).card big ql qd qn
            (h.le.trans (Nat.mul_le_mul_left r (by dsimp [a]; omega))) (by change S.card+(E v).card ≤ 2*r; omega) low de (by change Fintype.card W+deficit Q r ≤ r*K+3; omega)
        · refine finite_obstruction Q u 3 (E v).card (by omega) (by decide) few ql qd qn ?_ ?_ ?_ ?_ ?_
          · simpa [a,r] using h.le
          · simpa using low.trans source
          · simpa using de.trans (Nat.mul_le_mul_right _ source)
          · change Fintype.card W+deficit Q r ≤ r*K+2
            omega
          · intro U _ _ _ D _ dl dd dn w
            simpa using (fourth_all_boost D u dl dd dn w).2.1
      have inc : (u+6)*(u+4)+3 ≤ ∑ y ∈ E v, (S.filter (fun x => G.Adj x y)).card := by
        change r*c+3 ≤ _
        omega
      exact extra_predecessors G S (E v) u source (esize v) inc incomp
    have swap : (∑ v, ∑ y ∈ E v, deg y)=(u+5)*∑ y, deg y := by
      calc
        _ = ∑ v : V, ∑ y : V, if y∈E v then deg y else 0 := by simp [←sum_filter]
        _ = ∑ y : V, ∑ v : V, if v∈F y then deg y else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro y _
          apply sum_congr rfl
          intro v _
          by_cases h : y∈E v
          · simp only [if_pos h,if_pos ((reverse v y).mp h)]
          · simp only [if_neg h,if_neg (fun rev => h ((reverse v y).mpr rev))]
        _ = ∑ y : V, (u+5)*deg y := by
          apply sum_congr rfl
          intro y _
          simp [←sum_filter,fsize]
        _ = _ := (mul_sum _ _ _).symm
    have total : ∑ y, deg y=Fintype.card V*r := by
      unfold deg
      simp only [card_filter]
      rw [sum_comm]
      calc
        _ = ∑ x : V, outdegree G x := by simp only [outdegree,card_filter]
        _ = _ := by simp [hd,r]
    have lower := sum_le_sum (s:=(univ:Finset V)) (fun v _ => rows v)
    rw [swap,total,sum_const,card_univ,smul_eq_mul] at lower
    have positive := Fintype.card_pos (α:=V)
    dsimp [r] at lower
    nlinarith


  have fourth_all_subcritical (u : ℕ) 
      (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
      (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x) (hn : Free G (2*u+6)) :
      (u+6)*(2*u+6) ≤ Fintype.card V+deficit G (u+6) := by
    classical
    let r := u+6
    let K := 2*u+6
    have ind : Bound (r-1) K := by convert even_deficit (u+1) using 1 <;> dsimp [r,K] <;> omega
    by_contra! small
    obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,size,_⟩ := fill_batches r K (by dsimp [r]; omega) ind (deficit G r)
      V G hl hd hn rfl (Or.inl (by dsimp [r,K]; omega))
    letI : Fintype W := iw
    letI : Nonempty W := nw
    letI : DecidableRel Q.Adj := iq
    choose S sub card using fun x => Finset.exists_subset_card_eq (qd x)
    let D : Digraph W := ⟨fun x y => y∈S x⟩
    letI : DecidableRel D.Adj := fun x y => inferInstanceAs (Decidable (y∈S x))
    have arcs (x y : W) (e : D.Adj x y) : Q.Adj x y := (mem_filter.mp (sub x e)).2
    have reg (x : W) : outdegree D x=u+6 := by simpa [outdegree,D,r] using card x
    exact fourth_all_exact D u (fun x e => ql x (arcs _ _ e)) reg (free_hom id arcs ql qn) (by dsimp [r] at size; omega)



  constructor
  · intro r K hr hK V _ _ G _ hl hd hn
    rcases hK with high|⟨large,near⟩|⟨large,even⟩|⟨large,third⟩
    · exact large_order_deficit r K hr high V G hl hd hn
    · exact near_deficit r K large near V G hl hd hn
    · obtain ⟨u,ru⟩ : ∃ u, r=u+4 := ⟨r-4,by omega⟩
      have ku : K=2*u+4 := by omega
      subst r
      subst K
      exact even_deficit u V G hl hd hn
    · obtain ⟨u,ru⟩ : ∃ u, r=u+6 := ⟨r-6,by omega⟩
      have ku : K=2*u+7 := by omega
      subst r
      subst K
      exact third_deficit u V G hl hd hn
  · exact fourth_all_subcritical

theorem degree_deficit :
    ∀ (r K : ℕ), 1 ≤ r → (2*(r-1) ≤ K ∨ (3 ≤ r ∧ K=2*r-3) ∨ (4 ≤ r ∧ K=2*r-4) ∨ (6 ≤ r ∧ K=2*r-5)) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ x, ¬G.Adj x x) → (∀ x, 1 ≤ outdegree G x) → (¬∃ l ≤ K, HasDirectedCycleOfLength G l) →
    r*K+1 ≤ Fintype.card V + ∑ x, (r-outdegree G x) := budget_deficits.1

theorem shen_deficit (r K : ℕ) (hr : 1 ≤ r) (hk : 2*(r-1) ≤ K)
    (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 1 ≤ outdegree G x) (hn : ¬∃ t ≤ K, HasDirectedCycleOfLength G t) :
    r*K+1 ≤ Fintype.card V + ∑ x, (r-outdegree G x) := degree_deficit r K hr (Or.inl hk) V G hl hd hn

theorem shen_cycle {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r K : ℕ) (hr : 1 ≤ r) (hK : 2*(r-1) ≤ K) (order : Fintype.card V ≤ r*K)
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ t ≤ K, HasDirectedCycleOfLength G t := by
  by_contra hn
  have high := shen_deficit r K hr hK V G hl (fun x => hr.trans (hd x)) hn
  have zero : (∑ x, (r-outdegree G x))=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hd x))
  rw [zero,add_zero] at high
  omega

theorem shen_large_order {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) (order : r*(2*r-3)+1 ≤ Fintype.card V)
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ t ≤ ⌈(Fintype.card V : ℚ) / r⌉₊, HasDirectedCycleOfLength G t := by
  let K := ⌈(Fintype.card V : ℚ) / r⌉₊
  have pos : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have budget : Fintype.card V ≤ K*r := by
    exact_mod_cast (div_le_iff₀ pos).mp (Nat.le_ceil ((Fintype.card V : ℚ)/r))
  apply shen_cycle G r K (by omega) _ (by simpa [Nat.mul_comm] using budget) hl hd
  by_contra! small
  have upper := Nat.mul_le_mul_left r (show K ≤ 2*r-3 by omega)
  rw [Nat.mul_comm K r] at budget
  omega

/-- The two additional budgets follow by counting vertices with identical outgoing neighborhoods. -/
theorem extended_large_order {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 4 ≤ r) (order : r*(2*r-5)+1 ≤ Fintype.card V)
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ t ≤ ⌈(Fintype.card V : ℚ)/r⌉₊, HasDirectedCycleOfLength G t := by
  let K := ⌈(Fintype.card V : ℚ)/r⌉₊
  have pos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have budget : Fintype.card V ≤ K*r := by
    exact_mod_cast (div_le_iff₀ pos).mp (Nat.le_ceil ((Fintype.card V:ℚ)/r))
  have lower : 2*r-4 ≤ K := by
    by_contra! small
    have upper := Nat.mul_le_mul_left r (show K ≤ 2*r-5 by omega)
    rw [Nat.mul_comm K r] at budget
    omega
  have condition : 2*(r-1) ≤ K ∨ (3 ≤ r ∧ K=2*r-3) ∨ (4 ≤ r ∧ K=2*r-4) ∨ (6 ≤ r ∧ K=2*r-5) := by omega
  by_contra hn
  have major := degree_deficit r K (by omega) condition V G hl (fun x => (show 1 ≤ r by omega).trans (hd x)) hn
  have zero : (∑ x, (r-outdegree G x))=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hd x))
  rw [zero,add_zero,Nat.mul_comm] at major
  omega

theorem triple_large_order {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 6 ≤ r) (order : r*(2*r-6)+1 ≤ Fintype.card V)
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ t ≤ ⌈(Fintype.card V : ℚ)/r⌉₊, HasDirectedCycleOfLength G t := by
  let K := ⌈(Fintype.card V : ℚ)/r⌉₊
  have pos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have budget : Fintype.card V ≤ K*r := by
    exact_mod_cast (div_le_iff₀ pos).mp (Nat.le_ceil ((Fintype.card V:ℚ)/r))
  have lower : 2*r-5 ≤ K := by
    by_contra! small
    have upper := Nat.mul_le_mul_left r (show K ≤ 2*r-6 by omega)
    rw [Nat.mul_comm K r] at budget
    omega
  have condition : 2*(r-1) ≤ K ∨ (3 ≤ r ∧ K=2*r-3) ∨ (4 ≤ r ∧ K=2*r-4) ∨ (6 ≤ r ∧ K=2*r-5) := by omega
  by_contra hn
  have major := degree_deficit r K (by omega) condition V G hl (fun x => (show 1 ≤ r by omega).trans (hd x)) hn
  have zero : (∑ x, (r-outdegree G x))=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hd x))
  rw [zero,add_zero,Nat.mul_comm] at major
  omega

/-- The fourth budget covers every order strictly below rK. -/
theorem fourth_order {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 6 ≤ r) (lower : r*(2*r-7) < Fintype.card V)
    (upper : Fintype.card V < r*(2*r-6)) (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ t ≤ ⌈(Fintype.card V : ℚ)/r⌉₊, HasDirectedCycleOfLength G t := by
  obtain ⟨u,ru⟩ : ∃ u, r=u+6 := ⟨r-6,by omega⟩
  subst r
  have pos : (0:ℚ)<((u+6:ℕ):ℚ) := by exact_mod_cast (show 0 < u+6 by omega)
  have cap : Fintype.card V ≤ ⌈(Fintype.card V : ℚ)/(u+6 : ℕ)⌉₊*(u+6) := by
    exact_mod_cast (div_le_iff₀ pos).mp (Nat.le_ceil ((Fintype.card V : ℚ)/(u+6:ℕ)))
  have budget : 2*u+6 ≤ ⌈(Fintype.card V : ℚ)/(u+6:ℕ)⌉₊ := by
    by_contra! sm
    have lo := Nat.mul_le_mul_left (u+6) (show ⌈(Fintype.card V : ℚ)/(u+6:ℕ)⌉₊ ≤ 2*(u+6)-7 by omega)
    rw [Nat.mul_comm] at cap
    omega
  by_contra hn
  have free : ¬∃ t ≤ 2*u+6, HasDirectedCycleOfLength G t := fun ⟨t,le,cy⟩ => hn ⟨t,le.trans budget,cy⟩
  have th := budget_deficits.2 u V G hl (fun x => (show 1 ≤ u+6 by omega).trans (hd x)) free
  have zero : (∑ x, (u+6-outdegree G x))=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hd x))
  rw [zero,add_zero] at th
  have eq : 2*(u+6)-6=2*u+6 := by omega
  rw [eq] at upper
  omega

open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), r = 4 → Fintype.card V ≤ 12 →
    (∀ x, ¬ G.Adj x x) → (∀ x, outdegree G x = r) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    3 * ((Fintype.card V : ℤ) + 1) * ((r : ℤ) + 1) ≤
      ((Fintype.card V : ℤ) + 1)^2 + ((r : ℤ) + 1)^2 + 1 →

    (¬ ∃ k ≤ 3, HasDirectedCycleOfLength G k) →
    (∀ v : V, ∃ S E : Finset V, ⌈(Fintype.card V : ℚ) / r⌉₊ < S.card ∧
      E.card + 1 = r ∧ v ∉ S ∧ v ∉ E ∧
      (∀ y, y ∈ E ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y) ∧
      (∀ U : Finset V, U.Nonempty → U ⊂ S →
        r ≤ (Finset.univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, G.Adj x y)).card) ∧
      ∀ x y : S, Relation.ReflTransGen (fun a b : S => G.Adj a.1 b.1) x y) →
    (∀ (W : Type) [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
      (v : W) (F : Finset W) (e : W ↪ V),
      (∀ w, ¬ D.Adj w w) → (∀ w, ∃ σ : D.Adj ≃r D.Adj, σ v = w) →
      r ≤ outdegree D v → F.card * ⌈(Fintype.card W : ℚ) / r⌉₊ < Fintype.card W →
      ¬ (∀ x ∉ F, ∀ y ∉ F, D.Adj x y → G.Adj (e x) (e y))) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), r = 5 → Fintype.card V ≤ 25 →
    (∀ x, ¬ G.Adj x x) → (∀ x, outdegree G x = r) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    3 * ((Fintype.card V : ℤ) + 1) * ((r : ℤ) + 1) ≤
      ((Fintype.card V : ℤ) + 1)^2 + ((r : ℤ) + 1)^2 + 1 →

    (¬ ∃ k ≤ 3, HasDirectedCycleOfLength G k) →
    (∀ v : V, ∃ S E : Finset V, ⌈(Fintype.card V : ℚ) / r⌉₊ < S.card ∧
      E.card + 1 = r ∧ v ∉ S ∧ v ∉ E ∧
      (∀ y, y ∈ E ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y) ∧
      (∀ U : Finset V, U.Nonempty → U ⊂ S →
        r ≤ (Finset.univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, G.Adj x y)).card) ∧
      ∀ x y : S, Relation.ReflTransGen (fun a b : S => G.Adj a.1 b.1) x y) →
    (∀ (W : Type) [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
      (v : W) (F : Finset W) (e : W ↪ V),
      (∀ w, ¬ D.Adj w w) → (∀ w, ∃ σ : D.Adj ≃r D.Adj, σ v = w) →
      r ≤ outdegree D v → F.card * ⌈(Fintype.card W : ℚ) / r⌉₊ < Fintype.card W →
      ¬ (∀ x ∉ F, ∀ y ∉ F, D.Adj x y → G.Adj (e x) (e y))) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), 7 ≤ r → (Fintype.card V ≤ r*(2*r-7) ∨ Fintype.card V = r*(2*r-6)) →
    (∀ x, ¬ G.Adj x x) → (∀ x, outdegree G x = r) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    3 * ((Fintype.card V : ℤ) + 1) * ((r : ℤ) + 1) ≤
      ((Fintype.card V : ℤ) + 1)^2 + ((r : ℤ) + 1)^2 + 1 →

    (¬ ∃ k ≤ 3, HasDirectedCycleOfLength G k) →
    (∀ v : V, ∃ S E : Finset V, ⌈(Fintype.card V : ℚ) / r⌉₊ < S.card ∧
      E.card + 1 = r ∧ v ∉ S ∧ v ∉ E ∧
      (∀ y, y ∈ E ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y) ∧
      (∀ U : Finset V, U.Nonempty → U ⊂ S →
        r ≤ (Finset.univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, G.Adj x y)).card) ∧
      ∀ x y : S, Relation.ReflTransGen (fun a b : S => G.Adj a.1 b.1) x y) →
    (∀ (W : Type) [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
      (v : W) (F : Finset W) (e : W ↪ V),
      (∀ w, ¬ D.Adj w w) → (∀ w, ∃ σ : D.Adj ≃r D.Adj, σ v = w) →
      r ≤ outdegree D v → F.card * ⌈(Fintype.card W : ℚ) / r⌉₊ < Fintype.card W →
      ¬ (∀ x ∉ F, ∀ y ∉ F, D.Adj x y → G.Adj (e x) (e y))) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), r=6 → (Fintype.card V ≤ r*(2*r-7) ∨ Fintype.card V = r*(2*r-6)) →
    (∀ x, ¬ G.Adj x x) → (∀ x, outdegree G x = r) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    3 * ((Fintype.card V : ℤ) + 1) * ((r : ℤ) + 1) ≤
      ((Fintype.card V : ℤ) + 1)^2 + ((r : ℤ) + 1)^2 + 1 →

    (¬ ∃ k ≤ 3, HasDirectedCycleOfLength G k) →
    (∀ v : V, ∃ S E : Finset V, ⌈(Fintype.card V : ℚ) / r⌉₊ < S.card ∧
      E.card + 1 = r ∧ v ∉ S ∧ v ∉ E ∧
      (∀ y, y ∈ E ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y) ∧
      (∀ U : Finset V, U.Nonempty → U ⊂ S →
        r ≤ (Finset.univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, G.Adj x y)).card) ∧
      ∀ x y : S, Relation.ReflTransGen (fun a b : S => G.Adj a.1 b.1) x y) →
    (∀ (W : Type) [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
      (v : W) (F : Finset W) (e : W ↪ V),
      (∀ w, ¬ D.Adj w w) → (∀ w, ∃ σ : D.Adj ≃r D.Adj, σ v = w) →
      r ≤ outdegree D v → F.card * ⌈(Fintype.card W : ℚ) / r⌉₊ < Fintype.card W →
      ¬ (∀ x ∉ F, ∀ y ∉ F, D.Adj x y → G.Adj (e x) (e y))) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1.H2 := by
  intro four five higher six V _ _ G _ r hr hl degrees strong density noTri cut excl
  by_cases large : r*(2*r-5)+1 ≤ Fintype.card V
  · exact extended_large_order G r (by omega) large hl (fun x => (degrees x).ge)
  by_cases r4 : r=4
  · subst r
    exact four V G 4 rfl (by omega) hl degrees strong density noTri cut excl
  by_cases r5 : r=5
  · subst r
    exact five V G 5 rfl (by omega) hl degrees strong density noTri cut excl
  by_cases triple : r*(2*r-6)+1 ≤ Fintype.card V
  · exact triple_large_order G r (by omega) triple hl (fun x => (degrees x).ge)
  by_cases middle : r*(2*r-7) < Fintype.card V ∧ Fintype.card V < r*(2*r-6)
  · exact fourth_order G r (by omega) middle.1 middle.2 hl (fun x => (degrees x).ge)
  by_cases r6 : r=6
  · exact six V G r r6 (by omega) hl degrees strong density noTri cut excl
  exact higher V G r (by omega) (by omega) hl degrees strong density noTri cut excl

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
