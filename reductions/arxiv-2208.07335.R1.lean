import OMAStatements.S_arxiv_2208_07335
import Mathlib

/-!
# Reduction R1 for 8-Contraction-Critical Graphs with no K_7 Minor (arxiv-2208.07335)

We establish the foundational structural theorems of Mader (1968), Toft (1972),
and Jakobsen (1971) for every finite 8-contraction-critical graph `G` with no
`K_7` minor:
1. `G` is connected and has at least 10 vertices;
2. every vertex of `G` has degree at least 8 (via a unified star-contraction
   minor lemma and clique minor extraction);
3. the neighborhood of every degree-8 vertex has independence number at most 2
   (no independent triple inside `N(v)`).

This reduces the statement that `G` has at most one degree-8 vertex to:
- `H1`: no two adjacent vertices of `G` both have degree 8 (given all proved
  structural invariants), and
- `H2`: no two non-adjacent vertices of `G` both have degree 8 (given all proved
  structural invariants).
-/

namespace OMA.R_arxiv_2208_07335_R1

open OMA.S_arxiv_2208_07335

/-- H1: No two adjacent vertices of an 8-contraction-critical `K_7`-minor-free graph
satisfying the proved Mader-Toft-Jakobsen invariants can both have degree 8. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsCritical8 G → ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G →
    G.Connected →
    10 ≤ Fintype.card V →
    (∀ w : V, 8 ≤ (G.neighborSet w).ncard) →
    (∀ w : V, (G.neighborSet w).ncard = 8 →
      ∀ x ∈ G.neighborSet w, ∀ y ∈ G.neighborSet w, ∀ z ∈ G.neighborSet w,
        x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z) →
    ∀ u v : V, G.Adj u v → (G.neighborSet u).ncard = 8 → (G.neighborSet v).ncard = 8 → False

/-- H2: No two distinct non-adjacent vertices of an 8-contraction-critical
`K_7`-minor-free graph satisfying the proved Mader-Toft-Jakobsen invariants
can both have degree 8. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsCritical8 G → ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G →
    G.Connected →
    10 ≤ Fintype.card V →
    (∀ w : V, 8 ≤ (G.neighborSet w).ncard) →
    (∀ w : V, (G.neighborSet w).ncard = 8 →
      ∀ x ∈ G.neighborSet w, ∀ y ∈ G.neighborSet w, ∀ z ∈ G.neighborSet w,
        x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z) →
    ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      (G.neighborSet u).ncard = 8 → (G.neighborSet v).ncard = 8 → False

section Helpers

/-- Any proper induced subgraph of `G` is a proper minor of `G`. -/
private lemma isMinor_induce {V : Type} (G : SimpleGraph V) (S : Set V) :
    IsMinor (G.induce S) G := by
  refine ⟨fun x => {x.val}, fun x => ⟨x.val, rfl⟩, ?_, ?_, ?_⟩
  · intro x
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x.val, rfl⟩⟩ }
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    exact SimpleGraph.Reachable.refl _
  · intro a b hab
    rw [Set.disjoint_singleton]
    exact fun h => hab (Subtype.ext h)
  · intro a b hab
    exact ⟨a.val, rfl, b.val, rfl, hab⟩

/-- Every 8-contraction-critical finite graph is connected. -/
private lemma critical8_connected {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) : G.Connected := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    exact hcrit.1 ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {v} => isEmptyElim v)⟩
  by_contra hnc
  have hcomp_col : ∀ C : G.ConnectedComponent, (G.induce C.supp).Colorable 7 := by
    intro C
    have hminor : IsMinor (G.induce C.supp) G := isMinor_induce G C.supp
    have hnotiso : ¬ Nonempty ((G.induce C.supp) ≃g G) := by
      rintro ⟨e⟩
      have hcard_eq : Fintype.card C.supp = Fintype.card V := Fintype.card_congr e.toEquiv
      have hsub_all : ∀ v : V, v ∈ C.supp := by
        have hfin_eq : C.supp.toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          simpa [Fintype.card_coe] using hcard_eq
        intro v
        have : v ∈ C.supp.toFinset := by rw [hfin_eq]; exact Finset.mem_univ v
        exact Set.mem_toFinset.mp this
      apply hnc
      refine { preconnected := fun u v => ?_, nonempty := hne }
      have hu : G.connectedComponentMk u = C := hsub_all u
      have hv : G.connectedComponentMk v = C := hsub_all v
      exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
    exact hcrit.2 C.supp (G.induce C.supp) hminor hnotiso
  have hchoose : ∀ C : G.ConnectedComponent, (G.induce C.supp).Coloring (Fin 7) :=
    fun C => (hcomp_col C).some
  have hcolG : G.Colorable 7 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => hchoose (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
    intro u v huv
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
    let C := G.connectedComponentMk v
    have huC : u ∈ C.supp := hcomp
    have hvC : v ∈ C.supp := rfl
    have hadj : (G.induce C.supp).Adj ⟨u, huC⟩ ⟨v, hvC⟩ := huv
    have hdiff := (hchoose C).valid hadj
    have hgen : ∀ (C1 C2 : G.ConnectedComponent), C1 = C2 →
        ∀ (h1 : u ∈ C1.supp) (h2 : u ∈ C2.supp), hchoose C1 ⟨u, h1⟩ = hchoose C2 ⟨u, h2⟩ := by
      rintro C1 _ rfl _ _; rfl
    rw [hgen (G.connectedComponentMk u) C hcomp rfl huC]
    exact hdiff
  exact hcrit.1 hcolG

/-- Every vertex in an 8-contraction-critical finite graph has degree at least 7. -/
private lemma critical8_min_degree_ge_7 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) (v : V) : 7 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Set V := {u : V | u ≠ v}
  have hminor : IsMinor (G.induce S) G := isMinor_induce G S
  have hnotiso : ¬ Nonempty ((G.induce S) ≃g G) := by
    rintro ⟨e⟩
    have hcard_eq : Fintype.card S = Fintype.card V := Fintype.card_congr e.toEquiv
    have hS_lt : Fintype.card S < Fintype.card V := by
      have h1 : Fintype.card S = S.toFinset.card := by simp
      rw [h1]
      have h2 : S.toFinset = Finset.univ.erase v := by
        ext u; simp [S]
      rw [h2, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have : Nonempty V := ⟨v⟩
      have := Fintype.card_pos (α := V)
      omega
    omega
  obtain ⟨c⟩ := hcrit.2 S (G.induce S) hminor hnotiso
  let used : Finset (Fin 7) :=
    (G.neighborSet v).toFinset.attach.image (fun ⟨u, hu⟩ =>
      c ⟨u, (G.ne_of_adj (Set.mem_toFinset.mp hu)).symm⟩)
  have hcard_used : used.card ≤ (G.neighborSet v).ncard := by
    calc used.card
        ≤ (G.neighborSet v).toFinset.attach.card := Finset.card_image_le
      _ = (G.neighborSet v).toFinset.card := Finset.card_attach
      _ = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hfree : ∃ k : Fin 7, k ∉ used := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ used := fun k _ => hall k
    have h7 : 7 ≤ used.card := by
      have := Finset.card_le_card huniv
      simpa using this
    omega
  obtain ⟨k, hk⟩ := hfree
  have hcolG : G.Colorable 7 := by
    refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u = v then k else c ⟨u, hu⟩) ?_⟩
    intro a b hab
    by_cases ha : a = v
    · subst ha
      have hb : b ≠ a := hab.ne.symm
      simp only [dite_true, hb, dite_false]
      intro hkeq
      apply hk
      rw [hkeq]
      refine Finset.mem_image.mpr ⟨⟨b, Set.mem_toFinset.mpr hab⟩, Finset.mem_attach _ _, rfl⟩
    · by_cases hb : b = v
      · subst hb
        simp only [ha, dite_false, dite_true]
        intro hkeq
        apply hk
        rw [← hkeq]
        refine Finset.mem_image.mpr ⟨⟨a, Set.mem_toFinset.mpr hab.symm⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, dite_false]
        exact c.valid hab
  exact hcrit.1 hcolG

/-- Unified star-contraction lemma (Mader 1968 / Toft 1972 / Jakobsen 1971):
in an 8-contraction-critical graph `G`, if `I` is an independent set inside `N(v)`
with `1 <= I.card` and `deg(v) <= I.card + 5`, then contracting `{v} ∪ I` yields a
proper minor whose 7-coloring extends to a 7-coloring of `G`, contradiction. -/
private lemma critical8_no_indep_neighbor_subset {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) (v : V) (I : Finset V)
    (hI_sub : ∀ x ∈ I, G.Adj v x)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hI_pos : 1 ≤ I.card)
    (hdeg : (G.neighborSet v).ncard ≤ I.card + 5) : False := by
  classical
  have hv_not_I : v ∉ I := fun hv => G.loopless.irrefl v (hI_sub v hv)
  let B : Set V := insert v (I : Set V)
  let W := Option {u : V // u ∉ B}
  let f : W → Set V := fun w =>
    match w with
    | none => B
    | some u => {u.val}
  let H : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧ ∃ p ∈ f a, ∃ q ∈ f b, G.Adj p q
      symm := ⟨fun _ _ ⟨hne, p, hp, q, hq, hpq⟩ => ⟨hne.symm, q, hq, p, hp, hpq.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hminor : IsMinor H G := by
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro w
      cases w with
      | none => exact ⟨v, Or.inl rfl⟩
      | some u => exact ⟨u.val, rfl⟩
    · intro w
      cases w with
      | none =>
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v, Or.inl rfl⟩⟩ }
        have hreach : ∀ x : B, (G.induce B).Reachable ⟨v, Or.inl rfl⟩ x := by
          intro ⟨x, hx⟩
          rcases hx with rfl | hxI
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (hI_sub x hxI)
        exact (hreach a).symm.trans (hreach b)
      | some u =>
        refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨u.val, rfl⟩⟩ }
        simp only [f, Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        exact SimpleGraph.Reachable.refl _
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some u =>
          rw [Set.disjoint_singleton_right]
          exact u.property
      | some u =>
        cases b with
        | none =>
          rw [Set.disjoint_singleton_left]
          exact u.property
        | some u' =>
          rw [Set.disjoint_singleton]
          intro h
          exact hab (congrArg some (Subtype.ext h))
    · intro a b hab
      exact hab.2
  have hnotiso : ¬ Nonempty (H ≃g G) := by
    rintro ⟨e⟩
    have hcard_eq : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv
    have hW_card : Fintype.card W = 1 + Fintype.card {u : V // u ∉ B} := by
      dsimp only [W]
      rw [Fintype.card_option, Nat.add_comm]
    have hB_fin : B.toFinset = insert v I := by
      ext u; simp [B]
    have hB_card : B.toFinset.card = I.card + 1 := by
      rw [hB_fin, Finset.card_insert_of_notMem hv_not_I]
    have hcomp_card : Fintype.card {u : V // u ∉ B} + B.toFinset.card = Fintype.card V := by
      have h1 : Fintype.card {u : V // u ∉ B} = (Finset.univ \ B.toFinset).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext u; simp
      rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨c⟩ := hcrit.2 W H hminor hnotiso
  let c' : V → Fin 7 := fun u => if hu : u ∈ B then c none else c (some ⟨u, hu⟩)
  let Nv : Finset V := (G.neighborSet v).toFinset
  have hNv_card : Nv.card = (G.neighborSet v).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hI_sub_Nv : I ⊆ Nv := fun x hx => Set.mem_toFinset.mpr (hI_sub x hx)
  let used : Finset (Fin 7) := Nv.image c'
  have hused_sub : used ⊆ insert (c none) ((Nv \ I).image c') := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨u, huNv, rfl⟩
    by_cases huI : u ∈ I
    · have huB : u ∈ B := Or.inr huI
      simp only [c', huB, dite_true]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huNv, huI⟩, rfl⟩)
  have hused_le : used.card ≤ 6 := by
    have h1 : used.card ≤ (insert (c none) ((Nv \ I).image c')).card := Finset.card_le_card hused_sub
    have h2 : (insert (c none) ((Nv \ I).image c')).card ≤ 1 + ((Nv \ I).image c').card := by
      have := Finset.card_insert_le (c none) ((Nv \ I).image c')
      omega
    have h3 : ((Nv \ I).image c').card ≤ (Nv \ I).card := Finset.card_image_le
    have h4 : (Nv \ I).card + I.card = Nv.card := Finset.card_sdiff_add_card_eq_card hI_sub_Nv
    omega
  have hfree : ∃ k : Fin 7, k ∉ used := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ used := fun k _ => hall k
    have h7 : 7 ≤ used.card := by
      have := Finset.card_le_card huniv
      simpa using this
    omega
  obtain ⟨k, hk⟩ := hfree
  have hcolG : G.Colorable 7 := by
    refine ⟨SimpleGraph.Coloring.mk (fun u => if u = v then k else c' u) ?_⟩
    intro a b hab
    by_cases ha : a = v
    · subst ha
      have hb : b ≠ a := hab.ne.symm
      simp only [ite_true, hb, ite_false]
      intro hkeq
      apply hk
      rw [hkeq]
      exact Finset.mem_image.mpr ⟨b, Set.mem_toFinset.mpr hab, rfl⟩
    · by_cases hb : b = v
      · subst hb
        simp only [ha, ite_false, ite_true]
        intro hkeq
        apply hk
        rw [← hkeq]
        exact Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr hab.symm, rfl⟩
      · simp only [ha, hb, ite_false]
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · have haI : a ∈ I := by
            rcases haB with rfl | h
            · exact absurd rfl ha
            · exact h
          have hbI : b ∈ I := by
            rcases hbB with rfl | h
            · exact absurd rfl hb
            · exact h
          exact absurd hab (hI_indep a haI b hbI)
        · simp only [c', haB, hbB, dite_true, dite_false]
          have hadjH : H.Adj none (some ⟨b, hbB⟩) :=
            ⟨by simp, a, haB, b, rfl, hab⟩
          exact c.valid hadjH
        · simp only [c', haB, hbB, dite_true, dite_false]
          have hadjH : H.Adj (some ⟨a, haB⟩) none :=
            ⟨by simp, a, rfl, b, hbB, hab⟩
          exact c.valid hadjH
        · simp only [c', haB, hbB, dite_false]
          have hne : (some ⟨a, haB⟩ : W) ≠ some ⟨b, hbB⟩ := by
            intro h
            have := congrArg Subtype.val (Option.some.inj h)
            exact hab.ne this
          have hadjH : H.Adj (some ⟨a, haB⟩) (some ⟨b, hbB⟩) :=
            ⟨hne, a, rfl, b, rfl, hab⟩
          exact c.valid hadjH
  exact hcrit.1 hcolG

/-- A clique of size 7 in `G` yields a `K_7` minor of `G`. -/
private lemma isMinor_top_of_clique7 {V : Type} {G : SimpleGraph V}
    (S : Finset V) (hcard : S.card = 7)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  have e : Fin 7 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  refine ⟨fun i => {(e i).val}, fun i => ⟨(e i).val, rfl⟩, ?_, ?_, ?_⟩
  · intro i
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨(e i).val, rfl⟩⟩ }
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    exact SimpleGraph.Reachable.refl _
  · intro i j hij
    rw [Set.disjoint_singleton]
    intro h
    exact hij (e.injective (Subtype.ext h))
  · intro i j hij
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    exact ⟨(e i).val, rfl, (e j).val, rfl, hclique _ (e i).property _ (e j).property hne⟩

/-- Mader (1968) / Toft (1972): Every vertex in an 8-contraction-critical `K_7`-minor-free
graph has degree at least 8. -/
private lemma critical8_no_K7_min_degree_ge_8 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) (hnoK7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) (v : V) :
    8 ≤ (G.neighborSet v).ncard := by
  classical
  have hge7 : 7 ≤ (G.neighborSet v).ncard := critical8_min_degree_ge_7 hcrit v
  by_contra hlt
  push Not at hlt
  have hdeg7 : (G.neighborSet v).ncard = 7 := by omega
  let Nv : Finset V := (G.neighborSet v).toFinset
  have hNv_card : Nv.card = 7 := by
    dsimp only [Nv]
    rw [← Set.ncard_eq_toFinset_card', hdeg7]
  by_cases hcl : ∀ x ∈ Nv, ∀ y ∈ Nv, x ≠ y → G.Adj x y
  · exact hnoK7 (isMinor_top_of_clique7 Nv hNv_card hcl)
  · push Not at hcl
    rcases hcl with ⟨x, hx, y, hy, hxy, hnadj⟩
    have hx_adj : G.Adj v x := Set.mem_toFinset.mp hx
    have hy_adj : G.Adj v y := Set.mem_toFinset.mp hy
    let I : Finset V := {x, y}
    have hI_card : I.card = 2 := Finset.card_pair hxy
    have hI_sub : ∀ u ∈ I, G.Adj v u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hx_adj
      · rw [Finset.mem_singleton.mp hu']; exact hy_adj
    have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.loopless.irrefl _
      · rw [Finset.mem_singleton.mp hb']; exact hnadj
      · rw [Finset.mem_singleton.mp ha']; exact fun h => hnadj h.symm
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']; exact G.loopless.irrefl y
    exact critical8_no_indep_neighbor_subset hcrit v I hI_sub hI_indep (by omega) (by omega)

/-- Jakobsen (1971): The neighborhood of any degree-8 vertex in an 8-contraction-critical
`K_7`-minor-free graph contains no independent set of size 3. -/
private lemma critical8_no_K7_deg8_no_indep3 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) (v : V) (hdeg8 : (G.neighborSet v).ncard = 8)
    {x y z : V} (hx : x ∈ G.neighborSet v) (hy : y ∈ G.neighborSet v) (hz : z ∈ G.neighborSet v)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    G.Adj x y ∨ G.Adj y z ∨ G.Adj x z := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnxy, hnyz, hnxz⟩
  let I : Finset V := {x, y, z}
  have hI_card : I.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hI_sub : ∀ u ∈ I, G.Adj v u := by
    intro u hu
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact G.loopless.irrefl _
    · exact hnxy
    · exact hnxz
    · exact fun h => hnxy h.symm
    · exact G.loopless.irrefl _
    · exact hnyz
    · exact fun h => hnxz h.symm
    · exact fun h => hnyz h.symm
    · exact G.loopless.irrefl _
  exact critical8_no_indep_neighbor_subset hcrit v I hI_sub hI_indep (by omega) (by omega)

/-- Every 8-contraction-critical `K_7`-minor-free graph has at least 10 vertices. -/
private lemma critical8_no_K7_card_ge_10 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) (hnoK7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) :
    10 ≤ Fintype.card V := by
  classical
  have hconn := critical8_connected hcrit
  obtain ⟨v₀⟩ := hconn.nonempty
  have hge9 : 9 ≤ Fintype.card V := by
    have hdeg := critical8_no_K7_min_degree_ge_8 hcrit hnoK7 v₀
    have hsub : (G.neighborSet v₀).toFinset ⊆ Finset.univ.erase v₀ := by
      intro u hu
      have hadj : G.Adj v₀ u := Set.mem_toFinset.mp hu
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
      ← Set.ncard_eq_toFinset_card'] at hle
    omega
  by_contra hlt
  push Not at hlt
  have hcard9 : Fintype.card V = 9 := by omega
  -- Every vertex has degree >= 8 out of 8 other vertices, so G is complete K_9, hence has a K_7 minor!
  have hall_adj : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hdeg := critical8_no_K7_min_degree_ge_8 hcrit hnoK7 u
    have hsub : (G.neighborSet u).toFinset ⊆ Finset.univ.erase u := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(Set.mem_toFinset.mp hw).ne.symm, Finset.mem_univ w⟩
    have heq : (G.neighborSet u).toFinset = Finset.univ.erase u := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        ← Set.ncard_eq_toFinset_card']
      omega
    have hv_mem : v ∈ (G.neighborSet u).toFinset := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    exact Set.mem_toFinset.mp hv_mem
  obtain ⟨S, _, hS7⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := 7) (by simp [hcard9])
  exact hnoK7 (isMinor_top_of_clique7 S hS7 (fun x _ y _ hxy => hall_adj x y hxy))

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_07335.main := by
  classical
  intro h1 h2 V _ G hcrit hnoK7
  have hconn := critical8_connected hcrit
  have hcard10 := critical8_no_K7_card_ge_10 hcrit hnoK7
  have hmin8 := critical8_no_K7_min_degree_ge_8 hcrit hnoK7
  have hind3 : ∀ w : V, (G.neighborSet w).ncard = 8 →
      ∀ x ∈ G.neighborSet w, ∀ y ∈ G.neighborSet w, ∀ z ∈ G.neighborSet w,
        x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z :=
    fun w hw _ hx _ hy _ hz hxy hyz hxz =>
      critical8_no_K7_deg8_no_indep3 hcrit w hw hx hy hz hxy hyz hxz
  let S : Set V := {v : V | (G.neighborSet v).ncard = 8}
  rw [Set.ncard_eq_toFinset_card' S]
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  have huS : u ∈ S := Set.mem_toFinset.mp hu
  have hvS : v ∈ S := Set.mem_toFinset.mp hv
  have hu8 : (G.neighborSet u).ncard = 8 := huS
  have hv8 : (G.neighborSet v).ncard = 8 := hvS
  by_cases hadj : G.Adj u v
  · exact h1 V G hcrit hnoK7 hconn hcard10 hmin8 hind3 u v hadj hu8 hv8
  · exact h2 V G hcrit hnoK7 hconn hcard10 hmin8 hind3 u v huv hadj hu8 hv8

end OMA.R_arxiv_2208_07335_R1
