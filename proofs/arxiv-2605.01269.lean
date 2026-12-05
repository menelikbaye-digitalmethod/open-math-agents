import OMAStatements.S_arxiv_2605_01269
-- arxiv-2605.01269: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Proof of arXiv:2605.01269 — Extremal Problems for the Family of $k$-Strongly Connected Digraphs

Self-contained Lean 4 proof of:
1. Theorem 3.9: `sat(n, D_k) = (k - 1) * (2 * n - k) + (n - k + 1).choose 2` for `1 ≤ k ≤ n`.
2. Theorem 4.4: `6 * |A(D)| ≤ 6 * (n - k + 1).choose 2 + 17 * (k - 1) * (n - k + 1)` for `k ≥ 2`, `n ≥ 3(k - 1)` and any `D_k`-free digraph `D`.
3. Theorem 4.2: Construction `D_U(n, k)` of `n`-vertex `D_k`-saturated digraphs for `k ≥ 2`, `n ≥ 2(k - 1)` attaining `2 * |A(D)| = (3 * k - 4) * (n - k + 1) + n * (n - 1) - r * (m - r)`.
-/

open OMA.S_arxiv_2605_01269

namespace OMA.P_arxiv_2605_01269

section BasicDigraph

variable {V : Type*}

private lemma mem_arcSet [Fintype V] {D : StrictDigraph V} {e : V × V} :
    e ∈ arcSet D ↔ D.adj e.1 e.2 := by
  unfold arcSet; simp

private lemma reachIn_mono_adj {D₁ D₂ : StrictDigraph V} (hsub : ∀ x y, D₁.adj x y → D₂.adj x y)
    {U : Finset V} {u v : V} (h : ReachIn D₁ U u v) : ReachIn D₂ U u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact ih.tail ⟨hbc.1, hbc.2.1, hsub _ _ hbc.2.2⟩

private lemma isStronglyConnectedOn_mono_adj {D₁ D₂ : StrictDigraph V}
    (hsub : ∀ x y, D₁.adj x y → D₂.adj x y) {U : Finset V}
    (h : IsStronglyConnectedOn D₁ U) : IsStronglyConnectedOn D₂ U :=
  ⟨h.1, fun u hu v hv => reachIn_mono_adj hsub (h.2 u hu v hv)⟩

private lemma isKStronglyConnectedOn_mono_adj [DecidableEq V] {D₁ D₂ : StrictDigraph V}
    (hsub : ∀ x y, D₁.adj x y → D₂.adj x y) {k : ℕ} {U : Finset V}
    (h : IsKStronglyConnectedOn D₁ k U) : IsKStronglyConnectedOn D₂ k U :=
  ⟨h.1, fun S hS hScard => isStronglyConnectedOn_mono_adj hsub (h.2 S hS hScard)⟩

private lemma hasKStrongSub_mono_adj [Fintype V] [DecidableEq V] {D₁ D₂ : StrictDigraph V}
    (hsub : ∀ x y, D₁.adj x y → D₂.adj x y) {k : ℕ}
    (h : HasKStrongSub D₁ k) : HasKStrongSub D₂ k :=
  let ⟨U, hU⟩ := h; ⟨U, isKStronglyConnectedOn_mono_adj hsub hU⟩

/-- If there are no arcs from `B₂` to `B₁` in `D`, then no directed walk in `B₁ ∪ B₂` can go from
    `B₂` to `B₁`. -/
private lemma no_reach_from_sink_to_source [DecidableEq V] {D : StrictDigraph V}
    {W B₁ : Finset V} (hno : ∀ x ∈ W, x ∉ B₁ → ∀ y ∈ B₁, ¬ D.adj x y)
    {u v : V} (h : ReachIn D W u v) (hu : u ∉ B₁) : v ∉ B₁ := by
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    intro hc
    exact hno b hbc.1 ih c hc hbc.2.2

/-- A subset `W` partitioned into nonempty `B₁` and `B₂ = W \ B₁` with no arcs `B₂ → B₁` is NOT
    strongly connected. -/
private lemma not_stronglyConnected_of_cut [DecidableEq V] {D : StrictDigraph V}
    {W B₁ : Finset V} (hB₁sub : B₁ ⊆ W) (hB₁ne : B₁.Nonempty) (hB₂ne : (W \ B₁).Nonempty)
    (hno : ∀ x ∈ W \ B₁, ∀ y ∈ B₁, ¬ D.adj x y) :
    ¬ IsStronglyConnectedOn D W := by
  intro hsc
  obtain ⟨u, hu⟩ := hB₂ne
  obtain ⟨v, hv⟩ := hB₁ne
  have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
  have huNot : u ∉ B₁ := (Finset.mem_sdiff.mp hu).2
  have hreach := hsc.2 u huW v (hB₁sub hv)
  have hvNot := no_reach_from_sink_to_source
    (fun x hx hxnot y hy => hno x (Finset.mem_sdiff.mpr ⟨hx, hxnot⟩) y hy) hreach huNot
  exact hvNot hv

/-- Source strong component decomposition: for any finite nonempty `W : Finset V` that is NOT
    strongly connected in `D`, there exists a nonempty `B₁ ⊂ W` such that `B₂ = W \ B₁` is
    nonempty, `B₁` is strongly connected, and there are no arcs from `B₂` to `B₁`. -/
private lemma exists_source_cut [DecidableEq V] (D : StrictDigraph V) {W : Finset V}
    (hWne : W.Nonempty) (hnot : ¬ IsStronglyConnectedOn D W) :
    ∃ B₁ : Finset V, B₁ ⊆ W ∧ B₁.Nonempty ∧ (W \ B₁).Nonempty ∧
      IsStronglyConnectedOn D B₁ ∧ ∀ x ∈ W \ B₁, ∀ y ∈ B₁, ¬ D.adj x y := by
  classical
  let inR : V → Finset V := fun u => W.filter fun v => ReachIn D W v u
  obtain ⟨u₀, hu₀W, hmin⟩ := W.exists_min_image (fun u => (inR u).card) hWne
  let B₁ := inR u₀
  have hB₁sub : B₁ ⊆ W := Finset.filter_subset _ _
  have hu₀B₁ : u₀ ∈ B₁ := Finset.mem_filter.mpr ⟨hu₀W, Relation.ReflTransGen.refl⟩
  have hB₁ne : B₁.Nonempty := ⟨u₀, hu₀B₁⟩
  have hB₁_eq : ∀ x ∈ B₁, inR x = B₁ := by
    intro x hx
    have hxW : x ∈ W := (Finset.mem_filter.mp hx).1
    have hxu : ReachIn D W x u₀ := (Finset.mem_filter.mp hx).2
    have hsub : inR x ⊆ B₁ := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hxu⟩
    exact Finset.eq_of_subset_of_card_le hsub (hmin x hxW)
  have hno : ∀ x ∈ W \ B₁, ∀ y ∈ B₁, ¬ D.adj x y := by
    intro x hx y hy hadj
    have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
    have hxNot : x ∉ B₁ := (Finset.mem_sdiff.mp hx).2
    have hyW : y ∈ W := (Finset.mem_filter.mp hy).1
    have hyu : ReachIn D W y u₀ := (Finset.mem_filter.mp hy).2
    have hxu : ReachIn D W x u₀ := Relation.ReflTransGen.head ⟨hxW, hyW, hadj⟩ hyu
    exact hxNot (Finset.mem_filter.mpr ⟨hxW, hxu⟩)
  have hreach_in_B₁ : ∀ x y, ReachIn D W x y → y ∈ B₁ → ReachIn D B₁ x y := by
    intro x y h
    induction h with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      intro hc
      have hbB₁ : b ∈ B₁ := by
        by_contra hbnot
        exact hno b (Finset.mem_sdiff.mpr ⟨hbc.1, hbnot⟩) c hc hbc.2.2
      exact (ih hbB₁).tail ⟨hbB₁, hc, hbc.2.2⟩
  have hB₁sc : IsStronglyConnectedOn D B₁ := by
    refine ⟨hB₁ne, fun x hx y hy => ?_⟩
    have hyx : ReachIn D W x y := by
      have hx' : x ∈ inR y := by rw [hB₁_eq y hy]; exact hx
      exact (Finset.mem_filter.mp hx').2
    exact hreach_in_B₁ x y hyx hy
  have hB₂ne : (W \ B₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hEq : B₁ = W := Finset.Subset.antisymm hB₁sub hemp
    rw [hEq] at hB₁sc
    exact hnot hB₁sc
  exact ⟨B₁, hB₁sub, hB₁ne, hB₂ne, hB₁sc, hno⟩

/-- A complete subdigraph on `U` with `k + 1 ≤ U.card` is `k`-strongly connected. -/
private lemma complete_isKStronglyConnected [DecidableEq V] {D : StrictDigraph V}
    {k : ℕ} {U : Finset V} (hcard : k + 1 ≤ U.card)
    (hcomp : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → D.adj x y) :
    IsKStronglyConnectedOn D k U := by
  refine ⟨hcard, fun S hS hScard => ?_⟩
  have hne : (U \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : U ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  refine ⟨hne, fun u hu v hv => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hu, hv, hcomp u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv⟩

/-- Adding a single arc `(a, b)` to `D`: if `a, b ∈ U` and `D` has no `k`-strong subdigraph,
    and `U` is `k`-strongly connected in `D + (a, b)`, then `a ∈ U` and `b ∈ U`. -/
private lemma added_arc_in_kStrong [Fintype V] [DecidableEq V] {D : StrictDigraph V}
    {k : ℕ} (hfree : ¬ HasKStrongSub D k) {a b : V} (hab : a ≠ b)
    {U : Finset V} (hU : IsKStronglyConnectedOn (addArc D a b hab) k U) :
    a ∈ U ∧ b ∈ U := by
  by_contra hnot
  apply hfree
  refine ⟨U, hU.1, fun S hS hScard => ?_⟩
  have hsc := hU.2 S hS hScard
  refine ⟨hsc.1, fun u hu v hv => ?_⟩
  have hr := hsc.2 u hu v hv
  revert hv
  induction hr with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    intro _
    refine (ih hxy.1).tail ⟨hxy.1, hxy.2.1, ?_⟩
    rcases hxy.2.2 with h | ⟨rfl, rfl⟩
    · exact h
    · exfalso; exact hnot ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1⟩

/-- If `D` has a separator `S` (`D - S` not strongly connected) with `S.card ≤ k - 1`, and `B₁` is
    a source cut of `V \ S` (no arcs from `B₂ = (V \ S) \ B₁` to `B₁`), then NO `k`-strongly
    connected subdigraph `U` of `D` can meet BOTH `B₁` and `B₂`. -/
private lemma kStrong_disjoint_cut [DecidableEq V] {D : StrictDigraph V}
    {k : ℕ} {S B₁ B₂ U : Finset V}
    (hS : S.card < k)
    (hpart : ∀ v ∈ U, v ∈ S ∨ v ∈ B₁ ∨ v ∈ B₂)
    (hdisj1 : Disjoint S B₁) (hdisj2 : Disjoint S B₂) (hdisj12 : Disjoint B₁ B₂)
    (hno : ∀ x ∈ B₂, ∀ y ∈ B₁, ¬ D.adj x y)
    (hU : IsKStronglyConnectedOn D k U) :
    ¬ ((U ∩ B₁).Nonempty ∧ (U ∩ B₂).Nonempty) := by
  rintro ⟨h1, h2⟩
  have hSUsub : U ∩ S ⊆ U := Finset.inter_subset_left
  have hSUcard : (U ∩ S).card < k := lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hS
  have hsc := hU.2 (U ∩ S) hSUsub hSUcard
  have hB1sub : U ∩ B₁ ⊆ U \ (U ∩ S) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨(Finset.mem_inter.mp hx).1, fun h => Finset.disjoint_left.mp hdisj1 h.2 (Finset.mem_inter.mp hx).2⟩
  have hB2eq : (U \ (U ∩ S)) \ (U ∩ B₁) = U ∩ B₂ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hxU, hxnotS⟩, hxnotB1⟩
      refine ⟨hxU, ?_⟩
      rcases hpart x hxU with h | h | h
      · exact absurd ⟨hxU, h⟩ hxnotS
      · exact absurd ⟨hxU, h⟩ hxnotB1
      · exact h
    · rintro ⟨hxU, hxB2⟩
      exact ⟨⟨hxU, fun h => Finset.disjoint_left.mp hdisj2 h.2 hxB2⟩,
        fun h => Finset.disjoint_left.mp hdisj12 h.2 hxB2⟩
  apply not_stronglyConnected_of_cut hB1sub h1 (by rw [hB2eq]; exact h2)
  · intro x hx y hy
    rw [hB2eq] at hx
    exact hno x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
  · exact hsc

/-- General arc count decomposition for a digraph on `V` partitioned into `S ⊔ B₁ ⊔ B₂`. -/
private lemma arcSet_card_eq_sum [Fintype V] [DecidableEq V] (D : StrictDigraph V)
    (S B₁ B₂ : Finset V) (hcover : S ∪ B₁ ∪ B₂ = Finset.univ)
    (h1 : Disjoint S B₁) (h2 : Disjoint S B₂) (h12 : Disjoint B₁ B₂) :
    (arcSet D).card =
      ((arcSet D).filter fun e => e.1 ∈ S ∪ B₁ ∧ e.2 ∈ S ∪ B₁).card +
      ((arcSet D).filter fun e => e.1 ∈ S ∪ B₂ ∧ e.2 ∈ S ∪ B₂).card -
      ((arcSet D).filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card +
      ((arcSet D).filter fun e => e.1 ∈ B₁ ∧ e.2 ∈ B₂).card +
      ((arcSet D).filter fun e => e.1 ∈ B₂ ∧ e.2 ∈ B₁).card := by
  classical
  let E := arcSet D
  let E1 := E.filter fun e => e.1 ∈ S ∪ B₁ ∧ e.2 ∈ S ∪ B₁
  let E2 := E.filter fun e => e.1 ∈ S ∪ B₂ ∧ e.2 ∈ S ∪ B₂
  let ES := E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  let E12 := E.filter fun e => e.1 ∈ B₁ ∧ e.2 ∈ B₂
  let E21 := E.filter fun e => e.1 ∈ B₂ ∧ e.2 ∈ B₁
  have hES_eq : E1 ∩ E2 = ES := by
    ext ⟨u, v⟩
    simp only [E1, E2, ES, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨he, hu1, hv1⟩, ⟨_, hu2, hv2⟩⟩
      refine ⟨he, ?_, ?_⟩
      · exact hu1.elim id fun h => hu2.elim id fun h' => absurd h' (Finset.disjoint_left.mp h12 h)
      · exact hv1.elim id fun h => hv2.elim id fun h' => absurd h' (Finset.disjoint_left.mp h12 h)
    · rintro ⟨he, hu, hv⟩
      exact ⟨⟨he, Or.inl hu, Or.inl hv⟩, ⟨he, Or.inl hu, Or.inl hv⟩⟩
  have hE_eq : E = (E1 ∪ E2) ∪ (E12 ∪ E21) := by
    ext ⟨u, v⟩
    simp only [E1, E2, E12, E21, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      have hu : u ∈ S ∪ B₁ ∪ B₂ := by rw [hcover]; exact Finset.mem_univ u
      have hv : v ∈ S ∪ B₁ ∪ B₂ := by rw [hcover]; exact Finset.mem_univ v
      simp only [Finset.mem_union] at hu hv
      rcases hu with (huS | hu1) | hu2 <;> rcases hv with (hvS | hv1) | hv2
      · left; left; exact ⟨he, Or.inl huS, Or.inl hvS⟩
      · left; left; exact ⟨he, Or.inl huS, Or.inr hv1⟩
      · left; right; exact ⟨he, Or.inl huS, Or.inr hv2⟩
      · left; left; exact ⟨he, Or.inr hu1, Or.inl hvS⟩
      · left; left; exact ⟨he, Or.inr hu1, Or.inr hv1⟩
      · right; left; exact ⟨he, hu1, hv2⟩
      · left; right; exact ⟨he, Or.inr hu2, Or.inl hvS⟩
      · right; right; exact ⟨he, hu2, hv1⟩
      · left; right; exact ⟨he, Or.inr hu2, Or.inr hv2⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | (⟨he, _⟩ | ⟨he, _⟩)) <;> exact he
  have hdisj_u : Disjoint (E1 ∪ E2) (E12 ∪ E21) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hL hR
    simp only [E1, E2, E12, E21, Finset.mem_union, Finset.mem_filter] at hL hR
    rcases hL with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ <;> rcases hR with ⟨_, hu', hv'⟩ | ⟨_, hu', hv'⟩
    · rcases hv with h | h
      · exact Finset.disjoint_left.mp h2 h hv'
      · exact Finset.disjoint_left.mp h12 h hv'
    · rcases hu with h | h
      · exact Finset.disjoint_left.mp h2 h hu'
      · exact Finset.disjoint_left.mp h12 h hu'
    · rcases hu with h | h
      · exact Finset.disjoint_left.mp h1 h hu'
      · exact Finset.disjoint_left.mp h12 hu' h
    · rcases hv with h | h
      · exact Finset.disjoint_left.mp h1 h hv'
      · exact Finset.disjoint_left.mp h12 hv' h
  have hdisj_12 : Disjoint E12 E21 := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hL hR
    simp only [E12, E21, Finset.mem_filter] at hL hR
    exact Finset.disjoint_left.mp h12 hL.2.1 hR.2.1
  have hcard_u : (E1 ∪ E2).card + ES.card = E1.card + E2.card := by
    rw [← hES_eq]; exact Finset.card_union_add_card_inter E1 E2
  have hES_le : ES.card ≤ E1.card + E2.card := by omega
  have h1' : E.card = (E1 ∪ E2).card + E12.card + E21.card := by
    rw [hE_eq, Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_12, add_assoc]
  dsimp only [E, E1, E2, ES, E12, E21] at hcard_u hES_le h1'
  omega

/-- Induced strict digraph on a subset `U : Finset V`, reindexed by `Fin U.card`. -/
private def inducedDigraph {V : Type*} (D : StrictDigraph V) (U : Finset V)
    (e : Fin U.card ≃ U) : StrictDigraph (Fin U.card) where
  adj i j := D.adj (e i).val (e j).val
  loopless i := D.loopless (e i).val

private lemma inducedDigraph_reach_iff {V : Type*} [DecidableEq V] (D : StrictDigraph V)
    (U : Finset V) (e : Fin U.card ≃ U) (W : Finset (Fin U.card)) (i j : Fin U.card) :
    ReachIn (inducedDigraph D U e) W i j ↔
      ReachIn D (W.image fun x => (e x).val) (e i).val (e j).val := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact ih.tail ⟨Finset.mem_image_of_mem _ hbc.1, Finset.mem_image_of_mem _ hbc.2.1, hbc.2.2⟩
  · intro h
    suffices ∀ a b : V, ReachIn D (W.image fun x => (e x).val) a b →
        ∀ (i' j' : Fin U.card), (e i').val = a → (e j').val = b →
          ReachIn (inducedDigraph D U e) W i' j' from this _ _ h i j rfl rfl
    intro a b hab
    induction hab with
    | refl =>
      intro i' j' hi' hj'
      have : i' = j' := e.injective (Subtype.ext (hi'.trans hj'.symm))
      subst this; exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
      intro i' j' hi' hj'
      obtain ⟨b', hb'W, hb'eq⟩ := Finset.mem_image.mp hxy.1
      obtain ⟨c', hc'W, hc'eq⟩ := Finset.mem_image.mp hxy.2.1
      have hcj : c' = j' := e.injective (Subtype.ext (hc'eq.trans hj'.symm))
      subst hcj
      exact (ih i' b' hi' hb'eq).tail ⟨hb'W, hc'W, by show D.adj (e b').val (e c').val; rw [hb'eq, hc'eq]; exact hxy.2.2⟩

private lemma inducedDigraph_isKStrong_iff {V : Type*} [DecidableEq V] (D : StrictDigraph V)
    (U : Finset V) (e : Fin U.card ≃ U) (k : ℕ) (W : Finset (Fin U.card)) :
    IsKStronglyConnectedOn (inducedDigraph D U e) k W ↔
      IsKStronglyConnectedOn D k (W.image fun x => (e x).val) := by
  have hinj : Function.Injective (fun x : Fin U.card => (e x).val) :=
    fun x y h => e.injective (Subtype.ext h)
  constructor
  · rintro ⟨hcard, hconn⟩
    refine ⟨by rwa [Finset.card_image_of_injective W hinj], fun S hS hScard => ?_⟩
    let S' : Finset (Fin U.card) := W.filter fun x => (e x).val ∈ S
    have hS'sub : S' ⊆ W := Finset.filter_subset _ _
    have hS'im : S'.image (fun x => (e x).val) = S := by
      ext v
      simp only [S', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxS⟩, rfl⟩; exact hxS
      · intro hvS
        obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp (hS hvS)
        exact ⟨x, ⟨hxW, hvS⟩, rfl⟩
    have hS'card : S'.card < k := by
      rwa [← Finset.card_image_of_injective S' hinj, hS'im]
    have hsc := hconn S' hS'sub hS'card
    have him_sdiff : (W \ S').image (fun x => (e x).val) = W.image (fun x => (e x).val) \ S := by
      ext v; simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, ⟨hxW, hxnot⟩, rfl⟩
        refine ⟨⟨x, hxW, rfl⟩, fun hvS => hxnot ?_⟩
        rw [← hS'im] at hvS
        obtain ⟨y, hyS', hyEq⟩ := Finset.mem_image.mp hvS
        exact hinj hyEq ▸ hyS'
      · rintro ⟨⟨x, hxW, rfl⟩, hvnotS⟩
        refine ⟨x, ⟨hxW, fun hxS' => hvnotS ?_⟩, rfl⟩
        rw [← hS'im]; exact Finset.mem_image_of_mem _ hxS'
    rw [← him_sdiff]
    refine ⟨hsc.1.image _, fun u hu v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact (inducedDigraph_reach_iff D U e (W \ S') i j).mp (hsc.2 i hi j hj)
  · rintro ⟨hcard, hconn⟩
    refine ⟨by rwa [Finset.card_image_of_injective W hinj] at hcard, fun S' hS' hS'card => ?_⟩
    let S : Finset V := S'.image fun x => (e x).val
    have hSsub : S ⊆ W.image (fun x => (e x).val) := Finset.image_subset_image hS'
    have hScard : S.card < k := by rwa [Finset.card_image_of_injective S' hinj]
    have hsc := hconn S hSsub hScard
    have him_sdiff : (W \ S').image (fun x => (e x).val) = W.image (fun x => (e x).val) \ S := by
      ext v; simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, ⟨hxW, hxnot⟩, rfl⟩
        refine ⟨⟨x, hxW, rfl⟩, fun hvS => hxnot ?_⟩
        obtain ⟨y, hyS', hyEq⟩ := Finset.mem_image.mp hvS
        exact hinj hyEq ▸ hyS'
      · rintro ⟨⟨x, hxW, rfl⟩, hvnotS⟩
        exact ⟨x, ⟨hxW, fun hxS' => hvnotS (Finset.mem_image_of_mem _ hxS')⟩, rfl⟩
    rw [← him_sdiff] at hsc
    refine ⟨?_, fun i hi j hj => ?_⟩
    · obtain ⟨v, hv⟩ := hsc.1
      obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hv
      exact ⟨x, hx⟩
    · exact (inducedDigraph_reach_iff D U e (W \ S') i j).mpr
        (hsc.2 _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj))

private lemma inducedDigraph_arcSet_card {V : Type*} [Fintype V] [DecidableEq V]
    (D : StrictDigraph V) (U : Finset V) (e : Fin U.card ≃ U) :
    (arcSet (inducedDigraph D U e)).card =
      ((arcSet D).filter fun a => a.1 ∈ U ∧ a.2 ∈ U).card := by
  classical
  refine Finset.card_bij (fun p _ => ((e p.1).val, (e p.2).val)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    rw [mem_arcSet] at hp
    rw [Finset.mem_filter, mem_arcSet]
    exact ⟨hp, (e i).property, (e j).property⟩
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective (Subtype.ext h.1)) (e.injective (Subtype.ext h.2))
  · intro ⟨u, v⟩ hv
    rw [Finset.mem_filter, mem_arcSet] at hv
    refine ⟨(e.symm ⟨u, hv.2.1⟩, e.symm ⟨v, hv.2.2⟩), ?_, ?_⟩
    · rw [mem_arcSet]; show D.adj (e (e.symm ⟨u, hv.2.1⟩)).val (e (e.symm ⟨v, hv.2.2⟩)).val
      simp only [Equiv.apply_symm_apply]; exact hv.1
    · simp only [Equiv.apply_symm_apply]

private lemma inducedDigraph_free {V : Type*} [Fintype V] [DecidableEq V]
    {D : StrictDigraph V} {k : ℕ} (hfree : ¬ HasKStrongSub D k)
    (U : Finset V) (e : Fin U.card ≃ U) :
    ¬ HasKStrongSub (inducedDigraph D U e) k := by
  rintro ⟨W, hW⟩
  exact hfree ⟨W.image fun x => (e x).val, (inducedDigraph_isKStrong_iff D U e k W).mp hW⟩

private lemma arcSet_filter_le_prod_card {V : Type*} [Fintype V] [DecidableEq V]
    (D : StrictDigraph V) (A B : Finset V) :
    ((arcSet D).filter fun e => e.1 ∈ A ∧ e.2 ∈ B).card ≤ A.card * B.card := by
  have hsub : ((arcSet D).filter fun e => e.1 ∈ A ∧ e.2 ∈ B) ⊆ A ×ˢ B := by
    intro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    exact h.2
  calc ((arcSet D).filter fun e => e.1 ∈ A ∧ e.2 ∈ B).card
      ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B

private lemma arcSet_filter_offDiag_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : StrictDigraph V) (U : Finset V) :
    ((arcSet D).filter fun e => e.1 ∈ U ∧ e.2 ∈ U).card ≤ U.card * (U.card - 1) := by
  have hsub : ((arcSet D).filter fun e => e.1 ∈ U ∧ e.2 ∈ U) ⊆ U.offDiag := by
    intro ⟨u, v⟩ h
    rw [Finset.mem_filter, mem_arcSet] at h
    rw [Finset.mem_offDiag]
    dsimp only at h ⊢
    refine ⟨h.2.1, h.2.2, ?_⟩
    rintro rfl; exact D.loopless u h.1
  calc ((arcSet D).filter fun e => e.1 ∈ U ∧ e.2 ∈ U).card
      ≤ U.offDiag.card := Finset.card_le_card hsub
    _ = U.card * U.card - U.card := Finset.offDiag_card U
    _ = U.card * (U.card - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]

private lemma arcSet_card_le_complete {n : ℕ} (D : StrictDigraph (Fin n)) :
    (arcSet D).card ≤ n * (n - 1) := by
  have h := arcSet_filter_offDiag_le D Finset.univ
  have heq : ((arcSet D).filter fun e => e.1 ∈ (Finset.univ : Finset (Fin n)) ∧ e.2 ∈ Finset.univ) = arcSet D := by
    ext e; simp
  rw [heq, Finset.card_univ, Fintype.card_fin] at h
  exact h

end BasicDigraph

/-! ### Part 1: Exact Saturation Number `sat(n, D_k)` (Theorem 3.9) -/

section Saturation

/-- Lemma 2.1 (lower bound direction): Every `D_1`-saturated digraph on `Fin n` has at least
    `n.choose 2` arcs. -/
private lemma sat_k1_lower (n : ℕ) (D : StrictDigraph (Fin n)) (hsat : IsDkSaturated D 1) :
    n.choose 2 ≤ (arcSet D).card := by
  classical
  -- For every `i < j`, at least one of `(i, j)` or `(j, i)` is an arc in `D`!
  have hpair : ∀ i j : Fin n, i < j → D.adj i j ∨ D.adj j i := by
    intro i j hij
    by_contra hnone
    push Not at hnone
    have hij_ne : i ≠ j := ne_of_lt hij
    have hji_ne : j ≠ i := hij_ne.symm
    obtain ⟨U₁, hU₁⟩ := hsat.2 i j hij_ne hnone.1
    obtain ⟨U₂, hU₂⟩ := hsat.2 j i hji_ne hnone.2
    have hab1 := added_arc_in_kStrong hsat.1 hij_ne hU₁
    have hab2 := added_arc_in_kStrong hsat.1 hji_ne hU₂
    -- From `U₁` in `D + (i, j)`: `j` can reach `i` in `D` without using `(i, j)`!
    have hreach_ji : ReachIn D Finset.univ j i := by
      have hsc := hU₁.2 ∅ (Finset.empty_subset _) (by simp)
      rw [Finset.sdiff_empty] at hsc
      have hr := hsc.2 j hab1.2 i hab1.1
      -- Take the shortest path / strip any `(i, j)` step: actually a direct induction shows
      -- if `ReachIn (addArc D i j) U₁ x i`, then `ReachIn D univ x i`!
      suffices ∀ x, ReachIn (addArc D i j hij_ne) U₁ x i → ReachIn D Finset.univ x i from this j hr
      intro x hx
      induction hx using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hab' _ ih =>
        rcases hab'.2.2 with h | ⟨rfl, rfl⟩
        · exact Relation.ReflTransGen.head ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩ ih
        · exact Relation.ReflTransGen.refl
    have hreach_ij : ReachIn D Finset.univ i j := by
      have hsc := hU₂.2 ∅ (Finset.empty_subset _) (by simp)
      rw [Finset.sdiff_empty] at hsc
      have hr := hsc.2 i hab2.2 j hab2.1
      suffices ∀ x, ReachIn (addArc D j i hji_ne) U₂ x j → ReachIn D Finset.univ x j from this i hr
      intro x hx
      induction hx using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hab' _ ih =>
        rcases hab'.2.2 with h | ⟨rfl, rfl⟩
        · exact Relation.ReflTransGen.head ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩ ih
        · exact Relation.ReflTransGen.refl
    -- Then `U := {v | ReachIn D univ i v ∧ ReachIn D univ v i}` is a nontrivial strongly connected
    -- subdigraph of `D` containing both `i` and `j`, contradicting `¬ HasKStrongSub D 1`!
    let U : Finset (Fin n) := Finset.univ.filter fun v => ReachIn D Finset.univ i v ∧ ReachIn D Finset.univ v i
    have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_ij, hreach_ji⟩
    have hUcard : 2 ≤ U.card := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hiU; exact hjU
      calc 2 = ({i, j} : Finset (Fin n)).card := by rw [Finset.card_pair hij_ne]
        _ ≤ U.card := Finset.card_le_card hsub
    have hreach_U : ∀ x y, ReachIn D Finset.univ x y → x ∈ U → y ∈ U → ReachIn D U x y := by
      intro x y hxy
      induction hxy with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | @tail b c hxb hbc ih =>
        intro hxU hcU
        have hbU : b ∈ U := by
          have hx1 := (Finset.mem_filter.mp hxU).2.1
          have hc2 := (Finset.mem_filter.mp hcU).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1.trans hxb,
            Relation.ReflTransGen.head ⟨Finset.mem_univ _, Finset.mem_univ _, hbc.2.2⟩ hc2⟩
        exact (ih hxU hbU).tail ⟨hbU, hcU, hbc.2.2⟩
    apply hsat.1
    refine ⟨U, hUcard, fun S hS hScard => ?_⟩
    have hSemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSemp; rw [Finset.sdiff_empty]
    refine ⟨⟨i, hiU⟩, fun u hu v hv => ?_⟩
    have hu2 := (Finset.mem_filter.mp hu).2.2
    have hv1 := (Finset.mem_filter.mp hv).2.1
    exact hreach_U u v (hu2.trans hv1) hu hv
  -- Inject `{p : Fin n × Fin n | p.1 < p.2}` into `arcSet D`:
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs_card : pairs.card = n.choose 2 := by
    have h1 : pairs.card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact Finset.card_pair (ne_of_lt hp)
      · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hmem1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← heq]; simp
        have hmem2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← heq]; simp
        have hmem3 : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := by rw [heq]; simp
        have hmem4 : b₂ ∈ ({a₁, b₁} : Finset (Fin n)) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3 hmem4
        rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl <;> try exact Prod.ext rfl rfl
        all_goals exfalso; omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [pairs, h], rfl⟩
        · exact ⟨(b, a), by simp [pairs, h], Finset.pair_comm b a⟩
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpairs_card]
  refine Finset.card_le_card_of_injOn (fun p => if D.adj p.1 p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_coe, mem_arcSet]
    dsimp only
    split_ifs with h
    · exact h
    · exact (hpair a b hp).resolve_left h
  · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
    · exact Prod.ext heq.1 heq.2
    · exfalso; rcases heq with ⟨rfl, rfl⟩; exact lt_asymm h1 h2
    · exfalso; rcases heq with ⟨rfl, rfl⟩; exact lt_asymm h1 h2
    · exact Prod.ext heq.2 heq.1

/-- Every `D_k`-free digraph on `n ≥ k + 1` vertices has a separator `S` of exact size `k - 1`
    and a source cut `B₁, B₂` of `V \ S` (both nonempty, no arcs `B₂ → B₁`). -/
private lemma exists_sep_of_free {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (D : StrictDigraph (Fin n)) (hfree : ¬ HasKStrongSub D k) :
    ∃ S B₁ B₂ : Finset (Fin n),
      S.card = k - 1 ∧ B₁.Nonempty ∧ B₂.Nonempty ∧
      S ∪ B₁ ∪ B₂ = Finset.univ ∧
      Disjoint S B₁ ∧ Disjoint S B₂ ∧ Disjoint B₁ B₂ ∧
      ∀ x ∈ B₂, ∀ y ∈ B₁, ¬ D.adj x y := by
  classical
  -- Since `univ` has `n ≥ k + 1` vertices and is NOT `k`-strongly connected, there is `S₀` with
  -- `S₀.card < k` such that `univ \ S₀` is not strongly connected!
  have hnot_k : ¬ IsKStronglyConnectedOn D k Finset.univ := fun h => hfree ⟨Finset.univ, h⟩
  unfold IsKStronglyConnectedOn at hnot_k
  push Not at hnot_k
  obtain ⟨S₀, _, hS₀lt, hnot_sc⟩ := hnot_k (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hW₀ne : (Finset.univ \ S₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  obtain ⟨C₁, hC₁sub, hC₁ne, hC₂ne, _, hno₀⟩ := exists_source_cut D hW₀ne hnot_sc
  let C₂ := (Finset.univ \ S₀) \ C₁
  -- Pad `S₀` up to exact size `k - 1` by moving vertices from `C₁` or `C₂` while keeping both nonempty!
  have hpad : ∀ (m : ℕ), ∀ S A₁ A₂ : Finset (Fin n),
      S.card + m = k - 1 → A₁.Nonempty → A₂.Nonempty →
      S ∪ A₁ ∪ A₂ = Finset.univ →
      Disjoint S A₁ → Disjoint S A₂ → Disjoint A₁ A₂ →
      (∀ x ∈ A₂, ∀ y ∈ A₁, ¬ D.adj x y) →
      ∃ S' B₁ B₂ : Finset (Fin n),
        S'.card = k - 1 ∧ B₁.Nonempty ∧ B₂.Nonempty ∧
        S' ∪ B₁ ∪ B₂ = Finset.univ ∧
        Disjoint S' B₁ ∧ Disjoint S' B₂ ∧ Disjoint B₁ B₂ ∧
        ∀ x ∈ B₂, ∀ y ∈ B₁, ¬ D.adj x y := by
    intro m
    induction m with
    | zero =>
      intro S A₁ A₂ hcard h1 h2 hcov hd1 hd2 hd12 hno
      exact ⟨S, A₁, A₂, by omega, h1, h2, hcov, hd1, hd2, hd12, hno⟩
    | succ m ih =>
      intro S A₁ A₂ hcard h1 h2 hcov hd1 hd2 hd12 hno
      have htot : S.card + A₁.card + A₂.card = n := by
        have := congrArg Finset.card hcov
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd12⟩),
            Finset.card_union_of_disjoint hd1, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hbig : 2 ≤ A₁.card ∨ 2 ≤ A₂.card := by omega
      rcases hbig with h1big | h2big
      · obtain ⟨v, hv⟩ := h1
        have hvnotS : v ∉ S := fun h => Finset.disjoint_left.mp hd1 h hv
        refine ih (insert v S) (A₁.erase v) A₂ (by rw [Finset.card_insert_of_notMem hvnotS]; omega)
          ?_ h2 ?_ ?_ ?_ ?_ ?_
        · rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have := Finset.card_erase_of_mem hv; rw [hemp, Finset.card_empty] at this; omega
        · ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
          have hx : x ∈ S ∪ A₁ ∪ A₂ := by rw [hcov]; exact Finset.mem_univ x
          simp only [Finset.mem_union] at hx
          by_cases hxv : x = v
          · left; left; left; exact hxv
          · rcases hx with (h | h) | h
            · left; left; right; exact h
            · left; right; exact ⟨hxv, h⟩
            · right; exact h
        · rw [Finset.disjoint_left]; intro x hxS hx1
          simp only [Finset.mem_insert] at hxS; simp only [Finset.mem_erase] at hx1
          rcases hxS with rfl | hxS
          · exact hx1.1 rfl
          · exact Finset.disjoint_left.mp hd1 hxS hx1.2
        · rw [Finset.disjoint_left]; intro x hxS hx2
          simp only [Finset.mem_insert] at hxS
          rcases hxS with rfl | hxS
          · exact Finset.disjoint_left.mp hd12 hv hx2
          · exact Finset.disjoint_left.mp hd2 hxS hx2
        · exact Finset.disjoint_of_subset_left (Finset.erase_subset v A₁) hd12
        · intro x hx y hy; exact hno x hx y (Finset.mem_of_mem_erase hy)
      · obtain ⟨v, hv⟩ := h2
        have hvnotS : v ∉ S := fun h => Finset.disjoint_left.mp hd2 h hv
        refine ih (insert v S) A₁ (A₂.erase v) (by rw [Finset.card_insert_of_notMem hvnotS]; omega)
          h1 ?_ ?_ ?_ ?_ ?_ ?_
        · rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have := Finset.card_erase_of_mem hv; rw [hemp, Finset.card_empty] at this; omega
        · ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
          have hx : x ∈ S ∪ A₁ ∪ A₂ := by rw [hcov]; exact Finset.mem_univ x
          simp only [Finset.mem_union] at hx
          by_cases hxv : x = v
          · left; left; left; exact hxv
          · rcases hx with (h | h) | h
            · left; left; right; exact h
            · left; right; exact h
            · right; exact ⟨hxv, h⟩
        · rw [Finset.disjoint_left]; intro x hxS hx1
          simp only [Finset.mem_insert] at hxS
          rcases hxS with rfl | hxS
          · exact Finset.disjoint_left.mp hd12 hx1 hv
          · exact Finset.disjoint_left.mp hd1 hxS hx1
        · rw [Finset.disjoint_left]; intro x hxS hx2
          simp only [Finset.mem_insert] at hxS; simp only [Finset.mem_erase] at hx2
          rcases hxS with rfl | hxS
          · exact hx2.1 rfl
          · exact Finset.disjoint_left.mp hd2 hxS hx2.2
        · exact Finset.disjoint_of_subset_right (Finset.erase_subset v A₂) hd12
        · intro x hx y hy; exact hno x (Finset.mem_of_mem_erase hx) y hy
  refine hpad (k - 1 - S₀.card) S₀ C₁ C₂ (by omega) hC₁ne hC₂ne ?_ ?_ ?_ ?_ hno₀
  · ext x; simp only [C₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : x ∈ S₀
    · left; left; exact h1
    · by_cases h2 : x ∈ C₁
      · left; right; exact h2
      · right; exact ⟨h1, h2⟩
  · rw [Finset.disjoint_left]; intro x hxS hx1; exact (Finset.mem_sdiff.mp (hC₁sub hx1)).2 hxS
  · rw [Finset.disjoint_left]; intro x hxS hx2; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 hxS
  · rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 hx1

/-- Theorem 3.9 lower bound for all `k ≥ 1`, `n ≥ k`. -/
private lemma sat_lower : ∀ (k n : ℕ), 1 ≤ k → k ≤ n →
    ∀ D : StrictDigraph (Fin n), IsDkSaturated D k →
      (k - 1) * (2 * n - k) + (n - k + 1).choose 2 ≤ (arcSet D).card := by
  classical
  intro k n hk hkn
  by_cases hk1 : k = 1
  · subst hk1; intro D hsat
    have hn1 : n - 1 + 1 = n := by omega
    simpa [hn1] using sat_k1_lower n D hsat
  · have hk2 : 2 ≤ k := by omega
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D hsat
      by_cases hnk : n = k
      · -- Base case `n = k`: `D` must be complete `K_k^*` (`k*(k-1)` arcs), because adding any
        -- missing arc on `k` vertices CANNOT create a `k`-strong subdigraph (which needs `k + 1` vertices)!
        have hcomp : ∀ u v : Fin n, u ≠ v → D.adj u v := by
          intro u v huv
          by_contra hno
          obtain ⟨U, hU⟩ := hsat.2 u v huv hno
          have := Finset.card_le_univ U; rw [Fintype.card_fin] at this
          have := hU.1; omega
        have hall : arcSet D = (Finset.univ : Finset (Fin n)).offDiag := by
          ext ⟨u, v⟩
          rw [mem_arcSet, Finset.mem_offDiag]
          dsimp only
          exact ⟨fun h => ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => D.loopless u (heq ▸ h)⟩,
            fun h => hcomp u v h.2.2⟩
        rw [hall, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, hnk]
        have h1 : (k - k + 1).choose 2 = 0 := by simp
        rw [h1, add_zero]
        have h2 : k * k - k = (k - 1) * k := by
          rw [Nat.mul_sub_right_distrib, one_mul, Nat.mul_comm]
        rw [h2, show 2 * k - k = k by omega]
      · -- Inductive step `n ≥ k + 1`:
        have hn1 : k + 1 ≤ n := by omega
        obtain ⟨S, B₁, B₂, hScard, hB₁ne, hB₂ne, hcov, hd1, hd2, hd12, hno21⟩ :=
          exists_sep_of_free hk2 hn1 D hsat.1
        have htot : S.card + B₁.card + B₂.card = n := by
          have := congrArg Finset.card hcov
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd12⟩),
              Finset.card_union_of_disjoint hd1, Finset.card_univ, Fintype.card_fin] at this
          exact this
        -- Every arc `(u, v) ∈ B₁ × B₂` MUST be in `D` (Lemma 2.3):
        have hall12 : ∀ u ∈ B₁, ∀ v ∈ B₂, D.adj u v := by
          intro u hu v hv
          by_contra hmiss
          have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd12 hu (h ▸ hv)
          obtain ⟨U, hU⟩ := hsat.2 u v huv hmiss
          have huv_in := added_arc_in_kStrong hsat.1 huv hU
          -- In `D + (u, v)`, there are STILL no arcs from `B₂` to `B₁`!
          have hno' : ∀ x ∈ B₂, ∀ y ∈ B₁, ¬ (addArc D u v huv).adj x y := by
            intro x hx y hy hadj
            rcases hadj with h | ⟨rfl, rfl⟩
            · exact hno21 x hx y hy h
            · exact Finset.disjoint_left.mp hd12 hu hx
          have hpart : ∀ x ∈ U, x ∈ S ∨ x ∈ B₁ ∨ x ∈ B₂ := by
            intro x _
            have hx : x ∈ S ∪ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ x
            simpa [Finset.mem_union] using hx
          exact kStrong_disjoint_cut (by omega) hpart hd1 hd2 hd12 hno' hU
            ⟨⟨u, Finset.mem_inter.mpr ⟨huv_in.1, hu⟩⟩, ⟨v, Finset.mem_inter.mpr ⟨huv_in.2, hv⟩⟩⟩
        have h12_card : ((arcSet D).filter fun e => e.1 ∈ B₁ ∧ e.2 ∈ B₂).card = B₁.card * B₂.card := by
          have heq : ((arcSet D).filter fun e => e.1 ∈ B₁ ∧ e.2 ∈ B₂) = B₁ ×ˢ B₂ := by
            ext ⟨u, v⟩
            rw [Finset.mem_filter, mem_arcSet, Finset.mem_product]
            exact ⟨fun h => h.2, fun h => ⟨hall12 u h.1 v h.2, h⟩⟩
          rw [heq, Finset.card_product]
        -- Lemma 2.4(i): for any missing arc `e = (a, b)` inside `S ∪ B₁` or `S ∪ B₂`, any
        -- `k`-strong subdigraph `U` of `D + e` lies entirely inside `S ∪ B₁` or entirely inside `S ∪ B₂`!
        have hloc : ∀ (a b : Fin n) (hab : a ≠ b), ¬ D.adj a b →
            ((a ∈ S ∪ B₁ ∧ b ∈ S ∪ B₁) ∨ (a ∈ S ∪ B₂ ∧ b ∈ S ∪ B₂)) →
            ∀ U : Finset (Fin n), IsKStronglyConnectedOn (addArc D a b hab) k U →
              U ⊆ S ∪ B₁ ∨ U ⊆ S ∪ B₂ := by
          intro a b hab _ hside U hU
          have hno' : ∀ x ∈ B₂, ∀ y ∈ B₁, ¬ (addArc D a b hab).adj x y := by
            intro x hx y hy hadj
            rcases hadj with h | ⟨rfl, rfl⟩
            · exact hno21 x hx y hy h
            · rcases hside with ⟨ha, _⟩ | ⟨_, hb⟩
              · rcases Finset.mem_union.mp ha with h | h
                · exact Finset.disjoint_left.mp hd2 h hx
                · exact Finset.disjoint_left.mp hd12 h hx
              · rcases Finset.mem_union.mp hb with h | h
                · exact Finset.disjoint_left.mp hd1 h hy
                · exact Finset.disjoint_left.mp hd12 hy h
          have hpart : ∀ x ∈ U, x ∈ S ∨ x ∈ B₁ ∨ x ∈ B₂ := by
            intro x _
            have hx : x ∈ S ∪ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ x
            simpa [Finset.mem_union] using hx
          have hdis := kStrong_disjoint_cut (by omega) hpart hd1 hd2 hd12 hno' hU
          by_cases h1ne : (U ∩ B₁).Nonempty
          · left; intro x hx
            rcases hpart x hx with h | h | h
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ h
            · exfalso; exact hdis ⟨h1ne, ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩⟩
          · right; intro x hx
            rcases hpart x hx with h | h | h
            · exact Finset.mem_union_left _ h
            · exfalso; exact h1ne ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩
            · exact Finset.mem_union_right _ h
        -- Helper: given `Bi` (`B₁` or `B₂`), build a maximal `D_k`-free extension of `D[S ∪ Bi]`
        -- by adding a subset `Ai ⊆ S.offDiag \ A(D)`.
        let mkExt : ∀ (Bi : Finset (Fin n)), (Fin (S ∪ Bi).card ≃ ↥(S ∪ Bi)) →
            Finset (Fin n × Fin n) → StrictDigraph (Fin (S ∪ Bi).card) := fun Bi ei A =>
          { adj := fun x y => D.adj (ei x).val (ei y).val ∨ ((ei x).val, (ei y).val) ∈ A ∩ S.offDiag
            loopless := fun x h => by
              rcases h with h | h
              · exact D.loopless _ h
              · exact (Finset.mem_offDiag.mp (Finset.mem_inter.mp h).2).2.2 rfl }
        let missS : Finset (Fin n × Fin n) := S.offDiag.filter fun p => ¬ D.adj p.1 p.2
        have hmk_card : ∀ (Bi : Finset (Fin n)) (ei : Fin (S ∪ Bi).card ≃ ↥(S ∪ Bi))
            (A : Finset (Fin n × Fin n)), A ⊆ missS →
            (arcSet (mkExt Bi ei A)).card =
              ((arcSet D).filter fun p => p.1 ∈ S ∪ Bi ∧ p.2 ∈ S ∪ Bi).card + A.card := by
          intro Bi ei A hAsub
          have hAoff : A ⊆ S.offDiag := fun p hp => (Finset.mem_filter.mp (hAsub hp)).1
          have hAinter : A ∩ S.offDiag = A := Finset.inter_eq_left.mpr hAoff
          let Ebase : Finset (Fin (S ∪ Bi).card × Fin (S ∪ Bi).card) :=
            Finset.univ.filter fun p => D.adj (ei p.1).val (ei p.2).val
          let Eadd : Finset (Fin (S ∪ Bi).card × Fin (S ∪ Bi).card) :=
            Finset.univ.filter fun p => ((ei p.1).val, (ei p.2).val) ∈ A
          have hun : arcSet (mkExt Bi ei A) = Ebase ∪ Eadd := by
            ext ⟨x, y⟩
            rw [mem_arcSet, Finset.mem_union]
            simp only [mkExt, Ebase, Eadd, hAinter, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdisj : Disjoint Ebase Eadd := by
            rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
            simp only [Ebase, Eadd, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact (Finset.mem_filter.mp (hAsub h2)).2 h1
          have hbase_eq : Ebase.card = ((arcSet D).filter fun p => p.1 ∈ S ∪ Bi ∧ p.2 ∈ S ∪ Bi).card := by
            rw [← inducedDigraph_arcSet_card D (S ∪ Bi) ei]
            refine congrArg Finset.card ?_
            ext ⟨x, y⟩
            rw [mem_arcSet]; simp only [Ebase, inducedDigraph, Finset.mem_filter, Finset.mem_univ, true_and]
          have hadd_eq : Eadd.card = A.card := by
            refine Finset.card_bij (fun p _ => ((ei p.1).val, (ei p.2).val)) ?_ ?_ ?_
            · intro ⟨x, y⟩ hp; exact (Finset.mem_filter.mp hp).2
            · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
              simp only [Prod.mk.injEq] at h
              exact Prod.ext (ei.injective (Subtype.ext h.1)) (ei.injective (Subtype.ext h.2))
            · intro ⟨a, b⟩ hab
              have hoff := Finset.mem_offDiag.mp (hAoff hab)
              refine ⟨(ei.symm ⟨a, Finset.mem_union_left _ hoff.1⟩, ei.symm ⟨b, Finset.mem_union_left _ hoff.2.1⟩), ?_, ?_⟩
              · simp only [Eadd, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]; exact hab
              · simp only [Equiv.apply_symm_apply]
          rw [hun, Finset.card_union_of_disjoint hdisj, hbase_eq, hadd_eq]
        have hpull : ∀ (Bi : Finset (Fin n)) (ei : Fin (S ∪ Bi).card ≃ ↥(S ∪ Bi))
            (A : Finset (Fin n × Fin n)) (a b : Fin n) (hab : a ≠ b),
            (∀ x y : Fin (S ∪ Bi).card, (addArc D a b hab).adj (ei x).val (ei y).val → (mkExt Bi ei A).adj x y) →
            (∃ U ⊆ S ∪ Bi, IsKStronglyConnectedOn (addArc D a b hab) k U) →
            HasKStrongSub (mkExt Bi ei A) k := by
          rintro Bi ei A a b hab hsub ⟨U, hUsub, hU⟩
          let W : Finset (Fin (S ∪ Bi).card) := Finset.univ.filter fun x => (ei x).val ∈ U
          have hWim : W.image (fun x => (ei x).val) = U := by
            ext v; simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hv
              refine ⟨ei.symm ⟨v, hUsub hv⟩, ?_, by simp only [Equiv.apply_symm_apply]⟩
              simp only [Equiv.apply_symm_apply]; exact hv
          have hWind : IsKStronglyConnectedOn (inducedDigraph (addArc D a b hab) (S ∪ Bi) ei) k W :=
            (inducedDigraph_isKStrong_iff (addArc D a b hab) (S ∪ Bi) ei k W).mpr (by rw [hWim]; exact hU)
          exact ⟨W, isKStronglyConnectedOn_mono_adj hsub hWind⟩
        have hmake : ∀ (Bi : Finset (Fin n)) (ei : Fin (S ∪ Bi).card ≃ ↥(S ∪ Bi)),
            (∀ (a b : Fin n) (hab : a ≠ b), ¬ D.adj a b → a ∈ S ∪ Bi → b ∈ S ∪ Bi →
              (a ∈ Bi ∨ b ∈ Bi) → ∃ U ⊆ S ∪ Bi, IsKStronglyConnectedOn (addArc D a b hab) k U) →
            ∃ A ⊆ missS, IsDkSaturated (mkExt Bi ei A) k ∧
              ∀ a b : Fin n, (a, b) ∈ A → ∀ hab : a ≠ b,
                ¬ (∃ U ⊆ S ∪ Bi, IsKStronglyConnectedOn (addArc D a b hab) k U) := by
          intro Bi ei hloc_i
          let valid : Finset (Finset (Fin n × Fin n)) :=
            missS.powerset.filter fun A => ¬ HasKStrongSub (mkExt Bi ei A) k
          have hemp_mem : ∅ ∈ valid := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.empty_subset _, ?_⟩
            have heq : mkExt Bi ei ∅ = inducedDigraph D (S ∪ Bi) ei := by
              cases D; simp [mkExt, inducedDigraph]
            rw [heq]; exact inducedDigraph_free hsat.1 (S ∪ Bi) ei
          obtain ⟨A, hAmem, hAmax⟩ := valid.exists_max_image Finset.card ⟨∅, hemp_mem⟩
          rw [Finset.mem_filter, Finset.mem_powerset] at hAmem
          have hAsub : A ⊆ missS := hAmem.1
          have hAfree : ¬ HasKStrongSub (mkExt Bi ei A) k := hAmem.2
          have hAoff : A ⊆ S.offDiag := fun p hp => (Finset.mem_filter.mp (hAsub hp)).1
          refine ⟨A, hAsub, ⟨hAfree, ?_⟩, ?_⟩
          · intro x y hxy hno_ext
            let a := (ei x).val
            let b := (ei y).val
            have hab : a ≠ b := fun h => hxy (ei.injective (Subtype.ext h))
            have hnoD : ¬ D.adj a b := fun h => hno_ext (Or.inl h)
            have hnoA : (a, b) ∉ A := fun h => hno_ext (Or.inr (Finset.mem_inter.mpr ⟨h, hAoff h⟩))
            by_cases hbothS : a ∈ S ∧ b ∈ S
            · have hp_miss : (a, b) ∈ missS := Finset.mem_filter.mpr
                ⟨Finset.mem_offDiag.mpr ⟨hbothS.1, hbothS.2, hab⟩, hnoD⟩
              have hins_sub : insert (a, b) A ⊆ missS := Finset.insert_subset hp_miss hAsub
              have hins_not_valid : insert (a, b) A ∉ valid := by
                intro hmem
                have hle := hAmax (insert (a, b) A) hmem
                rw [Finset.card_insert_of_notMem hnoA] at hle; omega
              have hhas : HasKStrongSub (mkExt Bi ei (insert (a, b) A)) k := by
                by_contra hnf
                exact hins_not_valid (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hnf⟩)
              refine hasKStrongSub_mono_adj (fun u v huv => ?_) hhas
              rcases huv with h | h
              · exact Or.inl (Or.inl h)
              · rw [Finset.mem_inter, Finset.mem_insert] at h
                rcases h.1 with heq | hmemA
                · simp only [Prod.mk.injEq] at heq
                  exact Or.inr ⟨ei.injective (Subtype.ext heq.1), ei.injective (Subtype.ext heq.2)⟩
                · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hmemA, h.2⟩))
            · have haBi_or : a ∈ Bi ∨ b ∈ Bi := by
                have haU := (ei x).property; have hbU := (ei y).property
                rw [Finset.mem_union] at haU hbU
                rcases haU with haS | haB <;> rcases hbU with hbS | hbB
                · exact absurd ⟨haS, hbS⟩ hbothS
                · exact Or.inr hbB
                · exact Or.inl haB
                · exact Or.inl haB
              obtain ⟨U, hUsub, hU⟩ := hloc_i a b hab hnoD (ei x).property (ei y).property haBi_or
              let W : Finset (Fin (S ∪ Bi).card) := Finset.univ.filter fun z => (ei z).val ∈ U
              have hWim : W.image (fun z => (ei z).val) = U := by
                ext v; simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨z, hz, rfl⟩; exact hz
                · intro hv
                  refine ⟨ei.symm ⟨v, hUsub hv⟩, ?_, by simp only [Equiv.apply_symm_apply]⟩
                  simp only [Equiv.apply_symm_apply]; exact hv
              have hWind : IsKStronglyConnectedOn (inducedDigraph (addArc D a b hab) (S ∪ Bi) ei) k W :=
                (inducedDigraph_isKStrong_iff (addArc D a b hab) (S ∪ Bi) ei k W).mpr (by rw [hWim]; exact hU)
              refine ⟨W, isKStronglyConnectedOn_mono_adj (fun u v huv => ?_) hWind⟩
              rcases huv with h | ⟨he1, he2⟩
              · exact Or.inl (Or.inl h)
              · exact Or.inr ⟨ei.injective (Subtype.ext he1), ei.injective (Subtype.ext he2)⟩
          · intro a b habA hab hUex
            apply hAfree
            refine hpull Bi ei A a b hab (fun x y hxy => ?_) hUex
            rcases hxy with h | ⟨he1, he2⟩
            · exact Or.inl h
            · exact Or.inr (Finset.mem_inter.mpr ⟨by rw [he1, he2]; exact habA, by rw [he1, he2]; exact hAoff habA⟩)
        let e₁ : Fin (S ∪ B₁).card ≃ ↥(S ∪ B₁) := (Fintype.equivFinOfCardEq (Fintype.card_coe (S ∪ B₁))).symm
        let e₂ : Fin (S ∪ B₂).card ≃ ↥(S ∪ B₂) := (Fintype.equivFinOfCardEq (Fintype.card_coe (S ∪ B₂))).symm
        obtain ⟨A₁, hA₁sub, hsat₁, hA₁no⟩ := hmake B₁ e₁ fun a b hab hnoD ha hb haB1 => by
          obtain ⟨U, hU⟩ := hsat.2 a b hab hnoD
          have habU := added_arc_in_kStrong hsat.1 hab hU
          rcases hloc a b hab hnoD (Or.inl ⟨ha, hb⟩) U hU with h1 | h2
          · exact ⟨U, h1, hU⟩
          · exfalso
            rcases haB1 with h | h
            · rcases Finset.mem_union.mp (h2 habU.1) with hS | hB2
              · exact Finset.disjoint_left.mp hd1 hS h
              · exact Finset.disjoint_left.mp hd12 h hB2
            · rcases Finset.mem_union.mp (h2 habU.2) with hS | hB2
              · exact Finset.disjoint_left.mp hd1 hS h
              · exact Finset.disjoint_left.mp hd12 h hB2
        obtain ⟨A₂, hA₂sub, hsat₂, hA₂no⟩ := hmake B₂ e₂ fun a b hab hnoD ha hb haB2 => by
          obtain ⟨U, hU⟩ := hsat.2 a b hab hnoD
          have habU := added_arc_in_kStrong hsat.1 hab hU
          rcases hloc a b hab hnoD (Or.inr ⟨ha, hb⟩) U hU with h1 | h2
          · exfalso
            rcases haB2 with h | h
            · rcases Finset.mem_union.mp (h1 habU.1) with hS | hB1
              · exact Finset.disjoint_left.mp hd2 hS h
              · exact Finset.disjoint_left.mp hd12 hB1 h
            · rcases Finset.mem_union.mp (h1 habU.2) with hS | hB1
              · exact Finset.disjoint_left.mp hd2 hS h
              · exact Finset.disjoint_left.mp hd12 hB1 h
          · exact ⟨U, h2, hU⟩
        -- `A₁` and `A₂` are disjoint (since any `e ∈ missS` creates a `k`-strong subdigraph in either `D₁+e` or `D₂+e`)!
        have hA_disj : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          have hmiss := Finset.mem_filter.mp (hA₁sub h1)
          have hoff := Finset.mem_offDiag.mp hmiss.1
          obtain ⟨U, hU⟩ := hsat.2 a b hoff.2.2 hmiss.2
          rcases hloc a b hoff.2.2 hmiss.2 (Or.inl ⟨Finset.mem_union_left _ hoff.1, Finset.mem_union_left _ hoff.2.1⟩) U hU with hU1 | hU2
          · exact hA₁no a b h1 hoff.2.2 ⟨U, hU1, hU⟩
          · exact hA₂no a b h2 hoff.2.2 ⟨U, hU2, hU⟩
        -- Therefore `A₁.card + A₂.card + |E(S)| ≤ S.offDiag.card = (k - 1) * (k - 2)`!
        let ES := (arcSet D).filter fun e => e.1 ∈ S ∧ e.2 ∈ S
        have hA_sum_le : A₁.card + A₂.card + ES.card ≤ (k - 1) * (k - 2) := by
          have hsub_u : A₁ ∪ A₂ ⊆ missS := Finset.union_subset hA₁sub hA₂sub
          have hmiss_disj : Disjoint missS ES := by
            rw [Finset.disjoint_left]; intro ⟨a, b⟩ hm he
            rw [Finset.mem_filter] at hm he; rw [mem_arcSet] at he
            exact hm.2 he.1
          have hES_sub : ES ⊆ S.offDiag := by
            intro ⟨a, b⟩ he
            rw [Finset.mem_filter, mem_arcSet] at he
            rw [Finset.mem_offDiag]
            dsimp only at he ⊢
            exact ⟨he.2.1, he.2.2, fun h => D.loopless a (h ▸ he.1)⟩
          have hmiss_sub : missS ⊆ S.offDiag := Finset.filter_subset _ _
          have hle1 : (A₁ ∪ A₂).card ≤ missS.card := Finset.card_le_card hsub_u
          have hle2 : (missS ∪ ES).card ≤ S.offDiag.card := Finset.card_le_card (Finset.union_subset hmiss_sub hES_sub)
          rw [Finset.card_union_of_disjoint hA_disj] at hle1
          rw [Finset.card_union_of_disjoint hmiss_disj, Finset.offDiag_card, hScard] at hle2
          have hmul : (k - 1) * (k - 1) - (k - 1) = (k - 1) * (k - 2) := by
            zify [show 1 ≤ k by omega, show 2 ≤ k by omega,
                  show k - 1 ≤ (k - 1) * (k - 1) from Nat.le_mul_self _]; ring
          omega
        -- Apply induction hypothesis to `mkExt B₁ e₁ A₁` and `mkExt B₂ e₂ A₂`:
        have hU₁card : (S ∪ B₁).card = k - 1 + B₁.card := by rw [Finset.card_union_of_disjoint hd1, hScard]
        have hU₂card : (S ∪ B₂).card = k - 1 + B₂.card := by rw [Finset.card_union_of_disjoint hd2, hScard]
        have hB₁pos : 1 ≤ B₁.card := Finset.card_pos.mpr hB₁ne
        have hB₂pos : 1 ≤ B₂.card := Finset.card_pos.mpr hB₂ne
        have hih₁ := ih (S ∪ B₁).card (by omega) (by omega) (mkExt B₁ e₁ A₁) hsat₁
        have hih₂ := ih (S ∪ B₂).card (by omega) (by omega) (mkExt B₂ e₂ A₂) hsat₂
        rw [hmk_card B₁ e₁ A₁ hA₁sub, hU₁card] at hih₁
        rw [hmk_card B₂ e₂ A₂ hA₂sub, hU₂card] at hih₂
        have hdecomp := arcSet_card_eq_sum D S B₁ B₂ hcov hd1 hd2 hd12
        rw [h12_card] at hdecomp
        have hES_le_sum : ES.card ≤
            ((arcSet D).filter fun e => e.1 ∈ S ∪ B₁ ∧ e.2 ∈ S ∪ B₁).card +
            ((arcSet D).filter fun e => e.1 ∈ S ∪ B₂ ∧ e.2 ∈ S ∪ B₂).card := by
          have hsub1 : ES ⊆ (arcSet D).filter fun e => e.1 ∈ S ∪ B₁ ∧ e.2 ∈ S ∪ B₁ := by
            intro e he; simp only [ES, Finset.mem_filter, Finset.mem_union] at he ⊢
            exact ⟨he.1, Or.inl he.2.1, Or.inl he.2.2⟩
          exact le_trans (Finset.card_le_card hsub1) (Nat.le_add_right _ _)
        -- Now combine algebraically using `2 * c.choose 2 = c * (c - 1)`!
        have hc1 : 2 * B₁.card.choose 2 = B₁.card * (B₁.card - 1) := Nat.choose_two_right B₁.card ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self B₁.card).two_dvd
        have hc2 : 2 * B₂.card.choose 2 = B₂.card * (B₂.card - 1) := Nat.choose_two_right B₂.card ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self B₂.card).two_dvd
        have hc12 : 2 * (n - k + 1).choose 2 = (n - k + 1) * (n - k) := by
          have := Nat.choose_two_right (n - k + 1)
          have hdvd := (Nat.even_mul_pred_self (n - k + 1)).two_dvd
          have hmul := Nat.mul_div_cancel' hdvd
          rw [this]; simpa using hmul
        have hch_eq : (n - k + 1).choose 2 = B₁.card.choose 2 + B₂.card.choose 2 + B₁.card * B₂.card := by
          have hb_sum : B₁.card + B₂.card = n - k + 1 := by omega
          have h2 : 2 * (n - k + 1).choose 2 = 2 * (B₁.card.choose 2 + B₂.card.choose 2 + B₁.card * B₂.card) := by
            rw [mul_add, mul_add, hc1, hc2, hc12]
            zify [hB₁pos, hB₂pos, hkn] at hb_sum ⊢
            have h1 : (n : ℤ) - (k : ℤ) + 1 = (B₁.card : ℤ) + (B₂.card : ℤ) := by omega
            have h2' : (n : ℤ) - (k : ℤ) = (B₁.card : ℤ) + (B₂.card : ℤ) - 1 := by omega
            rw [h1, h2']; ring
          omega
        have hlin : (k - 1) * (2 * (k - 1 + B₁.card) - k) + (k - 1) * (2 * (k - 1 + B₂.card) - k) =
            (k - 1) * (2 * n - k) + (k - 1) * (k - 2) := by
          zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show k ≤ 2 * (k - 1 + B₁.card) by omega,
                show k ≤ 2 * (k - 1 + B₂.card) by omega, show k ≤ 2 * n by omega]
          have : (n : ℤ) = (k : ℤ) - 1 + (B₁.card : ℤ) + (B₂.card : ℤ) := by omega
          rw [this]; ring
        have hr1 : k - 1 + B₁.card - k + 1 = B₁.card := by omega
        have hr2 : k - 1 + B₂.card - k + 1 = B₂.card := by omega
        rw [hr1] at hih₁; rw [hr2] at hih₂
        dsimp only [ES] at hA_sum_le hES_le_sum
        omega

/-- Simple directed `(k-1)`-tree `K_{k-1}^* ∨ T_{n - k + 1}` achieving `sat(n, D_k)`. -/
private def satTree (k n : ℕ) : StrictDigraph (Fin n) where
  adj i j := i ≠ j ∧ (i.val < k - 1 ∨ j.val < k - 1 ∨ i.val < j.val)
  loopless _ h := h.1 rfl

private lemma satTree_isSaturated (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsDkSaturated (satTree k n) k := by
  constructor
  · rintro ⟨U, hUcard, hUconn⟩
    let S : Finset (Fin n) := U.filter fun i => i.val < k - 1
    have hSsub : S ⊆ U := Finset.filter_subset _ _
    have hScard : S.card < k := by
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => i.val < k - 1) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hcnt : (Finset.univ.filter (fun i : Fin n => i.val < k - 1)).card = k - 1 := by
        have hbij : (Finset.univ.filter (fun i : Fin n => i.val < k - 1)).card =
            (Finset.range (k - 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < k - 1 := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub; omega
    have hsc := hUconn S hSsub hScard
    have hUS_card : 2 ≤ (U \ S).card := by
      have := Finset.card_sdiff_add_card_eq_card hSsub; omega
    -- In `U \ S`, every vertex has `.val ≥ k - 1`, so `satTree` induces a strict `<` order!
    have hlt_reach : ∀ x y, ReachIn (satTree k n) (U \ S) x y → x.val ≤ y.val := by
      intro x y hr
      induction hr with
      | refl => exact le_rfl
      | @tail b c _ hbc ih =>
        have hb : ¬ (b.val < k - 1) := fun h => (Finset.mem_sdiff.mp hbc.1).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbc.1).1, h⟩)
        have hc : ¬ (c.val < k - 1) := fun h => (Finset.mem_sdiff.mp hbc.2.1).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbc.2.1).1, h⟩)
        rcases hbc.2.2.2 with h | h | h
        · exact absurd h hb
        · exact absurd h hc
        · omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (U \ S).card)
    have h1 := hlt_reach a b (hsc.2 a ha b hb)
    have h2 := hlt_reach b a (hsc.2 b hb a ha)
    exact hab (Fin.ext (by omega))
  · intro a b hab hno
    -- Since `¬ (satTree k n).adj a b` and `a ≠ b`, we must have `k - 1 ≤ a.val`, `k - 1 ≤ b.val`, and `b.val < a.val`!
    have ha : k - 1 ≤ a.val := by by_contra h; exact hno ⟨hab, Or.inl (by omega)⟩
    have hb : k - 1 ≤ b.val := by by_contra h; exact hno ⟨hab, Or.inr (Or.inl (by omega))⟩
    have hba : b.val < a.val := by
      have : ¬ (a.val < b.val) := fun h => hno ⟨hab, Or.inr (Or.inr h)⟩
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    let K : Finset (Fin n) := Finset.univ.filter fun i => i.val < k - 1
    let U : Finset (Fin n) := K ∪ {a, b}
    have hKcard : K.card = k - 1 := by
      have hbij : K.card = (Finset.range (k - 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact Fin.ext h
        · intro m hm
          have hm' : m < k - 1 := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hdisj : Disjoint K {a, b} := by
      rw [Finset.disjoint_right]
      intro x hx hxK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxlt := (Finset.mem_filter.mp hxK).2
      rcases hx with rfl | rfl <;> omega
    have hUcard : k + 1 ≤ U.card := by
      rw [Finset.card_union_of_disjoint hdisj, hKcard, Finset.card_pair hab]; omega
    refine ⟨U, complete_isKStronglyConnected hUcard fun x hx y hy hxy => ?_⟩
    simp only [U, K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxK | rfl | rfl
    · exact Or.inl ⟨hxy, Or.inl hxK⟩
    · rcases hy with hyK | rfl | rfl
      · exact Or.inl ⟨hxy, Or.inr (Or.inl hyK)⟩
      · exact absurd rfl hxy
      · exact Or.inr ⟨rfl, rfl⟩
    · rcases hy with hyK | rfl | rfl
      · exact Or.inl ⟨hxy, Or.inr (Or.inl hyK)⟩
      · exact Or.inl ⟨hxy, Or.inr (Or.inr hba)⟩
      · exact absurd rfl hxy

private lemma satTree_arcSet_card (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (arcSet (satTree k n)).card = (k - 1) * (2 * n - k) + (n - k + 1).choose 2 := by
  classical
  let K : Finset (Fin n) := Finset.univ.filter fun i => i.val < k - 1
  let T : Finset (Fin n) := Finset.univ.filter fun i => k - 1 ≤ i.val
  have hKcard : K.card = k - 1 := by
    have hbij : K.card = (Finset.range (k - 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < k - 1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hTcard : T.card = n - (k - 1) := by
    have hdisj : Disjoint K T := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [K, T, Finset.mem_filter] at hx1 hx2; omega
    have hun : K ∪ T = Finset.univ := by
      ext x; simp only [K, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, hKcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  -- Split `arcSet (satTree k n)` into `K.offDiag ∪ (K ×ˢ T) ∪ (T ×ˢ K) ∪ (T ×ˢ T).filter (·.1 < ·.2)`:
  let E1 := K.offDiag
  let E2 := K ×ˢ T
  let E3 := T ×ˢ K
  let E4 := (T ×ˢ T).filter fun p => p.1 < p.2
  have hEq : arcSet (satTree k n) = ((E1 ∪ E2) ∪ E3) ∪ E4 := by
    ext ⟨u, v⟩
    rw [mem_arcSet]
    simp only [satTree, E1, E2, E3, E4, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_product, K, T]
    constructor
    · rintro ⟨huv, hcond⟩
      by_cases hu : u.val < k - 1 <;> by_cases hv : v.val < k - 1
      · left; left; left; exact ⟨hu, hv, huv⟩
      · left; left; right; exact ⟨hu, by omega⟩
      · left; right; exact ⟨by omega, hv⟩
      · right; refine ⟨⟨by omega, by omega⟩, ?_⟩
        rcases hcond with h | h | h
        · exact absurd h hu
        · exact absurd h hv
        · exact h
    · rintro (((⟨hu, hv, huv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨huv, Or.inl hu⟩
      · exact ⟨fun h => by rw [h] at hu; omega, Or.inl hu⟩
      · exact ⟨fun h => by rw [h] at hu; omega, Or.inr (Or.inl hv)⟩
      · exact ⟨ne_of_lt hlt, Or.inr (Or.inr hlt)⟩
  have hd12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [E1, E2, K, T, Finset.mem_offDiag, Finset.mem_product, Finset.mem_filter] at h1 h2; omega
  have hd12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [E1, E2, E3, K, T, Finset.mem_union, Finset.mem_offDiag, Finset.mem_product, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hd123_4 : Disjoint ((E1 ∪ E2) ∪ E3) E4 := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [E1, E2, E3, E4, K, T, Finset.mem_union, Finset.mem_offDiag, Finset.mem_product, Finset.mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hE4 : E4.card = T.card.choose 2 := by
    have h1 : E4.card = (T.powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [E4, Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, Finset.card_pair (ne_of_lt hp.2)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hp.1.1; exact hp.1.2
      · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        simp only [E4, Finset.mem_filter, Finset.mem_product] at h1 h2
        have hmem1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← heq]; simp
        have hmem2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
        · exfalso; exact lt_irrefl _ h1.2
        · exact Prod.ext rfl rfl
        · exfalso; exact lt_asymm h1.2 h2.2
        · exfalso; exact lt_irrefl _ h1.2
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        have haT : a ∈ T := hs.1 (by simp)
        have hbT : b ∈ T := hs.1 (by simp)
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [E4, haT, hbT, h], rfl⟩
        · exact ⟨(b, a), by simp [E4, haT, hbT, h], Finset.pair_comm b a⟩
    rw [h1, Finset.card_powersetCard]
  rw [hEq, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hd12]
  simp only [E1, E2, E3, Finset.offDiag_card, Finset.card_product, hE4, hKcard, hTcard]
  have hT_eq : n - (k - 1) = n - k + 1 := by omega
  rw [hT_eq]
  have h1 : (k - 1) * (k - 1) - (k - 1) + (k - 1) * (n - k + 1) + (n - k + 1) * (k - 1) =
      (k - 1) * (2 * n - k) := by
    zify [hk, hkn, show k - 1 ≤ (k - 1) * (k - 1) from Nat.le_mul_self _,
          show k ≤ 2 * n by omega]
    ring
  omega

end Saturation

/-! ### Part 2: Extremal Upper Bound `ex(n, D_k)` (Lemma 4.3 & Theorem 4.4) -/

section ExtremalUpper

/-- Lemma 4.3: For `k ≥ 2` and `n ≥ k`, every `n`-vertex `D_k`-free digraph has
    `3 * |A(D)| ≤ 3 * n * (n - 1) - ((n - k + 1)^2 - 1)`
    (equivalently `3 * |A(D)| + (n - k + 1)^2 ≤ 3 * n * (n - 1) + 1`). -/
private lemma ex_preliminary (k : ℕ) (hk : 2 ≤ k) :
    ∀ n : ℕ, k ≤ n → ∀ D : StrictDigraph (Fin n), ¬ HasKStrongSub D k →
      3 * (arcSet D).card + (n - k + 1) * (n - k + 1) ≤ 3 * n * (n - 1) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hkn D hfree
    by_cases hnk : n = k
    · have hle := arcSet_card_le_complete D
      have h1 : n - k + 1 = 1 := by omega
      have hmul : 3 * (n * (n - 1)) = 3 * n * (n - 1) := by ring
      rw [h1]; omega
    · have hn1 : k + 1 ≤ n := by omega
      obtain ⟨S, B₁, B₂, hScard, hB₁ne, hB₂ne, hcov, hd1, hd2, hd12, hno21⟩ :=
        exists_sep_of_free hk hn1 D hfree
      have htot : S.card + B₁.card + B₂.card = n := by
        have := congrArg Finset.card hcov
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd12⟩),
            Finset.card_union_of_disjoint hd1, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hB₁pos : 1 ≤ B₁.card := Finset.card_pos.mpr hB₁ne
      have hB₂pos : 1 ≤ B₂.card := Finset.card_pos.mpr hB₂ne
      -- WLOG `B₁.card ≤ B₂.card`? Actually Lemma 4.3 doesn't even need WLOG! Wait:
      -- `3*(b₁*b₂) + (b₂^2 - 1) ≥ (b₁ + b₂)^2 - 1` requires `b₁ ≤ b₂`!
      -- Wait: check! `3*b₁*b₂ + b₂^2 - (b₁ + b₂)^2 = b₁*(b₂ - b₁) ≥ 0` iff `b₁ ≤ b₂`!
      -- Since `B₁` and `B₂` are symmetric for counting missing arcs (either `B₂ → B₁` has 0 arcs,
      -- so we miss `b₁ * b₂` arcs between `B₁` and `B₂`, AND we can apply IH to whichever of
      -- `S ∪ B₁` and `S ∪ B₂` is LARGER!!):
      -- Let `Bbig` be the larger of `B₁, B₂` and `Bsmall` the smaller!
      -- Both `S ∪ B₁` and `S ∪ B₂` are `D_k`-free, and missing arcs between `B₁` and `B₂` are
      -- disjoint from arcs inside `S ∪ Bbig`!
      have happly : ∀ (Bsmall Bbig : Finset (Fin n)),
          Bsmall.card ≤ Bbig.card →
          1 ≤ Bsmall.card → 1 ≤ Bbig.card →
          S ∪ Bsmall ∪ Bbig = Finset.univ →
          Disjoint S Bsmall → Disjoint S Bbig → Disjoint Bsmall Bbig →
          ((arcSet D).filter fun e => e.1 ∈ Bsmall ∧ e.2 ∈ Bbig).card +
          ((arcSet D).filter fun e => e.1 ∈ Bbig ∧ e.2 ∈ Bsmall).card ≤ Bsmall.card * Bbig.card →
          3 * (arcSet D).card + (n - k + 1) * (n - k + 1) ≤ 3 * n * (n - 1) + 1 := by
        intro Bsmall Bbig hle_b hs1 hb1 hcov' hds hdb hdsb hcross
        have htot' : S.card + Bsmall.card + Bbig.card = n := by
          have := congrArg Finset.card hcov'
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdb, hdsb⟩),
              Finset.card_union_of_disjoint hds, Finset.card_univ, Fintype.card_fin] at this
          exact this
        let Ubig := S ∪ Bbig
        have hUbig_card : Ubig.card = k - 1 + Bbig.card := by rw [Finset.card_union_of_disjoint hdb, hScard]
        let ebig : Fin Ubig.card ≃ ↥Ubig := (Fintype.equivFinOfCardEq (Fintype.card_coe Ubig)).symm
        have hih := ih Ubig.card (by omega) (by omega) (inducedDigraph D Ubig ebig)
          (inducedDigraph_free hfree Ubig ebig)
        rw [inducedDigraph_arcSet_card D Ubig ebig, hUbig_card] at hih
        have hdecomp := arcSet_card_eq_sum D S Bsmall Bbig hcov' hds hdb hdsb
        -- Bound `E(S ∪ Bsmall) - E(S)` by `Bsmall.card * (Bsmall.card - 1) + 2 * Bsmall.card * (k - 1)`:
        let E1 := (arcSet D).filter fun e => e.1 ∈ S ∪ Bsmall ∧ e.2 ∈ S ∪ Bsmall
        let ES := (arcSet D).filter fun e => e.1 ∈ S ∧ e.2 ∈ S
        have hE1_diff : E1.card - ES.card ≤ Bsmall.card * (Bsmall.card - 1) + 2 * Bsmall.card * (k - 1) := by
          have hES_sub : ES ⊆ E1 := fun e he => by
            simp only [ES, E1, Finset.mem_filter, Finset.mem_union] at he ⊢
            exact ⟨he.1, Or.inl he.2.1, Or.inl he.2.2⟩
          have hsd : (E1 \ ES).card + ES.card = E1.card := Finset.card_sdiff_add_card_eq_card hES_sub
          let A1 := Bsmall.offDiag
          let A2 := Bsmall ×ˢ S
          let A3 := S ×ˢ Bsmall
          have hsub : E1 \ ES ⊆ (A1 ∪ A2) ∪ A3 := by
            intro ⟨u, v⟩ h
            rw [Finset.mem_sdiff] at h
            simp only [E1, ES, Finset.mem_filter, Finset.mem_union] at h
            rw [mem_arcSet] at h
            simp only [A1, A2, A3, Finset.mem_union, Finset.mem_offDiag, Finset.mem_product]
            rcases h with ⟨⟨hadj, hu, hv⟩, hnotS⟩
            rcases hu with huS | huB <;> rcases hv with hvS | hvB
            · exact absurd ⟨hadj, huS, hvS⟩ hnotS
            · right; exact ⟨huS, hvB⟩
            · left; right; exact ⟨huB, hvS⟩
            · left; left; exact ⟨huB, hvB, fun heq => D.loopless u (heq ▸ hadj)⟩
          have hle := Finset.card_le_card hsub
          have hu1 := Finset.card_union_le (A1 ∪ A2) A3
          have hu2 := Finset.card_union_le A1 A2
          simp only [A1, A2, A3, Finset.offDiag_card, Finset.card_product, hScard] at hle hu1 hu2
          have h1 : Bsmall.card * Bsmall.card - Bsmall.card = Bsmall.card * (Bsmall.card - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          have h2 : Bsmall.card * (k - 1) + (k - 1) * Bsmall.card = 2 * Bsmall.card * (k - 1) := by ring
          omega
        have hES_le_E1 : ES.card ≤ E1.card := Finset.card_le_card fun e he => by
          simp only [ES, E1, Finset.mem_filter, Finset.mem_union] at he ⊢
          exact ⟨he.1, Or.inl he.2.1, Or.inl he.2.2⟩
        have hE_le : (arcSet D).card ≤
            ((arcSet D).filter fun e => e.1 ∈ Ubig ∧ e.2 ∈ Ubig).card +
            Bsmall.card * (Bsmall.card - 1) + 2 * Bsmall.card * (k - 1) + Bsmall.card * Bbig.card := by
          dsimp only [E1, ES, Ubig] at hE1_diff hES_le_E1 ⊢
          omega
        have hbig_sub : k - 1 + Bbig.card - k + 1 = Bbig.card := by omega
        rw [hbig_sub] at hih
        zify [show 1 ≤ k by omega, hkn, hs1, hb1, show 1 ≤ n by omega, show 1 ≤ k - 1 + Bbig.card by omega] at hih hE_le hle_b htot' hScard ⊢
        nlinarith only [hih, hE_le, hle_b, htot', hScard]
      have h21_zero : ((arcSet D).filter fun e => e.1 ∈ B₂ ∧ e.2 ∈ B₁).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ he ⟨hu, hv⟩
        exact hno21 u hu v hv (mem_arcSet.mp he)
      have h12_le : ((arcSet D).filter fun e => e.1 ∈ B₁ ∧ e.2 ∈ B₂).card ≤ B₁.card * B₂.card :=
        arcSet_filter_le_prod_card D B₁ B₂
      by_cases h12 : B₁.card ≤ B₂.card
      · exact happly B₁ B₂ h12 hB₁pos hB₂pos hcov hd1 hd2 hd12 (by omega)
      · refine happly B₂ B₁ (by omega) hB₂pos hB₁pos ?_ hd2 hd1 hd12.symm (by rw [mul_comm]; omega)
        ext x; have hx : x ∈ S ∪ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢; tauto

/-- Theorem 4.4: For `k ≥ 2` and `n ≥ 3 * (k - 1)`, every `n`-vertex `D_k`-free strict digraph `D`
    satisfies `6 * |A(D)| ≤ 6 * (n - k + 1).choose 2 + 17 * (k - 1) * (n - k + 1)`. -/
private lemma ex_upper (k : ℕ) (hk : 2 ≤ k) :
    ∀ n : ℕ, 3 * (k - 1) ≤ n → ∀ D : StrictDigraph (Fin n), ¬ HasKStrongSub D k →
      6 * (arcSet D).card ≤ 6 * (n - k + 1).choose 2 + 17 * (k - 1) * (n - k + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3 D hfree
    set m : ℕ := k - 1
    have hm1 : 1 ≤ m := by omega
    have hkn : k ≤ n := by omega
    have hch_n : 2 * (n - k + 1).choose 2 = (n - k + 1) * (n - k) := by
      have := Nat.choose_two_right (n - k + 1)
      have hdvd := (Nat.even_mul_pred_self (n - k + 1)).two_dvd
      have hmul := Nat.mul_div_cancel' hdvd
      rw [this]; simpa using hmul
    by_cases hle4 : n ≤ 4 * m
    · -- Case 1: `3 * m ≤ n ≤ 4 * m`, direct from Lemma 4.3 (`ex_preliminary`)!
      have hpre := ex_preliminary k hk n hkn D hfree
      zify [show 1 ≤ k by omega, hkn, show 1 ≤ n by omega] at hpre hch_n hle4 hn3 ⊢
      have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
      have hquad : ((n : ℤ) - 3 * (m : ℤ)) * ((n : ℤ) - 4 * (m : ℤ)) ≤ 0 := by
        nlinarith only [hn3, hle4]
      nlinarith only [hpre, hch_n, hkm_z, hquad, show (1 : ℤ) ≤ (m : ℤ) by omega,
        show 3 * (m : ℤ) ≤ (n : ℤ) by omega]
    · -- Case 2: `n > 4 * m`, decompose via separator `S` (`|S| = m`) and source cut `B₁, B₂`!
      have hn1 : k + 1 ≤ n := by omega
      obtain ⟨S, B₁, B₂, hScard, hB₁ne, hB₂ne, hcov, hd1, hd2, hd12, hno21⟩ :=
        exists_sep_of_free hk hn1 D hfree
      have h21_zero : ((arcSet D).filter fun e => e.1 ∈ B₂ ∧ e.2 ∈ B₁).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ he ⟨hu, hv⟩
        exact hno21 u hu v hv (mem_arcSet.mp he)
      have h12_le : ((arcSet D).filter fun e => e.1 ∈ B₁ ∧ e.2 ∈ B₂).card ≤ B₁.card * B₂.card :=
        arcSet_filter_le_prod_card D B₁ B₂
      -- Order `B₁, B₂` so `A₁.card ≤ A₂.card` (`A₁, A₂` symmetric for arc bounds!):
      have hstep : ∀ (A₁ A₂ : Finset (Fin n)),
          A₁.card ≤ A₂.card → 1 ≤ A₁.card → 1 ≤ A₂.card →
          S ∪ A₁ ∪ A₂ = Finset.univ →
          Disjoint S A₁ → Disjoint S A₂ → Disjoint A₁ A₂ →
          ((arcSet D).filter fun e => e.1 ∈ A₁ ∧ e.2 ∈ A₂).card +
          ((arcSet D).filter fun e => e.1 ∈ A₂ ∧ e.2 ∈ A₁).card ≤ A₁.card * A₂.card →
          6 * (arcSet D).card ≤ 6 * (n - k + 1).choose 2 + 17 * m * (n - k + 1) := by
        intro A₁ A₂ ha12 ha1pos ha2pos hcov' hda1 hda2 hda12 hcross
        set b₁ := A₁.card
        set b₂ := A₂.card
        have htot : m + b₁ + b₂ = n := by
          have := congrArg Finset.card hcov'
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hda2, hda12⟩),
              Finset.card_union_of_disjoint hda1, hScard, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have hdecomp := arcSet_card_eq_sum D S A₁ A₂ hcov' hda1 hda2 hda12
        let U₁ := S ∪ A₁
        let U₂ := S ∪ A₂
        have hU₁_card : U₁.card = m + b₁ := by rw [Finset.card_union_of_disjoint hda1, hScard]
        have hU₂_card : U₂.card = m + b₂ := by rw [Finset.card_union_of_disjoint hda2, hScard]
        let e₁ : Fin U₁.card ≃ ↥U₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe U₁)).symm
        let e₂ : Fin U₂.card ≃ ↥U₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe U₂)).symm
        -- Helper: split `A(D)` as `|E(A₁)| + |[A₁, S]| + |E(U₂)| + |cross|`:
        have hsplit_A1 : (arcSet D).card ≤
            ((arcSet D).filter fun e => e.1 ∈ A₁ ∧ e.2 ∈ A₁).card +
            2 * b₁ * m +
            ((arcSet D).filter fun e => e.1 ∈ U₂ ∧ e.2 ∈ U₂).card + b₁ * b₂ := by
          let E1 := (arcSet D).filter fun e => e.1 ∈ U₁ ∧ e.2 ∈ U₁
          let ES := (arcSet D).filter fun e => e.1 ∈ S ∧ e.2 ∈ S
          let EA1 := (arcSet D).filter fun e => e.1 ∈ A₁ ∧ e.2 ∈ A₁
          have hES_sub : ES ⊆ E1 := fun e he => by
            simp only [ES, E1, U₁, Finset.mem_filter, Finset.mem_union] at he ⊢
            exact ⟨he.1, Or.inl he.2.1, Or.inl he.2.2⟩
          have hsub : E1 \ ES ⊆ (EA1 ∪ (A₁ ×ˢ S)) ∪ (S ×ˢ A₁) := by
            intro ⟨u, v⟩ h
            simp only [E1, ES, EA1, U₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
              Finset.mem_product] at h ⊢
            rcases h with ⟨⟨he, hu, hv⟩, hnotS⟩
            rcases hu with huS | huA <;> rcases hv with hvS | hvA
            · exact absurd ⟨he, huS, hvS⟩ hnotS
            · right; exact ⟨huS, hvA⟩
            · left; right; exact ⟨huA, hvS⟩
            · left; left; exact ⟨he, huA, hvA⟩
          have hle := Finset.card_le_card hsub
          have hu1 := Finset.card_union_le (EA1 ∪ (A₁ ×ˢ S)) (S ×ˢ A₁)
          have hu2 := Finset.card_union_le EA1 (A₁ ×ˢ S)
          have hsd : (E1 \ ES).card + ES.card = E1.card := Finset.card_sdiff_add_card_eq_card hES_sub
          simp only [Finset.card_product, hScard] at hu1 hu2
          have hES_le : ES.card ≤ E1.card := Finset.card_le_card hES_sub
          have h2bm : A₁.card * (k - 1) + (k - 1) * A₁.card = 2 * b₁ * m := by dsimp only [b₁, m]; ring
          dsimp only [E1, ES, EA1, U₁, U₂] at hle hu1 hu2 hsd hES_le ⊢
          omega
        by_cases hsub1 : b₁ ≤ m
        · -- Subcase 2.1: `b₁ ≤ m`, so `U₂.card = m + b₂ = n - b₁ > 3 * m` -> IH on `U₂`!
          have hih2 := ih U₂.card (by omega) (by omega) (inducedDigraph D U₂ e₂)
            (inducedDigraph_free hfree U₂ e₂)
          rw [inducedDigraph_arcSet_card D U₂ e₂, hU₂_card] at hih2
          have hEA1 : ((arcSet D).filter fun e => e.1 ∈ A₁ ∧ e.2 ∈ A₁).card ≤ b₁ * (b₁ - 1) :=
            arcSet_filter_offDiag_le D A₁
          have hch_b2 : 2 * b₂.choose 2 = b₂ * (b₂ - 1) :=
            Nat.choose_two_right b₂ ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self b₂).two_dvd
          have hb2_eq : m + b₂ - k + 1 = b₂ := by omega
          rw [hb2_eq] at hih2
          zify [ha1pos, ha2pos, hkn, show 1 ≤ k by omega] at hih2 hsplit_A1 hEA1 hch_b2 hch_n htot hsub1 ⊢
          have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
          nlinarith only [hih2, hsplit_A1, hEA1, hch_b2, hch_n, htot, hkm_z, hsub1,
            show (1 : ℤ) ≤ (b₁ : ℤ) by omega, show (1 : ℤ) ≤ (m : ℤ) by omega]
        · by_cases hsub2 : 2 * m ≤ b₁
          · -- Subcase 2.2: `b₁ ≥ 2 * m` (and `b₂ ≥ b₁ ≥ 2 * m`), so IH on BOTH `U₁` and `U₂`!
            have hih1 := ih U₁.card (by omega) (by omega) (inducedDigraph D U₁ e₁)
              (inducedDigraph_free hfree U₁ e₁)
            have hih2 := ih U₂.card (by omega) (by omega) (inducedDigraph D U₂ e₂)
              (inducedDigraph_free hfree U₂ e₂)
            rw [inducedDigraph_arcSet_card D U₁ e₁, hU₁_card] at hih1
            rw [inducedDigraph_arcSet_card D U₂ e₂, hU₂_card] at hih2
            have hb1_eq : m + b₁ - k + 1 = b₁ := by omega
            have hb2_eq : m + b₂ - k + 1 = b₂ := by omega
            rw [hb1_eq] at hih1; rw [hb2_eq] at hih2
            have hch_b1 : 2 * b₁.choose 2 = b₁ * (b₁ - 1) :=
              Nat.choose_two_right b₁ ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self b₁).two_dvd
            have hch_b2 : 2 * b₂.choose 2 = b₂ * (b₂ - 1) :=
              Nat.choose_two_right b₂ ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self b₂).two_dvd
            have hD_le : (arcSet D).card ≤
                ((arcSet D).filter fun e => e.1 ∈ U₁ ∧ e.2 ∈ U₁).card +
                ((arcSet D).filter fun e => e.1 ∈ U₂ ∧ e.2 ∈ U₂).card + b₁ * b₂ := by
              dsimp only [U₁, U₂]; omega
            zify [ha1pos, ha2pos, hkn, show 1 ≤ k by omega] at hih1 hih2 hD_le hch_b1 hch_b2 hch_n htot ⊢
            have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
            nlinarith only [hih1, hih2, hD_le, hch_b1, hch_b2, hch_n, htot, hkm_z]
          · -- Subcase 2.3: `m < b₁ < 2 * m`!
            -- Apply Lemma 4.3 (`ex_preliminary`) to `D[A₁]` (order `b₁ ≥ k`):
            let eA1 : Fin b₁ ≃ ↥A₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe A₁)).symm
            have hpre1 := ex_preliminary k hk b₁ (by omega) (inducedDigraph D A₁ eA1)
              (inducedDigraph_free hfree A₁ eA1)
            rw [inducedDigraph_arcSet_card D A₁ eA1] at hpre1
            by_cases hb2_ge : 2 * m ≤ b₂
            · -- Subcase 2.3a: `b₂ ≥ 2 * m`, apply IH to `U₂`!
              have hih2 := ih U₂.card (by omega) (by omega) (inducedDigraph D U₂ e₂)
                (inducedDigraph_free hfree U₂ e₂)
              rw [inducedDigraph_arcSet_card D U₂ e₂, hU₂_card] at hih2
              have hb2_eq : m + b₂ - k + 1 = b₂ := by omega
              rw [hb2_eq] at hih2
              have hch_b2 : 2 * b₂.choose 2 = b₂ * (b₂ - 1) :=
                Nat.choose_two_right b₂ ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self b₂).two_dvd
              have hb1k : k ≤ b₁ := by omega
              zify [ha1pos, ha2pos, hkn, hb1k, show 1 ≤ k by omega] at hpre1 hih2 hsplit_A1 hch_b2 hch_n htot hsub1 hsub2 ⊢
              have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
              have hq1 : ((b₁ : ℤ) + (m : ℤ)) * ((b₁ : ℤ) - 2 * (m : ℤ)) ≤ 0 := by
                nlinarith only [hsub1, hsub2, show (1 : ℤ) ≤ (m : ℤ) by omega]
              nlinarith only [hpre1, hih2, hsplit_A1, hch_b2, hch_n, htot, hkm_z, hq1,
                show (1 : ℤ) ≤ (b₁ : ℤ) by omega, show (1 : ℤ) ≤ (m : ℤ) by omega]
            · -- Subcase 2.3b: `m < b₁ ≤ b₂ < 2 * m`, apply Lemma 4.3 to BOTH `D[A₁]` and `D[U₂]`!
              have hpre2 := ex_preliminary k hk U₂.card (by omega) (inducedDigraph D U₂ e₂)
                (inducedDigraph_free hfree U₂ e₂)
              rw [inducedDigraph_arcSet_card D U₂ e₂, hU₂_card] at hpre2
              have hb2_eq : m + b₂ - k + 1 = b₂ := by omega
              rw [hb2_eq] at hpre2
              have hb1k : k ≤ b₁ := by omega
              zify [ha1pos, ha2pos, hkn, hb1k, show 1 ≤ k by omega, show 1 ≤ m + b₂ by omega] at hpre1 hpre2 hsplit_A1 hch_n htot hsub1 hsub2 hb2_ge ha12 ⊢
              have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
              have hq1 : ((b₁ : ℤ) - (b₂ : ℤ)) * ((b₁ : ℤ) + (b₂ : ℤ) - (m : ℤ)) ≤ 0 := by
                nlinarith only [ha12, hsub1, show (1 : ℤ) ≤ (m : ℤ) by omega]
              have hq2 : ((b₂ : ℤ) - (m : ℤ)) * ((b₂ : ℤ) - 2 * (m : ℤ)) ≤ 0 := by
                nlinarith only [ha12, hsub1, hb2_ge, show (1 : ℤ) ≤ (m : ℤ) by omega]
              have hb1k_eq : (b₁ : ℤ) - (k : ℤ) + 1 = (b₁ : ℤ) - (m : ℤ) := by linarith only [hkm_z]
              rw [hb1k_eq] at hpre1
              have hstep_lin : 6 * ((arcSet D).card : ℤ) ≤
                  6 * ((b₁ : ℤ) * ((b₁ : ℤ) - 1)) - 2 * ((b₁ : ℤ) - (m : ℤ)) * ((b₁ : ℤ) - (m : ℤ)) + 2 +
                  12 * (b₁ : ℤ) * (m : ℤ) +
                  6 * ((m : ℤ) + (b₂ : ℤ)) * ((m : ℤ) + (b₂ : ℤ) - 1) - 2 * (b₂ : ℤ) * (b₂ : ℤ) + 2 +
                  6 * (b₁ : ℤ) * (b₂ : ℤ) := by
                linarith only [hpre1, hpre2, hsplit_A1]
              have hdiff : 6 * (((n - k + 1).choose 2 : ℕ) : ℤ) + 17 * (m : ℤ) * ((n : ℤ) - (k : ℤ) + 1) -
                  (6 * ((b₁ : ℤ) * ((b₁ : ℤ) - 1)) - 2 * ((b₁ : ℤ) - (m : ℤ)) * ((b₁ : ℤ) - (m : ℤ)) + 2 +
                   12 * (b₁ : ℤ) * (m : ℤ) +
                   6 * ((m : ℤ) + (b₂ : ℤ)) * ((m : ℤ) + (b₂ : ℤ) - 1) - 2 * (b₂ : ℤ) * (b₂ : ℤ) + 2 +
                   6 * (b₁ : ℤ) * (b₂ : ℤ)) =
                  -(b₁ : ℤ) * (b₁ : ℤ) + (b₁ : ℤ) * (m : ℤ) - (b₂ : ℤ) * (b₂ : ℤ) + 5 * (b₂ : ℤ) * (m : ℤ) -
                  4 * (m : ℤ) * (m : ℤ) + 3 * (b₁ : ℤ) + 3 * (b₂ : ℤ) + 6 * (m : ℤ) - 4 := by
                have hnb_eq : (n : ℤ) - (k : ℤ) + 1 = (b₁ : ℤ) + (b₂ : ℤ) := by linarith only [htot, hkm_z]
                have hnb_eq' : (n : ℤ) - (k : ℤ) = (b₁ : ℤ) + (b₂ : ℤ) - 1 := by linarith only [hnb_eq]
                have hch6 : 6 * (((n - k + 1).choose 2 : ℕ) : ℤ) = 3 * ((b₁ : ℤ) + (b₂ : ℤ)) * ((b₁ : ℤ) + (b₂ : ℤ) - 1) := by
                  have : 2 * (((n - k + 1).choose 2 : ℕ) : ℤ) = ((b₁ : ℤ) + (b₂ : ℤ)) * ((b₁ : ℤ) + (b₂ : ℤ) - 1) := by
                    rw [hch_n, hnb_eq, hnb_eq']
                  linarith only [this]
                rw [hch6, hnb_eq]; ring
              have hpoly_nonneg : 0 ≤ -(b₁ : ℤ) * (b₁ : ℤ) + (b₁ : ℤ) * (m : ℤ) - (b₂ : ℤ) * (b₂ : ℤ) +
                  5 * (b₂ : ℤ) * (m : ℤ) - 4 * (m : ℤ) * (m : ℤ) + 3 * (b₁ : ℤ) + 3 * (b₂ : ℤ) + 6 * (m : ℤ) - 4 := by
                linarith only [hq1, hq2, show (1 : ℤ) ≤ (b₁ : ℤ) by omega, show (1 : ℤ) ≤ (b₂ : ℤ) by omega, show (1 : ℤ) ≤ (m : ℤ) by omega]
              linarith only [hstep_lin, hdiff, hpoly_nonneg]
      by_cases h12 : B₁.card ≤ B₂.card
      · exact hstep B₁ B₂ h12 (Finset.card_pos.mpr hB₁ne) (Finset.card_pos.mpr hB₂ne) hcov hd1 hd2 hd12 (by omega)
      · refine hstep B₂ B₁ (by omega) (Finset.card_pos.mpr hB₂ne) (Finset.card_pos.mpr hB₁ne) ?_ hd2 hd1 hd12.symm (by rw [mul_comm]; omega)
        ext x; have hx : x ∈ S ∪ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢; tauto

end ExtremalUpper

/-! ### Part 3: Extremal Construction `D_U(n, k)` (Theorem 4.2) -/

section ExtremalConstruction

/-- Block index `i.val / (k - 1)` for the `D_U(n, k)` partition:
    - Block `0` is `V_0` (size `k - 1`, transitive tournament `i < j`).
    - Blocks `1, ..., t` are `V_1, ..., V_t` (`V_1..V_{t-1}` have size `k - 1`, `V_t` has size `r = n % (k - 1)`).
    - All bidirectional arcs between block `0` and blocks `≥ 1`.
    - Complete digraph inside each block `a ≥ 1`.
    - All forward arcs from block `a` to block `b` for `1 ≤ a < b`. -/
private def duDigraph (k n : ℕ) : StrictDigraph (Fin n) where
  adj i j :=
    let m := k - 1
    let bi := i.val / m
    let bj := j.val / m
    i ≠ j ∧
      ((bi = 0 ∧ bj = 0 ∧ i.val < j.val) ∨
       (bi = 0 ∧ 0 < bj) ∨
       (0 < bi ∧ bj = 0) ∨
       (0 < bi ∧ 0 < bj ∧ bi ≤ bj))
  loopless _ h := h.1 rfl

private lemma duDigraph_isSaturated (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * (k - 1) ≤ n) :
    IsDkSaturated (duDigraph k n) k := by
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  constructor
  · -- No `k`-strongly connected subdigraph `U`:
    rintro ⟨U, hUcard, hUconn⟩
    let V₀ : Finset (Fin n) := U.filter fun i => i.val / m = 0
    have hV₀_le : V₀.card ≤ m := by
      have hsub : V₀ ⊆ Finset.univ.filter (fun i : Fin n => i.val < m) := by
        intro i hi
        have hdiv : i.val / m = 0 := (Finset.mem_filter.mp hi).2
        have hlt : i.val < m := (Nat.div_eq_zero_iff.mp hdiv).resolve_left (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hcard : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
        have hbij : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i _ j _ h; exact Fin.ext h
          · intro x hx
            have hx' := Finset.mem_range.mp hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    have hUS_ne : (U \ V₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    -- Check if `U \ V₀` spans `≥ 2` distinct blocks `b ≥ 1`, or sits inside a single block `b₀ ≥ 1`:
    by_cases htwo : ∃ u ∈ U \ V₀, ∃ v ∈ U \ V₀, u.val / m < v.val / m
    · -- Remove `V₀` (`|V₀| ≤ m < k`): block index is monotone nondecreasing in `U \ V₀`!
      have hsc := hUconn V₀ (Finset.filter_subset _ _) (by omega)
      have hmono : ∀ x y, ReachIn (duDigraph k n) (U \ V₀) x y → x.val / m ≤ y.val / m := by
        intro x y hr
        induction hr with
        | refl => exact le_rfl
        | @tail b c _ hbc ih =>
          have hb0 : b.val / m ≠ 0 := fun h => (Finset.mem_sdiff.mp hbc.1).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbc.1).1, h⟩)
          have hc0 : c.val / m ≠ 0 := fun h => (Finset.mem_sdiff.mp hbc.2.1).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbc.2.1).1, h⟩)
          rcases hbc.2.2.2 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hle⟩
          · exact absurd h hb0
          · exact absurd h hb0
          · exact absurd h hc0
          · exact le_trans ih hle
      obtain ⟨u, hu, v, hv, huv⟩ := htwo
      have hvu := hmono v u (hsc.2 v hv u hu)
      omega
    · -- All vertices of `U \ V₀` lie in a SINGLE block `b₀ ≥ 1` (size `≤ m`)!
      obtain ⟨u₀, hu₀⟩ := hUS_ne
      set b₀ := u₀.val / m
      have hall_b0 : ∀ x ∈ U \ V₀, x.val / m = b₀ := by
        intro x hx
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact htwo ⟨x, hx, u₀, hu₀, h⟩
        · exact htwo ⟨u₀, hu₀, x, hx, h⟩
      have hUS_le : (U \ V₀).card ≤ m := by
        have hsub : U \ V₀ ⊆ Finset.univ.filter (fun i : Fin n => b₀ * m ≤ i.val ∧ i.val < (b₀ + 1) * m) := by
          intro x hx
          have hdiv := hall_b0 x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [← hdiv, mul_comm]; exact Nat.mul_div_le x.val m
          · have : x.val < (x.val / m + 1) * m := by
              rw [add_mul, one_mul, mul_comm (x.val / m) m]
              have := Nat.div_add_mod x.val m
              have := Nat.mod_lt x.val (show 0 < m by omega)
              omega
            rwa [hdiv] at this
        have hcard : (Finset.univ.filter (fun i : Fin n => b₀ * m ≤ i.val ∧ i.val < (b₀ + 1) * m)).card ≤ m := by
          have hinj : Set.InjOn (fun i : Fin n => i.val - b₀ * m)
              ↑(Finset.univ.filter (fun i : Fin n => b₀ * m ≤ i.val ∧ i.val < (b₀ + 1) * m)) := by
            intro x hx y hy h
            dsimp only at h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            exact Fin.ext (by omega)
          have him : ((Finset.univ.filter (fun i : Fin n => b₀ * m ≤ i.val ∧ i.val < (b₀ + 1) * m)).image
              fun i => i.val - b₀ * m) ⊆ Finset.range m := by
            intro z hz
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_range]
            have hmul : (b₀ + 1) * m = b₀ * m + m := by ring
            omega
          calc _ = ((Finset.univ.filter (fun i : Fin n => b₀ * m ≤ i.val ∧ i.val < (b₀ + 1) * m)).image
                    fun i => i.val - b₀ * m).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range m).card := Finset.card_le_card him
            _ = m := Finset.card_range m
        exact le_trans (Finset.card_le_card hsub) hcard
      -- Remove `U \ V₀` (`card ≤ m < k`): what remains is `V₀`, which has size `≥ U.card - m ≥ 2`
      -- AND is a transitive tournament (`i < j`), NOT strongly connected!
      have hsc := hUconn (U \ V₀) Finset.sdiff_subset (by omega)
      have hrem_eq : U \ (U \ V₀) = V₀ := by
        ext x; simp only [Finset.mem_sdiff, V₀, Finset.mem_filter]
        tauto
      rw [hrem_eq] at hsc
      have hV₀_ge2 : 2 ≤ V₀.card := by
        have hsd : (U \ V₀).card + V₀.card = U.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U)
        omega
      have hmono0 : ∀ x y, ReachIn (duDigraph k n) V₀ x y → x.val ≤ y.val := by
        intro x y hr
        induction hr with
        | refl => exact le_rfl
        | @tail b c _ hbc ih =>
          have hb0 : b.val / (k - 1) = 0 := (Finset.mem_filter.mp hbc.1).2
          have hc0 : c.val / (k - 1) = 0 := (Finset.mem_filter.mp hbc.2.1).2
          rcases hbc.2.2.2 with ⟨_, _, hlt⟩ | ⟨_, hpos⟩ | ⟨hpos, _⟩ | ⟨hpos, _, _⟩
          · omega
          · omega
          · omega
          · omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < V₀.card)
      have h1 := hmono0 a b (hsc.2 a ha b hb)
      have h2 := hmono0 b a (hsc.2 b hb a ha)
      exact hab (Fin.ext (by omega))
  · -- Adding any missing non-loop arc `(a, b)` creates a `k`-strongly connected subdigraph!
    intro a b hab hno
    set ba := a.val / m
    set bb := b.val / m
    by_cases hboth0 : ba = 0 ∧ bb = 0
    · -- Case 1: `a, b ∈ V_0` with `b.val < a.val`! Take `U = V_1 ∪ {a, b}` (`|U| = m + 2 = k + 1`), complete `K_{k+1}^*`!
      have hba_lt : b.val < a.val := by
        have : ¬ (a.val < b.val) := fun h => hno ⟨hab, Or.inl ⟨hboth0.1, hboth0.2, h⟩⟩
        have : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      let V₁ : Finset (Fin n) := Finset.univ.filter fun i => i.val / m = 1
      have hV₁_card : V₁.card = m := by
        have hbij : V₁.card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.val - m) ?_ ?_ ?_
          · intro i hi
            have hd : i.val / m = 1 := (Finset.mem_filter.mp hi).2
            have h1 := Nat.div_add_mod i.val m; rw [hd, mul_one] at h1
            have h2 := Nat.mod_lt i.val (show 0 < m by omega)
            rw [Finset.mem_range]; omega
          · intro i hi j hj heq
            have hdi : i.val / m = 1 := (Finset.mem_filter.mp hi).2
            have hdj : j.val / m = 1 := (Finset.mem_filter.mp hj).2
            have h1 := Nat.div_add_mod i.val m; rw [hdi, mul_one] at h1
            have h2 := Nat.div_add_mod j.val m; rw [hdj, mul_one] at h2
            exact Fin.ext (by omega)
          · intro r hr
            have hr' := Finset.mem_range.mp hr
            refine ⟨⟨m + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            have : (m + r) / m = 1 + r / m := by
              rw [show m + r = r + 1 * m by omega, Nat.add_mul_div_right _ _ (by omega)]; omega
            rw [this, Nat.div_eq_of_lt hr']
        rw [hbij, Finset.card_range]
      have hdisj : Disjoint V₁ {a, b} := by
        rw [Finset.disjoint_right]; intro x hx hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hxd : x.val / m = 1 := (Finset.mem_filter.mp hx1).2
        rcases hx with rfl | rfl <;> omega
      let U := V₁ ∪ {a, b}
      have hUcard : k + 1 ≤ U.card := by
        rw [Finset.card_union_of_disjoint hdisj, hV₁_card, Finset.card_pair hab]; omega
      refine ⟨U, complete_isKStronglyConnected hUcard fun x hx y hy hxy => ?_⟩
      simp only [U, V₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hx hy
      dsimp only [m, ba, bb] at hboth0 hx hy
      rcases hx with hx1 | rfl | rfl <;> rcases hy with hy1 | rfl | rfl
      · exact Or.inl ⟨hxy, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
      · exact Or.inl ⟨hxy, Or.inr (Or.inr (Or.inl ⟨by omega, hboth0.1⟩))⟩
      · exact Or.inl ⟨hxy, Or.inr (Or.inr (Or.inl ⟨by omega, hboth0.2⟩))⟩
      · exact Or.inl ⟨hxy, Or.inr (Or.inl ⟨hboth0.1, by omega⟩)⟩
      · exact absurd rfl hxy
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨hxy, Or.inr (Or.inl ⟨hboth0.2, by omega⟩)⟩
      · exact Or.inl ⟨hxy, Or.inl ⟨hboth0.2, hboth0.1, hba_lt⟩⟩
      · exact absurd rfl hxy
    · -- Case 2: `0 < bb < ba` (arc `(a, b)` goes backward from block `ba` to block `bb`!).
      -- Take `U := V_0 ∪ V_bb ∪ {a}` (or `V_0 ∪ V_bb ∪ V_ba`! Note `|V_0| = m`, `|V_bb| = m` since
      -- `bb < ba ≤ n / m` so `(bb + 1) * m ≤ ba * m ≤ a.val < n`!! Thus `|V_bb| = m` ALWAYS!!
      -- And `a ∉ V_0 ∪ V_bb`, so `|V_0 ∪ V_bb ∪ {a}| = 2*m + 1 ≥ k + 1`!).
      have hbb_pos : 0 < bb := by
        by_contra h0
        have hbb0 : bb = 0 := Nat.eq_zero_of_not_pos h0
        by_cases hba0 : ba = 0
        · exact hboth0 ⟨hba0, hbb0⟩
        · exact hno ⟨hab, Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hba0, hbb0⟩))⟩
      have hba_gt : bb < ba := by
        have hba_pos : 0 < ba := by
          by_contra h0; exact hno ⟨hab, Or.inr (Or.inl ⟨Nat.eq_zero_of_not_pos h0, hbb_pos⟩)⟩
        by_contra hle; exact hno ⟨hab, Or.inr (Or.inr (Or.inr ⟨hba_pos, hbb_pos, Nat.le_of_not_lt hle⟩))⟩
      let V₀ : Finset (Fin n) := Finset.univ.filter fun i => i.val / m = 0
      let Vb : Finset (Fin n) := Finset.univ.filter fun i => i.val / m = bb
      have hV₀_card : V₀.card = m := by
        have hbij : V₀.card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            have hd := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr ((Nat.div_eq_zero_iff.mp hd).resolve_left (by omega))
          · intro i _ j _ h; exact Fin.ext h
          · intro r hr
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.div_eq_of_lt hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hVb_card : Vb.card = m := by
        have hbound : (bb + 1) * m ≤ n := by
          have ha_lt : a.val < n := a.isLt
          have h1 : ba * m ≤ a.val := by rw [mul_comm]; exact Nat.mul_div_le a.val m
          have h2 : (bb + 1) * m ≤ ba * m := Nat.mul_le_mul_right m hba_gt
          omega
        have hbij : Vb.card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.val - bb * m) ?_ ?_ ?_
          · intro i hi
            have hd : i.val / m = bb := (Finset.mem_filter.mp hi).2
            have h1 := Nat.div_add_mod i.val m; rw [hd, mul_comm] at h1
            have h2 := Nat.mod_lt i.val (show 0 < m by omega)
            rw [Finset.mem_range]; omega
          · intro i hi j hj heq
            have hdi : i.val / m = bb := (Finset.mem_filter.mp hi).2
            have hdj : j.val / m = bb := (Finset.mem_filter.mp hj).2
            have h1 := Nat.div_add_mod i.val m; rw [hdi, mul_comm] at h1
            have h2 := Nat.div_add_mod j.val m; rw [hdj, mul_comm] at h2
            exact Fin.ext (by omega)
          · intro r hr
            have hr' := Finset.mem_range.mp hr
            refine ⟨⟨bb * m + r, by nlinarith only [hr', hbound]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            have : (bb * m + r) / m = bb + r / m := by
              rw [add_comm, Nat.add_mul_div_right _ _ (by omega)]; omega
            rw [this, Nat.div_eq_of_lt hr', add_zero]
        rw [hbij, Finset.card_range]
      have hd0b : Disjoint V₀ Vb := by
        rw [Finset.disjoint_left]; intro x hx0 hxb
        have h1 := (Finset.mem_filter.mp hx0).2
        have h2 := (Finset.mem_filter.mp hxb).2; omega
      have ha_not : a ∉ V₀ ∪ Vb := by
        simp only [V₀, Vb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      let U : Finset (Fin n) := insert a (V₀ ∪ Vb)
      have hUcard : k + 1 ≤ U.card := by
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hd0b, hV₀_card, hVb_card]; omega
      -- Show `U` is `k`-strongly connected in `D' := addArc (duDigraph k n) a b hab`!
      let D' := addArc (duDigraph k n) a b hab
      refine ⟨U, hUcard, fun S hS hScard => ?_⟩
      have hUS_ne : (U \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      refine ⟨hUS_ne, fun u hu v hv => ?_⟩
      by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      -- Helper: any `x ∈ U \ S` in `V₀` has bidirectional arcs with every `y ∈ U \ S` outside `V₀`!
      have hadj0 : ∀ x ∈ U \ S, x ∈ V₀ → ∀ y ∈ U \ S, y ∉ V₀ → D'.adj x y ∧ D'.adj y x := by
        intro x _ hx0 y _ hy0
        have hxd : x.val / (k - 1) = 0 := (Finset.mem_filter.mp hx0).2
        have hyd : y.val / (k - 1) ≠ 0 := fun h => hy0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hxy : x ≠ y := fun h => hyd (h ▸ hxd)
        exact ⟨Or.inl ⟨hxy, Or.inr (Or.inl ⟨hxd, Nat.pos_of_ne_zero hyd⟩)⟩,
          Or.inl ⟨hxy.symm, Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hyd, hxd⟩))⟩⟩
      -- Case A: Some `w ∈ V₀ \ S` survives!
      by_cases hw0 : ∃ w ∈ U \ S, w ∈ V₀
      · obtain ⟨w, hwUS, hwV0⟩ := hw0
        -- Every `x ∈ U \ S` not in `V₀` reaches `w` and is reached by `w`!
        -- And since `|S| < k = m + 1`, `S` cannot contain ALL of `Vb ∪ {a}` (size `m + 1`),
        -- so some `z ∈ (Vb ∪ {a}) \ S` survives (`z ∉ V₀`)!
        have hz_ex : ∃ z ∈ U \ S, z ∉ V₀ := by
          by_contra hnone; push Not at hnone
          have hsub : U \ S ⊆ V₀ := fun x hx => hnone x hx
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_sdiff_add_card_eq_card hS
          rw [hV₀_card] at h1
          have hUc : U.card = 2 * m + 1 := by
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_union_of_disjoint hd0b, hV₀_card, hVb_card]; omega
          omega
        obtain ⟨z, hzUS, hznot0⟩ := hz_ex
        -- Every vertex `x ∈ U \ S` reaches `w` and is reached by `w` in at most 2 steps (via `z` if `x ∈ V₀`)!
        have hto_w : ∀ x ∈ U \ S, ReachIn D' (U \ S) x w := by
          intro x hx
          by_cases hx0 : x ∈ V₀
          · have hxz := (hadj0 x hx hx0 z hzUS hznot0).1
            have hzw := (hadj0 w hwUS hwV0 z hzUS hznot0).2
            exact (Relation.ReflTransGen.single ⟨hx, hzUS, hxz⟩).tail ⟨hzUS, hwUS, hzw⟩
          · exact Relation.ReflTransGen.single ⟨hx, hwUS, (hadj0 w hwUS hwV0 x hx hx0).2⟩
        have hfrom_w : ∀ y ∈ U \ S, ReachIn D' (U \ S) w y := by
          intro y hy
          by_cases hy0 : y ∈ V₀
          · have hwz := (hadj0 w hwUS hwV0 z hzUS hznot0).1
            have hzy := (hadj0 y hy hy0 z hzUS hznot0).2
            exact (Relation.ReflTransGen.single ⟨hwUS, hzUS, hwz⟩).tail ⟨hzUS, hy, hzy⟩
          · exact Relation.ReflTransGen.single ⟨hwUS, hy, (hadj0 w hwUS hwV0 y hy hy0).1⟩
        exact (hto_w u hu).trans (hfrom_w v hv)
      · -- Case B: `V₀ ⊆ S`! Since `|V₀| = m` and `|S| ≤ m`, we MUST have `S = V₀`,
        -- so `U \ S = insert a Vb`, and `b ∈ Vb` has BOTH `(b, a)` (from `D`) and `(a, b)` (added arc),
        -- while `Vb` is complete!
        push Not at hw0
        have hV₀_sub_S : V₀ ⊆ S := by
          intro x hx
          by_contra hxnot
          exact hw0 x (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hx), hxnot⟩) hx
        have hS_eq : S = V₀ := (Finset.eq_of_subset_of_card_le hV₀_sub_S (by rw [hV₀_card]; omega)).symm
        have hbUS : b ∈ U \ S := by
          rw [hS_eq, Finset.mem_sdiff]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)), ?_⟩
          intro hb0; have := (Finset.mem_filter.mp hb0).2; omega
        have hmem_Vb_or_a : ∀ x ∈ U \ S, x = a ∨ x ∈ Vb := by
          intro x hx
          rw [hS_eq, Finset.mem_sdiff] at hx
          rcases Finset.mem_insert.mp hx.1 with rfl | h
          · exact Or.inl rfl
          · rcases Finset.mem_union.mp h with h0 | hb
            · exact absurd h0 hx.2
            · exact Or.inr hb
        have hto_b : ∀ x ∈ U \ S, ReachIn D' (U \ S) x b := by
          intro x hx
          by_cases hxb : x = b
          · subst hxb; exact Relation.ReflTransGen.refl
          rcases hmem_Vb_or_a x hx with rfl | hxVb
          · exact Relation.ReflTransGen.single ⟨hx, hbUS, Or.inr ⟨rfl, rfl⟩⟩
          · have hxd : x.val / (k - 1) = bb := (Finset.mem_filter.mp hxVb).2
            dsimp only [bb, m] at hxd hbb_pos
            exact Relation.ReflTransGen.single ⟨hx, hbUS, Or.inl ⟨hxb, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩⟩
        have hfrom_b : ∀ y ∈ U \ S, ReachIn D' (U \ S) b y := by
          intro y hy
          by_cases hby : b = y
          · subst hby; exact Relation.ReflTransGen.refl
          rcases hmem_Vb_or_a y hy with rfl | hyVb
          · dsimp only [ba, bb, m] at hbb_pos hba_gt
            exact Relation.ReflTransGen.single ⟨hbUS, hy, Or.inl ⟨hby, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩⟩
          · have hyd : y.val / (k - 1) = bb := (Finset.mem_filter.mp hyVb).2
            dsimp only [bb, m] at hyd hbb_pos
            exact Relation.ReflTransGen.single ⟨hbUS, hy, Or.inl ⟨hby, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩⟩
        exact (hto_b u hu).trans (hfrom_b v hv)

private lemma duDigraph_arcSet_card (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * (k - 1) ≤ n) :
    2 * (arcSet (duDigraph k n)).card + (n % (k - 1)) * (k - 1 - n % (k - 1)) =
      (3 * k - 4) * (n - k + 1) + n * (n - 1) := by
  classical
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  set t := n / m
  set r := n % m
  have hdiv : t * m + r = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  have hr_lt : r < m := Nat.mod_lt n (by omega)
  have ht2 : 2 ≤ t := by
    have : 2 * m ≤ t * m + r := by omega
    nlinarith only [this, hr_lt, hm1]
  -- Count `2 * |A(duDigraph k n)| = |A| + |A^rev|` by partitioning `univ.offDiag` into:
  -- 1. Pairs where BOTH arcs `(i, j)` and `(j, i)` are present (bidirectional):
  --    - `{0} ↔ {≥ 1}`: `2 * m * (n - m)` ordered pairs (each counted twice in `2*|A|`, vs once in `offDiag` -> +1 each!)
  --    - Same block `b ≥ 1`: `(t - 1) * m * (m - 1) + r * (r - 1)` ordered pairs!
  -- 2. Pairs where EXACTLY ONE of `(i, j)` and `(j, i)` is present (unidirectional):
  --    - Same block `0`: `m * (m - 1)` ordered pairs (half in `A`)
  --    - Different blocks `1 ≤ bi ≠ bj`: remaining ordered pairs (half in `A`).
  -- Directly: for EVERY ordered pair `(i, j) ∈ univ.offDiag`, `(i, j) ∈ A ∨ (j, i) ∈ A`!
  -- Therefore `|A| + |A^rev| = |univ.offDiag| + |A ∩ A^rev|`, i.e.,
  -- `2 * |A| = n * (n - 1) + |Bidir|`!!
  let A := arcSet (duDigraph k n)
  let Bidir : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag.filter fun p =>
    (duDigraph k n).adj p.1 p.2 ∧ (duDigraph k n).adj p.2 p.1
  let Arev : Finset (Fin n × Fin n) := A.image Prod.swap
  have hArev_card : Arev.card = A.card := Finset.card_image_of_injective A Prod.swap_injective
  have hunion : A ∪ Arev = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [A, Arev, Finset.mem_union, Finset.mem_image, mem_arcSet, duDigraph,
      Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (⟨hij, _⟩ | ⟨a, b, ⟨hab, _⟩, rfl, rfl⟩)
      · exact hij
      · exact hab.symm
    · intro hij
      by_cases h0 : i.val / (k - 1) = 0 ∧ j.val / (k - 1) = 0
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact ⟨hij, Or.inl ⟨h0.1, h0.2, h⟩⟩
        · right; exact ⟨j, i, ⟨hij.symm, Or.inl ⟨h0.2, h0.1, h⟩⟩, rfl, rfl⟩
      · by_cases hi0 : i.val / (k - 1) = 0
        · have hjne : j.val / (k - 1) ≠ 0 := fun hj0 => h0 ⟨hi0, hj0⟩
          left; exact ⟨hij, Or.inr (Or.inl ⟨hi0, Nat.pos_of_ne_zero hjne⟩)⟩
        · by_cases hj0 : j.val / (k - 1) = 0
          · left; exact ⟨hij, Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hi0, hj0⟩))⟩
          · rcases le_total (i.val / (k - 1)) (j.val / (k - 1)) with h | h
            · left; exact ⟨hij, Or.inr (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hi0, Nat.pos_of_ne_zero hj0, h⟩))⟩
            · right; exact ⟨j, i, ⟨hij.symm, Or.inr (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hj0, Nat.pos_of_ne_zero hi0, h⟩))⟩, rfl, rfl⟩
  have hinter : A ∩ Arev = Bidir := by
    ext ⟨i, j⟩
    simp only [A, Arev, Bidir, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, mem_arcSet,
      Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨a, b, h2, rfl, rfl⟩⟩
      exact ⟨fun h => (duDigraph k n).loopless a (h ▸ h1), h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, j, i, h2, rfl, rfl⟩
  have h2A : 2 * A.card = n * (n - 1) + Bidir.card := by
    have h1 := Finset.card_union_add_card_inter A Arev
    rw [hunion, hinter, hArev_card, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  -- Now compute `Bidir.card`!
  -- `(i, j) ∈ Bidir` iff `(i ∈ V₀ ∧ j ∉ V₀) ∨ (i ∉ V₀ ∧ j ∈ V₀) ∨ (i ≠ j ∧ 0 < bi ∧ bi = bj)`!
  let V₀ : Finset (Fin n) := Finset.univ.filter fun i => i.val / m = 0
  let W : Finset (Fin n) := Finset.univ.filter fun i => 0 < i.val / m
  let B01 := V₀ ×ˢ W
  let B10 := W ×ˢ V₀
  let Bsame : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag.filter fun p =>
    0 < p.1.val / m ∧ p.1.val / m = p.2.val / m
  have hBidir_eq : Bidir = (B01 ∪ B10) ∪ Bsame := by
    ext ⟨i, j⟩
    dsimp only [Bidir, B01, B10, Bsame, V₀, W]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product,
      Finset.mem_univ, true_and]
    dsimp only [duDigraph]
    constructor
    · rintro ⟨hij, ⟨_, h1⟩, ⟨_, h2⟩⟩
      by_cases hi0 : i.val / (k - 1) = 0
      · by_cases hj0 : j.val / (k - 1) = 0
        · exfalso
          rcases h1 with ⟨_, _, hlt1⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
          · rcases h2 with ⟨_, _, hlt2⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
          · omega
          · omega
          · omega
        · left; left; exact ⟨hi0, Nat.pos_of_ne_zero hj0⟩
      · by_cases hj0 : j.val / (k - 1) = 0
        · left; right; exact ⟨Nat.pos_of_ne_zero hi0, hj0⟩
        · right
          refine ⟨hij, Nat.pos_of_ne_zero hi0, ?_⟩
          rcases h1 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hle1⟩
          · exact absurd h hi0
          · exact absurd h hi0
          · exact absurd h hj0
          · rcases h2 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hle2⟩
            · exact absurd h hj0
            · exact absurd h hj0
            · exact absurd h hi0
            · exact le_antisymm hle1 hle2
    · rintro ((⟨hi0, hjpos⟩ | ⟨hipos, hj0⟩) | ⟨hij, hipos, heq⟩)
      · have hij : i ≠ j := fun h => by rw [h] at hi0; omega
        exact ⟨hij, ⟨hij, Or.inr (Or.inl ⟨hi0, hjpos⟩)⟩, ⟨hij.symm, Or.inr (Or.inr (Or.inl ⟨hjpos, hi0⟩))⟩⟩
      · have hij : i ≠ j := fun h => by rw [h] at hipos; omega
        exact ⟨hij, ⟨hij, Or.inr (Or.inr (Or.inl ⟨hipos, hj0⟩))⟩, ⟨hij.symm, Or.inr (Or.inl ⟨hj0, hipos⟩)⟩⟩
      · exact ⟨hij, ⟨hij, Or.inr (Or.inr (Or.inr ⟨hipos, heq ▸ hipos, le_of_eq heq⟩))⟩,
          ⟨hij.symm, Or.inr (Or.inr (Or.inr ⟨heq ▸ hipos, hipos, le_of_eq heq.symm⟩))⟩⟩
  have hd01_10 : Disjoint B01 B10 := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    simp only [B01, B10, V₀, W, Finset.mem_product, Finset.mem_filter] at h1 h2; omega
  have hd_same : Disjoint (B01 ∪ B10) Bsame := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    simp only [B01, B10, Bsame, V₀, W, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hV₀_card : V₀.card = m := by
    have hbij : V₀.card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr ((Nat.div_eq_zero_iff.mp (Finset.mem_filter.mp hi).2).resolve_left (by omega))
      · intro i _ j _ h; exact Fin.ext h
      · intro x hx; have hx' := Finset.mem_range.mp hx
        exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.div_eq_of_lt hx'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hW_card : W.card = n - m := by
    have hdisj : Disjoint V₀ W := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [V₀, W, Finset.mem_filter] at h1 h2; omega
    have hun : V₀ ∪ W = Finset.univ := by
      ext x; simp only [V₀, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.eq_zero_or_pos (x.val / m)
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, hV₀_card, Finset.card_univ, Fintype.card_fin] at this
    omega
  -- Compute `Bsame.card = ∑ b ∈ Finset.Ico 1 (t + 1), (blk b).card * ((blk b).card - 1)`!
  let blk : ℕ → Finset (Fin n) := fun b => Finset.univ.filter fun i => i.val / m = b
  have hblk_card_mid : ∀ b, 1 ≤ b → b < t → (blk b).card = m := by
    intro b _ hbt
    have hbij : (blk b).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val - b * m) ?_ ?_ ?_
      · intro i hi
        have hd : i.val / m = b := (Finset.mem_filter.mp hi).2
        have h1 := Nat.div_add_mod i.val m; rw [hd, mul_comm] at h1
        have h2 := Nat.mod_lt i.val (show 0 < m by omega)
        rw [Finset.mem_range]; omega
      · intro i hi j hj heq
        have hdi : i.val / m = b := (Finset.mem_filter.mp hi).2
        have hdj : j.val / m = b := (Finset.mem_filter.mp hj).2
        have h1 := Nat.div_add_mod i.val m; rw [hdi, mul_comm] at h1
        have h2 := Nat.div_add_mod j.val m; rw [hdj, mul_comm] at h2
        exact Fin.ext (by omega)
      · intro x hx
        have hx' := Finset.mem_range.mp hx
        have hlt : b * m + x < n := by nlinarith only [hbt, hx', hdiv, hm1]
        refine ⟨⟨b * m + x, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have : (b * m + x) / m = b + x / m := by rw [add_comm, Nat.add_mul_div_right _ _ (by omega)]; omega
        rw [this, Nat.div_eq_of_lt hx', add_zero]
    rw [hbij, Finset.card_range]
  have hblk_card_last : (blk t).card = r := by
    have hbij : (blk t).card = (Finset.range r).card := by
      refine Finset.card_bij (fun i _ => i.val - t * m) ?_ ?_ ?_
      · intro i hi
        have hd : i.val / m = t := (Finset.mem_filter.mp hi).2
        have h1 := Nat.div_add_mod i.val m; rw [hd, mul_comm] at h1
        have h2 := i.isLt
        rw [Finset.mem_range]; omega
      · intro i hi j hj heq
        have hdi : i.val / m = t := (Finset.mem_filter.mp hi).2
        have hdj : j.val / m = t := (Finset.mem_filter.mp hj).2
        have h1 := Nat.div_add_mod i.val m; rw [hdi, mul_comm] at h1
        have h2 := Nat.div_add_mod j.val m; rw [hdj, mul_comm] at h2
        exact Fin.ext (by omega)
      · intro x hx
        have hx' := Finset.mem_range.mp hx
        refine ⟨⟨t * m + x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have : (t * m + x) / m = t + x / m := by rw [add_comm, Nat.add_mul_div_right _ _ (by omega)]; omega
        rw [this, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hbij, Finset.card_range]
  have hBsame_eq : Bsame = (Finset.Ico 1 (t + 1)).biUnion fun b => (blk b).offDiag := by
    ext ⟨i, j⟩
    simp only [Bsame, blk, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hij, hipos, heq⟩
      have hi_le : i.val / m ≤ t := Nat.div_le_div_right (le_of_lt i.isLt)
      exact ⟨i.val / m, ⟨by omega, by omega⟩, rfl, heq.symm, hij⟩
    · rintro ⟨b, ⟨hb1, _⟩, rfl, hjb, hij⟩
      exact ⟨hij, by omega, hjb.symm⟩
  have hBsame_card : Bsame.card = (t - 1) * (m * (m - 1)) + r * (r - 1) := by
    rw [hBsame_eq, Finset.card_biUnion]
    · have hsplit : Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) := by
        ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm2 : m * m - m = m * (m - 1) := by symm; rw [Nat.mul_sub_left_distrib, mul_one]
      have hr2 : r * r - r = r * (r - 1) := by symm; rw [Nat.mul_sub_left_distrib, mul_one]
      have hmid : ∑ b ∈ Finset.Ico 1 t, (blk b).offDiag.card = (t - 1) * (m * (m - 1)) := by
        calc ∑ b ∈ Finset.Ico 1 t, (blk b).offDiag.card
            = ∑ b ∈ Finset.Ico 1 t, m * (m - 1) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              rw [Finset.mem_Ico] at hb
              rw [Finset.offDiag_card, hblk_card_mid b hb.1 hb.2, hm2]
          _ = (Finset.Ico 1 t).card * (m * (m - 1)) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (t - 1) * (m * (m - 1)) := by rw [Nat.card_Ico]
      rw [hmid, Finset.offDiag_card, hblk_card_last, hr2, add_comm]
    · intro b₁ _ b₂ _ hne
      change Disjoint (blk b₁).offDiag (blk b₂).offDiag
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      simp only [blk, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hBidir_card : Bidir.card = 2 * m * (n - m) + (t - 1) * (m * (m - 1)) + r * (r - 1) := by
    rw [hBidir_eq, Finset.card_union_of_disjoint hd_same, Finset.card_union_of_disjoint hd01_10]
    simp only [B01, B10, Finset.card_product, hV₀_card, hW_card, hBsame_card]
    ring
  rw [h2A, hBidir_card]
  have hnm : n - m = n - k + 1 := by omega
  rw [hnm]
  have hr_cases : r = 0 ∨ 1 ≤ r := by omega
  rcases hr_cases with hr0 | hr1
  · rw [hr0, zero_mul, zero_mul, add_zero, add_zero]
    rw [hr0, add_zero] at hdiv
    zify [hk, hm1, show 1 ≤ t by omega, show 1 ≤ n by omega, show k ≤ n by omega,
          show 4 ≤ 3 * k by omega] at hdiv ⊢
    have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
    have hnk_z : (n : ℤ) - (k : ℤ) + 1 = ((t : ℤ) - 1) * (m : ℤ) := by nlinarith only [hdiv, hkm_z]
    nlinarith only [hnk_z, hkm_z]
  · zify [hk, hm1, show 1 ≤ t by omega, hr1, le_of_lt hr_lt, show 1 ≤ n by omega, show k ≤ n by omega,
          show 4 ≤ 3 * k by omega] at hdiv ⊢
    have hkm_z : (k : ℤ) = (m : ℤ) + 1 := by omega
    have hnk_z : (n : ℤ) - (k : ℤ) + 1 = ((t : ℤ) - 1) * (m : ℤ) + (r : ℤ) := by nlinarith only [hdiv, hkm_z]
    nlinarith only [hnk_z, hkm_z]

end ExtremalConstruction

end OMA.P_arxiv_2605_01269

open OMA.S_arxiv_2605_01269 OMA.P_arxiv_2605_01269 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_01269.main := by
  refine ⟨fun k n hk hkn => ⟨sat_lower k n hk hkn,
      ⟨satTree k n, satTree_isSaturated k n hk hkn, satTree_arcSet_card k n hk hkn⟩⟩,
    fun k n hk hn3 D hfree => ex_upper k hk n hn3 D hfree,
    fun k n hk hn2 => ?_⟩
  refine ⟨duDigraph k n, duDigraph_isSaturated k n hk hn2, ?_, ?_⟩
  · have h := duDigraph_arcSet_card k n hk hn2
    omega
  · intro hdvd
    have h := duDigraph_arcSet_card k n hk hn2
    have hr0 : n % (k - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hr0, zero_mul, add_zero] at h
    exact h
