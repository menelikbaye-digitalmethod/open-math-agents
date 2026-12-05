import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3
import Mathlib

/-!
# Matchings among edges in no triangle

Erdős 151, four-clique-free variant. For two disjoint independent sets A and B,
use as neighbours of a in A the vertices of B joined to a by an edge lying in
no triangle of the ambient graph. In a counterexample these neighbours satisfy
a Hall inequality with defect H(n)-1-|B|. It yields a matching of size at
least |A|+|B|-H(n)+1 whenever the two sets together have size at least H(n).
For a proper eight-colouring, pair the colour classes in four blocks. The
four matchings are vertex-disjoint, so their union has at least
n-4(H(n)-1) edges. The Hall step is proved below for any finite set system.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1

/-- Finite Hall marriage theorem with a defect d. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (A B : Finset (Fin n)) (N : Fin n → Finset (Fin n)),
    (∀ a ∈ A, N a ⊆ B) →
    (∀ S ⊆ A, S.card ≤ (S.biUnion N).card + d) →
    ∃ (M : Finset (Fin n)) (f : Fin n → Fin n),
      M ⊆ A ∧ A.card ≤ M.card + d ∧ Set.InjOn f (M : Set (Fin n)) ∧ ∀ a ∈ M, f a ∈ N a

/-- In a remaining counterexample candidate, any two disjoint independent
sets of total size at least H(n) require distinct bare edges between them. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let b := (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)).card
    (∀ q : ℕ, 2 ≤ q → G.Colorable q →
      (q - 1) * n ≤ q.choose 2 * (Erdos151.H n - 1) + b) →
    (G.Colorable 8 → 28 ≤ b) →
    (∀ A B : Finset (Fin n), Disjoint A B → G.IsIndepSet (A : Set (Fin n)) →
      G.IsIndepSet (B : Set (Fin n)) → Erdos151.H n ≤ A.card + B.card →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n), M ⊆ A ∧
        A.card + B.card < Erdos151.H n + M.card ∧ Set.InjOn f (M : Set (Fin n)) ∧
        ∀ a ∈ M, f a ∈ B ∧ G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n


/-- Give every left vertex the same extra d neighbors, apply Hall, and discard
the vertices assigned to those extra neighbors. -/
theorem hall_with_defect : H1 := by
  classical
  intro n d A B N _ hdef
  let e : A ↪ Fin n := Function.Embedding.subtype _
  let expanded (a : A) : Finset (Fin n ⊕ Fin d) := (N a.val).disjSum univ
  have full (S : Finset A) : S.card ≤ (S.biUnion expanded).card := by
    by_cases hempty : S = ∅
    · simp [hempty]
    obtain ⟨a₀, ha₀⟩ := nonempty_iff_ne_empty.mpr hempty
    let T := S.map e
    have hT : T ⊆ A := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_map.mp hv
      exact a.property
    have heq : S.biUnion expanded = (T.biUnion N).disjSum (univ : Finset (Fin d)) := by
      ext u
      rcases u with p | q
      · simp only [mem_biUnion, expanded, inl_mem_disjSum]
        constructor
        · rintro ⟨a, ha, hp⟩
          exact ⟨a.val, mem_map.mpr ⟨a, ha, rfl⟩, hp⟩
        · rintro ⟨v, hv, hp⟩
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
          exact ⟨a, ha, hp⟩
      · simp only [mem_biUnion, expanded, inr_mem_disjSum, mem_univ, and_true, iff_true]
        exact ⟨a₀, ha₀⟩
    rw [heq, card_disjSum, card_univ, Fintype.card_fin]
    simpa [T] using hdef T hT
  obtain ⟨g, hg, permitted⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective expanded).mp full
  let C : Finset A := univ.filter (fun a => ∃ p : Fin n, g a = Sum.inl p)
  let f (v : Fin n) := if hv : v ∈ A then (g ⟨v, hv⟩).elim id (fun _ => v) else v
  have picked (a : A) (ha : a ∈ C) : g a = Sum.inl (f a.val) := by
    obtain ⟨p, hp⟩ := (mem_filter.mp ha).2
    simp [f, a.property, hp]
  have dummy : Cᶜ.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    cases h : g a with
    | inl p => exact False.elim ((mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _, p, h⟩))
    | inr q => exact mem_image.mpr ⟨q, mem_univ _, rfl⟩
  have dummyBound := card_le_card dummy
  rw [card_image_of_injective _ hg, card_image_of_injective _ Sum.inr_injective,
    card_compl, card_univ, Fintype.card_fin, Fintype.card_coe] at dummyBound
  have size : A.card ≤ (C.map e).card + d := by
    rw [card_map]
    omega
  refine ⟨C.map e, f, ?_, size, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, _, rfl⟩ := mem_map.mp hv
    exact a.property
  · intro v hv w hw heq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
    exact congrArg e (hg ((picked a ha).trans ((congrArg Sum.inl heq).trans (picked b hb).symm)))
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    have h := permitted a
    rw [picked a ha] at h
    exact inl_mem_disjSum.mp h


/-- The union of two independent sets contains no entire nontrivial maximal
clique when every edge between them lies in an ambient triangle. -/
private theorem free_pair {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hs : G.IsIndepSet (S : Set (Fin n))) (ht : G.IsIndepSet (T : Set (Fin n)))
    (hedge : ∀ a ∈ S, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z) :
    G.cliqueTransversalNumber ≤ n - (S ∪ T).card := by
  classical
  have cover : G.IsCliqueTransversal (S ∪ T)ᶜ := by
    intro K hK
    by_contra! bad
    have inside {w} (hw : w ∈ K) : w ∈ S ∨ w ∈ T :=
      mem_union.mp (by simpa only [mem_compl, not_not] using bad w hw)
    obtain ⟨maximal, size⟩ := hK
    have within (D : Finset (Fin n)) (ind : G.IsIndepSet (D : Set (Fin n)))
        {a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) (had : a ∈ D) (hbd : b ∈ D) : a = b := by
      by_contra ne
      exact (ind had hbd ne) (maximal.prop ha hb ne)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp size
    have ends : ∃ a ∈ K, ∃ b ∈ K, a ∈ S ∧ b ∈ T ∧ G.Adj a b := by
      rcases inside hx with xs | xt <;> rcases inside hy with ys | yt
      · exact False.elim (hxy (within S hs hx hy xs ys))
      · exact ⟨x, hx, y, hy, xs, yt, maximal.prop hx hy hxy⟩
      · exact ⟨y, hy, x, hx, ys, xt, maximal.prop hy hx hxy.symm⟩
      · exact False.elim (hxy (within T ht hx hy xt yt))
    obtain ⟨a, ha, b, hb, has, hbt, hab⟩ := ends
    have only_two {w} (hw : w ∈ K) : w = a ∨ w = b :=
      (inside hw).imp (within S hs hw ha · has) (within T ht hw hb · hbt)
    obtain ⟨z, haz, hbz⟩ := hedge a has b hbt hab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert, isClique_insert]
      refine ⟨maximal.prop, ?_⟩
      intro w hw _
      rcases only_two hw with rfl | rfl
      · exact haz.symm
      · exact hbz.symm
    have hzK := (maximal.le_of_ge hcl (subset_insert z K)) (mem_insert_self z K)
    rcases only_two hzK with rfl | rfl
    · exact G.irrefl haz
    · exact G.irrefl hbz
  have hτ : G.cliqueTransversalNumber ≤ ((S ∪ T)ᶜ).card := Nat.sInf_le ⟨_, cover, rfl⟩
  simpa only [card_compl, Fintype.card_fin] using hτ

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H3 := by
  classical
  intro hHall residual n hn G hK hdeg hbook countBare density eight
  by_contra fail
  apply fail
  apply residual n hn G hK hdeg hbook density eight
  intro A B hdis hA hB hsize
  let N (a : Fin n) := B.filter (fun b => G.Adj a b ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj b z)
  have subs (a : Fin n) : N a ⊆ B := filter_subset _ _
  have coverBound (S : Finset (Fin n)) (hS : S ⊆ A) :
      S.card + B.card < Erdos151.H n + (S.biUnion N).card := by
    let T := B \ S.biUnion N
    have tB : T ⊆ B := sdiff_subset
    have subB : S.biUnion N ⊆ B := by
      intro x hx
      obtain ⟨a, _, h⟩ := mem_biUnion.mp hx
      exact subs a h
    have separated : Disjoint S T := Finset.disjoint_left.mpr (fun x hx ht =>
      Finset.disjoint_left.mp hdis (hS hx) (tB ht))
    have edge (a) (ha : a ∈ S) (b) (hb : b ∈ T) (hab : G.Adj a b) :
        ∃ z, G.Adj a z ∧ G.Adj b z := by
      by_contra missing
      exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨tB hb, hab, missing⟩⟩)
    have hτ := free_pair G S T (fun ⦃_x⦄ hx ⦃_y⦄ hy hne => hA (hS hx) (hS hy) hne) (fun ⦃_x⦄ hx ⦃_y⦄ hy hne => hB (tB hx) (tB hy) hne) edge
    have hcard : (S ∪ T).card < Erdos151.H n := by
      by_contra! h
      exact fail (hτ.trans (Nat.sub_le_sub_left h n))
    rw [card_union_of_disjoint separated] at hcard
    have ht : T.card = B.card - (S.biUnion N).card := card_sdiff_of_subset subB
    have hle := card_le_card subB
    omega
  have smallB := coverBound ∅ (empty_subset _)
  simp at smallB
  let d := Erdos151.H n - 1 - B.card
  have hall (S) (hs : S ⊆ A) : S.card ≤ (S.biUnion N).card + d := by
    have := coverBound S hs
    dsimp [d]
    omega
  obtain ⟨M, f, hM, hcard, hinj, hadj⟩ := hHall n d A B N (fun a _ => subs a) hall
  refine ⟨M, f, hM, ?_, hinj, fun a ha => mem_filter.mp (hadj a ha)⟩
  dsimp [d] at hcard
  omega


/-- The Hall step has been discharged in this file. -/
theorem of_matching_case : H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H3 :=
  main hall_with_defect

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1
