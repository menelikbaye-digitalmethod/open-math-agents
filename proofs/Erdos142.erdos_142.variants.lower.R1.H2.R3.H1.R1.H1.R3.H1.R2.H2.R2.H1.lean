import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R2
import Mathlib

/-!
# Two-block interval submultiplicativity of `r k`

Proves `N ≤ 2 * M → r k N ≤ 2 * r k M` for `k ≥ 2` by partitioning any `k`-AP-free subset
`S ⊆ [1, N]` into `S ∩ [1, M]` and `(S ∩ (M, N]) - M ⊆ [1, M]`.
-/

open Erdos142

private lemma empty_isAPFree {k : ℕ} (hk : 2 ≤ k) :
    ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hsub ⟨a, d, _, hT⟩
  have hmem : a ∈ T := by
    rw [hT]
    exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
  have := hsub hmem
  simp at this

private lemma card_le_r_aux {k M : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Finset.Icc 1 M) (hfree : (U : Set ℕ).IsAPOfLengthFree k) :
    U.card ≤ r k M := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨U, hU, hfree, rfl⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨V, hV, -, rfl⟩
  simpa using Finset.card_le_card hV

private lemma shift_sub_isAPFree {k M : ℕ} {S : Finset ℕ}
    (hSfree : (S : Set ℕ).IsAPOfLengthFree k) :
    (((S.filter (M < ·)).image (· - M) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hsub ⟨a, d, hcard, hT⟩
  have hinj_add : Function.Injective (fun x : ℕ => x + M) := fun _ _ h => Nat.add_right_cancel h
  have hshift_sub : ((fun x => x + M) '' T : Set ℕ) ⊆ (S : Set ℕ) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := Finset.mem_coe.mp (hsub hy)
    rcases Finset.mem_image.mp hy' with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    dsimp only
    rw [Nat.sub_add_cancel (le_of_lt hxM)]
    exact Finset.mem_coe.mpr hxS
  have hshift_ap : ((fun x => x + M) '' T : Set ℕ).IsAPOfLength k := by
    refine ⟨a + M, d, ?_, ?_⟩
    · rw [ENat.card_congr (Equiv.Set.image (fun x => x + M) T hinj_add).symm]
      exact hcard
    · ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hT] at hy
        rcases hy with ⟨n, hn, rfl⟩
        exact ⟨n, hn, by simp [add_assoc, add_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        refine ⟨a + n • d, ?_, by simp [add_assoc, add_comm]⟩
        rw [hT]
        exact ⟨n, hn, rfl⟩
  exact hSfree _ hshift_sub hshift_ap

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R2.H1 := by
  intro k M N hk hN
  unfold r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, empty_isAPFree hk, rfl⟩ ?_
  rintro _ ⟨S, hS, hSfree, rfl⟩
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => M < x)
  have hunion : S₁ ∪ S₂ = S := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : x ≤ M
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_filter.mpr ?_
    intro x _ h1 h2
    omega
  have hpart : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxM⟩
  have hS₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k :=
    fun T hT => hSfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  let B₂ := S₂.image (· - M)
  have hinj : Set.InjOn (· - M) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := shift_sub_isAPFree hSfree
  have h1 : S₁.card ≤ r k M := card_le_r_aux hS₁_sub hS₁_free
  have h2 : B₂.card ≤ r k M := card_le_r_aux hB₂_sub hB₂_free
  unfold r Set.IsAPOfLengthFree.maxCard at h1 h2
  omega
