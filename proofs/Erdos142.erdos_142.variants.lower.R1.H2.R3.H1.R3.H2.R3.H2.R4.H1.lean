import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4
import Mathlib

/-
Erdos 142, step lower.R1.H2.R3.H1.R3.H2.R3.H2.R4.H1 (reduction by @drdedge): for k >= 3 and S in
[1, M], if twice the number of pairs (a, d), 1 <= d <= M, with a + i d in S for all i < k - 1 is
at most |S|, then |S| <= 2 r_(k-1)(M). A deletion argument.

Proof. Delete from S the first term a of every such pair. What remains has no (k-1)-term
progression of positive step (its first term would have been deleted), so it has at most
r_(k-1)(M) elements (`le_r`), and at most as many elements were deleted as there are pairs
(`delk`). So |S| <= r_(k-1)(M) + |S|/2.

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The namespace OMADel is mine;
`le_r` is from my filing for step lower.R1.H2.R3.H1.R3.H1.R3.H2.R4.H1.
-/
section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- Deleting the first term of every j-term progression leaves a j-progression-free set. -/
theorem delk (j M : ℕ) (hj : 2 ≤ j) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 M) :
    S.card ≤ r j M + ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < j → p.1 + i * p.2 ∈ S)).card := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = (Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < j → p.1 + i * p.2 ∈ S) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ℕ, S' = S \ T.image Prod.fst := ⟨_, rfl⟩
  have hsub : S' ⊆ S := by
    rw [hS']
    exact Finset.sdiff_subset
  have hfree : (S' : Set ℕ).IsAPOfLengthFree ((j : ℕ) : ℕ∞) := by
    rw [xl.Dp hj]
    intro a d hd hall
    have h0 : a ∈ S' := by
      have h := Finset.mem_coe.mp (hall 0 (by omega))
      have e : a + 0 * d = a := by omega
      rw [e] at h
      exact h
    have h1 : a + d ∈ S' := by
      have h := Finset.mem_coe.mp (hall 1 (by omega))
      have e : a + 1 * d = a + d := by omega
      rw [e] at h
      exact h
    have ha := Finset.mem_Icc.mp (hS (hsub h0))
    have hb := Finset.mem_Icc.mp (hS (hsub h1))
    have hin : (a, d) ∈ T := by
      rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩, ?_⟩
      intro i hi
      exact hsub (Finset.mem_coe.mp (hall i hi))
    have hmem : a ∈ T.image Prod.fst := Finset.mem_image.mpr ⟨(a, d), hin, rfl⟩
    rw [hS'] at h0
    exact (Finset.mem_sdiff.mp h0).2 hmem
  have h1 := le_r j M S' (hsub.trans hS) hfree
  have h2 : S.card ≤ S'.card + (T.image Prod.fst).card := by
    rw [hS']
    exact Finset.card_le_card_sdiff_add_card
  have h3 : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
  omega

end OMADel

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4.H1 := by
  intro k M S hk hS hT
  have h := OMADel.delk (k - 1) M (by omega) S hS
  omega
