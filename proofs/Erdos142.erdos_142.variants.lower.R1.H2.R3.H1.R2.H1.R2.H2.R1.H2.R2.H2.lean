import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# A set with no k-term progression in {0, ..., N-1} has at most r_k(N) elements

Step H2 of reduction R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R2 of Erdős 142 (reduction by @SSmurf): for k >
1, every A ⊆ range N containing no a + i d, i < k, with d > 0 has |A| ≤ r_k(N). Elementary.

Proof. shift A up by 1 to a subset of [1, N] of the same size; a progression in the shifted set
shifts back to one in A, so the shifted set is progression-free (lemma xl.Dp) and has at most
r_k(N) elements by the definition of r_k (lemmas le_r, range_le_r).
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). The lemma le_r after it is from my earlier filings.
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

/-- A subset of {0, ..., N-1} with no k-term progression has at most r_k(N) elements. -/
theorem range_le_r (k N : ℕ) (hk : 2 ≤ k) (A : Finset ℕ) (hA : A ⊆ Finset.range N)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) : A.card ≤ r k N := by
  have hinj : Function.Injective (fun j : ℕ => j + 1) := fun x y h => Nat.succ.inj h
  rw [← Finset.card_image_of_injective A hinj]
  apply le_r k N
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have h1 := Finset.mem_range.mp (hA hj)
    show j + 1 ∈ Finset.Icc 1 N
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [xl.Dp hk]
    intro b e he hall
    apply hno
    refine ⟨b - 1, e, he, fun i hi => ?_⟩
    obtain ⟨j0, hj0, e0⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall 0 (by omega)))
    have e0' : j0 + 1 = b + 0 * e := e0
    obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall i hi))
    have ej' : j + 1 = b + i * e := ej
    have e3 : b - 1 + i * e = j := by omega
    rw [e3]
    exact hj

end OMADel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro k N hk A hA hno
  exact OMADel.range_le_r k N hk A hA hno
