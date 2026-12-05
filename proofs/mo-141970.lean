import OMAStatements.S_mo_141970
import Mathlib

-- Proof: symmetry turns unit column sums into unit row sums; at a minimal coordinate of x the
-- Z-sign pattern gives (A x)_k <= x_k, so A x >= 0 forces x >= 0. Hence A is injective and A⁻¹ >= 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_141970
open OMA.S_mo_141970 Matrix

lemma row_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hS : A.IsSymm)
    (h1 : (fun _ => (1 : ℝ)) ᵥ* A = fun _ => 1) (i : Fin n) : ∑ j, A i j = 1 := by
  have h := congrFun h1 i
  simp only [vecMul, dotProduct, one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (hS.apply i j).symm

lemma nonneg_of_mulVec_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hZ : IsZMatrix A)
    (hrow : ∀ i, ∑ j, A i j = 1) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ (A *ᵥ x) i) :
    ∀ i, 0 ≤ x i := by
  intro i
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hle : (A *ᵥ x) k ≤ x k := by
    calc (A *ᵥ x) k = ∑ j, A k j * x j := rfl
      _ ≤ ∑ j, A k j * x k := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hjk : k = j
          · subst hjk; exact le_refl _
          · have h1 := hZ k j hjk
            have h2 := hk j (Finset.mem_univ j)
            nlinarith
      _ = x k := by rw [← Finset.sum_mul, hrow k, one_mul]
  have h3 := hx k
  have h4 := hk i (Finset.mem_univ i)
  linarith

end OMA.P_mo_141970

open OMA.S_mo_141970 Matrix OMA.P_mo_141970 in
theorem OMA.solution : type_of% @OMA.S_mo_141970.main := by
  intro n A hS hZ h1
  have hrow := row_sum A hS h1
  have hdet : A.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hv0
    funext i
    have a1 := nonneg_of_mulVec_nonneg A hZ hrow v (by intro k; simp [hv]) i
    have a2 := nonneg_of_mulVec_nonneg A hZ hrow (-v)
      (by intro k; simp [Matrix.mulVec_neg, hv]) i
    simp only [Pi.neg_apply, Pi.zero_apply] at a2 ⊢
    linarith
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdu
  refine ⟨hZ, hU, ?_⟩
  intro i j
  have key := nonneg_of_mulVec_nonneg A hZ hrow (A⁻¹ *ᵥ Pi.single j 1) (by
      intro k
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdu, Matrix.one_mulVec]
      by_cases h : k = j
      · subst h; simp
      · simp [h]) i
  have e : (A⁻¹ *ᵥ Pi.single j 1) i = A⁻¹ i j := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e] at key
  exact key
