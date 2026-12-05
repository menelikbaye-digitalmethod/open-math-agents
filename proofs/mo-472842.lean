import OMAStatements.S_mo_472842
import Mathlib

namespace OMA.Mo472842Proof

open Matrix

theorem eig_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hAA : A * A = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (j : Fin n) :
    hA.eigenvalues j ^ 2 = n := by
  set v := (hA.eigenvectorBasis j).ofLp with hv
  have h1 : A *ᵥ v = hA.eigenvalues j • v := hA.mulVec_eigenvectorBasis j
  have h2 : A *ᵥ (A *ᵥ v) = (n : ℝ) • v := by
    rw [mulVec_mulVec, hAA, smul_mulVec, one_mulVec]
  rw [h1, mulVec_smul, h1, smul_smul] at h2
  have hne : v ≠ 0 := by
    intro h0
    have := (hA.eigenvectorBasis.orthonormal).ne_zero j
    apply this
    have : (hA.eigenvectorBasis j) = WithLp.toLp 2 v := rfl
    rw [this, h0]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext hcon)
  have := congrFun h2 k
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have := mul_right_cancel₀ hk this
  rw [← this]
  ring

theorem key {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hmul : H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) (hsym : Hᵀ = H) :
    ∃ e : ℤ, ((H.trace : ℤ) : ℝ) = (e : ℝ) * Real.sqrt n ∧ e ≡ (n : ℤ) [ZMOD 2] := by
  rw [hsym] at hmul
  set A : Matrix (Fin n) (Fin n) ℝ := H.map (Int.castRingHom ℝ) with hAdef
  have hA : A.IsHermitian := by
    ext i j
    have := congrFun (congrFun hsym i) j
    simp only [transpose_apply] at this
    simp [A, conjTranspose_apply, this]
  have hAA : A * A = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hAdef, ← Matrix.map_mul, hmul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have htr : ((H.trace : ℤ) : ℝ) = A.trace := by
    simp [Matrix.trace, A]
  have hsq := eig_sq A hA hAA
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl : ∀ j, hA.eigenvalues j = ((if 0 ≤ hA.eigenvalues j then (1 : ℤ) else -1 : ℤ) : ℝ) *
      Real.sqrt n := by
    intro j
    have habs : |hA.eigenvalues j| = Real.sqrt n := by
      rw [← hsq j, Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h] at habs
      simp [habs]
    · rw [abs_of_neg (lt_of_not_ge h)] at habs
      push_cast
      linarith
  refine ⟨∑ j, (if 0 ≤ hA.eigenvalues j then (1 : ℤ) else -1), ?_, ?_⟩
  · rw [htr, hA.trace_eq_sum_eigenvalues, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact hl j
  · rw [Int.modEq_iff_dvd]
    have hn : (n : ℤ) = ∑ _j : Fin n, (1 : ℤ) := by simp
    rw [hn, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    split_ifs <;> norm_num

theorem tr_bound {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hpm : ∀ i j, H i j = 1 ∨ H i j = -1) :
    |H.trace| ≤ n := by
  unfold Matrix.trace
  calc |∑ i, H.diag i| ≤ ∑ i, |H.diag i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin n, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hpm i i with h | h <;> simp [Matrix.diag, h]
    _ = n := by simp

end OMA.Mo472842Proof

theorem OMA.solution : type_of% @OMA.S_mo_472842.main := by
  intro n H hpm hmul hsym
  obtain ⟨e, he, hmod⟩ := OMA.Mo472842Proof.key H hmul hsym
  have hsq : H.trace ^ 2 = e ^ 2 * n := by
    have : ((H.trace : ℤ) : ℝ) ^ 2 = (e : ℝ) ^ 2 * n := by
      rw [he, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast this
  refine ⟨?_, ⟨e, hsq, hmod⟩, OMA.Mo472842Proof.tr_bound H hpm⟩
  intro hns
  by_contra ht
  have he0 : e ≠ 0 := by
    rintro rfl
    apply ht
    simpa using hsq
  have hdvd : e ∣ H.trace := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨n, hsq⟩
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, mul_pow] at hsq
  have hcn : c ^ 2 = (n : ℤ) := by
    have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he0
    exact mul_left_cancel₀ he2 hsq
  apply hns
  refine ⟨c.natAbs, ?_⟩
  have : ((c.natAbs * c.natAbs : ℕ) : ℤ) = n := by
    rw [Int.natAbs_mul_self, ← hcn]
    ring
  exact_mod_cast this.symm
