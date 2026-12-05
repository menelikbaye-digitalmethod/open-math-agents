import OMAStatements.S_mo_309863
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_309863.main := by
  intro T L E D f k μ M R w hE hD hi ho
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hsum : ∑ j ∈ Finset.range (k + 1), w j = 1 := by
    have h := add_pow (1 : ℝ) 1 k
    simp only [one_pow, one_mul] at h
    dsimp [w]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← h]
    norm_num
  have hex : (R : ℂ) = ∑ j ∈ Finset.range (k + 1), (w j : ℂ) * M j := by
    dsimp [R]
    rw [← integral_complex_ofReal]
    have hp (t : ℝ) : (( (f t).re ^ k : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (k + 1), (w j : ℂ) *
          (f t ^ j * (starRingEnd ℂ (f t)) ^ (k - j)) := by
      have hz : ((f t).re : ℂ) = (f t + starRingEnd ℂ (f t)) / 2 := by
        rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [Complex.ofReal_pow, hz, div_pow, add_pow, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [w]
      push_cast
      ring
    simp_rw [hp]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
    · intro j hj
      exact (hi j hj).const_mul _
  have hn (j : ℕ) (z : ℂ) : ‖(w j : ℂ) * z‖ = w j * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
  have htotal : ∑ j ∈ Finset.range (k + 1), w j * E = E := by
    rw [← Finset.sum_mul, hsum, one_mul]
  refine ⟨hex, ?_, ?_⟩
  · intro hk
    have hh : ‖(R : ℂ)‖ ≤ E := by
      rw [hex, ← htotal]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      rw [hn]
      apply mul_le_mul_of_nonneg_left _ (hw j)
      apply ho j hj
      obtain ⟨a, ha⟩ := hk
      have hj' := Finset.mem_range.mp hj
      omega
    simpa using hh
  · intro m hm hd
    let A : ℝ := T * (m.factorial : ℝ) * L ^ m
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsplit : (R : ℂ) - (w m : ℂ) * (A : ℂ) =
        ∑ j ∈ Finset.range (k + 1), (w j : ℂ) * (M j - if j = m then (A : ℂ) else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hex]
      congr 1
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hmem, if_true]
    have hbound : ‖(R : ℂ) - (w m : ℂ) * (A : ℂ)‖ ≤ E + w m * D := by
      rw [hsplit]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range (k + 1), (w j * E + if j = m then w m * D else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [hn]
          by_cases he : j = m
          · subst j
            simp only [if_true]
            exact (mul_le_mul_of_nonneg_left hd (hw m)).trans (le_add_of_nonneg_left (mul_nonneg (hw m) hE))
          · simp only [he, if_false, sub_zero, add_zero]
            exact mul_le_mul_of_nonneg_left (ho j hj (by have := Finset.mem_range.mp hj; omega)) (hw j)
        _ = E + w m * D := by simp [Finset.sum_add_distrib, htotal, Finset.sum_ite_eq', hmem]
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub, A] using hbound
