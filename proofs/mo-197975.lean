import OMAStatements.S_mo_197975

namespace OMA.Mo197975Proof

open Polynomial OMA.S_mo_197975

/-- For a polynomial of degree at most `r`, the `r`-truncated Taylor sum agrees with translation. -/
lemma truncTaylor_eq_eval_add {r : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ r) (z t : ℂ) :
    truncTaylor r p z t = p.eval (z + t) := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range' (n := r + 1) (by rw [natDegree_taylor]; omega)]
  simp only [truncTaylor, taylor_coeff]

/-- The cubic `X ^ 3` has no zeros in the open upper half-plane. -/
lemma upperStable_X_cube : upperStable (X ^ 3 : ℂ[X]) := by
  intro z hz h
  simp only [eval_pow, eval_X] at h
  have hz0 : z = 0 := eq_zero_of_pow_eq_zero h
  rw [hz0, Complex.zero_im] at hz
  exact lt_irrefl 0 hz

/-- The order-2 Taylor truncation of `X ^ 3` at `t = 1` vanishes in the open upper half-plane. -/
lemma exists_upper_zero_truncTaylor_two :
    ∃ z : ℂ, 0 < z.im ∧ truncTaylor 2 (X ^ 3) z 1 = 0 := by
  let z : ℂ := ⟨-3 / 2, Real.sqrt 3 / 2⟩
  refine ⟨z, by positivity, ?_⟩
  have h3 : truncTaylor 3 (X ^ 3) z 1 = (z + 1) ^ 3 := by
    rw [truncTaylor_eq_eval_add (by simp), eval_pow, eval_X]
  have hsplit : truncTaylor 3 (X ^ 3) z 1 = truncTaylor 2 (X ^ 3) z 1 + 1 := by
    rw [truncTaylor, Finset.sum_range_succ, ← truncTaylor, ← taylor_coeff]
    have hcoeff : (taylor z (X ^ 3 : ℂ[X])).coeff 3 = 1 := by
      have h := coeff_taylor_natDegree z (X ^ 3 : ℂ[X])
      rwa [natDegree_X_pow, (monic_X_pow 3).leadingCoeff] at h
    rw [hcoeff]
    ring
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : (z + 1) ^ 3 = 1 := by
    apply Complex.ext
    · simp only [z, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im]
      linear_combination (3 / 8) * hsq
    · simp only [z, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im]
      linear_combination (-Real.sqrt 3 / 8) * hsq
  linear_combination h3 - hsplit + hcube

end OMA.Mo197975Proof

theorem OMA.solution : type_of% @OMA.S_mo_197975.main := by
  refine ⟨?_, OMA.Mo197975Proof.upperStable_X_cube,
    OMA.Mo197975Proof.exists_upper_zero_truncTaylor_two⟩
  intro r p hdeg
  refine ⟨OMA.Mo197975Proof.truncTaylor_eq_eval_add hdeg, ?_⟩
  intro hstab z t hz ht
  rw [OMA.Mo197975Proof.truncTaylor_eq_eval_add hdeg]
  apply hstab
  simp only [Complex.add_im]
  linarith
