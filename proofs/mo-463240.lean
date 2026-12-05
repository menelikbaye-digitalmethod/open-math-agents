import OMAStatements.S_mo_463240
import Mathlib

/-!
MathOverflow 463240. Two logarithms of z differ by a multiple of 2 pi i, and log z + 2 pi i is one
of them, so independence of the choice forces exp (2 pi i w) = 1, that is, w is an integer.
Conversely exp (n a) = (exp a) ^ n = z ^ n for an integer n. The exponent 3 + 4 i is not an integer
because its imaginary part is 4.
-/

namespace OMA.MO463240

open OMA.S_mo_463240

lemma indep_iff (z w : ℂ) (hz : z ≠ 0) : IndependentOfLog z w ↔ ∃ n : ℤ, w = (n : ℂ) := by
  constructor
  · intro h
    have hb : Complex.exp (Complex.log z + 2 * Real.pi * Complex.I) = z := by
      rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_two_pi_mul_I, mul_one]
    have h1 := h (Complex.log z) (Complex.log z + 2 * Real.pi * Complex.I) (Complex.exp_log hz) hb
    rw [mul_add, Complex.exp_add] at h1
    have h2 : Complex.exp (w * (2 * Real.pi * Complex.I)) = 1 :=
      (mul_right_eq_self₀.1 h1.symm).resolve_right (Complex.exp_ne_zero _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    exact ⟨n, mul_right_cancel₀ Complex.two_pi_I_ne_zero hn⟩
  · rintro ⟨n, rfl⟩ a b ha hb
    rw [Complex.exp_int_mul, Complex.exp_int_mul, ha, hb]

end OMA.MO463240

open OMA.S_mo_463240 OMA.MO463240 in
theorem OMA.solution : type_of% @OMA.S_mo_463240.main := by
  refine ⟨fun z w hz => indep_iff z w hz, fun z hz h => ?_⟩
  obtain ⟨n, hn⟩ := (indep_iff z _ hz).1 h
  have him := congrArg Complex.im hn
  simp at him
