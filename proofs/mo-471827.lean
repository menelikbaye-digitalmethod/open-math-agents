import OMAStatements.S_mo_471827
import Mathlib
open OMA.S_mo_471827
theorem OMA.solution : type_of% @OMA.S_mo_471827.main := by
  intro b hb hu
  let T : K ≃ₜ K := { toFun := fun x => -x / b, invFun := fun y => -y * b, left_inv := by intro x; field_simp, right_inv := by intro x; field_simp, continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hv (x : K) : (-x / (b : K)).valuation = x.valuation := by
    by_cases hx : x = 0
    · simp [hx]
    have hh := Padic.valuation_pow (-x) 2
    rw [neg_sq, Padic.valuation_pow] at hh
    rw [div_eq_mul_inv, Padic.valuation_mul (neg_ne_zero.mpr hx) (inv_ne_zero hb), Padic.valuation_inv, hu]; omega
  refine ⟨T, fun _ => rfl, ⟨by change -0 / (b : K) = 0; simp, hv, ?_, ?_⟩, ?_⟩
  · intro x
    change -(2*x) / (b : K) = 2*(-x / b)
    ring
  · intro x
    change -(step 1 b x) / (b : K) = step 1 (-1) (-x / b)
    by_cases hx : x = 0
    · simp [hx, step]
    have hn := div_ne_zero (neg_ne_zero.mpr hx) hb
    simp only [step, if_neg hx, if_neg hn, hv, one_mul, neg_one_mul]
    field_simp
    <;> ring
  · rintro x ⟨r, rfl⟩
    exact ⟨-r / b, by change -(r : K) / b = _; push_cast; rfl⟩
