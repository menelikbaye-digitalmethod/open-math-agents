import Mathlib

/-!
# Approximating an integral representation of the Number Partition Problem

Source: https://mathoverflow.net/questions/38253

The integral is taken with the limits and exponential normalization as printed.
A sign assignment is represented by a Boolean function, with `true` denoting `+1`.
-/
namespace OMA.S_mo_38253

open scoped BigOperators Interval

/-- An exact analytic evaluation of the printed integral for arbitrary integer input. -/
theorem main : ∀ (n : ℕ) (a : Fin n → ℤ),
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ θ in (-(Real.pi : ℝ))..Real.pi,
          ∏ k, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) +
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)))) =
      ∑ σ : Fin n → Bool,
        let s : ℤ := ∑ k, if σ k then a k else -(a k)
        if s = 0 then 1 else
          Complex.sin (2 * (Real.pi : ℂ)^2 * (s : ℂ)) /
            (2 * (Real.pi : ℂ)^2 * (s : ℂ)) := by sorry

end OMA.S_mo_38253
