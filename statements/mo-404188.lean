import Mathlib

/-!
# The least positive value of a random polynomial exceeds z >= 1 with probability 0

Source: https://mathoverflow.net/questions/404188
Credit: @t1c1

f = c_d x^d + ... + c_1 x + c_0 has independent coefficients uniform on [-1,1], d is a positive even
integer, and m_f = inf {f(x) : f(x) > 0}. Question 2 asks for rough bounds, as z grows, on the
probability that f is nonnegative on the reals and m_f > z. main states that this probability is 0
for every z >= 1 (Question 1 is not stated). Conventions: the coefficient vector c lies in
Fin (d + 1) -> R with Lebesgue measure, and the uniform law is Lebesgue measure on the cube
[-1,1]^(d+1) divided by 2^(d+1), so main says the event inside the cube has measure 0; m_f is
taken in EReal, where an infimum over no positive values is top.
-/

namespace OMA.S_mo_404188

/-- The polynomial with coefficient vector `c`, so `c i` is the coefficient of `x ^ i`. -/
noncomputable def poly (d : ℕ) (c : Fin (d + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (d + 1), c i * x ^ (i : ℕ)

/-- `m_f`, the infimum of the positive values of `poly d c`, in `EReal` (it is `⊤` when `poly d c`
takes no positive value). -/
noncomputable def mf (d : ℕ) (c : Fin (d + 1) → ℝ) : EReal :=
  ⨅ (x : ℝ) (_ : 0 < poly d c x), ((poly d c x : ℝ) : EReal)

theorem main : ∀ d : ℕ, 0 < d → Even d → ∀ z : ℝ, 1 ≤ z →
    MeasureTheory.volume {c : Fin (d + 1) → ℝ | (∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x, 0 ≤ poly d c x) ∧ (z : EReal) < mf d c} = 0 := by
  sorry

end OMA.S_mo_404188
