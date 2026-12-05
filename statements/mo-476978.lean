import Mathlib

/-!
# A continued fraction and the triangle `P(n,k)`

Source: https://mathoverflow.net/questions/476978
Credit: @marcusbuffett

Question (MathOverflow 476978, 2024). Let `f(n)` be an arbitrary function with integer values and
let `a(n)` be the integer sequence with generating function `1 / U(x)`, where
`U(x) = 1 - f(0)x / (1 - f(1)x / (1 - f(2)x / (1 - f(3)x / ...)))`.
Let `P(n,k)` be the triangle with `P(n,k) = 0` if `k > n`, `P(n,k) = 1` if `k = 0`, and
`P(n,k) = P(n-1,k) + f(n-k) P(n,k-1)` otherwise. The asker conjectures that `P(n,n) = a(n)` and
asks for a proof.

Conventions:
* The continued fraction is read through its tails. Write `V_k = 1 - f(k)x / V_{k+1}`, so that
  `U = V_0`, and put `W_k = 1 / V_k`. Then `W_k = 1 / (1 - f(k) x W_{k+1})`, which for formal
  power series over `ℤ` is the equation `W_k = 1 + f(k) x W_{k+1} W_k`, and `a(n) = [x^n] W_0`.
* `IsTails f W` says that the family `W` of formal power series satisfies these equations for
  every `k`. `main` asserts that such a family exists and that every such family has
  `[x^n] W_0 = P(n,n)` for every `n`.
-/

namespace OMA.S_mo_476978

open PowerSeries

/-- The triangle `P(n,k)`: `0` if `k > n`, `1` if `k = 0`, and
`P(n-1,k) + f(n-k) P(n,k-1)` otherwise. -/
def P (f : ℕ → ℤ) (n k : ℕ) : ℤ :=
  if _h : n < k then 0
  else if _hk : k = 0 then 1
  else P f (n - 1) k + f (n - k) * P f n (k - 1)
termination_by n + k
decreasing_by all_goals omega

/-- The tails `W_k = 1 / (1 - f(k) x / (1 - f(k+1) x / ...))` of the continued fraction:
`W_k = 1 / (1 - f(k) x W_{k+1})`, that is `W_k = 1 + f(k) x W_{k+1} W_k`. -/
def IsTails (f : ℕ → ℤ) (W : ℕ → PowerSeries ℤ) : Prop :=
  ∀ k : ℕ, W k = 1 + C (f k) * X * W (k + 1) * W k

/-- For every integer-valued `f`, the coefficients `a(n)` of `1 / U(x)` are `P(n,n)`. -/
theorem main : ∀ f : ℕ → ℤ,
    (∃ W : ℕ → PowerSeries ℤ, IsTails f W) ∧
      ∀ W : ℕ → PowerSeries ℤ, IsTails f W → ∀ n : ℕ, coeff n (W 0) = P f n n := by
  sorry

end OMA.S_mo_476978
