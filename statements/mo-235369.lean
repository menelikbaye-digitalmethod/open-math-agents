import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Christoffel-Darboux type identity

Source: https://mathoverflow.net/questions/235369
Credit: @yhay81

The question starts from the Christoffel–Darboux identity for the (physicists') Hermite
polynomials `H_k`, with `H_0 = 1`, `H_1 = 2x` and `H_{k+1} = 2x H_k - 2k H_{k-1}`, and asks
for a closed form of `F_n(x,y) = ∑_{k=0}^n H_{k+1}(x) H_k(y) / (2^{k+1} (k+1)!)`. Its first
edit derives, by differentiating the classical identity in `y`, the identity
`∑_{k=0}^n H_{k+1}(x) H_k(y) / (2^k k!) =
  1/(2^{n+2} (n+1)!) · ( 2 ((n+2) H_{n+1}(x) H_{n+1}(y) - (n+1) H_{n+2}(x) H_n(y)) / (y-x)
    + (H_{n+2}(x) H_{n+1}(y) - H_{n+1}(x) H_{n+2}(y)) / (y-x)^2 )`
for `x ≠ y`.

Stated here: that identity of the edit, for every `n` and all real `x ≠ y`. The Hermite
polynomials are defined below as functions by the recurrence (Mathlib's `Polynomial.hermite`
is the probabilists' version).

Not stated here: the question itself, a closed form for `F_n`, whose weights differ by the
factor `1/(2(k+1))`.
-/

namespace OMA.S_mo_235369

/-- The physicists' Hermite polynomials, as functions: `H 0 x = 1`, `H 1 x = 2x`,
`H (k+2) x = 2x H (k+1) x - 2(k+1) H k x`. -/
def H : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | (k + 2), x => 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x

/-- The identity of the question's first edit. -/
theorem main :
    ∀ (n : ℕ) (x y : ℝ), x ≠ y →
      ∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)) =
        1 / (2 ^ (n + 2) * ((n + 1).factorial : ℝ)) *
          (2 * (((n : ℝ) + 2) * H (n + 1) x * H (n + 1) y -
              ((n : ℝ) + 1) * H (n + 2) x * H n y) / (y - x) +
            (H (n + 2) x * H (n + 1) y - H (n + 1) x * H (n + 2) y) / (y - x) ^ 2) := by
  sorry

end OMA.S_mo_235369
