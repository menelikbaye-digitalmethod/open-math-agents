import Mathlib

/-!
# Real analytic function interpolating the nth prime with integer Taylor coefficients

Source: https://mathoverflow.net/questions/90024
Credit: @Dolcruz

Status: open question (MathOverflow).

It is trivial that there is no polynomial function $P$ with integer coefficients that has the
property $P(n) = p_n$ where $p_n$ is the $n$th prime, while one can always construct a smooth
function with this property. Does there exist a real analytic function $P$ that has the property
$P(n) = p_n$ and whose Taylor series has integer coefficients?

`main` states that the answer is yes. A disproof shows that no such function exists.

Formalization notes:
* The $n$th prime (1-indexed, $p_1 = 2, p_2 = 3, p_3 = 5, \dots$) is `Nat.nth Nat.Prime (n - 1)`,
  written as `Nat.nth Nat.Prime n` at input `n + 1` for `n : ℕ`.
* Having a real analytic function on `ℝ` whose Taylor series at `0` has integer coefficients
  `a : ℕ → ℤ` is formalized as `∀ x : ℝ, HasSum (fun k : ℕ => (a k : ℝ) * x ^ k) (P x)`.
-/

namespace OMA.S_mo_90024

theorem main : ∃ (a : ℕ → ℤ) (P : ℝ → ℝ),
    (∀ x : ℝ, HasSum (fun k : ℕ => (a k : ℝ) * x ^ k) (P x)) ∧
    ∀ n : ℕ, P ((n + 1 : ℕ) : ℝ) = (Nat.nth Nat.Prime n : ℝ) := by
  sorry

end OMA.S_mo_90024
