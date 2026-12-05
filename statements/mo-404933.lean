import Mathlib

/-!
# Nearest integers to derivatives of zeta

Source: https://mathoverflow.net/questions/404933
Credit: @chalu72

The question (posed by joro): let `ζ^(k)(s)` denote the `k`-th derivative of the Riemann zeta
function. For real `x`, let `[x]` denote the nearest integer to `x`.

* Conjecture 1: for integer `B ≥ 2` we have `[ζ^(1)(1 - 1/B)] = [ζ^(1)(1 + 1/B)]`.
* Conjecture 2: let `k = 1` or `k = 2`. Then `[ζ^(k)(1 - 1/B)] = -B^(k+1) * k!`.

`main` is the conjunction of the two conjectures.

Reading of the source:
* in Conjecture 2 the integer `B` ranges over `B ≥ 2` as in Conjecture 1 (the source says that
  both conjectures were checked for integer `B` up to `10^5`);
* `ζ^(k)` is the `k`-th derivative of the complex function `riemannZeta`; its values at real
  arguments other than 1 are real, and the nearest integer is taken of the real part;
* the nearest integer is `round` (a tie, if one occurred, would be rounded up).

The page has no answer; in a comment Pietro Majer expects both conjectures to be true.
-/

namespace OMA.S_mo_404933

/-- The `k`-th derivative of the Riemann zeta function at the real point `x`, as a real number. -/
noncomputable def zetaDeriv (k : ℕ) (x : ℝ) : ℝ :=
  (iteratedDeriv k riemannZeta (x : ℂ)).re

theorem main :
    (∀ B : ℕ, 2 ≤ B →
      round (zetaDeriv 1 (1 - 1 / (B : ℝ))) = round (zetaDeriv 1 (1 + 1 / (B : ℝ)))) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ B : ℕ, 2 ≤ B →
      round (zetaDeriv k (1 - 1 / (B : ℝ))) = -((B : ℤ) ^ (k + 1) * (k.factorial : ℤ))) := by
  sorry

end OMA.S_mo_404933
