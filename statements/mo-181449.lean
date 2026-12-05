import Mathlib

/-!
# Non-trivial bounds for polynomials at a fixed point

Source: https://mathoverflow.net/questions/181449
Credit: @zarnab222-dev

For a polynomial f of degree d the question states, with z = -1 and nodes z_k = k (0 <= k <= d), the identity
f(-1) = sum_{k=0}^{d} binom(d+1, k+1) (-1)^k f(k), and that it gives |f(-1)| <= (2^(d+1) - 1) max_{k in [0,d]} |f(k)|.
This states both claims for every d and every complex polynomial f of degree at most d (natDegree <= d, which
includes degree exactly d). The maximum is expressed through an arbitrary bound M on all |f(k)|, 0 <= k <= d.
-/

namespace OMA.S_mo_181449

theorem main : ∀ (d : ℕ) (f : Polynomial ℂ), f.natDegree ≤ d →
    f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) ∧
    ∀ M : ℝ, (∀ k ≤ d, ‖f.eval (k : ℂ)‖ ≤ M) → ‖f.eval (-1)‖ ≤ (2 ^ (d + 1) - 1) * M := by
  sorry

end OMA.S_mo_181449
