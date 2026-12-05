import Mathlib

/-!
# A series for `ζ` at negative integers `≡ 3 (mod 4)`

Source: https://mathoverflow.net/questions/342830
Credit: @jarrettbranch

The asker derived the identity
*`Σ_{k≥1} (-1)^{k+1} k^{4n+1} / (e^{kπ} - (-1)^k) = (1/2) ζ(-4n-1) + δ_{n0}/(4π)`* for
`n = 0, 1, 2, …` (generalizing `1/(e^π + 1) + 3/(e^{3π} + 1) + ⋯ = 1/24`), and asks about
generalizations.

Conventions:
* `ζ` is `riemannZeta`; the identity is stated in `ℂ` with `HasSum`, the sum over `k ≥ 1` written
  with `k + 1` for `k`.
* `main` states the identity for all `n`.
-/

namespace OMA.S_mo_342830

/-- The `k`-th term, at `k ≥ 1`. -/
noncomputable def term (n k : ℕ) : ℝ :=
  (-1) ^ (k + 1) * (k : ℝ) ^ (4 * n + 1) / (Real.exp (k * Real.pi) - (-1) ^ k)

/-- The identity of mo-342830. -/
theorem main : ∀ n : ℕ, HasSum (fun k : ℕ => (term n (k + 1) : ℂ))
    (1 / 2 * riemannZeta (-(4 * (n : ℂ) + 1)) + if n = 0 then 1 / (4 * Real.pi) else 0) := by
  sorry

end OMA.S_mo_342830
