import Mathlib

/-!
# An inequality for integrals involving Laguerre polynomials

Source: https://mathoverflow.net/questions/427112
Credit: Sudharsan Rajendiran

For integers `k ≥ n` the question defines
`A(k,n) = Γ(1+k) / (n! Γ(1+k-n)²) · ∫₀^∞ e^(-r) r^(k-n) / L_n(-r) dr`,
where `L_n(-r) = ∑_{m=0}^{n} Γ(1+n) / (Γ(1+m)² Γ(1+n-m)) · r^m` is the Laguerre polynomial
evaluated at `-r`. The asker observes that it seems that `A(k,n) < 1` (checked for several
small `n`), without a proof; we state this conjectured inequality.

Conventions:
* `k, n` are natural numbers, so `Γ(1+j) = j!`.
* We assume `1 ≤ n ≤ k`: for `n = 0` one has `L_0 = 1` and `A(k,0) = 1` exactly, so the strict
  inequality needs `n ≥ 1` (the asker speaks of `n = 2, 3, ...`).
* The integral is the Lebesgue (Bochner) integral over `(0, ∞)`; the integrand is continuous,
  positive and integrable there.
-/

namespace OMA.S_mo_427112

/-- `L_n(-r) = ∑_{m=0}^{n} n! / ((m!)² (n-m)!) · r^m`, the Laguerre polynomial `L_n` at `-r`. -/
noncomputable def lagNeg (n : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (n - m) : ℝ)) * r ^ m

/-- `A(k,n) = k! / (n! ((k-n)!)²) · ∫₀^∞ e^(-r) r^(k-n) / L_n(-r) dr`. -/
noncomputable def A (k n : ℕ) : ℝ :=
  (Nat.factorial k : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial (k - n) : ℝ) ^ 2) *
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * r ^ (k - n) / lagNeg n r

/-- Conjecture (MathOverflow 427112): `A(k,n) < 1` for all integers `1 ≤ n ≤ k`. -/
theorem main : ∀ k n : ℕ, 1 ≤ n → n ≤ k → A k n < 1 := by
  sorry

end OMA.S_mo_427112
