import Mathlib

/-!
The question asks how Euler products of Dirichlet series relate to meromorphic continuation. This
file states the Euler product of a Dirichlet L-series: for a Dirichlet character χ and Re s > 1,
the product over primes of (1 − χ(p) p^(−s))⁻¹ equals L(χ, s).

Source: https://mathoverflow.net/questions/199898
-/

namespace OMA.S_mo_199898

/-- The Euler product of a Dirichlet L-series. -/
theorem main : ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re →
    ∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹ = LSeries (fun n => χ n) s := by
  sorry

end OMA.S_mo_199898
