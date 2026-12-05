import Mathlib

/-!
# Lower bound for some sums of roots of unity

Source: https://mathoverflow.net/questions/315925
Credit: Sudharsan Rajendiran

Let n be a prime and x_k = ±1 for k = 0, ..., n-1, and let ρ be a primitive n-th root of unity.
The asker notes the easy lower bound 1 / n^(n-1) for |∑ x_k ρ^k| when the sum is nonzero, and
expects (hopefully) an exponential lower bound e^(-C n) for some constant C. We state this
expected bound, for n prime as in the question.

Conventions: ρ = exp(2 π i / n). Any other primitive n-th root ρ^j (j coprime to n) gives the
same set of sums, since k ↦ j k permutes the residues mod n, so this choice loses no generality.
The signs are a function x : Fin n → ℤ with x k = 1 or x k = -1.
-/

namespace OMA.S_mo_315925

/-- The sum ∑_{k < n} x_k ρ^k with ρ = exp(2 π i / n). -/
noncomputable def signSum (n : ℕ) (x : Fin n → ℤ) : ℂ :=
  ∑ k : Fin n, (x k : ℂ) * Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n.Prime → ∀ x : Fin n → ℤ, (∀ k, x k = 1 ∨ x k = -1) →
      signSum n x ≠ 0 → Real.exp (-(C * n)) ≤ ‖signSum n x‖ := by
  sorry

end OMA.S_mo_315925
