import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_38952

/-- Without a distributional hypothesis on the lines, the proposed
1/(p+1) average can be zero while the selected primes have density one.
The initial set of primes in this example is the set of all primes. -/
theorem main :
    ∃ (v : ℤ × ℤ) (_ : v ≠ 0),
      (∀ p : ℕ, ∀ hp : p.Prime,
        letI : Fact p.Prime := ⟨hp⟩
        ∃ V : Submodule (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) V = 1 ∧ ((v.1 : ZMod p), (v.2 : ZMod p)) ∈ V) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_38952
