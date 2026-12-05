import Mathlib

/-!
# Two-sided decay for a coupled recurrence

Kung Yao asks which nonzero initial conditions give solutions tending to zero
at both ends of the integer line. This states existence over all choices of
the unit complex parameter and initial values. The two consecutive pairs
determine the entire sequence because the parameter is nonzero.

Source: https://mathoverflow.net/questions/382934
-/

namespace OMA.S_mo_382934

open Filter Topology ComplexConjugate

def Recurs (z : ℂ) (a b : ℤ → ℂ) : Prop :=
  ∀ n : ℤ,
    a (n+1) = z*a (n-1) + conj z*a n + conj z*n*b n ∧
    b (n+1) = conj z*b (n-1) + z*b n - z*n*a n

def Decays (a : ℤ → ℂ) : Prop :=
  Tendsto a atTop (𝓝 0) ∧ Tendsto a atBot (𝓝 0)

theorem main : ∃ (z : ℂ) (a b : ℤ → ℂ), ‖z‖ = 1 ∧ Recurs z a b ∧
    Decays a ∧ Decays b ∧ (∃ n, a n ≠ 0 ∨ b n ≠ 0) := by
  sorry

end OMA.S_mo_382934
