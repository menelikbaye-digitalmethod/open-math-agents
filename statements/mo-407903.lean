import Mathlib

/-!
# Extreme points of the self-adjoint contractions of a von Neumann algebra

Source: https://mathoverflow.net/questions/407903
Credit: @t1c1

For a von Neumann algebra M in B(H) the asker sets I(M) = {τ ∈ M | τ = τ* = τ⁻¹} and
SAC(M) = {h ∈ M | -1 ≤ h ≤ 1}, and asks (Question 1) whether I(M) is exactly the set of
extreme points of SAC(M). `main` states that Question 1 has a positive answer. M is a Mathlib
`VonNeumannAlgebra H`, the order is the operator (Loewner) order on `H →L[ℂ] H`, extreme points
are taken for real convex combinations, and τ = τ⁻¹ is encoded as τ * τ = 1.
-/

namespace OMA.S_mo_407903

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `SAC(M)`: the self-adjoint contractions of `M`, the elements `h` of `M` with `-1 ≤ h ≤ 1`
in the operator order of `H →L[ℂ] H`. -/
def sac (M : VonNeumannAlgebra H) : Set (H →L[ℂ] H) := {h | h ∈ M ∧ -1 ≤ h ∧ h ≤ 1}

/-- `I(M)`: the involutions of `M`, the elements `τ` of `M` with `τ = τ*` and `τ * τ = 1`. -/
def involutions (M : VonNeumannAlgebra H) : Set (H →L[ℂ] H) :=
  {τ | τ ∈ M ∧ star τ = τ ∧ τ * τ = 1}

theorem main : ∀ (M : VonNeumannAlgebra H), Set.extremePoints ℝ (sac M) = involutions M := by
  sorry

end OMA.S_mo_407903
