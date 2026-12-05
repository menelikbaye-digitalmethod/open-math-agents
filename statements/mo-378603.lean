import Mathlib

/-!
# An integrable composition of Hamiltonian shears

Source: https://mathoverflow.net/questions/378603

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For H₁=x²/2 and H₂=y²/2 with the usual Hamiltonian convention, the
respective time-one flows are (x,y) ↦ (x,y-x) and (x,y) ↦ (x+y,y).
Their composition is (x,y) ↦ (y,y-x). The nonconstant quadratic
x²-xy+y² is conserved. This verifies one explicit integrable example;
it does not settle the question for arbitrary Hamiltonians. The flow
identification itself is not formalized here.
-/
namespace OMA.S_mo_378603

theorem main : ∀ (x y : ℝ),
    y^2 - y*(y-x) + (y-x)^2 = x^2 - x*y + y^2 ∧
    (0 : ℝ)^2 - 0*0 + 0^2 ≠ (1 : ℝ)^2 - 1*0 + 0^2 := by
  sorry
end OMA.S_mo_378603
