import Mathlib

/-! Source: https://mathoverflow.net/questions/221751 -/

open Matrix

namespace OMA.S_mo_221751

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def S : Mat := fun _ _ => 1

def perturbation (a b : ℝ) : Mat := diagonal ![a, b]

def feasible (a b : ℝ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ (S + perturbation a b).PosDef

noncomputable def residual (a b : ℝ) : Mat :=
  1 - S * (S + perturbation a b)⁻¹

noncomputable def entryNorm (A : Mat) : ℝ :=
  max (max |A 0 0| |A 0 1|) (max |A 1 0| |A 1 1|)

/-- With the all-ones rank-one matrix, the infimum of the constrained
entrywise minimax problem is (1/2), and no feasible diagonal attains it. -/
theorem main :
    (∀ a b, feasible a b → 1 / 2 < entryNorm (residual a b)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a b, feasible a b ∧ entryNorm (residual a b) < 1 / 2 + ε) := by sorry

end OMA.S_mo_221751
