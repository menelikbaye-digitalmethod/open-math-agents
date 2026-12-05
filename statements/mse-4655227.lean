import Mathlib

/-!
# Regular tetrahedra cannot fill an edge by whole dihedral angles

Source: https://math.stackexchange.com/questions/4655227
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This checks a local obstruction relevant to regular tetrahedron
packings. The regular tetrahedron's dihedral angle arccos(1/3)
is strictly between pi/3 and 2pi/5. Thus no integral number of
whole dihedral angles can fill a full turn around an edge.
-/

namespace OMA.S_mse_4655227

theorem main :
    Real.pi/3 < Real.arccos (1/3) ∧ Real.arccos (1/3) < 2*Real.pi/5 ∧
    ∀ n : ℕ, (n:ℝ)*Real.arccos (1/3) ≠ 2*Real.pi := by
  sorry

end OMA.S_mse_4655227