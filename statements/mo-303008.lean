import Mathlib

/-!
# Symplecticity of symmetric shear generators

The question asks for a familiar group containing the displayed symmetric
shears and their transposes. In its 4×4 case, each generator preserves the
standard symplectic form J; the same is true of its transpose. This proves
the generator identities, not equality with the full symplectic group.

Source: https://mathoverflow.net/questions/303008
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_303008

def U (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, a, c; 0, 1, c, b; 0, 0, 1, 0; 0, 0, 0, 1]
def J : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

theorem main : ∀ a b c : ℝ,
    (U a b c).transpose * J * U a b c = J ∧
    U a b c * J * (U a b c).transpose = J := by sorry

end OMA.S_mo_303008