import Mathlib

/-!
# Alternation of the determinant integral

For the integral over ℝ³ of det(X,Y,Z) in the question, exchanging the
first two vector fields changes its sign, and repeating the first field
makes it zero. The integral is the standard Bochner integral; no claim is
made about classification by manifold invariants.

Source: https://mathoverflow.net/questions/387001
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_387001

abbrev V := Fin 3 → ℝ

def columns (a b c : V) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ![a i,b i,c i] j

noncomputable def F (X Y Z : V → V) : ℝ := ∫ p : V, (columns (X p) (Y p) (Z p)).det

theorem main : ∀ X Y Z : V → V, F X Y Z = -F Y X Z ∧ F X X Z = 0 := by sorry

end OMA.S_mo_387001