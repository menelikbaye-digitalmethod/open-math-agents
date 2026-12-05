import Mathlib
/-!
# When does S ∩ GL_4(ℝ) have precisely two connected components where S ⊂ M_4(ℝ) is a linear subspace?
Source: https://mathoverflow.net/questions/307217
Credit: @Aryan-Poonacha
‘whether there exists $A$ (we can freely choose $x, y$) such that $S \cap GL_4(\mathbb R)$ has precisely two connected components or precisely one component.’
The second question on the connectedness of the restricted conjugacy image is omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission's own and were not taken from the source.
A has columns e_2, x, e_4, y with x, y ∈ ℝ^4 free; S = ker φ ∩ ker ψ, φ B = (AB - BA)e_1, ψ B = (AB - BA)e_3.
First ask: for some x, y the set S ∩ GL_4(ℝ), in the subspace topology of M_4(ℝ), has exactly one or exactly two connected components.
-/
namespace OMA.S_mo_307217

/-- The matrix `A = (e_2, x, e_4, y)` given by its columns (indices are 0-based). -/
def A (x y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.transpose (Matrix.of (![Pi.single 1 1, x, Pi.single 3 1, y] : Fin 4 → Fin 4 → ℝ))

/-- `S = ker φ ∩ ker ψ`. -/
def S (x y : Fin 4 → ℝ) : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {B | Matrix.mulVec (A x y * B - B * A x y) (Pi.single 0 1) = 0 ∧
    Matrix.mulVec (A x y * B - B * A x y) (Pi.single 2 1) = 0}

theorem main : ∃ x y : Fin 4 → ℝ,
    Nat.card (ConnectedComponents ↥(S x y ∩ {B : Matrix (Fin 4) (Fin 4) ℝ | B.det ≠ 0})) = 1 ∨
    Nat.card (ConnectedComponents ↥(S x y ∩ {B : Matrix (Fin 4) (Fin 4) ℝ | B.det ≠ 0})) = 2 := by
  sorry

end OMA.S_mo_307217

