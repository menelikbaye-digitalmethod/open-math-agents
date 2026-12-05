import Mathlib

/-! # The homology of the proposed direct limit of SO(p,q)
Source: https://mathoverflow.net/questions/230636
We test the necessary well-definedness assertion for the displayed inclusions,
even on the identity components. Block indices retain the order of the source:
new positive coordinates, old coordinates, new negative coordinates.
-/
namespace OMA.S_mo_230636
abbrev Idx (p q : ℕ) := Fin p ⊕ Fin q
def form (p q : ℕ) : Matrix (Idx p q) (Idx p q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)
abbrev SO (p q : ℕ) := {A : Matrix (Idx p q) (Idx p q) ℝ //
  A.det = 1 ∧ A.transpose * form p q * A = form p q}
def identity (p q : ℕ) : SO p q := ⟨1, by simp⟩
def extend (p q r s : ℕ) (A : Matrix (Idx p q) (Idx p q) ℝ) :
    Matrix (Fin r ⊕ (Idx p q ⊕ Fin s)) (Fin r ⊕ (Idx p q ⊕ Fin s)) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 (-1))
def targetForm (p q r s : ℕ) :
    Matrix (Fin r ⊕ (Idx p q ⊕ Fin s)) (Fin r ⊕ (Idx p q ⊕ Fin s)) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (form p q) 0 0 (-1))
/-- Necessary well-definedness of the claimed transition maps from signature
`(p,q)` to `(p+r,q+s)`, restricted to the identity component. -/
theorem main : ∀ (p q r s : ℕ) (A : SO p q),
    A ∈ connectedComponent (identity p q) →
    (extend p q r s A.val).det = 1 ∧
    (extend p q r s A.val).transpose * targetForm p q r s *
      extend p q r s A.val = targetForm p q r s := by sorry
end OMA.S_mo_230636
