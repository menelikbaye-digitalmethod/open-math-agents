import Mathlib

/-!
# How big is the center of an orthogonal group?

Source: https://mathoverflow.net/questions/32164
Credit: @faddat

The question: How big is the center of an arbitrary orthogonal group `O(m,n)`?  The asker
would like to see how the situation changes for more general orthogonal groups like the
Lorentz group `O(3,1)`, and recalls from somewhere that the Lorentz group has a 4-element
center.  The reply given in the comments (Robin Chapman): The centre of `O(m,n)` for
`m + n ≥ 1` always has exactly two elements: `I` and `-I`.

Formalisation choices.  As in the question (and as the asker confirms in the comments) the
base field is the real numbers.  `O(m,n)` is the indefinite orthogonal group, realised as the
set of real square matrices `A` indexed by `Fin m ⊕ Fin n` with `Aᵀ * J * A = J`, where `J` is
the diagonal matrix with `m` entries `1` followed by `n` entries `-1`.  Such a matrix is
automatically invertible and these matrices form a group under multiplication, so the centre
is the set of `A` in `O(m,n)` commuting with every `B` in `O(m,n)`.  The statement says that
this centre is exactly the set consisting of `1` and `-1`, and that `1` and `-1` are different
matrices (so the centre has exactly two elements), whenever `m + n ≥ 1`.
-/

namespace OMA.S_mo_32164

/-- The Gram matrix of the standard quadratic form of signature `(m, n)`. -/
def J (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

/-- Membership in the indefinite orthogonal group `O(m,n)`. -/
def IsOrth (m n : ℕ) (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) : Prop :=
  A.transpose * J m n * A = J m n

/-- The centre of `O(m,n)` is `{1, -1}` and has exactly two elements when `m + n ≥ 1`. -/
theorem main : ∀ m n : ℕ, 1 ≤ m + n →
    {A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ |
        IsOrth m n A ∧ ∀ B, IsOrth m n B → A * B = B * A} = {1, -1} ∧
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) ≠ -1 := by
  sorry

end OMA.S_mo_32164
