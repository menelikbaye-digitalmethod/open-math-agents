import Mathlib

/-!
# Injectivity of the Lie group exponential on (a neighbourhood of 0 in k) x p

Source: https://mathoverflow.net/questions/155602

The question: let `g = k ⊕ p` be a Cartan decomposition of a semisimple Lie algebra
(the example given is `G = SL_n(ℝ)`, `k` = skew-symmetric matrices, `p` = symmetric traceless
matrices).  *Does there exist some open `W ⊆ k` such that `exp` is injective on `W × p`?*
(The asker expects injectivity on an open neighbourhood of `0 × p` and asks whether this
neighbourhood can be taken globally of product type.)  We state the affirmative claim.

Conventions and reading choices.
* The setting is a linear one, as in the question's example: `g` is a real Lie subalgebra of
  `gl_n(ℝ) = Matrix (Fin n) (Fin n) ℝ` (bracket = commutator, any `n`) which is semisimple
  (`LieAlgebra.IsSemisimple`) and stable under transposition.  For such `g` the Cartan involution
  is `A ↦ -Aᵀ`, and the Cartan decomposition is `g = k ⊕ p` with `k = kPart g` the skew-symmetric
  elements of `g` and `p = pPart g` the symmetric elements of `g`.  For `g = sl_n(ℝ)`
  (`LieAlgebra.SpecialLinear.sl (Fin n) ℝ`) this is exactly the example of the question.
* `exp` is the matrix exponential `NormedSpace.exp`, i.e. the exponential map of the linear
  group with Lie algebra `g`.
* `W ⊆ k` open means: `W` is the trace on `k` of an open set `U` of the ambient matrix space
  (`W = U ∩ k`, i.e. `W` is open in the subspace topology of `k`).  `W` is required to contain `0`
  (it is a neighbourhood of `0` in `k`; without this the empty set would make the claim trivial).
* `W × p` is identified with the subset `{X + Y | X ∈ W, Y ∈ p}` of `g = k ⊕ p`; injectivity of
  `exp` on it is stated on pairs: `exp (X₁ + Y₁) = exp (X₂ + Y₂)` implies `X₁ = X₂` and `Y₁ = Y₂`
  (equivalent to `X₁ + Y₁ = X₂ + Y₂`, since the decomposition is direct).
-/

namespace OMA.S_mo_155602

open Matrix

/-- The Lie ring structure on `n × n` real matrices: the bracket is the commutator. -/
instance matrixLieRing (n : ℕ) : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing

/-- The `k`-part of a transpose-stable Lie algebra of real matrices: its skew-symmetric
elements. -/
def kPart {n : ℕ} (g : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) := {X | X ∈ g ∧ Xᵀ = -X}

/-- The `p`-part of a transpose-stable Lie algebra of real matrices: its symmetric elements. -/
def pPart {n : ℕ} (g : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) := {Y | Y ∈ g ∧ Yᵀ = Y}

theorem main :
    ∀ (n : ℕ) (g : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)),
      LieAlgebra.IsSemisimple ℝ g → (∀ A ∈ g, Aᵀ ∈ g) →
      ∃ W : Set (Matrix (Fin n) (Fin n) ℝ), W ⊆ kPart g ∧
        (∃ U : Set (Matrix (Fin n) (Fin n) ℝ), IsOpen U ∧ W = U ∩ kPart g) ∧
        (0 : Matrix (Fin n) (Fin n) ℝ) ∈ W ∧
        ∀ X₁ ∈ W, ∀ Y₁ ∈ pPart g, ∀ X₂ ∈ W, ∀ Y₂ ∈ pPart g,
          NormedSpace.exp (X₁ + Y₁) = NormedSpace.exp (X₂ + Y₂) → X₁ = X₂ ∧ Y₁ = Y₂ := by
  sorry

end OMA.S_mo_155602
