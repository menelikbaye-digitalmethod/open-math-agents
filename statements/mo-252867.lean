import Mathlib

/-!
# Exchanging coordinates in $K(\ell^2(G)) \rtimes G$ by a homotopy

Source: https://mathoverflow.net/questions/252867 (hänsel, 23 October 2016)
Credit: @sobrien032

Could $\alpha$ and $\beta$ be homotopic?

Or could at least $\alpha(p)$ and $\beta(p)$ be homotopic projections for some projection $p$?

`main` states the affirmative answer to both questions for every finite group.

* Write `U_g δ_b = δ_{g b}` and `V_h δ_b = δ_{b h⁻¹}`. Read the symbols
  `L_g` and `R_h` in the formulas for the maps as the implementing operators
  `U_g` and `V_h`. The action denoted by `R` in the target is conjugation by
  `V_h`. On the source the action on ℂ is trivial.
* Since G is finite, all operators on ℓ²(G) are compact, and the standard basis
  identifies them with matrices. A group algebra element with coefficients `f(g)`
  is represented in `Source` by the matrix `A(x,y) = f(x y⁻¹)`.
* `Target` is the faithful regular matrix model of the right-action crossed product.
  For coefficients `T_h` of the crossed product, the entry at `((a,x),(b,y))` is
  `(T_h V_h)(a,b)` for `h = x y⁻¹`. Indeed, the regular representation sends
  `T ⋊ h` to `(T V_h) ⊗ U_h`. It is multiplicative by covariance and preserves
  the adjoint since the implementing operators are unitary. It is faithful since
  the column with group coordinate `y = 1` recovers every `T_h V_h`, hence every
  `T_h`. Its image consists of exactly the matrices invariant under simultaneous
  right translation of `x,y`, since such matrices depend on `x,y` only through
  `x y⁻¹`. Finite group crossed products have the same full and reduced model
  here: the algebraic crossed product is finite dimensional and already has the
  faithful matrix C*-norm. The matrix types carry the operator-norm topology.
* In these coordinates, for `n = |G|`, the entry of `alpha A` is
  `n⁻¹ A(a x,b y)`. On the generator `g` the entry from the question is
  `n⁻¹ (U_g V_h)(a,b)` with `h = x y⁻¹`, which equals
  `n⁻¹ U_g(a x,b y)`. The entry of `beta A` is `n⁻¹ A(x,y)`, since
  the average of the `V_h` has every entry equal to `n⁻¹` and is fixed by
  right multiplication by any `V_g`. These are complex-linear non-unital
  *-homomorphisms.
* A homotopy is a family on the closed unit interval that is continuous at each
  input in the target's norm, the usual point-norm convention. A projection is a
  self-adjoint idempotent. The projection clause keeps the question's existential
  quantifier without imposing a nonzero condition.
* The Green–Julg motivation and the two closing remarks are context outside the two
  homotopy questions.
-/

namespace OMA.S_mo_252867

open scoped Matrix.Norms.L2Operator

/-- Matrices fixed by simultaneous reindexing along each of the given permutations. -/
def invariantMatrices {D I : Type*} [Fintype I] [DecidableEq I]
    (action : D → Equiv.Perm I) : StarSubalgebra ℂ (Matrix I I ℂ) where
  carrier := {M | ∀ d i j, M (action d i) (action d j) = M i j}
  mul_mem' := by
    intro M N hM hN d i j
    have eM : M.submatrix (action d) (action d) = M := Matrix.ext (hM d)
    have eN : N.submatrix (action d) (action d) = N := Matrix.ext (hN d)
    have h := Matrix.submatrix_mul_equiv M N (action d) (action d) (action d)
    rw [eM, eN] at h
    exact (congrArg (fun A : Matrix I I ℂ => A i j) h).symm
  one_mem' := by
    intro d i j
    simp [Matrix.one_apply]
  add_mem' := by
    intro M N hM hN d i j
    simp only [Matrix.add_apply, hM d i j, hN d i j]
  zero_mem' := by
    intro d i j
    rfl
  algebraMap_mem' := by
    intro c d i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  star_mem' := by
    intro M hM d i j
    simp only [Matrix.star_apply, hM d j i]

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- Right translation on the group coordinate of the regular crossed-product representation. -/
def blockRight (g : G) : Equiv.Perm (G × G) :=
  (Equiv.refl G).prodCongr (Equiv.mulRight g)

/-- The trivial-action crossed product, in its left regular matrix representation. -/
abbrev Source : StarSubalgebra ℂ (Matrix G G ℂ) :=
  invariantMatrices (fun g : G => Equiv.mulRight g)

/-- The right-action crossed product, in its faithful regular matrix representation. -/
abbrev Target : StarSubalgebra ℂ (Matrix (G × G) (G × G) ℂ) :=
  invariantMatrices (blockRight G)

/-- The right-translation averaging projection. -/
noncomputable def average : Matrix G G ℂ :=
  Matrix.of (fun _ _ => (Fintype.card G : ℂ)⁻¹)

/-- The map obtained by using the averaging projection in the compact-operator factor. -/
noncomputable def beta : Source G →⋆ₙₐ[ℂ] Target G where
  toFun A := ⟨Matrix.kronecker (average G) A.val, by
    intro g i j
    change (Fintype.card G : ℂ)⁻¹ * A.val (i.2 * g) (j.2 * g) =
      (Fintype.card G : ℂ)⁻¹ * A.val i.2 j.2
    exact congrArg ((Fintype.card G : ℂ)⁻¹ * ·) (A.property g i.2 j.2)⟩
  map_zero' := by
    apply Subtype.ext
    exact Matrix.kronecker_zero _
  map_add' A B := by
    apply Subtype.ext
    exact Matrix.kronecker_add _ _ _
  map_mul' A B := by
    apply Subtype.ext
    change Matrix.kronecker (average G) (A.val * B.val) =
      Matrix.kronecker (average G) A.val * Matrix.kronecker (average G) B.val
    simp only [Matrix.kronecker, ← Matrix.mul_kronecker_mul]
    congr 1
    ext i j
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [average, Matrix.mul_apply, hc]
  map_smul' c A := by
    apply Subtype.ext
    exact Matrix.kronecker_smul _ _ _
  map_star' A := by
    apply Subtype.ext
    change Matrix.kronecker (average G) A.val.conjTranspose =
      (Matrix.kronecker (average G) A.val).conjTranspose
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker]
    congr 1
    ext i j
    simp [average, Matrix.conjTranspose_apply]

/-- Reindexing `(a,x)` to `(a,a*x)` commutes with right translation of `x`. -/
def shear : Equiv.Perm (G × G) where
  toFun i := (i.1, i.1 * i.2)
  invFun i := (i.1, i.1⁻¹ * i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- The map using the left regular representation and the group averaging projection. -/
noncomputable def alpha : Source G →⋆ₙₐ[ℂ] Target G where
  toFun A := ⟨(beta G A).val.submatrix (shear G) (shear G), by
    intro g i j
    have h (i : G × G) : shear G (blockRight G g i) = blockRight G g (shear G i) := by
      exact Prod.ext rfl (mul_assoc i.1 i.2 g).symm
    change (beta G A).val (shear G (blockRight G g i)) (shear G (blockRight G g j)) =
      (beta G A).val (shear G i) (shear G j)
    rw [h i, h j]
    exact (beta G A).property g (shear G i) (shear G j)⟩
  map_zero' := by
    apply Subtype.ext
    change (beta G 0).val.submatrix _ _ = 0
    rw [map_zero]
    rfl
  map_add' A B := by
    apply Subtype.ext
    change (beta G (A + B)).val.submatrix _ _ = _
    rw [map_add]
    rfl
  map_mul' A B := by
    apply Subtype.ext
    change (beta G (A * B)).val.submatrix _ _ = _
    rw [map_mul]
    exact (Matrix.submatrix_mul_equiv (beta G A).val (beta G B).val
      (shear G) (shear G) (shear G)).symm
  map_smul' c A := by
    apply Subtype.ext
    change (beta G (c • A)).val.submatrix _ _ = _
    rw [map_smul]
    rfl
  map_star' A := by
    apply Subtype.ext
    change (beta G (star A)).val.submatrix _ _ = _
    rw [map_star]
    rfl

/-- Both homotopies exist inside the stated crossed product. -/
theorem main : ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
    (∃ H : unitInterval → (Source G →⋆ₙₐ[ℂ] Target G),
      H 0 = alpha G ∧ H 1 = beta G ∧ ∀ A, Continuous (fun t => H t A)) ∧
    (∃ p : Source G, IsStarProjection p ∧
      ∃ q : unitInterval → Target G, Continuous q ∧
        q 0 = alpha G p ∧ q 1 = beta G p ∧ ∀ t, IsStarProjection (q t)) := by
  sorry

end OMA.S_mo_252867
