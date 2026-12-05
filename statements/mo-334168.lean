import Mathlib

/-!
# MathOverflow 334168

Source: https://mathoverflow.net/questions/334168

Over a field of characteristic `p > 0`, does there exist a
restricted simple Lie algebra with no nonzero `p`-algebraic
elements? (An element is `p`-algebraic when the restricted
subalgebra it generates is finite-dimensional.) There are no
answers; the comments do not settle the question.
-/

open LieAlgebra PolynomialModule

namespace OMA.S_mo_334168

universe u

variable (k : Type u) [Field k] (p : ℕ) [CharP k p]
variable (L : Type u) [LieRing L] [LieAlgebra k L]

/-- The adjoint action of a single element, as a `k`-linear endomorphism. -/
def adLinear (x : L) : L →ₗ[k] L where
  toFun y := ⁅x, y⁆
  map_add' := lie_add x
  map_smul' t y := lie_smul t x y

/-- The endomorphism of `L[t]` sending a polynomial `f` to
`ad(t x + y)(f)`, i.e. the coefficientwise rule
`(ad(t x + y) f)_n = ⁅y, f_n⁆ + ⁅x, f_{n-1}⁆`. -/
noncomputable def adTxAddY (x y : L) :
    PolynomialModule k L →ₗ[k] PolynomialModule k L :=
  (coeffLinearEquiv k k).symm.toLinearMap ∘ₗ
    (Finsupp.mapRange.linearMap (adLinear k L y) +
      Finsupp.lmapDomain L k Nat.succ ∘ₗ
        Finsupp.mapRange.linearMap (adLinear k L x)) ∘ₗ
      (coeffLinearEquiv k k).toLinearMap

/-- The Jacobson summand `s_i(x, y)`, recovered from the
coefficient of `t^{i-1}` in `(ad(t x + y))^{p-1}(x)`. -/
noncomputable def jacobsonSummand (x y : L) (i : ℕ) : L :=
  (i : k)⁻¹ •
    ((adTxAddY k L x y ^ (p - 1)) (ofCoeff k (Finsupp.single 0 x))).coeff (i - 1)

/-- A restricted Lie algebra over a field of characteristic `p`. -/
class RestrictedLieAlgebra where
  pOp : L → L
  pOp_smul : ∀ (c : k) (x : L), pOp (c • x) = c ^ p • pOp x
  pOp_ad : ∀ (x : L), ad k L (pOp x) = ad k L x ^ p
  pOp_add : ∀ (x y : L),
    pOp (x + y) = pOp x + pOp y +
      ∑ i ∈ Finset.Icc 1 (p - 1), jacobsonSummand k p L x y i

variable [RestrictedLieAlgebra k p L]

/-- A Lie ideal closed under the `p`-map. -/
def IsRestrictedIdeal (I : LieIdeal k L) : Prop :=
  ∀ x ∈ I, RestrictedLieAlgebra.pOp (k := k) (p := p) (L := L) x ∈ I

/-- A restricted Lie algebra is restricted-simple when it is
nonabelian and has no nontrivial restricted ideals. -/
def IsRestrictedSimple : Prop :=
  (¬ IsLieAbelian L) ∧
    ∀ I : LieIdeal k L, IsRestrictedIdeal k p L I → I = ⊥ ∨ I = ⊤

/-- An element is `p`-algebraic when the restricted subalgebra it
generates (the span of its iterated `p`-powers) is finite-dimensional. -/
def IsPAlgebraic (x : L) : Prop :=
  Module.Finite k
    (Submodule.span k
      (Set.range fun n : ℕ =>
        (RestrictedLieAlgebra.pOp (k := k) (p := p) (L := L))^[n] x))

/-- Does there exist a restricted simple Lie algebra, over a field of
positive characteristic, with no nonzero `p`-algebraic element? -/
theorem main :
    ∃ (k : Type u) (_ : Field k) (p : ℕ) (_ : CharP k p) (_ : p.Prime)
      (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L)
      (_ : RestrictedLieAlgebra k p L),
      IsRestrictedSimple k p L ∧
        ∀ (x : L), x ≠ 0 → ¬ IsPAlgebraic k p L x := by
  sorry

end OMA.S_mo_334168
