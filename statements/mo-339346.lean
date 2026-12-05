import Mathlib

/-!
# Rational homology of a topological pushout

Source: https://mathoverflow.net/questions/339346 (Ilias A., 2019-08-28; CC BY-SA).
Credit: @Toolbloxindex

Let a contractible Hausdorff topological group `X` contain the discrete additive
real group as a closed subgroup. Form `E` by balancing the usual real line and
`X` over this subgroup, and form `D` as the topological pushout of the power of
the canonical map from `X` to `E` and the ordered multiplication map. The
question asks, “Is the homology $H_{i}(D,\mathbf{Z})$ a rational vector space for $i>0$?”

Conventions: The subgroup inclusion is an injective homomorphism from
`Multiplicative ℝ` whose range is closed and discrete in the subspace topology.
The other copy of `ℝ` has the usual topology. The balanced product has the
quotient topology, with the right translation on `X` and the left translation
on the real coordinate. The map `h` sends `x` to the class of `(0, x)`. The power
arity `n` is a natural number, and powers are products indexed by `Fin n` with
increasing index order for multiplication and the group identity as the empty
product. The pushout is in Mathlib's `TopCat`. The homological degree `i` is a
positive natural number. Homology is Mathlib singular homology in
`AddCommGrpCat` with coefficient group `ℤ` lifted to the universe of `X`.
Rational vector space structure means a `Module ℚ` structure on the resulting
additive group.

Not stated here: nothing.
-/

namespace OMA.S_mo_339346

open CategoryTheory CategoryTheory.Limits

universe u

variable {X : Type u} [Group X] [TopologicalSpace X]

/-- The balanced quotient, identifying `(a + r, x)` with `(r, x * ι (.ofAdd a))`. -/
abbrev BalancedProduct (ι : Multiplicative ℝ →* X) :=
  Quot (fun p q : ℝ × X ↦
    ∃ a : ℝ, p.1 = a + q.1 ∧ q.2 = p.2 * ι (Multiplicative.ofAdd a))

/-- The continuous map from the group to the balanced quotient sending `x` to `[0, x]`. -/
def toBalancedProduct (ι : Multiplicative ℝ →* X) : C(X, BalancedProduct ι) :=
  ⟨fun x ↦ Quot.mk _ (0, x), continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

/-- Multiply the coordinates of a finite power of the group in increasing index order. -/
def productMap [IsTopologicalGroup X] (n : ℕ) : C((Fin n → X), X) :=
  (List.ofFn (fun k : Fin n ↦ (⟨fun x ↦ x k, continuous_apply k⟩ : C((Fin n → X), X)))).prod

/-- The pushout of the coordinatewise balanced-quotient map and the ordered multiplication map. -/
noncomputable def pushoutSpace [IsTopologicalGroup X] (ι : Multiplicative ℝ →* X)
    (n : ℕ) : TopCat.{u} :=
  pushout (TopCat.ofHom (ContinuousMap.piMap (fun _ : Fin n ↦ toBalancedProduct ι)))
    (TopCat.ofHom (productMap n))

/-- Singular homology in degree `i` with integer coefficients, in the category of abelian groups. -/
noncomputable def integralHomology (D : TopCat.{u}) (i : ℕ) : AddCommGrpCat.{u} :=
  ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} i).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).obj D

theorem main :
    ∀ (X : Type u) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
      [T2Space X] [ContractibleSpace X] (ι : Multiplicative ℝ →* X)
      (_ : Function.Injective ι) (_ : DiscreteTopology ι.range)
      (_ : IsClosed (ι.range : Set X)) (n i : ℕ),
      (0 < i → Nonempty (Module ℚ (integralHomology (pushoutSpace ι n) i))) := by
  sorry

end OMA.S_mo_339346
