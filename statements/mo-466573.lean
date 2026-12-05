import Mathlib

/-!
# mo-466573: normal states pulled back along *-isomorphisms of abstract von Neumann algebras

MathOverflow question 466573 asks (Result 2): given a *-isomorphism `φ : N → M` between two
abstract von Neumann algebras and a normal state `ω` of `M`, is `ω ∘ φ` a normal state of `N`?

Translation choices.
* An abstract von Neumann algebra is a W*-algebra in the sense of Sakai: a C*-algebra admitting
  a Banach space predual. This is Mathlib's `WStarAlgebra` on top of `CStarAlgebra`.
* The order on a C*-algebra is the usual one (`StarOrderedRing`: `x ≤ y` iff `y - x` is a sum
  of elements `star s * s`), supplied in Mathlib style as `[PartialOrder M] [StarOrderedRing M]`.
* A state is a complex linear functional `ω` that is positive (`0 ≤ x → 0 ≤ ω x`, with the
  standard order on `ℂ`) and satisfies `ω 1 = 1`.
* Normality is the order-theoretic definition valid for abstract von Neumann algebras
  (Kadison–Ringrose Def. 7.1.1): for every monotone increasing net `x i` of self-adjoint elements
  over a nonempty directed index set with least upper bound `a`, the real numbers `ω (x i)`
  have least upper bound `ω a`. (A positive functional is real on self-adjoint elements, so we
  compare real parts.)
* A *-isomorphism is a `StarAlgEquiv` over `ℂ`.
-/

namespace OMA.S_mo_466573

universe u

/-- `ω` is a state: a positive complex linear functional with `ω 1 = 1`. -/
def IsState {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (ω : M →ₗ[ℂ] ℂ) : Prop :=
  open scoped ComplexOrder in
  (∀ x : M, 0 ≤ x → 0 ≤ ω x) ∧ ω 1 = 1

/-- `ω` is normal: it preserves least upper bounds of increasing nets of self-adjoint
elements. -/
def IsNormal {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (ω : M →ₗ[ℂ] ℂ) : Prop :=
  ∀ (ι : Type u) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (x : ι → M) (a : M),
    (∀ i, IsSelfAdjoint (x i)) → Monotone x → IsLUB (Set.range x) a →
      IsLUB (Set.range fun i => (ω (x i)).re) (ω a).re

/-- `ω` is a normal state. -/
def IsNormalState {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (ω : M →ₗ[ℂ] ℂ) : Prop :=
  IsState ω ∧ IsNormal ω

/-- Result 2 of the question: the pullback of a normal state along a *-isomorphism of
abstract von Neumann algebras is a normal state. -/
theorem main :
    ∀ (N M : Type u) [CStarAlgebra N] [WStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
      [CStarAlgebra M] [WStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
      (φ : N ≃⋆ₐ[ℂ] M) (ω : M →ₗ[ℂ] ℂ),
      IsNormalState ω → IsNormalState (ω ∘ₗ (φ : N →⋆ₐ[ℂ] M).toLinearMap) := by
  sorry

end OMA.S_mo_466573
