import Mathlib

/-!
# Order bounded version of monotone complete C*-algebras

Source: https://mathoverflow.net/questions/458180
-- Credit: @max-otc

Let `A` be a C*-algebra with self-adjoint part `A_sa`, ordered by the cone of positive elements.
`A` is monotone complete if every increasing norm bounded net in `A_sa` has a supremum in `A_sa`.
Property `(*)`: every increasing net in `A_sa` that is bounded above by an element of `A_sa` has a
supremum in `A_sa`.

The refuted claim is the one in the first version of the answer by Alec Gow: that the
non-unital C*-algebras with property `(*)` are exactly those whose unitization is monotone
complete. The comment by Jochen Glueck refutes it with `c_0`, which satisfies `(*)` while its
unitization `c` is not monotone complete.
The claim stated as `main` is: for every (non-unital) C*-algebra `A` with `(*)`, the unitization
of `A` is monotone complete.

Conventions: `a ≤ b` means `b - a = star z * z` for some `z`, which is the usual order given by
positive elements in a C*-algebra. Nets are indexed by nonempty directed preordered types.
The supremum is the least upper bound among self-adjoint elements. The unitization is
`Unitization ℂ A`.
-/

namespace OMA.S_mo_458180

/-- The order on the self-adjoint part induced by the cone of positive elements. -/
def LE' {R : Type} [NonUnitalRing R] [StarRing R] (a b : R) : Prop :=
  ∃ z : R, b - a = star z * z

/-- Property `(*)`: every increasing net of self-adjoint elements that is bounded above by a
self-adjoint element has a supremum in the self-adjoint part. -/
def PropStar (R : Type) [NonUnitalRing R] [StarRing R] : Prop :=
  ∀ (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (f : ι → R) (b : R),
    (∀ i, IsSelfAdjoint (f i)) → IsSelfAdjoint b →
    (∀ i j, i ≤ j → LE' (f i) (f j)) → (∀ i, LE' (f i) b) →
    ∃ s : R, IsSelfAdjoint s ∧ (∀ i, LE' (f i) s) ∧
      ∀ t : R, IsSelfAdjoint t → (∀ i, LE' (f i) t) → LE' s t

/-- Monotone completeness: every increasing norm bounded net of self-adjoint elements has a
supremum in the self-adjoint part. -/
def MonotoneComplete (R : Type) [NonUnitalRing R] [StarRing R] [Norm R] : Prop :=
  ∀ (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (f : ι → R),
    (∀ i, IsSelfAdjoint (f i)) →
    (∀ i j, i ≤ j → LE' (f i) (f j)) → (∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) →
    ∃ s : R, IsSelfAdjoint s ∧ (∀ i, LE' (f i) s) ∧
      ∀ t : R, IsSelfAdjoint t → (∀ i, LE' (f i) t) → LE' s t

theorem main : ∀ (A : Type) [NonUnitalCStarAlgebra A],
    PropStar A → MonotoneComplete (Unitization ℂ A) := by
  sorry

end OMA.S_mo_458180
