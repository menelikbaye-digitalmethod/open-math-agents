import Mathlib

/-!
# Pro-algebraic completion of the free semigroup on one generator

Source: https://mathoverflow.net/questions/83769 (Benjamin Steinberg, 2011-12-18; CC BY-SA).
Credit: @Toolbloxindex

Is it true that the underlying semigroup of the pro-algebraic completion of $\mathbb N^+$ can be described as $\mathbb N^+\sqcup G$ where $G$ is the pro-algebraic completion of the additive group of integers, where adding an element of $\mathbb N^+$ to an element of $G$ is done by first identifying an element of $\mathbb N^+$ with its copy in $\mathbb Z\subseteq G$? The proposed description is an isomorphism of semigroups, with the original operation on each summand.

Conventions: The ground field is an arbitrary algebraically closed field, of any characteristic.
The additive semigroups of positive naturals `ℕ+` and integers `ℤ` use Mathlib's `Multiplicative`
type tag, so multiplication in Lean means addition in the question. Positive naturals start at one.
Affine algebraic semigroups are polynomial zero loci in `Fin n → K` for finite `n : ℕ`, with
associative polynomial multiplication. Regular maps have polynomial coordinates. The completion
is the inverse limit on ground-field points of all affine algebraic semigroups marked by a
semigroup homomorphism from the discrete source, with marking-preserving regular homomorphisms
as transitions. Mathlib's `Subsemigroup` and `MulHom.eqLocus` give the compatible families with
pointwise multiplication. For the integer completion, the same limit uses only affine algebraic
groups, whose inversion is regular. An integer maps to the family obtained by evaluating all
markings at that integer. The disjoint union is Lean's `Sum`, and the mixed products use the
canonical image of the corresponding integer in the group summand.

Not stated here: The analogous descriptions for profinite semigroups and free monogenic compact
semigroups.
-/

namespace OMA.S_mo_83769

universe u v

/-- An affine algebraic set over the ground field in finitely many coordinates. -/
structure AffineSet (K : Type u) [Field K] where
  dim : ℕ
  points : Set (Fin dim → K)
  closed : ∃ equations : Set (MvPolynomial (Fin dim) K),
    points = {x | ∀ p ∈ equations, MvPolynomial.eval x p = 0}

/-- A map of affine algebraic sets is regular when its coordinates are polynomial on the source. -/
def AffineSet.IsRegular {K : Type u} [Field K] (X Y : AffineSet K)
    (f : X.points → Y.points) : Prop :=
  ∀ j, ∃ p : MvPolynomial (Fin X.dim) K,
    ∀ x : X.points, MvPolynomial.eval x.val p = (f x).val j

/-- An affine algebraic set with an associative regular multiplication. -/
structure AffineSemigroup (K : Type u) [Field K] where
  space : AffineSet K
  [semigroup : Semigroup space.points]
  regularMul : ∀ j, ∃ p : MvPolynomial (Fin space.dim ⊕ Fin space.dim) K,
    ∀ x y : space.points, MvPolynomial.eval (Sum.elim x.val y.val) p = (x * y).val j

/-- The semigroup structure specified on the points of the affine algebraic semigroup. -/
instance {K : Type u} [Field K] (S : AffineSemigroup K) :
    Semigroup S.space.points := S.semigroup

/-- A test semigroup is an affine algebraic group when its multiplication admits a group
structure with regular inversion. -/
def AffineSemigroup.IsAlgebraicGroup {K : Type u} [Field K] (S : AffineSemigroup K) : Prop :=
  ∃ g : Group S.space.points,
    (∀ x y, @Mul.mul _ g.toMonoid.toSemigroup.toMul x y = x * y) ∧
      S.space.IsRegular S.space (@Inv.inv _ g.toDivInvMonoid.toInv)

/-- A finite-type algebraic target equipped with a homomorphism from the discrete source. -/
structure TestObject (K : Type u) [Field K] (D : Type v) [Semigroup D]
    (eligible : AffineSemigroup K → Prop) where
  target : AffineSemigroup K
  allowed : eligible target
  mark : D →ₙ* target.space.points

/-- A transition between marked targets is a regular homomorphism commuting with the markings. -/
structure Transition {K : Type u} [Field K] {D : Type v} [Semigroup D]
    (eligible : AffineSemigroup K → Prop) where
  source : TestObject K D eligible
  destination : TestObject K D eligible
  hom : source.target.space.points →ₙ* destination.target.space.points
  regular : source.target.space.IsRegular destination.target.space hom
  commutes : ∀ d : D, hom (source.mark d) = destination.mark d

/-- The inverse limit of the marked algebraic targets, with coordinatewise multiplication. -/
def completion {K : Type u} [Field K] {D : Type v} [Semigroup D]
    (eligible : AffineSemigroup K → Prop) :
    Subsemigroup ((i : TestObject K D eligible) → i.target.space.points) :=
  ⨅ t : Transition (D := D) eligible,
    (t.hom.comp (Pi.evalMulHom _ t.source)).eqLocus (Pi.evalMulHom _ t.destination)

/-- The canonical point of a completion obtained by evaluating all markings at one element. -/
def completionPoint {K : Type u} [Field K] {D : Type v} [Semigroup D]
    (eligible : AffineSemigroup K → Prop) (d : D) : completion (D := D) eligible :=
  ⟨fun i => i.mark d,
    Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr (t.commutes d)⟩

/-- The additive semigroup of positive naturals, written multiplicatively. -/
abbrev Positive := Multiplicative ℕ+

/-- All affine algebraic semigroup targets are eligible for the semigroup completion. -/
abbrev positiveCompletion (K : Type u) [Field K] :=
  completion (K := K) (D := Positive) (fun _ => True)

/-- The group completion uses algebraic group targets and the additive group of integers. -/
abbrev integerCompletion (K : Type u) [Field K] :=
  completion (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup

/-- The map from the positive naturals to the integer completion via the additive integers. -/
def positiveToIntegerCompletion (K : Type u) [Field K] (n : Positive) :
    integerCompletion K :=
  completionPoint AffineSemigroup.IsAlgebraicGroup
    (Multiplicative.ofAdd (Int.ofNat (n.toAdd : ℕ)))

/-- The proposed multiplication on the disjoint union of the positive naturals and the
integer completion. -/
def disjointMul (K : Type u) [Field K] :
    Positive ⊕ integerCompletion K → Positive ⊕ integerCompletion K →
      Positive ⊕ integerCompletion K
  | .inl n, .inl m => .inl (n * m)
  | .inl n, .inr g => .inr (positiveToIntegerCompletion K n * g)
  | .inr g, .inl n => .inr (g * positiveToIntegerCompletion K n)
  | .inr g, .inr h => .inr (g * h)

theorem main : ∀ (K : Type u) [Field K] [IsAlgClosed K],
    ∃ e : (Positive ⊕ integerCompletion K) ≃ positiveCompletion K,
      (∀ x y, e (disjointMul K x y) = e x * e y) := by
  sorry

end OMA.S_mo_83769
