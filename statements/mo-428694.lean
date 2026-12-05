import Mathlib

/-!
# Compactness of the minimal ideal of a compact Hausdorff polytopological semigroup

Source: https://mathoverflow.net/questions/428694
Credit: @jwr404

A semigroup `X` with a topology is a polytopological semigroup if for every `n ≥ 1` and
`a₀, a₁, ..., aₙ ∈ X¹ = X ∪ {1}`, the polynomial map `x ↦ a₀ x a₁ x ... x aₙ` is continuous
on `X`. Every nonempty compact Hausdorff semitopological semigroup has a unique minimal
two-sided ideal. The problem asks whether the minimal ideal of every nonempty compact
Hausdorff polytopological semigroup `X` is closed in `X` (equivalently, compact).
-/

namespace OMA.S_mo_428694

/-- Left multiplication by an element of `X¹ = Option X` (`none` acts as the adjoined identity). -/
def mulOptLeft {X : Type*} [Semigroup X] : Option X → X → X
  | none, x => x
  | some a, x => a * x

/-- Right multiplication by an element of `X¹ = Option X` (`none` acts as the adjoined identity). -/
def mulOptRight {X : Type*} [Semigroup X] : X → Option X → X
  | x, none => x
  | x, some a => x * a

/-- The polynomial map `x ↦ a₀ x a₁ x ... x aₙ` on a semigroup `X` for `a₀, a₁, ..., aₙ ∈ X¹`
(`n ≥ 1`). -/
def polyMap {X : Type*} [Semigroup X] (a₀ a₁ : Option X) : List (Option X) → X → X
  | [], x => mulOptRight (mulOptLeft a₀ x) a₁
  | a :: as, x => polyMap (some (mulOptRight (mulOptLeft a₀ x) a₁)) a as x

/-- A semigroup with a topology is polytopological if every polynomial map
`x ↦ a₀ x a₁ x ... x aₙ` (`n ≥ 1`, `aᵢ ∈ X¹`) is continuous. -/
def IsPolytopologicalSemigroup (X : Type*) [Semigroup X] [TopologicalSpace X] : Prop :=
  ∀ (a₀ a₁ : Option X) (as : List (Option X)), Continuous (polyMap a₀ a₁ as)

/-- A nonempty two-sided ideal of a semigroup `X`. -/
def IsTwoSidedIdeal {X : Type*} [Semigroup X] (I : Set X) : Prop :=
  I.Nonempty ∧ ∀ x ∈ I, ∀ y : X, x * y ∈ I ∧ y * x ∈ I

/-- `K` is the minimal (least) nonempty two-sided ideal of `X`. -/
def IsMinimalIdeal {X : Type*} [Semigroup X] (K : Set X) : Prop :=
  IsTwoSidedIdeal K ∧ ∀ I : Set X, IsTwoSidedIdeal I → K ⊆ I

theorem main :
    ∀ (X : Type) [Semigroup X] [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X],
      IsPolytopologicalSemigroup X →
      ∀ K : Set X, IsMinimalIdeal K → IsClosed K := by
  sorry

end OMA.S_mo_428694
