import Mathlib

/-!
# An uncountable Baire γ-space without an isolated point exists?

Source: https://mathoverflow.net/questions/437230 (Alexander Osipov, CC BY-SA 4.0).
Credit: @jeremyfo

The source: an open cover `U` of a space `X` is
* an ω-cover if `X` does not belong to `U` and every finite subset of `X` is contained in a
  member of `U`;
* a γ-cover if it is infinite and each `x ∈ X` belongs to all but finitely many elements of
  `U`.
`X` is a γ-space if for any open ω-cover `α` of `X` there is a sequence `β ⊆ α` such that `β`
is a γ-cover of `X`. A topological space is Baire if the intersection of any sequence of open
dense subsets is dense. Question. Let `X` be an uncountable Baire γ-space (+ `X` is perfectly
normal). Then `X` contains an isolated point?

`main` states the positive answer for all uncountable Baire γ-spaces. A counterexample is a
proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Spaces are Tychonoff (`T35Space`), the standing assumption of the theory of γ-spaces
  (Gerlits and Nagy, Some properties of C(X), cited by the source).
* A sequence `β ⊆ α` which is a γ-cover is a countable subfamily of `α` which is a γ-cover.
* Baire is Mathlib's `BaireSpace`, and a point `x` is isolated when `{x}` is open.

Not stated here: the variant in which `X` is in addition perfectly normal, which is the
special case of `main` for such spaces.
-/

namespace OMA.S_mo_437230

universe u

/-- An open ω-cover: a family of open sets, not containing the whole space, such that every
finite subset of the space is contained in a member. -/
def IsOmegaCover {X : Type u} [TopologicalSpace X] (α : Set (Set X)) : Prop :=
  (∀ U ∈ α, IsOpen U) ∧ Set.univ ∉ α ∧ ∀ F : Set X, F.Finite → ∃ U ∈ α, F ⊆ U

/-- A γ-cover: an infinite family such that every point belongs to all but finitely many of
its members. -/
def IsGammaCover {X : Type u} (β : Set (Set X)) : Prop :=
  β.Infinite ∧ ∀ x : X, {U ∈ β | x ∉ U}.Finite

/-- A γ-space: every open ω-cover contains a countable subfamily which is a γ-cover. -/
def IsGammaSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ α : Set (Set X), IsOmegaCover α → ∃ β : Set (Set X), β ⊆ α ∧ β.Countable ∧ IsGammaCover β

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T35Space X],
      Uncountable X → BaireSpace X → IsGammaSpace X → ∃ x : X, IsOpen ({x} : Set X) := by
  sorry

end OMA.S_mo_437230
