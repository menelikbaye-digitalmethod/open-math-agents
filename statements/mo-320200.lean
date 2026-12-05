import Mathlib

/-!
# A possible characterization of stratifiable spaces

Source: https://mathoverflow.net/questions/320200

A regular space `X` is semi-stratifiable if every point `x` has neighborhoods `U n x`
(`n ∈ ℕ`) such that every closed set `F ⊆ X` equals `⋂ n, U n [F]`, where
`U n [F] = ⋃ x ∈ F, U n x`. If moreover every closed `F` equals `⋂ n, closure (U n [F])`, the
space `X` is stratifiable. A space `X` is an `r'`-space if its set `X'` of non-isolated points is
a retract of `X`, and a hereditary `r'`-space if every subspace of `X` is an `r'`-space. Every
stratifiable space is a hereditary `r'`-space, while uncountable Mrówka-Isbell spaces are
semi-stratifiable but not `r'`-spaces.

Question: is every semi-stratifiable hereditary `r'`-space stratifiable? `main` states the
answer yes. A disproof is a semi-stratifiable hereditary `r'`-space that is not stratifiable.
(The question also asks what happens if `X` is moreover hereditarily paracompact; that variant
is not formalized separately, and it follows from `main`.)

Formalization: regular spaces are taken to be `T₁` as well, as usual, via `T3Space`. A
neighborhood of `x` is a member of `nhds x`, not necessarily open. `nonIsolated X` is the set of
points `x` for which `{x}` is not open. A retraction onto it is a continuous self-map of `X` with
values in `nonIsolated X` that fixes `nonIsolated X` pointwise. When `nonIsolated X` is empty
(for instance for a discrete subspace) no map from a nonempty space lands in it, and `X` counts
as an `r'`-space; this is the reading under which every stratifiable space is a hereditary
`r'`-space. Subspaces carry the subspace topology. The spaces range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_320200

def IsSemiStratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U : ℕ → X → Set X, (∀ n x, U n x ∈ nhds x) ∧
    ∀ F : Set X, IsClosed F → F = ⋂ n, ⋃ x ∈ F, U n x

def IsStratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U : ℕ → X → Set X, (∀ n x, U n x ∈ nhds x) ∧
    ∀ F : Set X, IsClosed F → F = ⋂ n, closure (⋃ x ∈ F, U n x)

def nonIsolated (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ¬IsOpen ({x} : Set X)}

def IsRPrimeSpace (X : Type*) [TopologicalSpace X] : Prop :=
  (nonIsolated X).Nonempty →
    ∃ r : C(X, X), (∀ x, r x ∈ nonIsolated X) ∧ ∀ x ∈ nonIsolated X, r x = x

def IsHereditarilyRPrimeSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, IsRPrimeSpace S

theorem main : ∀ (X : Type) [TopologicalSpace X] [T3Space X], IsSemiStratifiable X →
    IsHereditarilyRPrimeSpace X → IsStratifiable X := by
  sorry

end OMA.S_mo_320200
