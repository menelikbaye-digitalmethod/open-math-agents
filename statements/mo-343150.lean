import Mathlib

/-!
# Are there finitely-presented astral monoids?

Source: https://mathoverflow.net/questions/343150
Credit: @yhay81

The question calls a semigroup `S` `k`-astral if there is a finite set `F ⊆ S` such that for all
`s₁, ..., s_k ∈ S` there is `s ∈ S` with `sᵢ ∈ sF` for every `i`, and astral if it is `k`-astral
for every `k`. It asks whether there is an infinite finitely presented astral monoid or semigroup.

A comment on the question answers this for groups and, more generally, for left-cancellative
monoids: such a monoid that is already `2`-astral must be finite. (If `1 = su` and `g = sv` with
`u, v ∈ F`, left cancellation gives `us = 1`, so `g = u⁻¹v` lies in a finite set fixed by `F`.)
That claim is stated here: every left-cancellative `2`-astral monoid is finite. In particular no
infinite group, and no infinite left-cancellative monoid, is astral.

Not stated here: the general question for monoids and semigroups that are not left-cancellative,
which the source leaves open, and the informal requests for names and natural examples.
-/

namespace OMA.S_mo_343150

/-- A semigroup `S` is `k`-astral if some finite `F ⊆ S` has the property that every `k` elements
`s₀, ..., s_{k-1}` of `S` all lie in a single set `sF = {s * f | f ∈ F}`. -/
def KAstral (k : ℕ) (S : Type*) [Semigroup S] : Prop :=
  ∃ F : Finset S, ∀ x : Fin k → S, ∃ s : S, ∀ i, ∃ f ∈ F, x i = s * f

/-- Every left-cancellative `2`-astral monoid is finite. -/
theorem main :
    ∀ (M : Type) [Monoid M] [IsLeftCancelMul M], KAstral 2 M → Finite M := by
  sorry

end OMA.S_mo_343150
