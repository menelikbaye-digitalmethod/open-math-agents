import Mathlib

/-!
# A question about Moore spaces

Asked by Garabed Gulbenkian on MathOverflow.
Source: https://mathoverflow.net/questions/33698
Credit: @evnsnclr

The unrestricted theorem would say that in every Moore space, each non-degenerate
continuum contains a proper non-degenerate subcontinuum.

The final sentence asks whether the unrestricted theorem follows from the Moore space
axioms. Here a Moore space has the standard point-set topology meaning of a regular
T₁ space with a development. Mathlib's `T3Space` expresses the separation
condition. The development is a sequence of open covers such that for each point
and each open neighborhood, some cover has all its members containing that point
inside the neighborhood. See G. M. Reed,
On Screenability and Metrizability of Moore Spaces, Canadian J. Math. 23 (1971).

The opening sentence defines a continuum as closed and connected. Both sets are
tested for closedness in the ambient space, which is equivalent to testing it
relative to the parent continuum for the subcontinuum because the parent is closed.
The second sentence specifies more than one point, expressed by `Set.Nontrivial`.
The sentence proposing the unrestricted theorem specifies strict inclusion and leaves
the continuum unrestricted by compactness or local compactness.

Lipham's completely metrizable widely connected space refutes the unrestricted
theorem. Its non-degenerate connected subsets are dense, so any such subset that is
closed is the whole space. See https://arxiv.org/html/1608.00292#S6.

In Lean, checked the development given by metric balls of radius `1 / (n + 1)`
and verified that `[0, 1/2]` satisfies the conclusion for `[0, 1]` in ℝ.
Separately enumerated all 31 subsets of discrete spaces of sizes zero through
four. The open-separation test for connectedness agreed with the singleton
criterion, so none of those subsets satisfied the non-degenerate continuum premise.
-/

namespace OMA.S_mo_33698

universe u

/-- Each cover consists of open sets, and the stars of a point refine its neighborhoods. -/
def HasDevelopment (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ covers : ℕ → Set (Set X),
    (∀ n, ∀ U ∈ covers n, IsOpen U) ∧
    (∀ n (x : X), ∃ U ∈ covers n, x ∈ U) ∧
    ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
      ∃ n, ∀ U ∈ covers n, x ∈ U → U ⊆ V

theorem main :
    ∀ (X : Type u) [TopologicalSpace X], T3Space X → HasDevelopment X →
      ∀ C : Set X, IsClosed C → IsConnected C → C.Nontrivial →
        ∃ D : Set X, D ⊂ C ∧ IsClosed D ∧ IsConnected D ∧ D.Nontrivial := by
  sorry

end OMA.S_mo_33698

