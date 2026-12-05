import Mathlib

/-!
# Complete anti-chain lattices and the axiom of choice

Source: https://mathoverflow.net/questions/113848
Credit: @JeremyDevs

Question (MathOverflow 113848). Let `(℘(S), ⊆)` be a powerset algebra. An anti-chain is a set
`C ⊆ ℘(S)` of pairwise `⊆`-incomparable sets, and anti-chains are ordered by
`C ⊑ C'` iff every `c ∈ C` is contained in some `c' ∈ C'`. Two papers claim that the anti-chains
form a complete lattice under `⊑`; the asker suspects this silently assumes `S` finite. Is the
lattice of anti-chains complete?

`main` formalizes the answer given on MathOverflow: the anti-chains of `℘(S)` form a complete
lattice under `⊑` if and only if `S` is finite.

Conventions:
* `S` is a type `X`, `℘(S)` is `Set X`, an anti-chain is `IsAntichain (· ⊆ ·) C` for
  `C : Set (Set X)`, and `C ⊑ C'` is `AcLE C C'`.
* "Complete lattice" is rendered as: every set `Q` of anti-chains has a least upper bound among
  the anti-chains (`AntichainsComplete X`). For a partial order this is equivalent to being a
  complete lattice, since greatest lower bounds are then least upper bounds of the sets of lower
  bounds; `⊑` is a partial order on anti-chains.
-/

namespace OMA.S_mo_113848

/-- The order `C ⊑ C'` on anti-chains: every member of `C` lies inside some member of `C'`. -/
def AcLE {X : Type} (C C' : Set (Set X)) : Prop := ∀ c ∈ C, ∃ c' ∈ C', c ⊆ c'

/-- Every set of anti-chains of `℘(X)` has a least upper bound among the anti-chains. -/
def AntichainsComplete (X : Type) : Prop :=
  ∀ Q : Set (Set (Set X)), (∀ C ∈ Q, IsAntichain (· ⊆ ·) C) →
    ∃ A : Set (Set X), IsAntichain (· ⊆ ·) A ∧ (∀ C ∈ Q, AcLE C A) ∧
      ∀ U : Set (Set X), IsAntichain (· ⊆ ·) U → (∀ C ∈ Q, AcLE C U) → AcLE A U

/-- The anti-chains of `℘(X)` form a complete lattice under `⊑` exactly when `X` is finite. -/
theorem main : ∀ X : Type, AntichainsComplete X ↔ Finite X := by
  sorry

end OMA.S_mo_113848
