import Mathlib

/-! # Quotients by algebraic group actions at the level of the Grothendieck ring
https://mathoverflow.net/questions/377875 -/

namespace OMA.S_mo_377875

universe u v

/-- The restriction to finite reduced varieties of a quotient operation depending
only on the ordinary class, for one fixed finite constant group. -/
def RespectsFiniteQuotients {A : Type v} (cls : Type u → A)
    (G : Type u) [Group G] (Q : A → A) : Prop :=
  ∀ (X : Type u) [Finite X] [MulAction G X],
    Q (cls X) = cls (MulAction.orbitRel.Quotient G X)

theorem main : ∀ {A : Type v} (cls : Type u → A),
    (∀ X Y : Type u, [Finite X] → [Finite Y] → Nat.card X ≠ Nat.card Y →
      cls X ≠ cls Y) →
    ¬ ∃ Q : A → A, RespectsFiniteQuotients cls
      (ULift.{u} (Multiplicative (ZMod 2))) Q := by sorry

end OMA.S_mo_377875
