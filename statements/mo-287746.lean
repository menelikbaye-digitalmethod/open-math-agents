import Mathlib

namespace OMA.S_mo_287746

def StronglyRegular {S : Type*} [Semigroup S] (b : S) : Prop :=
  ∃ x y : S, b = (b * b) * x ∧ b = y * (b * b)

def MutualInverses {S : Type*} [Semigroup S] (a b : S) : Prop :=
  a * b * a = a ∧ b * a * b = b

/-- A unit with respect to a local identity (e). -/
def LocalUnit {S : Type*} [Semigroup S] (b : S) : Prop :=
  ∃ e c : S, e * e = e ∧ e * b = b ∧ b * e = b ∧ e * c = c ∧ c * e = c ∧
    b * c = e ∧ c * b = e

/-- Strongly regular inverses are precisely inverses that are units in a local
monoid. Idempotent inverses give a strictly stronger condition. -/
theorem main :
    (∀ (S : Type*) [Semigroup S] (a : S),
      ((∃ b, MutualInverses a b ∧ StronglyRegular b) ↔
        ∃ b, MutualInverses a b ∧ LocalUnit b) ∧
      ((∃ b, MutualInverses a b ∧ b * b = b) →
        ∃ b, MutualInverses a b ∧ StronglyRegular b)) ∧
    (∃ (S : Type) (_ : Semigroup S) (a : S),
      (∃ b, MutualInverses a b ∧ StronglyRegular b) ∧
      ¬ ∃ b, MutualInverses a b ∧ b * b = b) := by
  sorry

end OMA.S_mo_287746
