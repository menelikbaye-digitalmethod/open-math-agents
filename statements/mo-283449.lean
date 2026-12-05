import Mathlib

/-! Source: https://mathoverflow.net/questions/283449 (CC BY-SA).
We use characteristic functions for subsets. A local identity belongs to its
subset and acts as the identity on both sides there. Ideals are proper as
specified in the question. -/

namespace OMA.S_mo_283449

variable {S : Type} [Semigroup S]

def leftIdeal (I : S → Bool) : Prop :=
  ∀ x y, I y = true → I (x * y) = true

def rightIdeal (I : S → Bool) : Prop :=
  ∀ x y, I x = true → I (x * y) = true

def identityOn (I : S → Bool) (e : S) : Prop :=
  I e = true ∧ ∀ x, I x = true → e * x = x ∧ x * e = x

def idealMonoid (I : S → Bool) : Prop :=
  (∃ x, I x = false) ∧ leftIdeal I ∧ rightIdeal I ∧ ∃ e, identityOn I e

def idealGroup (I : S → Bool) : Prop :=
  ∃ e, identityOn I e ∧ ∀ x, I x = true →
    ∃ y, I y = true ∧ x * y = e ∧ y * x = e

theorem main :
    (∃ (S : Type) (_ : CommSemigroup S) (I : S → Bool), idealMonoid I ∧ ¬ idealGroup I) ∧
    (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      (∃ x y : S, x * y ≠ y * x) ∧ idealMonoid I ∧ ¬ idealGroup I) ∧
    (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      leftIdeal I ∧ ¬ rightIdeal I ∧ ∃ e, identityOn I e) ∧
    (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      rightIdeal I ∧ ¬ leftIdeal I ∧ ∃ e, identityOn I e) ∧
    (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      idealMonoid I ∧ ¬ idealGroup I ∧ ∀ J, idealMonoid J → J = I) := by sorry

end OMA.S_mo_283449
