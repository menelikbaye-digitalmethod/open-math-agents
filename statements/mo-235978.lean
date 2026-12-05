import Mathlib

namespace OMA.S_mo_235978

open scoped BigOperators

structure TwoPolymatroid (S : Type*) [Fintype S] [DecidableEq S] where
  f : Finset S → ℤ
  empty : f ∅ = 0
  mono : ∀ X Y : Finset S, X ⊆ Y → f X ≤ f Y
  submod : ∀ X Y : Finset S, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y
  singleton : ∀ x : S, f {x} ≤ 2

def dualFun {S : Type*} [Fintype S] [DecidableEq S]
    (P : TwoPolymatroid S) (X : Finset S) : ℤ :=
  2 * (X.card : ℤ) - P.f Finset.univ + P.f (Finset.univ \ X)

def IsMatching {S : Type*} [Fintype S] [DecidableEq S]
    (f : Finset S → ℤ) (X : Finset S) : Prop :=
  f X = 2 * (X.card : ℤ)

def IsSpanning {S : Type*} [Fintype S] [DecidableEq S]
    (f : Finset S → ℤ) (X : Finset S) : Prop :=
  f X = f Finset.univ

def weight {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℤ) (X : Finset S) : ℤ :=
  X.sum w

theorem main :
    ∀ {S : Type*} [Fintype S] [DecidableEq S] (P : TwoPolymatroid S),
    (dualFun P ∅ = 0) ∧
    (∀ X Y : Finset S, X ⊆ Y → dualFun P X ≤ dualFun P Y) ∧
    (∀ X Y : Finset S,
      dualFun P (X ∪ Y) + dualFun P (X ∩ Y) ≤ dualFun P X + dualFun P Y) ∧
    (∀ x : S, dualFun P {x} ≤ 2) ∧
    (∀ X : Finset S,
      IsMatching (dualFun P) X ↔ IsSpanning (P.f) (Finset.univ \ X)) ∧
    (∀ X : Finset S,
      IsSpanning (dualFun P) X ↔ IsMatching (P.f) (Finset.univ \ X)) ∧
    (∀ (w : S → ℤ) (X : Finset S),
      weight w (Finset.univ \ X) = weight w Finset.univ - weight w X) ∧
    (∀ (w : S → ℤ) (t : ℤ),
      (∃ X : Finset S, IsMatching (P.f) X ∧ weight w X = t) ↔
      (∃ Y : Finset S,
        IsSpanning (dualFun P) Y ∧ weight w Y = weight w Finset.univ - t)) ∧
    (∀ (w : S → ℤ) (t : ℤ),
      (∃ X : Finset S, IsSpanning (P.f) X ∧ weight w X = t) ↔
      (∃ Y : Finset S,
        IsMatching (dualFun P) Y ∧ weight w Y = weight w Finset.univ - t)) := by
  sorry

end OMA.S_mo_235978
