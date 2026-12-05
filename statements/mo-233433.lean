import Mathlib

/-! # Kolmogorov complexity of models of computation

Source: https://mathoverflow.net/questions/233433
-/
namespace OMA.S_mo_233433

abbrev Machine := List Bool → Part (List Bool)

def Chaitin (m : Machine) : Prop :=
  Partrec m ∧ ∃ viable : Set (List Bool),
    (∀ p, (m p).Dom → p ∈ viable) ∧
    (∀ ⦃p q : List Bool⦄, p ∈ viable → q ∈ viable → p <+: q → p = q)

def Universal (u : Machine) : Prop :=
  Chaitin u ∧ ∀ m : Machine, Chaitin m → ∃ i : List Bool, ∀ s : List Bool, u (i ++ s) = m s

theorem main : ∀ (u v : Machine), Universal u → Universal v →
    (∃ c : Nat, ∀ (p : List Bool) (x : List Bool), x ∈ u p →
      ∃ q : List Bool, x ∈ v q ∧ q.length ≤ p.length + c) ∧
    (∃ d : Nat, ∀ (p : List Bool) (x : List Bool), x ∈ v p →
      ∃ q : List Bool, x ∈ u q ∧ q.length ≤ p.length + d) := by sorry

end OMA.S_mo_233433
