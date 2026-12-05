import Mathlib

/-! Source: E.R, https://mathoverflow.net/questions/306151 (CC BY-SA).
We give an ideal-theoretic necessary and sufficient condition and an example
where the two lifting assumptions and pairwise comaximality hold by themselves. -/

namespace OMA.S_mo_306151

def Lifts {R : Type*} [CommRing R] (I J : Ideal R) : Prop :=
  ∀ x : R, x^2-x ∈ I → ∃ e ∈ J, IsIdempotentElem e ∧ x-e ∈ I

def Separates {R : Type*} [CommRing R] (I K : Ideal R) : Prop :=
  ∃ h ∈ I, IsIdempotentElem h ∧ 1-h ∈ K

theorem main :
    (∀ (R : Type) [CommRing R] (I K : Ideal R), Separates I K ↔
      ∃ U V : Ideal R, U ≤ I ∧ V ≤ K ∧ IsCoprime U V ∧ U*V = ⊥) ∧
    (∃ (R : Type) (_ : CommRing R) (I J K : Ideal R), I ≠ ⊤ ∧ J ≠ ⊤ ∧ K ≠ ⊤ ∧
      IsCoprime I J ∧ IsCoprime I K ∧ IsCoprime J K ∧
      Lifts I J ∧ Lifts K J ∧ ¬ Separates I K) := by sorry

end OMA.S_mo_306151
