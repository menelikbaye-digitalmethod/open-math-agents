import Mathlib

/-!
# On the compactification of partial semigroups

Source: https://mathoverflow.net/questions/299134
Credit: @marcusbuffett
-/

namespace OMA.S_mo_299134

open scoped BigOperators

open Set

def associative {S : Type} (mul : S → S → Option S) : Prop :=
  ∀ a b c, (mul a b).bind (fun ab => mul ab c) =
    (mul b c).bind (fun bc => mul a bc)

def rightDomain {S : Type} (mul : S → S → S → Prop) (a : S) : Set S :=
  {b | ∃ c, mul a b c}

def productRelation {S : Type} (mul : S → S → Option S) (l : ℕ) :
    (Fin l → S) → (Fin l → S) → (Fin l → S) → Prop :=
  fun x y z => ∀ i, mul (x i) (y i) = some (z i)

def closedUnder {S : Type} (mul : S → S → S → Prop) (E : Set S) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ z, mul x y z → z ∈ E

def adequate {S : Type} (mul : S → S → S → Prop) (E : Set S) : Prop :=
  ∀ F : Finset S, (↑F : Set S) ⊆ E →
    ∃ y ∈ E, ∀ x ∈ F, y ∈ rightDomain mul x

def cofinalDomains {S : Type} (mul : S → S → S → Prop) (E A : Set S) : Prop :=
  ∀ F : Finset S, (↑F : Set S) ⊆ A →
    ∃ H : Finset S, (↑H : Set S) ⊆ E ∧
      ∀ y ∈ E, (∀ x ∈ H, y ∈ rightDomain mul x) →
        ∀ x ∈ F, y ∈ rightDomain mul x

def twoSidedIdeal {S : Type} (mul : S → S → S → Prop) (J E : Set S) : Prop :=
  J ⊆ E ∧ ∀ x ∈ J, ∀ y ∈ E, ∀ z, (mul x y z ∨ mul y x z) → z ∈ J

def betaDomains {S : Type} [TopologicalSpace S]
    (mul : S → S → S → Prop) (A : Set S) : Set (StoneCech S) :=
  {u | ∀ x ∈ A, u ∈ closure (stoneCechUnit '' rightDomain mul x)}

theorem main :
    (¬ ∀ (S : Type) [TopologicalSpace S] [DiscreteTopology S]
      (l : ℕ) (mul : S → S → Option S) (_ : associative mul)
      (E J : Set (Fin l → S)),
        let op := productRelation mul l
        closedUnder op E → adequate op E → cofinalDomains op E univ →
        (∀ a : S, (fun _ => a) ∈ E) → twoSidedIdeal op J E →
        adequate op J → cofinalDomains op J E →
        stoneCechUnit '' J ⊆ betaDomains op J) ∧
    (∀ (S : Type) [TopologicalSpace S] [DiscreteTopology S]
      (mul : S → S → Option S), associative mul →
        ∀ y : S,
          stoneCechUnit y ∈ betaDomains (fun a b c => mul a b = some c) univ ↔
            ∀ x : S, (mul x y).isSome) := by
  sorry

end OMA.S_mo_299134
