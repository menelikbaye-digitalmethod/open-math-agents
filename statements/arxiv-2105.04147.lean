import Mathlib

/-!
# Disjointness and nesting of fragmentary combinatorial weights

Xavier Caruso, Agnès David, and Ariane Mézard,
*Combinatorics of Serre weights in the potentially Barsotti–Tate setting*,
Lemma 2.2.2.
https://arxiv.org/abs/2105.04147

The three sets of partial weights come from Definition 2.1.4. Lists store
the newest binary coordinate first. At each index the bb weights are
disjoint from both other sets, and the ab and ba sets are nested.
-/

namespace OMA.S_arxiv_2105_04147

inductive Letter where
  | A | B | AB | O
  deriving DecidableEq

def sameClass (a b : Letter) : Prop :=
  (a = .A ∨ a = .AB) ↔ (b = .A ∨ b = .AB)

def IsFragment (ℓ : ℕ) (F : ℕ → Letter × Letter) : Prop :=
  0 < ℓ ∧ ((F 0).1 = .O ∨ (F 0).2 = .O) ∧ F 0 ≠ (.O, .O) ∧
    (∀ i, 0 < i → i < ℓ → (F i).1 ≠ .O ∧ (F i).2 ≠ .O) ∧
    (∀ i, i + 1 < ℓ → (F i).1 ≠ .AB ∧ (F i).2 ≠ .AB) ∧
    (1 < ℓ → ((F (ℓ - 1)).1 = .AB ∨ (F (ℓ - 1)).2 = .AB) ∧
      F (ℓ - 1) ≠ (.AB, .AB))

def addBit (b : Bool) (s : Set (List Bool)) : Set (List Bool) :=
  List.cons b '' s

noncomputable def partialWeights (ℓ : ℕ) (F : ℕ → Letter × Letter) :
    ℕ → Set (List Bool) × Set (List Bool) × Set (List Bool) := by
  classical
  exact fun i => Nat.rec
    (if ℓ = 1 ∧ ((F 0).1 = .A ∨ (F 0).1 = .B ∨ (F 0).2 = .A ∨ (F 0).2 = .B)
      then ∅ else {[true]},
      if (F 0).1 = .O then ∅ else {[false]},
      if (F 0).2 = .O then ∅ else {[false]})
    (fun j (bb, ab, ba) =>
      (addBit true (if sameClass (F j).1 (F j).2 then ab ∪ ba else bb),
        addBit false (if sameClass (F (j + 1)).1 (F j).1 then ab else ba ∪ bb),
        addBit false (if sameClass (F (j + 1)).2 (F j).2 then ba else ab ∪ bb))) i

theorem main : ∀ (ℓ : ℕ) (F : ℕ → Letter × Letter), IsFragment ℓ F →
    ∀ (i : ℕ), i < ℓ →
    let (bb, ab, ba) := partialWeights ℓ F i
    Disjoint ab bb ∧ Disjoint ba bb ∧ (ab ⊆ ba ∨ ba ⊆ ab) := by
  sorry

end OMA.S_arxiv_2105_04147
