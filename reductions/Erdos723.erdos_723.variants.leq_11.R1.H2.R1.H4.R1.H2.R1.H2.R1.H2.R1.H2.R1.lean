import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic

-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.

/-! Classify the 11 remaining two-triple heavy-line patterns into two disjoint-triple
patterns, five shared-triple patterns with seven pairs, and four shared-triple
patterns with eight or nine pairs. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ H : Fin 6 → Fin 19 → Bool,
    (∀ a, (univ.filter fun p => H a p = true).card = 5) →
    (∀ a b, a ≠ b → (univ.filter fun p => H a p = true ∧ H b p = true).card ≤ 1) →
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => H a p = true
    (∀ p, (C p).card ≤ 3) →
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let x := (F.filter fun T => T.card = 2).card
    let y := (F.filter fun T => T.card = 3).card
    y = 2 → 7 ≤ x → x ≤ 9 →
    (x ≠ 7 ∨ ¬ (∃ p q : Fin 19, (C p).card = 3 ∧ (C q).card = 3 ∧ C p ∪ C q = univ)) →
    let bad : List (List Nat) := [[3,5,6,9,10,17,28,33,50],[3,5,6,9,10,20,24,44,49],[3,5,9,14,18,20,34,36,56]]
    let good : List (List Nat) := [[3,5,9,14,18,20,24,34,36,49],[3,5,9,14,18,20,24,34,36,40,49],[3,5,6,9,10,17,20,44,50],[3,5,6,9,10,17,28,36,50],[3,5,6,9,17,24,33,42,52],[3,5,6,9,17,26,34,40,52],[3,5,6,9,18,24,36,42,49],[3,5,6,9,10,17,20,24,44,50],[3,5,6,9,10,17,20,33,44,50],[3,5,6,9,10,17,28,36,40,50],[3,5,6,9,10,17,20,24,33,44,50]]
    ¬ (∃ e : Equiv.Perm (Fin 6), ∃ i : Fin 3, (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (bad[i.val]!).toFinset) →
    ∃ e : Equiv.Perm (Fin 6), ∃ i : Fin 11, (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (good[i.val]!).toFinset

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 3) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pats : List (List Nat) := [[3,5,9,14,18,20,24,34,36,49],[3,5,9,14,18,20,24,34,36,40,49]]
    ∃ e : Equiv.Perm (Fin 6), ∃ i : Fin 2, (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (pats[i.val]!).toFinset

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 3) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pats : List (List Nat) := [[3,5,6,9,10,17,20,44,50],[3,5,6,9,10,17,28,36,50],[3,5,6,9,17,24,33,42,52],[3,5,6,9,17,26,34,40,52],[3,5,6,9,18,24,36,42,49]]
    ∃ e : Equiv.Perm (Fin 6), ∃ i : Fin 5, (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (pats[i.val]!).toFinset

def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 3) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pats : List (List Nat) := [[3,5,6,9,10,17,20,24,44,50],[3,5,6,9,10,17,20,33,44,50],[3,5,6,9,10,17,28,36,40,50],[3,5,6,9,10,17,20,24,33,44,50]]
    ∃ e : Equiv.Perm (Fin 6), ∃ i : Fin 4, (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (pats[i.val]!).toFinset

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro classify noDisj noSh7 noSh89
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, hy, hx1, hx2, hDisj, notBad⟩
  classical
  have pairMeet : ∀ a b : Fin 6, a ≠ b → (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true ∧ M (.inl b) (.inl p) = true).card ≤ 1 := by
    intro a b hab
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨_, hap, hbp⟩ := mem_filter.mp hp
    obtain ⟨_, haq, hbq⟩ := mem_filter.mp hq
    have huniq := rowPairs (.inl a) (.inl b) (fun eq => hab (Sum.inl.inj eq))
    exact Sum.inl.inj (huniq.unique ⟨hap, hbp⟩ ⟨haq, hbq⟩)
  obtain ⟨e, i, hi⟩ := classify (fun a p => M (.inl a) (.inl p)) five pairMeet maxTriple hy hx1 hx2 hDisj notBad
  fin_cases i
  · exact noDisj ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨0, by decide⟩, hi⟩
  · exact noDisj ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨1, by decide⟩, hi⟩
  · exact noSh7 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨0, by decide⟩, hi⟩
  · exact noSh7 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨1, by decide⟩, hi⟩
  · exact noSh7 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨2, by decide⟩, hi⟩
  · exact noSh7 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨3, by decide⟩, hi⟩
  · exact noSh7 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨4, by decide⟩, hi⟩
  · exact noSh89 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨0, by decide⟩, hi⟩
  · exact noSh89 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨1, by decide⟩, hi⟩
  · exact noSh89 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨2, by decide⟩, hi⟩
  · exact noSh89 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxTriple, e, ⟨3, by decide⟩, hi⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
