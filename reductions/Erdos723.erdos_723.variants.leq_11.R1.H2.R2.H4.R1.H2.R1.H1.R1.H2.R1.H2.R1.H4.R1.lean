import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.FinCases

/-!
Reduction `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1`.
Splits the four 13-to-15-edge `A <= 2` pair-only weight-19 heavy-line graphs
(the two 13-edge `K_6 - 2e` graphs, `K_6 - e`, and `K_6`) into individual single-graph leaves.
-/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

open Finset

-- 13-edge graph (missing two incident edges: (3,5) and (4,5)).
def H1 : Prop :=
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
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pat : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36]
    ∃ e : Equiv.Perm (Fin 6), (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset

-- 13-edge graph (missing two disjoint edges: (3,4) and (2,5)).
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
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pat : List Nat := [3,5,6,9,10,12,17,18,20,33,34,40,48]
    ∃ e : Equiv.Perm (Fin 6), (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset

-- 14-edge graph K_6 - e (missing single edge (4,5), |Aut| = 48).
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
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pat : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40]
    ∃ e : Equiv.Perm (Fin 6), (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset

-- 15-edge complete graph K_6 (zero missing pairs, |Aut| = 720).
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
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pat : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
    ∃ e : Equiv.Perm (Fin 6), (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  rintro ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, i, himg⟩
  fin_cases i
  · exact h1 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, himg⟩
  · exact h2 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, himg⟩
  · exact h3 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, himg⟩
  · exact h4 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, himg⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
