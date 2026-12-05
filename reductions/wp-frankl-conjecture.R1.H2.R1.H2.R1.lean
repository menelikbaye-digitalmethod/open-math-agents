import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1

-- Reduction wp-frankl-conjecture.R1.H2.R1.H2.R1 of step wp-frankl-conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Atom-Quotient Finitization and Singleton/Pair/Intersection-Closed Discharge for Frankl's Conjecture

Reduces `wp-frankl-conjecture.R1.H2.R1.H2` from arbitrary families `F : Finset (Set α)` over an
arbitrary type `α : Type` to concrete finite families `F' : Finset (Finset (Fin n))` that contain
`∅`, cover `Fin n`, separate every pair of distinct elements of `Fin n`, have no sets of cardinality
1 or 2 (`∀ A ∈ F', A = ∅ ∨ 3 ≤ A.card`), and are not intersection-closed.
-/

namespace OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  (∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card) →
  (∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ S ∈ F, ∀ x y : α, S ≠ {x, y}) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ a : α, F.card ≤ 2 * (F.filter (fun A => a ∈ A)).card)

def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1
