import Mathlib

/-!
# Induction on formulas of the language with constants

Athanassios Tzouvaras, *Consequences of Vopěnka's Principle over weak set
theories*, Definitions 2.5–2.7 and Lemma 2.8.
https://arxiv.org/abs/2303.15045

Formulas are witnessed by a finite sequence of formation steps, with each
non-atomic step referring to earlier positions. A class of formulas containing
the atomic formulas and closed under all three formation rules is the whole
class of formulas.
-/

namespace OMA.S_arxiv_2303_15045

/-- A natural-number variable or a constant indexed by the given set. -/
abbrev Term (A : Type*) := ℕ ⊕ A

inductive Atom (A : Type*)
  | equal (s t : Term A)
  | unary (t : Term A)
  | binary (s t : Term A)

inductive Formula (A : Type*)
  | atom (a : Atom A)
  | neg (φ : Formula A)
  | conj (φ ψ : Formula A)
  | ex (m : ℕ) (φ : Formula A)

/-- A formation sequence with its final formula at index n. -/
def formed {A : Type*} (φ : Formula A) : Prop :=
  ∃ (n : ℕ) (f : Fin (n + 1) → Formula A), f (Fin.last n) = φ ∧
    ∀ k, (∃ a, f k = .atom a) ∨ (∃ j < k, f k = .neg (f j)) ∨
      (∃ j < k, ∃ l < k, f k = .conj (f j) (f l)) ∨
      (∃ j < k, ∃ m, f k = .ex m (f j))

theorem main : ∀ {A : Type*} (X : Set (Formula A)),
    X ⊆ {φ | formed φ} →
    (∀ a, Formula.atom a ∈ X) →
    (∀ φ ∈ X, Formula.neg φ ∈ X) →
    (∀ φ ∈ X, ∀ ψ ∈ X, Formula.conj φ ψ ∈ X) →
    (∀ m φ, φ ∈ X → Formula.ex m φ ∈ X) →
    X = {φ | formed φ} := by
  sorry

end OMA.S_arxiv_2303_15045
