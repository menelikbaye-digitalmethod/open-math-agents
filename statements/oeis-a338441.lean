import Mathlib

/-!
# OEIS A338441: permutation of the squarefree numbers

Source: https://oeis.org/A338441
Credit: @max-otc

Claim: the lexicographically earliest sequence of distinct squarefree numbers such that, for every prime p, every maximal run of consecutive multiples of p has length exactly 3, is a permutation of the squarefree numbers.
Conventions: the sequence is encoded as f : ℕ → ℕ with f i the term of OEIS index i+1 (offset 1). 'Lexicographically earliest' means valid and not lexicographically above any other valid sequence. If no such sequence exists the statement is vacuous.
-/

namespace OMA.S_oeis_a338441

/-- Validity: injective, all terms squarefree, and for every prime p each maximal run of multiples of p
starting at index s has exactly the length 3. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i, Squarefree (f i)) ∧
  ∀ p : ℕ, p.Prime → ∀ s : ℕ, p ∣ f s → (s = 0 ∨ ¬ p ∣ f (s - 1)) →
    p ∣ f (s + 1) ∧ p ∣ f (s + 2) ∧ ¬ p ∣ f (s + 3)

/-- f is valid and no valid sequence is lexicographically smaller. -/
def IsLexMin (f : ℕ → ℕ) : Prop :=
  Valid f ∧ ∀ g : ℕ → ℕ, Valid g → ¬ Pi.Lex (· < ·) (· < ·) g f

theorem main : ∀ f : ℕ → ℕ, IsLexMin f → Set.range f = {n : ℕ | Squarefree n} := by
  sorry

end OMA.S_oeis_a338441
