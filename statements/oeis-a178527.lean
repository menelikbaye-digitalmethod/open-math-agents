import Mathlib

open Finset

namespace OMA.S_oeis_a178527

def inSequence (p : ℕ) : Prop :=
  p.Prime ∧ (2 < (p-2).primeFactors.card ∨ 2 < (p+2).primeFactors.card)

def count (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : ℕ :=
  ((range (x+1)).filter P).card

def ordinaryPair (p : ℕ) : Prop := p.Prime ∧ (p+4).Prime

def sequencePair (p : ℕ) : Prop := inSequence p ∧ inSequence (p+4)

instance (p : ℕ) : Decidable (inSequence p) := by
  unfold inSequence
  infer_instance

instance (p : ℕ) : Decidable (ordinaryPair p) := by
  unfold ordinaryPair
  infer_instance

instance (p : ℕ) : Decidable (sequencePair p) := by
  unfold sequencePair
  infer_instance

/-- The entry's second conjecture, with pairs counted once both primes
are at most x, and with the positive denominators cleared. -/
theorem main : ∀ x : ℕ, 107 ≤ x →
    count ordinaryPair (x-4) * count inSequence x <
      count sequencePair (x-4) * count Nat.Prime x := by
  sorry

end OMA.S_oeis_a178527
