import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime

/-!
# A337431. Repeated largest prime factors of Mersenne numbers

Source: https://oeis.org/A337431 (Thomas Ordowski, August 2026).
For k ≥ 2 both neighbors of 2^k have prime factors. Existence of a
later repetition is equivalent to existence of a first later repetition
by well-ordering. The source singles out k = 109 as an exception.
Credit: @darad124.
-/

namespace OMA.S_oeis_a337431

def largest (n p : Nat) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ q : Nat, q.Prime → q ∣ n → q ≤ p

def member (k : Nat) : Prop :=
  ∃ p, largest (2^k-1) p ∧ ∀ q : Nat, q.Prime → q ∣ 2^k+1 → q < p

def repeats (k : Nat) : Prop :=
  ∃ m > k, ∃ p, largest (2^k-1) p ∧ largest (2^m-1) p

theorem main : ∀ k : Nat, 2 ≤ k → k ≠ 109 → (member k ↔ repeats k) := by
  sorry

end OMA.S_oeis_a337431
