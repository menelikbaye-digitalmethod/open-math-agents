import Mathlib

/-!
# A294205: prime walk by single bit flips

Source: https://oeis.org/A294205
-- Credit: @julianibarz

Statement:
a(1) = 2; for n > 1, a(n) is the least prime p not already in the sequence such
that the Hamming distance between p and a(n-1) is 1.
Conjecture: this sequence is infinite.

Conventions:
- Offset 1, as in OEIS. The Hamming distance of x and y is the number of bit
  positions i where the binary digits of x and y differ (all differing positions
  are below x + y + 1, so counting over that range is exact).
- pre n is the list [a(n+1), a(n), ..., a(1)] (newest term first); next s is the
  least prime not in s at Hamming distance 1 from the head of s, and 0 if no such
  prime exists (a junk value, never reached if the conjecture holds).
- a n is the head of pre (n - 1), so a 1 = 2; a 0 is a junk value (equal to 2).
- The sequence is infinite exactly when every step is defined, i.e. when for
  every n at least 1 some prime not among a(1), ..., a(n) has Hamming distance 1
  from a(n). Up to the first failing step all terms are the genuine OEIS terms,
  so main is equivalent to the conjecture.
-/

namespace OMA.S_oeis_a294205

/-- Hamming distance between the binary representations of x and y. -/
def hammingDist (x y : ℕ) : ℕ :=
  ((Finset.range (x + y + 1)).filter (fun i => x.testBit i ≠ y.testBit i)).card

/-- p is an admissible next term after the terms s (newest first). -/
def Cand (s : List ℕ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ p ∉ s ∧ hammingDist (s.headD 0) p = 1

/-- The least admissible next term, or 0 if none exists. -/
noncomputable def next (s : List ℕ) : ℕ := by
  classical
  exact if h : ∃ p, Cand s p then Nat.find h else 0

/-- pre n = [a(n+1), ..., a(1)]. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => next (pre n) :: pre n

/-- The sequence A294205, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (pre (n - 1)).headD 0

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ (∀ i, 1 ≤ i → i ≤ n → p ≠ a i) ∧
        hammingDist (a n) p = 1 := by
  sorry

end OMA.S_oeis_a294205
