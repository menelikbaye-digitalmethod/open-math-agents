import Mathlib

/-!
# A308617: Repeated A088387 values between consecutive primes

Source: https://oeis.org/A308617
-- Credit: @julianibarz

Statement:
Conjecture: N = 2. Checked up to 10^8.
Here N > 1 is the number of solutions to A088387(i) = p in the
interval prevprime(i)..nextprime(i).

Conventions:
- The OEIS offset is 1,1. The increasing sequence is represented by its
  set of terms a308617, rather than by a zero-based enumeration.
- A088387(n) is the prime base of the largest prime power in the prime
  factorization of n, as in the entry's Maple code. Its value at 1 is 1;
  the unused argument 0 is assigned 1 as well.
- q and r are consecutive primes. The interval is closed, as in the
  source title; solutions count distinct integer arguments in that interval.
- The conjecture is per repeated prime value p, not per gap: the source
  gives an example of two different repeated values in the same gap.
- The live entry and b-file were inaccessible; the saved full OEIS entry
  supplies the definition, examples, terms, offset and conjecture.
-/

namespace OMA.S_oeis_a308617

def a088387 (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    (n.primeFactors.sup (fun p => p ^ n.primeFactorsList.count p)).minFac

def consecutivePrimes (q r : ℕ) : Prop :=
  Nat.Prime q ∧ Nat.Prime r ∧ q < r ∧
    ∀ k ∈ Finset.Ioo q r, ¬ Nat.Prime k

def solutions (q r p : ℕ) : Finset ℕ :=
  (Finset.Icc q r).filter (fun i => a088387 i = p)

def termsInGap (q r : ℕ) : Finset ℕ :=
  (Finset.Icc q r).filter (fun i => 1 < (solutions q r (a088387 i)).card)

def a308617 : Set ℕ :=
  {i | ∃ q r : ℕ, consecutivePrimes q r ∧ i ∈ termsInGap q r}

theorem main :
    ∀ q r p : ℕ, consecutivePrimes q r → Nat.Prime p →
      1 < (solutions q r p).card → (solutions q r p).card = 2 := by
  sorry

end OMA.S_oeis_a308617
