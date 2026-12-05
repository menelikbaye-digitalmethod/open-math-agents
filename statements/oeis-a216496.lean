import Mathlib

/-!
# A216496: Primes that are not in A094383

Source: https://oeis.org/A216496
-- Credit: @julianibarz

Statement:
Conjecture: a(25)=557 is the last term.

Conventions:
- The OEIS offset is 1: a n is the nth term in increasing order for n ≥ 1.
- A094383 consists of primes p for which some positive integer d makes
  p-d, p-2*d, and p-3*d prime. As in the source program, require 3*d < p.
- The finite search bound d ≤ p/3 is redundant when 3*d < p, and makes
  membership decidable. All subtractions are in ℕ and are exact under this guard.
- A216496 consists of primes outside A094383. Nat.nth is zero-indexed, so
  a n uses index n-1. Its default value 0 at missing indices is not a term.
- Last term means that no member of A216496 is greater than 557.
-/

namespace OMA.S_oeis_a216496

def InA094383 (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ d ∈ Finset.Icc 1 (p / 3),
    3 * d < p ∧ Nat.Prime (p - d) ∧ Nat.Prime (p - 2 * d) ∧ Nat.Prime (p - 3 * d)

instance : DecidablePred InA094383 := fun p => by
  unfold InA094383
  infer_instance

def IsTerm (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ InA094383 p

instance : DecidablePred IsTerm := fun p =>
  inferInstanceAs (Decidable (Nat.Prime p ∧ ¬ InA094383 p))

noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsTerm (n - 1)

theorem main : a 25 = 557 ∧ ∀ p : ℕ, IsTerm p → p ≤ 557 := by
  sorry

end OMA.S_oeis_a216496
