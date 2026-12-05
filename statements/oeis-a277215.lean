import Mathlib

/-!
# Alternating Collatz trajectories ending at their maximum

Source: https://oeis.org/A277215

The conjecture asks whether, for every n, some odd multiplier q makes the first 2n steps
from 2*(q*2^n - 1) alternate between halving and tripling plus one and end at the
maximum of the trajectory.

Formalization notes:
* The start and proposed maximum are 2*(q*2^n - 1) and 2*(q*3^n - 1), respectively.
  As in the entry, q is odd and not a multiple of 3, and the start is not 1 modulo 3.
  The products inside the subtractions are positive for any such q.
* Each of the first n even terms before the endpoint is 2 modulo 4, so its half is odd.
  The odd term must exceed 1 so that the next step is taken. The endpoint is 0 modulo 4,
  so the alternating run cannot continue.
* The positive trajectory stops at its first 1, as in the entry's program.
  Fixing 1 under iteration lets the maximum be expressed as a bound at every time.
  The entry explicitly uses the fixed trajectory at 0 for n = 0.
* Existence of an admissible multiplier gives a least admissible start by well-ordering.
  The conjecture only asks for existence, leaving the actual minimum unspecified.
-/

namespace OMA.S_oeis_a277215

def collatz (x : ℕ) : ℕ :=
  if x = 1 then 1 else if x % 2 = 0 then x / 2 else 3 * x + 1

def start (n q : ℕ) : ℕ := 2 * (q * 2 ^ n - 1)

def endpoint (n q : ℕ) : ℕ := 2 * (q * 3 ^ n - 1)

def Admissible (n q : ℕ) : Prop :=
  q % 2 = 1 ∧ q % 3 ≠ 0 ∧ start n q % 3 ≠ 1 ∧
  (∀ j < n,
    (collatz^[2 * j]) (start n q) % 4 = 2 ∧
    1 < (collatz^[2 * j + 1]) (start n q)) ∧
  (collatz^[2 * n]) (start n q) = endpoint n q ∧
  endpoint n q % 4 = 0 ∧
  (start n q = 0 ∨ ∃ t, (collatz^[t]) (start n q) = 1) ∧
  ∀ t, (collatz^[t]) (start n q) ≤ endpoint n q

theorem main : ∀ n : ℕ, ∃ q : ℕ, Admissible n q := by
  sorry

end OMA.S_oeis_a277215
