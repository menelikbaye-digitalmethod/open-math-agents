import Mathlib

/-!
# A390468: Average of the Ulam-Warburton and toothpick cellular automata

Source: https://oeis.org/A390468
Author of the entry: Omar E. Pol, Nov 06 2025.

Conjectures (from the formula section of the entry):
"Conjecture 1: a(2^k) = 4^k, k >= 0."
"Conjecture 2: a(2^k) = 1 + A323650(2^k), k >= 1."

Formalization notes.
* Offset 0. The entry defines a(n) = (A147562(n) + A139250(n))/2; the average is taken in
  the rationals, so no truncation happens.
* `uw` is A147562 (Ulam-Warburton automaton), given by the closed formula used in the
  Mathematica program of the entry: a(0) = 0, a(1) = 1, and for m >= 1 the m-th increment is
  4*3^(wt(m)-1), where wt(m) is the binary weight, written `(Nat.digits 2 m).sum`.
* `tp` is A139250 (toothpick automaton), given by the recurrence used in the entry's program
  (after David A. Corneth): a(0) = 0, a(1) = 1, and for n >= 2, writing 2^i for the largest
  power of 2 not above n (i = `Nat.log 2 n`, i.e. BitLength(n) - 1),
  a(n) = (2*4^i + 1)/3 + 2*a(n - 2^i) + a(n - 2^i + 1) - 1.
  The division is exact and the sum before the final - 1 is at least 1, so natural number
  arithmetic does not truncate.
* `fg` is A323650 (flower garden sequence), given by the Mathematica program of that entry:
  the accumulated sums, starting from 0, of the list L(0), 2*L(0), L(1), 2*L(1), ..., where
  L(m) is the m-th increment of A147562 (L(0) = 1, L(m) = 4*3^(wt(m)-1) for m >= 1).
* Both conjectures are stated as a conjunction over the ranges given in the entry.
-/

namespace OMA.S_oeis_a390468

/-- Increments of A147562: 1 at m = 0, otherwise 4*3^(binary weight of m - 1). -/
def L (m : ℕ) : ℕ := if m = 0 then 1 else 4 * 3 ^ ((Nat.digits 2 m).sum - 1)

/-- A147562: number of ON cells in the Ulam-Warburton automaton after n stages. -/
def uw : ℕ → ℕ
  | 0 => 0
  | n + 1 => uw n + L n

/-- A139250: number of toothpicks after n stages. -/
def tp (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else
    (2 ^ (2 * Nat.log 2 n + 1) + 1) / 3 + 2 * tp (n - 2 ^ Nat.log 2 n)
      + tp (n - 2 ^ Nat.log 2 n + 1) - 1
termination_by n
decreasing_by
  all_goals
    have h1 : 2 ≤ 2 ^ Nat.log 2 n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.log 2 n :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_log_of_pow_le (by norm_num) (by omega))
    have h2 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    omega

/-- A323650: flower garden sequence. -/
def fg : ℕ → ℕ
  | 0 => 0
  | m + 1 => fg m + (m % 2 + 1) * L (m / 2)

/-- A390468. -/
def a (n : ℕ) : ℚ := ((uw n : ℚ) + (tp n : ℚ)) / 2

theorem main :
    (∀ k : ℕ, a (2 ^ k) = 4 ^ k) ∧
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k) = 1 + (fg (2 ^ k) : ℚ)) := by
  sorry

end OMA.S_oeis_a390468
