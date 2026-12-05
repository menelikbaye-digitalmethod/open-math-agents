import Mathlib

/-!
# A243228: Number of isoscent sequences of length n with exactly two ascents.

Source: https://oeis.org/A243228
Credit: @timlantin

Conjecture (Colin Barker, May 05 2019, in the formula section of A243228):
  G.f.: x^4*(3 - 5*x + x^2)*(1 - x - x^2) / ((1 - x)^3*(1 - 2*x)^2*(1 - 4*x + 3*x^2 + x^3)).

Reading of the source:
* A243228 is column k=2 of A242351 (Joerg Arndt and Alois P. Heinz), whose comment defines:
  an isoscent sequence of length n is an integer sequence [s(1),...,s(n)] with s(1) = 0 and
  0 <= s(i) <= 1 plus the number of level steps in [s(1),...,s(i)].
* A level step is a pair of adjacent equal entries s(j) = s(j+1); an ascent is a pair of
  adjacent entries with s(j) < s(j+1). `levels` and `ascents` count them in a list.
* The bound on s(i) is stated literally: `levels (s.take (i + 1))` is the number of level steps
  in the prefix [s(1),...,s(i)] (0-indexed position i, so the prefix has i+1 entries). Counting
  the level steps of the shorter prefix [s(1),...,s(i-1)] instead (as the Maple program of
  A242351 does) gives the same sequences: the two counts differ only when s(i) = s(i-1), and
  then s(i) already satisfies the bound of s(i-1).
* Entries are natural numbers, so 0 <= s(i) is automatic. The empty sequence is isoscent
  (A242351 has T(0,0) = 1); it has no ascents, so it does not matter here.
* The OEIS offset is 4. `a n` is defined for all n and is 0 for n < 4, in agreement with the
  factor x^4 of the generating function.
* The generating function identity is stated in the ring of formal power series over the
  integers with the denominator cleared; the denominator has constant term 1, so this is
  equivalent to the quotient form.
* Checked numerically: a brute-force count from this definition for n <= 7 and a state
  recursion for n <= 39 agree with the OEIS data (3, 25, 128, 525, 1901, ...) and with the
  expansion of the conjectured generating function.
-/

namespace OMA.S_oeis_a243228

open PowerSeries

/-- The number of level steps (adjacent equal entries) of a finite sequence. -/
def levels : List ℕ → ℕ
  | x :: y :: l => (if x = y then 1 else 0) + levels (y :: l)
  | _ => 0

/-- The number of ascents (adjacent entries with the first smaller than the second). -/
def ascents : List ℕ → ℕ
  | x :: y :: l => (if x < y then 1 else 0) + ascents (y :: l)
  | _ => 0

/-- Isoscent sequences: the first entry is 0, and every entry is at most 1 plus the number of
level steps in the prefix ending at that entry. -/
def IsIsoscent (s : List ℕ) : Prop :=
  s.headD 0 = 0 ∧ ∀ i < s.length, s.getD i 0 ≤ 1 + levels (s.take (i + 1))

/-- A243228(n): the number of isoscent sequences of length n with exactly two ascents. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {s : List ℕ | s.length = n ∧ IsIsoscent s ∧ ascents s = 2}

theorem main :
    (PowerSeries.mk fun n => (a n : ℤ)) *
        ((1 - X) ^ 3 * (1 - 2 * X) ^ 2 * (1 - 4 * X + 3 * X ^ 2 + X ^ 3)) =
      X ^ 4 * (3 - 5 * X + X ^ 2) * (1 - X - X ^ 2) := by
  sorry

end OMA.S_oeis_a243228
