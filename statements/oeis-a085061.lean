import Mathlib

/-!
# A085061: a(0) = 1; a(n+1) is the largest positive number (of at most two) such that abs(a(n) - a(n+1)) is the smallest prime not occurring earlier as difference of successive terms and a(n) + a(n+1) is composite.

Source: https://oeis.org/A085061
Credit: @ivillar

Status: false as stated (counterexample n = 24: a(29) = 485 < a(24) = 594; also a(28) = a(24) =
594), kept as the target of a disproof.

Conjectures in the comments of A085061 (Amarnath Murthy and Meenakshi Srikanth, Jun 27 2003):
Conjecture 1: a(n+5) > a(n).
Conjecture 2: There are no numbers which occur more than once.

A085061 (offset 0; edited, corrected and extended by Klaus Brockhaus, Jun 28 2003): data 1, 3, 6,
19, 14, 21, 4, 23, 34, 57, 86, 117, 158, 121, 164, 211, 264, 205, 266, 199, 270, 353, 426, 505,
594, 691, 590, 487, 594, 485, 598, ...

Example of the entry: a(5) = 21; the smallest primes not occurring earlier as difference of
successive terms are 11 and 17; for 11 the two numbers x with abs(21 - x) = 11 are 10 and 32,
but neither 21 + 10 = 31 nor 21 + 32 = 53 is composite; for 17 they are 4 and 38, and
21 + 4 = 25 is composite while 21 + 38 = 59 is not; hence a(6) = 4.

Formalization notes:
* A candidate successor of x for the difference p is a positive y with abs(x - y) = p (that is,
  y = x + p or y + p = x) and x + y composite (`Cand`). From the current term x and the list
  `used` of the differences of successive terms so far, the step takes the smallest prime p not
  in `used` that has a candidate successor of x (`Good`, `Nat.find`), and then the larger of the
  (at most two) candidates x + p and x - p: x + p if it is a candidate, else x - p. This is the
  reading of the definition given by the example and by the PARI program of the entry, and it
  reproduces all 52 terms of the data (n = 0..51). The value (0, used) when no such prime exists
  is only a placeholder.
* `st n` is the pair (a(n), the differences |a(k+1) - a(k)| for k < n, the latest first), and
  a(n) is its first component.
* The two conjectures are stated as one conjunction, for every n ≥ 0 (the offset is 0):
  a(n) < a(n+5), and `a` is injective. On the data both fail: a(29) = 485 < a(24) = 594, and
  a(28) = a(24) = 594.
-/

namespace OMA.S_oeis_a085061

/-- y is a candidate successor of x for the difference p: y > 0, abs(x - y) = p and x + y is
composite. -/
def Cand (x p y : ℕ) : Prop :=
  0 < y ∧ (y = x + p ∨ y + p = x) ∧ 1 < x + y ∧ ¬ (x + y).Prime

/-- p is a prime, not among the earlier differences `used`, with a candidate successor of x. -/
def Good (x : ℕ) (used : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ used ∧ ∃ y, Cand x p y

open Classical in
/-- One step: the smallest good prime p, and the larger candidate x + p or x - p. -/
noncomputable def step (s : ℕ × List ℕ) : ℕ × List ℕ :=
  if h : ∃ p, Good s.1 s.2 p then
    (if Cand s.1 (Nat.find h) (s.1 + Nat.find h) then s.1 + Nat.find h else s.1 - Nat.find h,
      Nat.find h :: s.2)
  else (0, s.2)

/-- The state after n steps: (a(n), the differences of successive terms so far). -/
noncomputable def st : ℕ → ℕ × List ℕ
  | 0 => (1, [])
  | n + 1 => step (st n)

/-- A085061(n). -/
noncomputable def a (n : ℕ) : ℕ := (st n).1

/-- Conjectures 1 and 2 of the entry. -/
theorem main : (∀ n : ℕ, a n < a (n + 5)) ∧ Function.Injective a := by
  sorry

end OMA.S_oeis_a085061
