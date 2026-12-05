import Mathlib

/-!
# OEIS A026219: Barker's conjectured g.f. and recurrence for the position of n in A026218

Source: https://oeis.org/A026219 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A026219: Position of n in A026218. (Offset 1.)
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Oct 15 2019: G.f.: x*(1 + 2*x + 4*x^2 + x^3 + 4*x^4 + x^5 + 3*x^6) / ((1 - x)^2*(1 + x)^2*(1 - x + x^2)*(1 + x + x^2)). a(n) = a(n-2) + a(n-6) - a(n-8) for n>8.

The entries it rests on:
  A026218 (offset 1): a(n) = (1/3)*(s(n) + 2), where s(n) is the n-th number congruent to
  1 mod 3 in A026177.
  A026177 (offset 1): For n >= 2, let h = floor(n/2), L = n-h, R = n+h; then a(R) = n if n odd
  or a(L) already defined, otherwise a(L) = n. (Its program starts from a(1) = 1.)

Formalization notes:
* A026177 is built by running the entry's process. A partial sequence is a function ℕ → ℕ in
  which the value 0 means "not yet defined" (every value the process writes is >= 1).
  `start` has only a(1) = 1. `place n f` is the step for the number n: with h = n/2 (floor
  division), it writes n at position n + h if n is odd or position n - h is already defined
  in f, and otherwise at position n - h. `stage k` is the partial sequence after the numbers
  2, 3, ..., k+1 have been placed in this order.
* `A026177 p = stage (2 * p) p`. Position p cannot change after that stage: the step for n
  writes only at n - h >= n/2 or at n + h >= n, so only steps with n <= 2p can write at
  position p, and stage 2p contains all steps up to n = 2p + 1.
* "The n-th number congruent to 1 mod 3 in A026177" is read in the order of the sequence:
  it is the term A026177(p) at the n-th index p >= 1 (counting from 1) whose term is congruent
  to 1 mod 3. `Nat.nth` counts from 0, hence the argument n - 1. `A026218 n` is (s(n) + 2)/3
  with natural-number division, which is exact because s(n) is 1 mod 3.
* "Position of n in A026218" is the index k >= 1 with A026218(k) = n. `a n` is the least such
  index (`sInf`; it would be 0 if n did not occur). A026218 is a permutation of the positive
  integers, so for n >= 1 the index is unique and nothing is chosen.
* The g.f. is the offset-1 ordinary generating function Sum_{n>=1} a(n) x^n, stated as an
  identity of formal power series over ℤ with the denominator multiplied out to the left side.
  The coefficient of x^0 is set to 0 explicitly.
* The recurrence is stated in ℤ (it has a minus sign) for every n > 8, as in the entry.
* The proof file proves the entry's first listed terms 1, 2, 5, 3, 9, 4, 13, 6, 17, 7, 21, 8
  from these definitions as controls.
-/

namespace OMA.S_oeis_a026219

/-- The partial sequence before any step: only a(1) = 1 is defined (0 means "not yet defined"). -/
def start : ℕ → ℕ := fun p => if p = 1 then 1 else 0

/-- The step of the A026177 process for the number n: with h = floor(n/2), L = n - h and
R = n + h, write n at position R if n is odd or a(L) is already defined, otherwise at
position L. -/
def place (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  if n % 2 = 1 ∨ f (n - n / 2) ≠ 0 then Function.update f (n + n / 2) n
  else Function.update f (n - n / 2) n

/-- The partial sequence after the numbers 2, 3, ..., k + 1 have been placed, in this order. -/
def stage : ℕ → ℕ → ℕ
  | 0 => start
  | k + 1 => place (k + 2) (stage k)

/-- A026177(p) for p >= 1: the value at position p, final from stage 2p on. -/
def A026177 (p : ℕ) : ℕ := stage (2 * p) p

/-- A026218(n) for n >= 1: (s(n) + 2)/3, where s(n) is the n-th term of A026177 that is
congruent to 1 mod 3. -/
noncomputable def A026218 (n : ℕ) : ℕ :=
  (A026177 (Nat.nth (fun p => 1 ≤ p ∧ A026177 p % 3 = 1) (n - 1)) + 2) / 3

/-- A026219(n): the position of n in A026218 (the least index k >= 1 with A026218(k) = n). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ A026218 k = n}

/-- Barker's conjectured generating function and recurrence for A026219. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 *
          (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 6) ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 2) + a (n - 6) - a (n - 8) := by
  sorry

end OMA.S_oeis_a026219
