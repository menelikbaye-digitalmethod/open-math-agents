import Mathlib

/-!
# A227589: Maximum label within a minimal labeling of n identical 4-sided dice yielding the most possible sums.

Source: https://oeis.org/A227589
Credit: @ivillar

Status: false as stated (counterexample: the coefficient of x^0 of the g.f. identity; the g.f. as
printed gives a(0) = -1, but a(0) = 1), kept as the target of a disproof.

Conjectures in the formula section of A227589:
Conjecture: a(n) = (n^2 + 3n + 5 - (-1)^n)/2 for n > 1.
Conjecture: a(n) = 2*a(n-1)-2*a(n-3)+a(n-4) for n>5. G.f.: (x^5-x^4-x^2+2*x+1) / ((x-1)^3*(x+1)).
- Colin Barker, Aug 01 2013
(The comment of the entry notes that the closed form is an upper bound for a(n), by the labeling
(1, 2, (n^2+n+4)/2, (n^2+3n+5-(-1)^n)/2), and that a computer search shows this labeling is
optimal for n = 2..53.)

A227589 (offset 0, Jens Voß, Jul 17 2013): data 1, 4, 7, 12, 16, 23, 29, 38, 46, 57, 67, 80, ...
Example of the entry: three tetrahedra labeled (1, 2, 8, 12) yield 20 possible sums, no labeling
yields more, and no labeling with labels < 12 yields 20 sums, so a(3) = 12.

Formalization notes:
* A labeling is a map `l : Fin 4 → ℕ` with positive labels (the labels need not be distinct). The
  possible sums of n dice with this labeling are the sums l(f 1) + ... + l(f n) over all outcomes
  f : Fin n → Fin 4. A labeling yields the most possible sums when no positive labeling yields
  more. a(n) is the least k such that some labeling with all labels in [1, k] yields the most
  possible sums, i.e. the maximum label of a minimal such labeling. (For n = 0 every labeling
  yields the single sum 0, so a(0) = 1, as in the data.)
* The three conjectures are stated as one conjunction: the closed form in `ℚ` for n > 1, the
  recurrence in `ℤ` for n > 5, and the g.f. Sum_{n>=0} a(n) x^n as an identity of formal power
  series over `ℤ` with the denominator cleared.
* As printed, the g.f. gives the negatives of the terms (-1, -4, -7, ...): its denominator
  (x-1)^3*(x+1) has constant coefficient -1, and its numerator has constant coefficient 1. The
  closed form and the recurrence agree with the data.
-/

namespace OMA.S_oeis_a227589

open PowerSeries

/-- The set of possible sums of n dice, each with the four face labels `l`. -/
def sums (n : ℕ) (l : Fin 4 → ℕ) : Finset ℕ :=
  Finset.univ.image fun f : Fin n → Fin 4 => ∑ i, l (f i)

/-- `l` is a labeling with positive labels yielding the most possible sums for n dice. -/
def IsBest (n : ℕ) (l : Fin 4 → ℕ) : Prop :=
  (∀ i, 1 ≤ l i) ∧ ∀ l' : Fin 4 → ℕ, (∀ i, 1 ≤ l' i) → (sums n l').card ≤ (sums n l).card

/-- A227589(n): the least k such that some labeling with all labels in [1, k] yields the most
possible sums for n dice. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ l : Fin 4 → ℕ, IsBest n l ∧ ∀ i, l i ≤ k}

/-- The conjectures of the entry: closed form, recurrence and g.f. -/
theorem main :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = ((n : ℚ) ^ 2 + 3 * n + 5 - (-1) ^ n) / 2) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1)) = X ^ 5 - X ^ 4 - X ^ 2 + 2 * X + 1 := by
  sorry

end OMA.S_oeis_a227589
