import Mathlib

/-!
# OEIS A244242: Chai Wah Wu's conjectured linear recurrence (for n > 57) and rational g.f. for the number of partitions of n into 6 parts whose i-th smallest part is different from i

Source: https://oeis.org/A244242 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A244242: Number of partitions of n into 6 parts such that every i-th smallest part (counted with multiplicity) is different from i.
The conjecture, as the entry gives it:
  Conjectures from Chai Wah Wu, Apr 18 2024: a(n) = a(n-1) + a(n-2) - a(n-5) - 2*a(n-7) + a(n-9) + a(n-10) + a(n-11) + a(n-12) - 2*a(n-14) - a(n-16) + a(n-19) + a(n-20) - a(n-21) for n > 57. G.f.: x^27*(-x^30 + 2*x^25 + 2*x^24 + 2*x^23 + 4*x^22 + 2*x^21 + x^20 - 9*x^19 - 12*x^18 - 16*x^17 - 12*x^16 + x^15 + 13*x^14 + 24*x^13 + 25*x^12 + 20*x^11 + 3*x^10 - 11*x^9 - 23*x^8 - 22*x^7 - 15*x^6 - 6*x^5 + 5*x^4 + 9*x^3 + 9*x^2 + 5*x + 1)/((x - 1)^6*(x + 1)^3*(x^2 + 1)*(x^2 - x + 1)*(x^2 + x + 1)^2*(x^4 + x^3 + x^2 + x + 1)).

Formalization notes:
* A partition of n into 6 parts is a `Nat.Partition n` whose multiset of parts has 6 elements.
  Its parts in increasing order, counted with multiplicity, are the list `p.parts.sort (· ≤ ·)`;
  the i-th smallest part (i = 1..6) is the entry of that list at index i - 1, and the condition
  is that this entry is different from i. With the 0-based index j = i - 1 this reads
  `(p.parts.sort (· ≤ ·))[j] ≠ j + 1` for every valid index j.
* `a n` is defined for every natural n as the number of such partitions. The entry has offset
  27; the definition gives a(n) = 0 for n < 27 (the smallest admissible partition is
  2 + 3 + 4 + 5 + 6 + 7), so the power series ∑_{n ≥ 0} a(n) x^n is the g.f. of the entry.
* The recurrence is stated in ℤ for every n ≥ 58 (the entry's "for n > 57"); all indices
  n - 1, ..., n - 21 are then at least 37, so natural-number subtraction is exact.
* The g.f. is stated as an identity of formal power series over ℚ, cleared of its denominator:
  (∑ a(n) x^n) * denominator = numerator, with numerator and denominator factors written
  exactly as in the entry. The denominator has constant term 1, so it is a unit and the
  identity is equivalent to the quotient form.
* Controls: the proof file derives from this definition a(n) = 0 for n < 27 and
  a(27), ..., a(57) = 1, 6, 16, 31, 52, 76, 107, 143, 184, 233, 289, 354, 427, 512, 606, 716,
  835, 972, 1122, 1292, 1476, 1685, 1909, 2161, 2432, 2734, 3057, 3417, 3799, 4222, 4673, the
  first 31 terms of the entry's DATA.
-/

namespace OMA.S_oeis_a244242

/-- A244242: the number of partitions of n into 6 parts whose i-th smallest part (counted with
multiplicity) is different from i, for every i = 1..6. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : n.Partition // p.parts.card = 6 ∧
    ∀ (i : ℕ) (h : i < (p.parts.sort (· ≤ ·)).length), (p.parts.sort (· ≤ ·))[i] ≠ i + 1}

/-- Wu's conjectures: the recurrence for n > 57 and the rational g.f. -/
theorem main : (∀ n : ℕ, 58 ≤ n → (a n : ℤ) =
      a (n - 1) + a (n - 2) - a (n - 5) - 2 * a (n - 7) + a (n - 9) + a (n - 10) + a (n - 11)
      + a (n - 12) - 2 * a (n - 14) - a (n - 16) + a (n - 19) + a (n - 20) - a (n - 21)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((PowerSeries.X - 1) ^ 6 * (PowerSeries.X + 1) ^ 3 * (PowerSeries.X ^ 2 + 1)
        * (PowerSeries.X ^ 2 - PowerSeries.X + 1) * (PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 2
        * (PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.X ^ 27 *
        (-PowerSeries.X ^ 30 + 2 * PowerSeries.X ^ 25 + 2 * PowerSeries.X ^ 24
          + 2 * PowerSeries.X ^ 23 + 4 * PowerSeries.X ^ 22 + 2 * PowerSeries.X ^ 21
          + PowerSeries.X ^ 20 - 9 * PowerSeries.X ^ 19 - 12 * PowerSeries.X ^ 18
          - 16 * PowerSeries.X ^ 17 - 12 * PowerSeries.X ^ 16 + PowerSeries.X ^ 15
          + 13 * PowerSeries.X ^ 14 + 24 * PowerSeries.X ^ 13 + 25 * PowerSeries.X ^ 12
          + 20 * PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 10 - 11 * PowerSeries.X ^ 9
          - 23 * PowerSeries.X ^ 8 - 22 * PowerSeries.X ^ 7 - 15 * PowerSeries.X ^ 6
          - 6 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 4 + 9 * PowerSeries.X ^ 3
          + 9 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1) := by
  sorry

end OMA.S_oeis_a244242
