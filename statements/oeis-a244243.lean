import Mathlib

/-!
# OEIS A244243: Chai Wah Wu's conjectured linear recurrence (for n > 77) and rational g.f. for the number of partitions of n into 7 parts whose i-th smallest part is different from i

Source: https://oeis.org/A244243 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A244243: Number of partitions of n into 7 parts such that every i-th smallest part (counted with multiplicity) is different from i.
The conjecture, as the entry gives it:
  Conjectures from Chai Wah Wu, Apr 18 2024: a(n) = a(n-1) + a(n-2) - a(n-5) - a(n-7) - a(n-8) + a(n-10) + a(n-11) + 2*a(n-12) - 2*a(n-16) - a(n-17) - a(n-18) + a(n-20) + a(n-21) + a(n-23) - a(n-26) - a(n-27) + a(n-28) for n > 77. G.f.: x^35*(-x^42 + 2*x^36 + 2*x^35 + 2*x^34 + 2*x^33 + 4*x^32 + x^31 + 2*x^30 - 3*x^29 - 8*x^28 - 14*x^27 - 25*x^26 - 24*x^25 - 16*x^24 + 4*x^23 + 29*x^22 + 50*x^21 + 58*x^20 + 56*x^19 + 28*x^18 - 8*x^17 - 47*x^16 - 75*x^15 - 76*x^14 - 60*x^13 - 28*x^12 + 10*x^11 + 42*x^10 + 55*x^9 + 53*x^8 + 33*x^7 + 14*x^6 - 5*x^5 - 18*x^4 - 19*x^3 - 14*x^2 - 6*x - 1)/(x^28 - x^27 - x^26 + x^23 + x^21 + x^20 - x^18 - x^17 - 2*x^16 + 2*x^12 + x^11 + x^10 - x^8 - x^7 - x^5 + x^2 + x - 1).

Formalization notes:
* A partition of n into 7 parts is a `Nat.Partition n` whose multiset of parts has 7 elements.
  Its parts in increasing order, counted with multiplicity, are the list `p.parts.sort (· ≤ ·)`;
  the i-th smallest part (i = 1..7) is the entry of that list at index i - 1, and the condition
  is that this entry is different from i. With the 0-based index j = i - 1 this reads
  `(p.parts.sort (· ≤ ·))[j] ≠ j + 1` for every valid index j.
* `a n` is defined for every natural n as the number of such partitions. The entry has offset
  35; the definition gives a(n) = 0 for n < 35 (the smallest admissible partition is
  2 + 3 + 4 + 5 + 6 + 7 + 8), so the power series ∑_{n ≥ 0} a(n) x^n is the g.f. of the entry.
* The recurrence is stated in ℤ for every n ≥ 78 (the entry's "for n > 77"); all indices
  n - 1, ..., n - 28 are then at least 50, so natural-number subtraction is exact.
* The g.f. is stated as an identity of formal power series over ℚ, cleared of its denominator:
  (∑ a(n) x^n) * denominator = numerator. The entry gives the denominator as one expanded
  polynomial of degree 28 and it is stated in that form, term by term; the numerator is
  x^35 times the entry's polynomial, term by term. The denominator has constant term -1, so it
  is a unit and the identity is equivalent to the quotient form.
* Controls: the proof file derives from this definition a(n) = 0 for n < 35 and
  a(35), ..., a(77) = 1, 7, 22, 48, 88, 140, 207, 291, 389, 508, 646, 809, 995, 1212, 1457,
  1742, 2061, 2425, 2833, 3295, 3808, 4386, 5024, 5737, 6522, 7394, 8349, 9406, 10559, 11827,
  13208, 14721, 16361, 18153, 20090, 22198, 24472, 26938, 29591, 32462, 35543, 38866, 42427,
  the first 43 terms of the entry's DATA.
-/

namespace OMA.S_oeis_a244243

/-- A244243: the number of partitions of n into 7 parts whose i-th smallest part (counted with
multiplicity) is different from i, for every i = 1..7. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : n.Partition // p.parts.card = 7 ∧
    ∀ (i : ℕ) (h : i < (p.parts.sort (· ≤ ·)).length), (p.parts.sort (· ≤ ·))[i] ≠ i + 1}

/-- Wu's conjectures: the recurrence for n > 77 and the rational g.f. -/
theorem main : (∀ n : ℕ, 78 ≤ n → (a n : ℤ) =
      a (n - 1) + a (n - 2) - a (n - 5) - a (n - 7) - a (n - 8) + a (n - 10) + a (n - 11)
      + 2 * a (n - 12) - 2 * a (n - 16) - a (n - 17) - a (n - 18) + a (n - 20) + a (n - 21)
      + a (n - 23) - a (n - 26) - a (n - 27) + a (n - 28)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
      (PowerSeries.X ^ 28 - PowerSeries.X ^ 27 - PowerSeries.X ^ 26 + PowerSeries.X ^ 23
        + PowerSeries.X ^ 21 + PowerSeries.X ^ 20 - PowerSeries.X ^ 18 - PowerSeries.X ^ 17
        - 2 * PowerSeries.X ^ 16 + 2 * PowerSeries.X ^ 12 + PowerSeries.X ^ 11
        + PowerSeries.X ^ 10 - PowerSeries.X ^ 8 - PowerSeries.X ^ 7 - PowerSeries.X ^ 5
        + PowerSeries.X ^ 2 + PowerSeries.X - 1) =
      PowerSeries.X ^ 35 *
        (-PowerSeries.X ^ 42 + 2 * PowerSeries.X ^ 36 + 2 * PowerSeries.X ^ 35
          + 2 * PowerSeries.X ^ 34 + 2 * PowerSeries.X ^ 33 + 4 * PowerSeries.X ^ 32
          + PowerSeries.X ^ 31 + 2 * PowerSeries.X ^ 30 - 3 * PowerSeries.X ^ 29
          - 8 * PowerSeries.X ^ 28 - 14 * PowerSeries.X ^ 27 - 25 * PowerSeries.X ^ 26
          - 24 * PowerSeries.X ^ 25 - 16 * PowerSeries.X ^ 24 + 4 * PowerSeries.X ^ 23
          + 29 * PowerSeries.X ^ 22 + 50 * PowerSeries.X ^ 21 + 58 * PowerSeries.X ^ 20
          + 56 * PowerSeries.X ^ 19 + 28 * PowerSeries.X ^ 18 - 8 * PowerSeries.X ^ 17
          - 47 * PowerSeries.X ^ 16 - 75 * PowerSeries.X ^ 15 - 76 * PowerSeries.X ^ 14
          - 60 * PowerSeries.X ^ 13 - 28 * PowerSeries.X ^ 12 + 10 * PowerSeries.X ^ 11
          + 42 * PowerSeries.X ^ 10 + 55 * PowerSeries.X ^ 9 + 53 * PowerSeries.X ^ 8
          + 33 * PowerSeries.X ^ 7 + 14 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 5
          - 18 * PowerSeries.X ^ 4 - 19 * PowerSeries.X ^ 3 - 14 * PowerSeries.X ^ 2
          - 6 * PowerSeries.X - 1) := by
  sorry

end OMA.S_oeis_a244243
