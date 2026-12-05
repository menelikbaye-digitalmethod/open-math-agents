import Mathlib

/-!
# A229016: Median-of-three arrays of length-8 arrays over 0..n with no adjacent equal elements

Source: https://oeis.org/A229016 (OEIS Foundation, CC BY-SA 4.0).
Credit: @VestigeClub

Entry A229016 (R. H. Hardin, offset 1): Number of arrays of median of three adjacent elements
of some length 8 0..n array, with no adjacent equal elements in the latter.
Data: 2, 105, 830, 3527, 10860, 27379, 60180, 119653, 220318, 381749, ...

Formulas and conjectures in the OEIS entry:
* Empirical:
    a(n) = (11/90)*n^6 + (11/5)*n^5 + (167/36)*n^4 - (43/6)*n^3 + (583/180)*n^2 - (61/30)*n + 1.
* Conjectures from Colin Barker (Sep 14 2018):
    G.f.: x*(2 + 91*x + 137*x^2 - 148*x^3 - 4*x^4 + 9*x^5 + x^6) / (1 - x)^7.
    a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for n > 7.

Formalization notes:
* A length-8 array over `{0, ..., n}` is `x : Fin 8 → Fin (n + 1)`.
* `noAdjEq n x` requires `x i ≠ x (i + 1)` for every `i < 7`.
* `median3` returns the middle of three elements in a linear order (`max (min x y) (min (max x y) z)`).
* `medArray n x : Fin 6 → Fin (n + 1)` takes the median of `(x i, x (i + 1), x (i + 2))` for `i < 6`.
* `a n` is the cardinality of the image of `medArray n` on all length-8 arrays satisfying `noAdjEq n`.
  For `n = 0`, `Fin 1` has only one element so no length-8 array satisfies `noAdjEq 0` and `a 0 = 0`.
* `main` states all three conjectured formulas: the empirical degree-6 polynomial for `n ≥ 1`,
  Colin Barker's generating function in `PowerSeries ℤ` (with denominator `(1 - X)^7` cleared),
  and the 7th-order linear recurrence for `n > 7`.
-/

namespace OMA.S_oeis_a229016

/-- The median (middle value) of three elements of a linear order. -/
def median3 {α : Type*} [LinearOrder α] (x y z : α) : α :=
  max (min x y) (min (max x y) z)

/-- A length-8 array over `0..n` has no adjacent equal elements. -/
def noAdjEq (n : ℕ) (x : Fin 8 → Fin (n + 1)) : Prop :=
  ∀ i : Fin 7, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩

instance (n : ℕ) (x : Fin 8 → Fin (n + 1)) : Decidable (noAdjEq n x) := by
  unfold noAdjEq
  infer_instance

/-- The length-6 array of medians of three adjacent elements of `x`. -/
def medArray (n : ℕ) (x : Fin 8 → Fin (n + 1)) : Fin 6 → Fin (n + 1) :=
  fun i => median3 (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩)

/-- A229016: number of length-6 median-of-three arrays arising from length-8 `0..n` arrays
with no adjacent equal elements. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ.filter (noAdjEq n)).image (medArray n)).card

/-- Empirical polynomial formula and Colin Barker's conjectures (Sep 14 2018) for A229016. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) =
        (11 / 90 : ℚ) * (n : ℚ) ^ 6 + (11 / 5 : ℚ) * (n : ℚ) ^ 5 +
          (167 / 36 : ℚ) * (n : ℚ) ^ 4 - (43 / 6 : ℚ) * (n : ℚ) ^ 3 +
          (583 / 180 : ℚ) * (n : ℚ) ^ 2 - (61 / 30 : ℚ) * (n : ℚ) + 1) ∧
    ((1 - PowerSeries.X) ^ 7 * PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X *
        (2 + 91 * PowerSeries.X + 137 * PowerSeries.X ^ 2 - 148 * PowerSeries.X ^ 3 -
          4 * PowerSeries.X ^ 4 + 9 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6)) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) =
        7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
          21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) := by
  sorry

end OMA.S_oeis_a229016
