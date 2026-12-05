import Mathlib

/-!
# A229017: Median-of-three arrays of length-9 arrays over 0..n with no adjacent equal elements

Source: https://oeis.org/A229017 (OEIS Foundation, CC BY-SA 4.0).
Credit: @VestigeClub

Entry A229017 (R. H. Hardin, offset 1): Number of arrays of median of three adjacent elements
of some length 9 0..n array, with no adjacent equal elements in the latter.
Data: 2, 193, 2054, 10735, 38768, 111311, 273124, 597477, 1197190, 2238005, ...

Formulas and conjectures in the OEIS entry:
* Empirical:
    a(n) = (5/126)*n^7 + (233/180)*n^6 + (1073/180)*n^5 - (85/18)*n^4 - (89/36)*n^3
           + (617/180)*n^2 - (177/70)*n + 1.
* Conjectures from Colin Barker (Sep 14 2018):
    G.f.: x*(2 + 177*x + 566*x^2 - 405*x^3 - 268*x^4 + 121*x^5 + 8*x^6 - x^7) / (1 - x)^8.
    a(n) = 8*a(n-1) - 28*a(n-2) + 56*a(n-3) - 70*a(n-4) + 56*a(n-5) - 28*a(n-6)
           + 8*a(n-7) - a(n-8) for n > 8.

Formalization notes:
* A length-9 array over `{0, ..., n}` is `x : Fin 9 → Fin (n + 1)`.
* `noAdjEq n x` requires `x i ≠ x (i + 1)` for every `i < 8`.
* `median3` returns the middle of three elements in a linear order (`max (min x y) (min (max x y) z)`).
* `medArray n x : Fin 7 → Fin (n + 1)` takes the median of `(x i, x (i + 1), x (i + 2))` for `i < 7`.
* `a n` is the cardinality of the image of `medArray n` on all length-9 arrays satisfying `noAdjEq n`.
  For `n = 0`, `Fin 1` has only one element so no length-9 array satisfies `noAdjEq 0` and `a 0 = 0`.
* `main` states all three conjectured formulas: the empirical degree-7 polynomial for `n ≥ 1`,
  Colin Barker's generating function in `PowerSeries ℤ` (with denominator `(1 - X)^8` cleared),
  and the 8th-order linear recurrence for `n > 8`.
-/

namespace OMA.S_oeis_a229017

/-- The median (middle value) of three elements of a linear order. -/
def median3 {α : Type*} [LinearOrder α] (x y z : α) : α :=
  max (min x y) (min (max x y) z)

/-- A length-9 array over `0..n` has no adjacent equal elements. -/
def noAdjEq (n : ℕ) (x : Fin 9 → Fin (n + 1)) : Prop :=
  ∀ i : Fin 8, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩

instance (n : ℕ) (x : Fin 9 → Fin (n + 1)) : Decidable (noAdjEq n x) := by
  unfold noAdjEq
  infer_instance

/-- The length-7 array of medians of three adjacent elements of `x`. -/
def medArray (n : ℕ) (x : Fin 9 → Fin (n + 1)) : Fin 7 → Fin (n + 1) :=
  fun i => median3 (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩)

/-- A229017: number of length-7 median-of-three arrays arising from length-9 `0..n` arrays
with no adjacent equal elements. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ.filter (noAdjEq n)).image (medArray n)).card

/-- Empirical polynomial formula and Colin Barker's conjectures (Sep 14 2018) for A229017. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) =
        (5 / 126 : ℚ) * (n : ℚ) ^ 7 + (233 / 180 : ℚ) * (n : ℚ) ^ 6 +
          (1073 / 180 : ℚ) * (n : ℚ) ^ 5 - (85 / 18 : ℚ) * (n : ℚ) ^ 4 -
          (89 / 36 : ℚ) * (n : ℚ) ^ 3 + (617 / 180 : ℚ) * (n : ℚ) ^ 2 -
          (177 / 70 : ℚ) * (n : ℚ) + 1) ∧
    ((1 - PowerSeries.X) ^ 8 * PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X *
        (2 + 177 * PowerSeries.X + 566 * PowerSeries.X ^ 2 - 405 * PowerSeries.X ^ 3 -
          268 * PowerSeries.X ^ 4 + 121 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 -
          PowerSeries.X ^ 7)) ∧
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) =
        8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
          56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) := by
  sorry

end OMA.S_oeis_a229017
