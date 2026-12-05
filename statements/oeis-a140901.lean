import Mathlib

/-!
# A140901: Nondecreasing 3 × 5 matrices with entries in 0..n

Source: https://oeis.org/A140901

Number of `3 × 5` matrices with elements in `0..n` such that every row and every
column is in nondecreasing order (offset `0,2`: `a(0) = 1, a(1) = 56, a(2) = 1176, ...`).
Hardin's empirical product formula (under all 6 permutations of `n, 5, 3`) and
Berselli's conjectured ordinary generating function are stated below.
-/

namespace OMA.S_oeis_a140901

/-- A `3 × 5` matrix with entries in `0..n` whose rows and columns are nondecreasing. -/
def Valid (n : ℕ) (M : Fin 3 → Fin 5 → Fin (n + 1)) : Prop :=
  (∀ i : Fin 3, Monotone (fun j : Fin 5 => M i j)) ∧
  (∀ j : Fin 5, Monotone (fun i : Fin 3 => M i j))

instance (n : ℕ) (M : Fin 3 → Fin 5 → Fin (n + 1)) : Decidable (Valid n M) := by
  unfold Valid Monotone
  infer_instance

/-- The count of nondecreasing `3 × 5` matrices with entries in `0..n`. -/
def a (n : ℕ) : ℕ := (Finset.univ.filter (Valid n)).card

/-- Hardin's empirical product formula evaluated at `(p, q, r)` with `s = p + q + r - 1`. -/
def empFormula (p q r : ℕ) : ℚ :=
  let s := p + q + r - 1
  ∏ i ∈ Finset.range r,
    ((Nat.choose s (p + i) * Nat.factorial i : ℚ) / (((s : ℚ) - (i : ℚ)) ^ (r - i - 1)))

/-- Ordinary generating function of `a`, with OEIS offset `0`. -/
noncomputable def gf : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (a n : ℤ))

theorem main :
    (∀ n : ℕ,
      (a n : ℚ) = empFormula n 5 3 ∧
      (a n : ℚ) = empFormula n 3 5 ∧
      (a n : ℚ) = empFormula 5 n 3 ∧
      (a n : ℚ) = empFormula 5 3 n ∧
      (a n : ℚ) = empFormula 3 n 5 ∧
      (a n : ℚ) = empFormula 3 5 n) ∧
    gf * (1 - PowerSeries.X) ^ 16 =
      1 + 40 * PowerSeries.X + 400 * PowerSeries.X ^ 2 + 1456 * PowerSeries.X ^ 3 +
        2212 * PowerSeries.X ^ 4 + 1456 * PowerSeries.X ^ 5 + 400 * PowerSeries.X ^ 6 +
        40 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8 := by
  sorry

end OMA.S_oeis_a140901
