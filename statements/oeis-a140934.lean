import Mathlib

/-!
# A140934: Nondecreasing 2 × 11 matrices with entries in 0..n

Source: https://oeis.org/A140934

Number of `2 × 11` matrices with elements in `0..n` such that every row and every
column is in nondecreasing order (offset `0,2`: `a(0) = 1, a(1) = 78, a(2) = 2366, ...`).
Hardin's empirical product formula (under all 6 permutations of `n, 11, 2`),
Berselli's conjectured generating function, closed form, Narayana triangle
identity, and pronic product formula, and Eldar's two conjectured infinite
series identities are stated below.
-/

namespace OMA.S_oeis_a140934

/-- A `2 × 11` matrix with entries in `0..n` whose rows and columns are nondecreasing. -/
def Valid (n : ℕ) (M : Fin 2 → Fin 11 → Fin (n + 1)) : Prop :=
  (∀ i : Fin 2, Monotone (fun j : Fin 11 => M i j)) ∧
  (∀ j : Fin 11, Monotone (fun i : Fin 2 => M i j))

instance (n : ℕ) (M : Fin 2 → Fin 11 → Fin (n + 1)) : Decidable (Valid n M) := by
  unfold Valid Monotone
  infer_instance

/-- The count of nondecreasing `2 × 11` matrices with entries in `0..n`. -/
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
      (a n : ℚ) = empFormula n 11 2 ∧
      (a n : ℚ) = empFormula n 2 11 ∧
      (a n : ℚ) = empFormula 11 n 2 ∧
      (a n : ℚ) = empFormula 11 2 n ∧
      (a n : ℚ) = empFormula 2 n 11 ∧
      (a n : ℚ) = empFormula 2 11 n) ∧
    (∀ n : ℕ,
      (a n : ℚ) = (((n : ℚ) + 12) / (12 * (n : ℚ) + 12)) * (Nat.choose (n + 11) 11 : ℚ) ^ 2) ∧
    (∀ n : ℕ,
      (n + 12) * a n = Nat.choose (n + 12) 12 * Nat.choose (n + 12) 11) ∧
    (∀ n : ℕ,
      (a n : ℚ) = ∏ i ∈ Finset.Icc 1 11,
        ((((n + i) * (n + i + 1) : ℕ) : ℚ) / (((i * (i + 1) : ℕ) : ℚ)))) ∧
    gf * (1 - PowerSeries.X) ^ 23 =
      1 + 55 * PowerSeries.X + 825 * PowerSeries.X ^ 2 + 4950 * PowerSeries.X ^ 3 +
        13860 * PowerSeries.X ^ 4 + 19404 * PowerSeries.X ^ 5 + 13860 * PowerSeries.X ^ 6 +
        4950 * PowerSeries.X ^ 7 + 825 * PowerSeries.X ^ 8 + 55 * PowerSeries.X ^ 9 +
        PowerSeries.X ^ 10 ∧
    HasSum (fun n : ℕ => (1 : ℝ) / (a n : ℝ))
      ((3538258540001 : ℝ) / 8820 - 40646320 * Real.pi ^ 2) ∧
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (a n : ℝ))
      ((1678950598 : ℝ) / 2205 - 23068672 * Real.log 2 / 21) := by
  sorry

end OMA.S_oeis_a140934
