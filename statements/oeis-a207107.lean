import Mathlib

/-!
# A207107: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

Status: open conjecture (empirical formula of R. H. Hardin, Feb 15 2012; g.f. and recurrence conjectured by
Colin Barker, Feb 20 2018).

Source: https://oeis.org/A207107

R. H. Hardin's sequence (offset 1, data 9, 81, 271, 643, 1271, 2239, ...). An array is a map x : Fin n → Fin 4 → Fin 2
(x i j is the entry in row i and column j, value 0 or 1). A pattern p q r is avoided horizontally when no
three consecutive entries of a row, read from left to right, are p q r, and vertically when no three consecutive
entries of a column, read from top to bottom, are p q r. (This reading reproduces the data of the entry.)

Formulas of the entry, all formalized in `main`:
Empirical: a(n) = (5/12)*n^4 + (13/2)*n^3 + (115/12)*n^2 - (17/2)*n + 1 (n ≥ 1) (over ℚ);
G.f.: x*(9 + 36*x - 44*x^2 + 8*x^3 + x^4) / (1 - x)^5 (of Sum_(n ≥ 1) a(n) x^n, as a power series over ℚ);
a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n > 5.
-/

namespace OMA.S_oeis_a207107

/-- A row avoids 0 0 0 and 0 1 1: no three consecutive entries, read left to right, form one of these patterns. -/
def LineOK (u : Fin 4 → Fin 2) : Prop :=
  ∀ i j l : Fin 4, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → (u i, u j, u l) ∉ ([(0, 0, 0), (0, 1, 1)] : List (Fin 2 × Fin 2 × Fin 2))

/-- Three consecutive rows u, v, w (rows i, i+1, i+2): in no column do the three entries, read top to bottom, form one of the patterns 0 0 1 and 1 1 0. -/
def TriOK (u v w : Fin 4 → Fin 2) : Prop :=
  ∀ j : Fin 4, (u j, v j, w j) ∉ ([(0, 0, 1), (1, 1, 0)] : List (Fin 2 × Fin 2 × Fin 2))

/-- The array conditions: every row avoids the horizontal patterns and every three consecutive rows avoid the vertical patterns in each column. -/
def Good {L : ℕ} (x : Fin L → Fin 4 → Fin 2) : Prop :=
  (∀ i, LineOK (x i)) ∧
    (∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → TriOK (x i) (x j) (x l))

/-- a(n): the number of such n X 4 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin n → Fin 4 → Fin 2 // Good x}

/-- The conjectured g.f. x*(9 + 36*x - 44*x^2 + 8*x^3 + x^4) / (1 - x)^5. -/
noncomputable def G : PowerSeries ℚ :=
  (PowerSeries.X * (9 + 36 * PowerSeries.X - 44 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) * ((1 - PowerSeries.X) ^ 5)⁻¹

/-- The recurrence, the g.f. and the empirical closed form. -/
theorem main :
    (∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) + 10 * (a (n - 3) : ℤ) - 5 * (a (n - 4) : ℤ) + (a (n - 5) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (5 / 12) * (n : ℚ) ^ 4 + (13 / 2) * (n : ℚ) ^ 3 + (115 / 12) * (n : ℚ) ^ 2 - (17 / 2) * (n : ℚ) + 1) := by
  sorry

end OMA.S_oeis_a207107
