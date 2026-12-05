import Mathlib

/-!
# A208284: Number of n X 5 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

Status: open conjecture (empirical formula of R. H. Hardin, Feb 25 2012; g.f. and recurrence conjectured by
Colin Barker, Jun 29 2018).

Source: https://oeis.org/A208284

R. H. Hardin's sequence (offset 1, data 16, 256, 1260, 3984, 9900, 21096, ...). An array is a map x : Fin n → Fin 5 → Fin 2
(x i j is the entry in row i and column j, value 0 or 1). A pattern p q r is avoided horizontally when no
three consecutive entries of a row, read from left to right, are p q r, and vertically when no three consecutive
entries of a column, read from top to bottom, are p q r. (This reading reproduces the data of the entry.)

Formulas of the entry, all formalized in `main`:
Empirical: a(n) = (5/6)*n^5 + 9*n^4 + (91/6)*n^3 - 9*n^2 (n ≥ 1) (over ℚ);
G.f.: 4*x*(2 - x)*(2 + 21*x + 6*x^2 - 4*x^3) / (1 - x)^6 (of Sum_(n ≥ 1) a(n) x^n, as a power series over ℚ);
a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n > 6.
-/

namespace OMA.S_oeis_a208284

/-- A row avoids 0 0 0 and 0 0 1: no three consecutive entries, read left to right, form one of these patterns. -/
def LineOK (u : Fin 5 → Fin 2) : Prop :=
  ∀ i j l : Fin 5, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → (u i, u j, u l) ∉ ([(0, 0, 0), (0, 0, 1)] : List (Fin 2 × Fin 2 × Fin 2))

/-- Three consecutive rows u, v, w (rows i, i+1, i+2): in no column do the three entries, read top to bottom, form one of the patterns 0 0 1 and 1 1 0. -/
def TriOK (u v w : Fin 5 → Fin 2) : Prop :=
  ∀ j : Fin 5, (u j, v j, w j) ∉ ([(0, 0, 1), (1, 1, 0)] : List (Fin 2 × Fin 2 × Fin 2))

/-- The array conditions: every row avoids the horizontal patterns and every three consecutive rows avoid the vertical patterns in each column. -/
def Good {L : ℕ} (x : Fin L → Fin 5 → Fin 2) : Prop :=
  (∀ i, LineOK (x i)) ∧
    (∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → TriOK (x i) (x j) (x l))

/-- a(n): the number of such n X 5 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin n → Fin 5 → Fin 2 // Good x}

/-- The conjectured g.f. 4*x*(2 - x)*(2 + 21*x + 6*x^2 - 4*x^3) / (1 - x)^6. -/
noncomputable def G : PowerSeries ℚ :=
  (4 * PowerSeries.X * (2 - PowerSeries.X) * (2 + 21 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3)) * ((1 - PowerSeries.X) ^ 6)⁻¹

/-- The recurrence, the g.f. and the empirical closed form. -/
theorem main :
    (∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 15 * (a (n - 2) : ℤ) + 20 * (a (n - 3) : ℤ) - 15 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - (a (n - 6) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (5 / 6) * (n : ℚ) ^ 5 + 9 * (n : ℚ) ^ 4 + (91 / 6) * (n : ℚ) ^ 3 - 9 * (n : ℚ) ^ 2) := by
  sorry

end OMA.S_oeis_a208284
