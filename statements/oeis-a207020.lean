import Mathlib

/-!
# A207020: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically.

Status: open conjecture (empirical formula of R. H. Hardin, Feb 14 2012; g.f. and recurrence conjectured by
Colin Barker, Jun 17 2018).

Source: https://oeis.org/A207020

R. H. Hardin's sequence (offset 1, data 9, 81, 252, 558, 1035, 1719, ...). An array is a map x : Fin n → Fin 4 → Fin 2
(x i j is the entry in row i and column j, value 0 or 1). A pattern p q r is avoided horizontally when no
three consecutive entries of a row, read from left to right, are p q r, and vertically when no three consecutive
entries of a column, read from top to bottom, are p q r. (This reading reproduces the data of the entry.)

Formulas of the entry, all formalized in `main`:
Empirical: a(n) = 6*n^3 + (27/2)*n^2 - (21/2)*n (n ≥ 1) (over ℚ);
G.f.: 9*x*(1 + 5*x - 2*x^2) / (1 - x)^4 (of Sum_(n ≥ 1) a(n) x^n, as a power series over ℚ);
a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n > 4.
-/

namespace OMA.S_oeis_a207020

/-- A row avoids 0 0 0 and 0 1 1: no three consecutive entries, read left to right, form one of these patterns. -/
def LineOK (u : Fin 4 → Fin 2) : Prop :=
  ∀ i j l : Fin 4, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → (u i, u j, u l) ∉ ([(0, 0, 0), (0, 1, 1)] : List (Fin 2 × Fin 2 × Fin 2))

/-- Three consecutive rows u, v, w (rows i, i+1, i+2): in no column do the three entries, read top to bottom, form one of the patterns 0 0 1 and 1 0 1. -/
def TriOK (u v w : Fin 4 → Fin 2) : Prop :=
  ∀ j : Fin 4, (u j, v j, w j) ∉ ([(0, 0, 1), (1, 0, 1)] : List (Fin 2 × Fin 2 × Fin 2))

/-- The array conditions: every row avoids the horizontal patterns and every three consecutive rows avoid the vertical patterns in each column. -/
def Good {L : ℕ} (x : Fin L → Fin 4 → Fin 2) : Prop :=
  (∀ i, LineOK (x i)) ∧
    (∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → TriOK (x i) (x j) (x l))

/-- a(n): the number of such n X 4 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin n → Fin 4 → Fin 2 // Good x}

/-- The conjectured g.f. 9*x*(1 + 5*x - 2*x^2) / (1 - x)^4. -/
noncomputable def G : PowerSeries ℚ :=
  (9 * PowerSeries.X * (1 + 5 * PowerSeries.X - 2 * PowerSeries.X ^ 2)) * ((1 - PowerSeries.X) ^ 4)⁻¹

/-- The recurrence, the g.f. and the empirical closed form. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 6 * (a (n - 2) : ℤ) + 4 * (a (n - 3) : ℤ) - (a (n - 4) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 6 * (n : ℚ) ^ 3 + (27 / 2) * (n : ℚ) ^ 2 - (21 / 2) * (n : ℚ)) := by
  sorry

end OMA.S_oeis_a207020
