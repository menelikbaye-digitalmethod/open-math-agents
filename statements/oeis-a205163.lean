import Mathlib

/-!
# A205163: Number of (n+1) X 2 0..3 arrays with every 2 X 2 subblock having unequal diagonal elements or unequal antidiagonal elements, and new values 0..3 introduced in row major order.

Status: open conjecture (empirical recurrence of R. H. Hardin, Jan 22 2012; g.f. and closed form conjectured by
Colin Barker, Mar 03 2018).

Source: https://oeis.org/A205163

R. H. Hardin's sequence (offset 1, data 13, 159, 2277, 33831, 506493, ...). An array is a map
x : Fin (n + 1) → Fin 2 → Fin 4 (x i j is the entry in row i and column j, value in 0..3). The 2 X 2 subblocks are
the blocks of two consecutive rows u (row i), v (row i+1); their diagonal elements are u 0, v 1 and their
antidiagonal elements are u 1, v 0. New values are introduced in row major order: reading the entries row by row,
each value first appears after all smaller values, i.e. every value smaller than an entry occurs at an earlier
position in row-major order. (This reading reproduces the data of the entry.)

Formulas of the entry, all formalized in `main`:
Empirical (Hardin): a(n) = 18*a(n-1) - 45*a(n-2) (for n ≥ 3, the first n where a(n-2) is a term);
G.f.: x*(13 - 75*x) / ((1 - 3*x)*(1 - 15*x)) (of Sum_(n ≥ 1) a(n) x^n, as a power series over ℚ);
a(n) = 3^(n-1)*(2*5^n+3) (n ≥ 1).
-/

namespace OMA.S_oeis_a205163

/-- The 2 X 2 block with top row u and bottom row v has unequal diagonal elements (u 0, v 1) or unequal
antidiagonal elements (u 1, v 0). -/
def BlockOK (u v : Fin 2 → Fin 4) : Prop := u 0 ≠ v 1 ∨ u 1 ≠ v 0

/-- New values are introduced in row-major order: every value smaller than an entry occurs at an earlier
position (an earlier row, or the same row and an earlier column). -/
def RowMajorNew {L : ℕ} (x : Fin L → Fin 2 → Fin 4) : Prop :=
  ∀ i j, ∀ v : ℕ, v < (x i j : ℕ) →
    ∃ (i' : Fin L) (j' : Fin 2), ((i' : ℕ) < i ∨ (i' = i ∧ (j' : ℕ) < j)) ∧ (x i' j' : ℕ) = v

/-- The conditions on an (n+1) X 2 array. -/
def Good {n : ℕ} (x : Fin (n + 1) → Fin 2 → Fin 4) : Prop :=
  (∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)) ∧ RowMajorNew x

/-- a(n): the number of such (n+1) X 2 arrays. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin (n + 1) → Fin 2 → Fin 4 // Good x}

/-- Barker's conjectured g.f. x*(13 - 75*x) / ((1 - 3*x)*(1 - 15*x)). -/
noncomputable def G : PowerSeries ℚ :=
  (PowerSeries.X * (13 - 75 * PowerSeries.X)) * ((1 - 3 * PowerSeries.X) * (1 - 15 * PowerSeries.X))⁻¹

theorem main :
    (∀ n : ℕ, 3 ≤ n → (a n : ℤ) = 18 * (a (n - 1) : ℤ) - 45 * (a (n - 2) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 3 ^ (n - 1) * (2 * 5 ^ n + 3)) := by
  sorry

end OMA.S_oeis_a205163
