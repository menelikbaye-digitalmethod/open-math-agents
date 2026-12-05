import Mathlib

/-!
# A269091: Number of n X 2 0..3 arrays with some element plus some horizontally or vertically adjacent neighbor totalling three exactly once.

Status: open conjecture (empirical recurrence of R. H. Hardin, Feb 19 2016; g.f. and closed form conjectured by
Colin Barker, Mar 21 2018).

Source: https://oeis.org/A269091

R. H. Hardin's sequence (offset 1, data 4, 96, 1152, 11424, 103488, 889056, ...). An array is a map x : Fin n → Fin 2 → Fin 4
(x i j is the entry in row i and column j, value in 0..3). The adjacent pairs of cells are the horizontal pairs
(i, 0), (i, 1) and the vertical pairs (i, j), (i + 1, j); the condition is that exactly one adjacent pair has entries
totalling 3. (This reading reproduces the data of the entry.)

Formulas of the entry, all formalized in `main`:
Empirical (Hardin): a(n) = 14*a(n-1) - 49*a(n-2) for n > 3.
Conjectures from Colin Barker, Mar 21 2018:
G.f.: 4*x*(1 + 10*x + x^2) / (1 - 7*x)^2 (of Sum_(n ≥ 1) a(n) x^n, as a power series over ℚ);
a(n) = 96*7^(n-3)*(5*n-3) for n>1 (over ℚ, with integer exponents: for n = 2 the power with exponent n-3 = -1 is an inverse).
-/

namespace OMA.S_oeis_a269091

/-- The number of adjacent pairs of cells of x (horizontal pairs (i, 0), (i, 1) and vertical pairs (i, j),
(i + 1, j)) whose entries total 3. -/
def pairs : (n : ℕ) → (Fin n → Fin 2 → Fin 4) → ℕ
  | 0, _ => 0
  | m + 1, x => (∑ i : Fin (m + 1), if (x i 0 : ℕ) + x i 1 = 3 then 1 else 0) +
      ∑ i : Fin m, ∑ j : Fin 2, if (x i.castSucc j : ℕ) + x i.succ j = 3 then 1 else 0

/-- a(n): the number of n X 2 arrays with exactly one such pair. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin n → Fin 2 → Fin 4 // pairs n x = 1}

/-- Barker's conjectured g.f. 4*x*(1 + 10*x + x^2) / (1 - 7*x)^2. -/
noncomputable def G : PowerSeries ℚ :=
  (4 * PowerSeries.X * (1 + 10 * PowerSeries.X + PowerSeries.X ^ 2)) * ((1 - 7 * PowerSeries.X) ^ 2)⁻¹

theorem main :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 14 * (a (n - 1) : ℤ) - 49 * (a (n - 2) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = 96 * (7 : ℚ) ^ ((n : ℤ) - 3) * (5 * (n : ℚ) - 3)) := by
  sorry

end OMA.S_oeis_a269091
