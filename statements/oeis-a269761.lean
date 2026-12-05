import Mathlib

/-!
# A269761: Number of n X 2 0..5 arrays with some element plus some horizontally or vertically adjacent neighbor totalling five exactly once.

Status: open conjecture (empirical recurrence of R. H. Hardin, Mar 04 2016; g.f. and closed form conjectured by
Colin Barker, Jan 28 2019).

Source: https://oeis.org/A269761

R. H. Hardin's sequence (offset 1, data 6, 480, 17520, 524160, 14288400, 368958240, ...). An array is a map x : Fin n → Fin 2 → Fin 6
(x i j is the entry in row i and column j, value in 0..5). The adjacent pairs of cells are the horizontal pairs
(i, 0), (i, 1) and the vertical pairs (i, j), (i + 1, j); the condition is that exactly one adjacent pair has entries
totalling 5. (This reading reproduces the data of the entry.)

Formulas of the entry, all formalized in `main`:
Empirical (Hardin): a(n) = 42*a(n-1) - 441*a(n-2) for n > 3.
Conjectures from Colin Barker, Jan 28 2019:
G.f.: 6*x*(1 + 38*x + x^2) / (1 - 21*x)^2 (of Sum_(n ≥ 1) a(n) x^n, as a power series over ℚ);
a(n) = 80 * 3^(n-2) * 7^(n-3) * (31*n-20) for n>1 (over ℚ, with integer exponents: for n = 2 the power with exponent n-3 = -1 is an inverse).
-/

namespace OMA.S_oeis_a269761

/-- The number of adjacent pairs of cells of x (horizontal pairs (i, 0), (i, 1) and vertical pairs (i, j),
(i + 1, j)) whose entries total 5. -/
def pairs : (n : ℕ) → (Fin n → Fin 2 → Fin 6) → ℕ
  | 0, _ => 0
  | m + 1, x => (∑ i : Fin (m + 1), if (x i 0 : ℕ) + x i 1 = 5 then 1 else 0) +
      ∑ i : Fin m, ∑ j : Fin 2, if (x i.castSucc j : ℕ) + x i.succ j = 5 then 1 else 0

/-- a(n): the number of n X 2 arrays with exactly one such pair. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin n → Fin 2 → Fin 6 // pairs n x = 1}

/-- Barker's conjectured g.f. 6*x*(1 + 38*x + x^2) / (1 - 21*x)^2. -/
noncomputable def G : PowerSeries ℚ :=
  (6 * PowerSeries.X * (1 + 38 * PowerSeries.X + PowerSeries.X ^ 2)) * ((1 - 21 * PowerSeries.X) ^ 2)⁻¹

theorem main :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 42 * (a (n - 1) : ℤ) - 441 * (a (n - 2) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = 80 * (3 : ℚ) ^ ((n : ℤ) - 2) * (7 : ℚ) ^ ((n : ℤ) - 3) * (31 * (n : ℚ) - 20)) := by
  sorry

end OMA.S_oeis_a269761
