import Mathlib

/-!
# A204609: Number of (n+1) X 2 0..1 arrays with the determinants of 2 X 2 subblocks nondecreasing rightwards and downwards.

Status: open conjecture (empirical recurrence of R. H. Hardin, Jan 17 2012; g.f. and closed form conjectured by
Colin Barker, Feb 20 2018), with Barker's formulas read with offset 0: as printed for the offset-1 sequence his
closed form fails at n = 3 (a(3) = 125, while the formula gives 335 = a(4)); see below.

Source: https://oeis.org/A204609

R. H. Hardin's sequence (offset 1, data 16, 47, 125, 335, 907, 2470, 6740, ...). An array is a map
x : Fin (n + 1) → Fin 2 → Fin 2 (x i j is the entry in row i and column j, value 0 or 1). With two columns the
2 X 2 subblocks are the blocks of two consecutive rows, so 'nondecreasing rightwards' is empty and 'nondecreasing
downwards' says det(rows i, i+1) ≤ det(rows i+1, i+2), where det of the rows (p, q), (r, s) is p*s - q*r.
(This reading reproduces the data of the entry.)

Formulas of the entry:
Empirical (Hardin): a(n) = 3*a(n-1) - 2*a(n-3) for n > 6.
Conjectures from Colin Barker, Feb 20 2018:
G.f.: (16 - x - 16*x^2 - 8*x^3 - 4*x^4 - x^5) / ((1 - x)*(1 - 2*x - 2*x^2)).
a(n) = (112 + (193-113*sqrt(3))*(1-sqrt(3))^n + (1+sqrt(3))^n*(193+113*sqrt(3))) / 24 for n > 2.

Barker indexes the sequence from 0 here: the constant term 16 of the g.f. is a(1), and the closed form at n is
a(n + 1) (it gives 335, 907, 2470 at n = 3, 4, 5). So `main` states the g.f. as Sum_(n ≥ 0) a(n+1) x^n (a power
series over ℚ) and the closed form as a(n + 1) = ... for n > 2 (over ℝ). Read literally with offset 1, the closed
form already fails at n = 3.
-/

namespace OMA.S_oeis_a204609

/-- Three consecutive rows u, v, w (rows i, i+1, i+2): the determinant of the 2 X 2 block of rows i, i+1 is at most that of the block of rows i+1, i+2. -/
def TriOK (u v w : Fin 2 → Fin 2) : Prop :=
  ((u 0 : ℕ) : ℤ) * ((v 1 : ℕ) : ℤ) - ((u 1 : ℕ) : ℤ) * ((v 0 : ℕ) : ℤ) ≤
    ((v 0 : ℕ) : ℤ) * ((w 1 : ℕ) : ℤ) - ((v 1 : ℕ) : ℤ) * ((w 0 : ℕ) : ℤ)

/-- The array conditions: the determinants of the 2 X 2 subblocks are nondecreasing downwards. -/
def Good {L : ℕ} (x : Fin L → Fin 2 → Fin 2) : Prop :=
  (∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → TriOK (x i) (x j) (x l))

/-- a(n): the number of such (n+1) X 2 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin (n + 1) → Fin 2 → Fin 2 // Good x}

/-- Barker's conjectured g.f. (16 - x - 16*x^2 - 8*x^3 - 4*x^4 - x^5) / ((1 - x)*(1 - 2*x - 2*x^2)), of the
sequence read with offset 0. -/
noncomputable def G : PowerSeries ℚ :=
  (16 - PowerSeries.X - 16 * PowerSeries.X ^ 2 - 8 * PowerSeries.X ^ 3 - 4 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) *
    ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2))⁻¹

/-- Hardin's recurrence (n > 6), and Barker's g.f. and closed form, read with offset 0 (b(n) = a(n+1)). -/
theorem main :
    (∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 2 * (a (n - 3) : ℤ)) ∧
    PowerSeries.mk (fun n => (a (n + 1) : ℚ)) = G ∧
    (∀ n : ℕ, 3 ≤ n → (a (n + 1) : ℝ) = (112 + (193 - 113 * Real.sqrt 3) * (1 - Real.sqrt 3) ^ n +
      (1 + Real.sqrt 3) ^ n * (193 + 113 * Real.sqrt 3)) / 24) := by
  sorry

end OMA.S_oeis_a204609
