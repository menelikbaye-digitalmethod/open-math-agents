import Mathlib

/-!
# A251135: Number of (n+1) X (6+1) 0..2 arrays with no 2 X 2 subblock having the sum of its diagonal elements greater than the maximum of its antidiagonal elements.

Source: https://oeis.org/A251135
Credit: @Salofe

Sequence of R. H. Hardin, Nov 30 2014. Offset 1; data 4699, 9786, 15830, 27738, 46023, 79226,
135959, 240780, ...

Conjectures of the entry, quoted verbatim:
* Formula section, R. H. Hardin, Nov 30 2014:
  Empirical: a(n) = 6*a(n-1) - 13*a(n-2) + 10*a(n-3) + 5*a(n-4) - 14*a(n-5) + 9*a(n-6) - 2*a(n-7)
  for n>10.
* Conjectures from Colin Barker, Nov 26 2018: (Start)
  G.f.: x*(4699 - 18408*x + 18201*x^2 + 12986*x^3 - 35970*x^4 + 22238*x^5 - 2915*x^6 - 1012*x^7
  + 39*x^8 + 2*x^9) / ((1 - x)^5*(1 + x)*(1 - 2*x)).
  a(n) = (9*(3271+441*(-1)^n+441*2^(1+n)) + 15178*n + 4111*n^2 + 578*n^3 + 35*n^4) / 12 for n>3.
  (End)

Formalization notes:
* An (n+1) X 7 array with entries in 0..2 is a map x : Fin (n+1) → Fin 7 → Fin 3 (row i, column j).
  Arrays are counted as labelled objects (no identification under symmetries), as in the data.
* The 2 X 2 subblocks are formed by rows i, i+1 (i < n) and columns j, j+1 (j < 6). With upper row
  p = x(i,j), q = x(i,j+1) and lower row r = x(i+1,j), s = x(i+1,j+1), the diagonal elements are
  p, s and the antidiagonal elements are q, r. `Blk p q r s` says that p + s is not greater than
  max(q, r); every subblock must satisfy it.
* a(n) is defined for every n; only n ≥ 1 (the offset) enters the statement.
* The recurrence is stated for n > 10, over ℤ (all indices n-1, ..., n-7 are then at least 4).
* The g.f. is the formal power series Sum_{n ≥ 1} a(n) x^n over ℚ (the coefficient of x^0 is 0);
  division by the denominator, whose constant term is 1, is multiplication by its inverse in ℚ⟦X⟧.
* The closed form is stated for n > 3, over ℚ.
-/

namespace OMA.S_oeis_a251135

/-- The condition on a 2 X 2 subblock with upper row p, q and lower row r, s: the sum p + s of its
diagonal elements is not greater than the maximum of its antidiagonal elements q, r. -/
def Blk (p q r s : ℕ) : Prop :=
  ¬ (max q r < p + s)

/-- a(n): the number of (n+1) X 7 arrays with entries in 0..2 all of whose 2 X 2 subblocks satisfy
`Blk`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin (n + 1) → Fin 7 → Fin 3 //
    ∀ i : Fin n, ∀ j : Fin 6,
      Blk (x i.castSucc j.castSucc) (x i.castSucc j.succ) (x i.succ j.castSucc) (x i.succ j.succ)}

/-- The conjectured generating function x*(4699 - 18408*x + 18201*x^2 + 12986*x^3 - 35970*x^4 +
22238*x^5 - 2915*x^6 - 1012*x^7 + 39*x^8 + 2*x^9) / ((1 - x)^5*(1 + x)*(1 - 2*x)). -/
noncomputable def G : PowerSeries ℚ :=
  (PowerSeries.X * (4699 - 18408 * PowerSeries.X + 18201 * PowerSeries.X ^ 2 + 12986 * PowerSeries.X ^ 3 - 35970 * PowerSeries.X ^ 4 + 22238 * PowerSeries.X ^ 5 - 2915 * PowerSeries.X ^ 6 - 1012 * PowerSeries.X ^ 7 + 39 * PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9)) *
    ((1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X))⁻¹

/-- The empirical recurrence (n > 10), the generating function and the closed form (n > 3). -/
theorem main :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = 6 * a (n - 1) - 13 * a (n - 2) + 10 * a (n - 3) + 5 * a (n - 4) - 14 * a (n - 5) + 9 * a (n - 6) - 2 * a (n - 7)) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G) ∧
    (∀ n : ℕ, 3 < n → (a n : ℚ) = (9 * (3271 + 441 * (-1) ^ n + 441 * 2 ^ (1 + n)) + 15178 * (n : ℚ) + 4111 * (n : ℚ) ^ 2 + 578 * (n : ℚ) ^ 3 + 35 * (n : ℚ) ^ 4) / 12) := by
  sorry

end OMA.S_oeis_a251135
