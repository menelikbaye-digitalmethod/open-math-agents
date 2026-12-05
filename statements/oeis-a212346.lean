/-
Problem ID: oeis-a212346
OEIS A212346: Sequence of coefficients of x^0 in marked mesh pattern generating function
Q_{n,132}^(0,4,0,0)(x).
https://oeis.org/A212346

OEIS Conjectures:
1. Conjecture: this appears to equal (n+3)(n^2-4)/6 for n >= 3, see A129936.
2. Conjectures from Colin Barker, Feb 11 2015:
   - a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n > 6.
   - G.f.: (2*x^6 - 5*x^5 + 3*x^4 - x^3 + 4*x^2 - 3*x + 1) / (x - 1)^4.

Reference:
S. Kitaev, J. Remmel and M. Tiefenbruck, Marked mesh patterns in 132-avoiding permutations I,
arXiv:1201.6243, 2012.
-/

import Mathlib

namespace OMA.S_oeis_a212346

/-- A permutation `σ` of `Fin n` avoids the pattern `132` if there are no indices `i < j < k`
with `σ i < σ k < σ j`. -/
def Avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ i < σ k ∧ σ k < σ j)

open Classical in
/-- Number of occurrences of the marked mesh pattern `MMP(0, 4, 0, 0)` in `σ`:
the number of positions `j` having at least `4` elements in quadrant II (strictly to the left
of `j` and strictly greater than `σ j`). -/
noncomputable def mmp0400 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n =>
    4 ≤ (Finset.univ.filter fun i : Fin n => i < j ∧ σ j < σ i).card).card

open Classical in
/-- The marked mesh pattern generating polynomial `Q_{n,132}^(0,4,0,0)(x)`. -/
noncomputable def Q132_0400 (n : ℕ) : Polynomial ℕ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Avoids132 σ),
    Polynomial.X ^ (mmp0400 σ)

/-- OEIS A212346(n): coefficient of `x^0` in `Q_{n,132}^(0,4,0,0)(x)`. -/
noncomputable def A212346 (n : ℕ) : ℕ :=
  (Q132_0400 n).coeff 0

/-- Ordinary generating function `∑_{n ≥ 0} A212346(n) * x^n` in `ℤ⟦x⟧`. -/
noncomputable def gfA212346 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (A212346 n : ℤ)

/-- All OEIS A212346 conjectures:
1. Closed form `A212346 n = (n + 3) * (n^2 - 4) / 6` for `n ≥ 3`.
2. Colin Barker's linear recurrence for `n > 6`.
3. Colin Barker's rational generating function `(1 - X)^4 * gfA212346 = 2*X^6 - 5*X^5 + 3*X^4 - X^3 + 4*X^2 - 3*X + 1`. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → A212346 n = (n + 3) * (n ^ 2 - 4) / 6) ∧
    (∀ n : ℕ, 6 < n →
      (A212346 n : ℤ) =
        4 * (A212346 (n - 1) : ℤ) - 6 * (A212346 (n - 2) : ℤ) +
          4 * (A212346 (n - 3) : ℤ) - (A212346 (n - 4) : ℤ)) ∧
    ((PowerSeries.X - (1 : PowerSeries ℤ)) ^ 4 * gfA212346 =
      2 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) := by
  sorry

end OMA.S_oeis_a212346
