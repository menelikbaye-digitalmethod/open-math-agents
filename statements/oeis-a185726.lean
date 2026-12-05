import Mathlib

/-!
The entry records Georg Fischer’s June 1, 2026 conjectures about rows of A185726.
The definition of the whole array is unknown, but the displayed ten terms of
the first row are enough to test the claim that its generating function has
numerator 1-X^4 and an eventual recurrence with signature (4,-6,4,-1).
The denominator may be any rational polynomial, without a degree or normalization
assumption. The recurrence may start arbitrarily late. We state precisely this
necessary first-row consequence of the all-rows conjecture.
Source: https://oeis.org/A185726
-/

namespace OMA.S_oeis_a185726
open Polynomial
open scoped Polynomial PowerSeries

def rowData : ℕ → ℚ := fun k => [1,3,8,18,35,61,98,148,213,295].getD k 0

/-- A continuation of the published first row, indexed from its constant term. -/
def Matches (F : PowerSeries ℚ) : Prop :=
  ∀ k < 10, PowerSeries.coeff k F = rowData k

/-- The numerator proposed in the entry and the annihilating recurrence polynomial. -/
noncomputable def numerator : ℚ[X] := 1-X^4
noncomputable def annihilator : ℚ[X] := (1-X)^4

/-- An eventual recurrence with signature (4,-6,4,-1) means that multiplication
by (1-X)^4 leaves a polynomial. Its degree is unrestricted. -/
def RowClaim : Prop := ∃ (F : PowerSeries ℚ) (D S : ℚ[X]), Matches F ∧
  (D : PowerSeries ℚ)*F=(numerator : PowerSeries ℚ) ∧
  (annihilator : PowerSeries ℚ)*F=(S : PowerSeries ℚ)

theorem main : RowClaim := by
  sorry
end OMA.S_oeis_a185726
