import OMAStatements.S_oeis_a165025
-- Shortest-proof record: 1889 significant characters, versus 2780 on main.
-- Previously accepted kernel derivation, reoffered under the shorter-proof rule.
import Mathlib

open PowerSeries
theorem coeff_lags (a : ℕ → ℤ) (S : Finset ℕ) (p : ℕ → ℤ) (n : ℕ) :
    coeff n (((∑ i ∈ S, C (p i) * X ^ i) : ℤ⟦X⟧) * mk a) =
      ∑ i ∈ S, p i * (if i ≤ n then a (n-i) else 0) := by
  rw [Finset.sum_mul]
  simp only [map_sum, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk]

-- Turn all integer constants into constant power series, for symbolic GF
-- coefficients at nonzero exponents (do not leave them as opaque casts).
theorem coeff_intCast (n : ℕ) (c : ℤ) :
    (coeff n) (c : ℤ⟦X⟧) = if n = 0 then c else 0 := by
  have hc : (C c : ℤ⟦X⟧) = (c : ℤ⟦X⟧) :=
    map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) c
  rw [←hc]
  exact PowerSeries.coeff_C n c

open PowerSeries
def denCoeff : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -2
  | 3 => -1
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | 7 => -1
  | _ => 0

def numCoeff : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => -2
  | 8 => 0
  | 9 => 3
  | 10 => 0
  | 11 => -1
  | _ => 0


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a165025.main) := by
  rintro ⟨hrec, hgf⟩
  let A : ℕ → ℤ := fun n => (OMA.S_oeis_a165025.a n : ℤ)
  let D : ℕ → ℤ := denCoeff
  let N : ℕ → ℤ := numCoeff
  have hden : (((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2)) : ℤ⟦X⟧) =
      (∑ i ∈ Finset.range 8, C (D i) * X ^ i) := by
    simp [D, denCoeff, Finset.sum_range_succ]
    ring
  have hnum_poly : ((X * (1 - X ^ 2 + X ^ 3 - 2 * X ^ 6 + 3 * X ^ 8 - X ^ 10) : PowerSeries ℤ)) =
      (∑ i ∈ Finset.range 12, C (N i) * X ^ i) := by
    simp [N, numCoeff, Finset.sum_range_succ]
    ring
  have hnum : coeff 9 ((X * (1 - X ^ 2 + X ^ 3 - 2 * X ^ 6 + 3 * X ^ 8 - X ^ 10) : PowerSeries ℤ)) = (3 : ℤ) := by
    rw [hnum_poly]
    simp only [map_sum, coeff_C_mul, coeff_X_pow]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
          N, numCoeff]
    all_goals (simp)
  have hgf' :
      ((∑ i ∈ Finset.range 8, C (D i) * X ^ i) : ℤ⟦X⟧) * mk A = ((X * (1 - X ^ 2 + X ^ 3 - 2 * X ^ 6 + 3 * X ^ 8 - X ^ 10) : PowerSeries ℤ)) := by
    rw [← hden]
    simpa only [A, mul_comm] using hgf
  have hcoeff := congrArg (coeff 9) hgf'
  rw [coeff_lags, hnum] at hcoeff
  simp [D, denCoeff, Finset.sum_range_succ] at hcoeff
  have hr := hrec 9 (by norm_num)
  dsimp only [A] at hcoeff
  norm_num at hr hcoeff
  omega

