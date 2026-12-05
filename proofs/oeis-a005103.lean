import OMAStatements.S_oeis_a005103
import Mathlib.Tactic

namespace OMA.P_oeis_a005103

open OMA.S_oeis_a005103

private lemma coeff_den_mul (F : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff k (((1 : PowerSeries ℤ) - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3) * F) =
      PowerSeries.coeff k F
      - (if 1 ≤ k then 2 * PowerSeries.coeff (k - 1) F else 0)
      + (if 3 ≤ k then 2 * PowerSeries.coeff (k - 3) F else 0) := by
  have h1 : ((1 : PowerSeries ℤ) - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3) * F =
      F - PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 1 * F) +
      PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 3 * F) := by
    simp only [map_ofNat, pow_one]
    ring
  rw [h1, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_rhs (k : ℕ) :
    PowerSeries.coeff k
      ((1 : PowerSeries ℤ) + PowerSeries.X + 2 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4) =
      (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) +
      (if k = 2 then 2 else 0) + (if k = 3 then 2 else 0) + (if k = 4 then 6 else 0) := by
  have hrw : (1 : PowerSeries ℤ) + PowerSeries.X + 2 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 =
      1 + PowerSeries.X ^ 1 + PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 4 := by
    simp
  rw [hrw, map_add, map_add, map_add, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma disprove_main :
    ¬ (((1 : PowerSeries ℤ) - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3) *
        PowerSeries.mk (fun n => (a005103 n : ℤ)) =
        1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4) := by
  intro h
  have hcoeff : ∀ k : ℕ,
      (a005103 k : ℤ)
      - (if 1 ≤ k then 2 * (a005103 (k - 1) : ℤ) else 0)
      + (if 3 ≤ k then 2 * (a005103 (k - 3) : ℤ) else 0) =
      (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) +
      (if k = 2 then 2 else 0) + (if k = 3 then 2 else 0) + (if k = 4 then 6 else 0) := by
    intro k
    have hk := congrArg (PowerSeries.coeff k) h
    rw [coeff_den_mul, coeff_rhs] at hk
    simpa only [PowerSeries.coeff_mk] using hk
  have h0 := hcoeff 0
  have h1 := hcoeff 1
  have h2 := hcoeff 2
  have h3 := hcoeff 3
  have h4 := hcoeff 4
  have h5 := hcoeff 5
  have h6 := hcoeff 6
  have h7 := hcoeff 7
  have h8 := hcoeff 8
  have h9 := hcoeff 9
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hnonneg : (0 : ℤ) ≤ (a005103 9 : ℤ) := Int.natCast_nonneg _
  omega

end OMA.P_oeis_a005103

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005103.main) :=
  OMA.P_oeis_a005103.disprove_main
