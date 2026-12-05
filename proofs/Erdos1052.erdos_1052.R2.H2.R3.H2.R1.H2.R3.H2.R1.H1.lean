import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R3.H2.R1.H1
-- Credit: @weed1231

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3_H2_R1.H1 := by
  intro q hq h32
  let v := (1 + q).factorization 2
  let r := ordCompl[2] (1 + q)
  have hlarge : 11 < q := by
    have hh := Nat.le_of_dvd (show 0 < 1 + q by omega) h32
    omega
  have hperiod : 2 ^ v % 11 = 2 ^ (v % 10) % 11 := by
    have hv : v = v % 10 + 10 * (v / 10) := by omega
    conv_lhs => rw [hv, pow_add, pow_mul]
    have hbase : Nat.ModEq 11 (2 ^ 10) 1 := by decide
    have hp := Nat.ModEq.pow (v / 10) hbase
    have hk : (2 ^ 10) ^ (v / 10) % 11 = 1 := by
      simpa only [Nat.ModEq, one_pow, Nat.one_mod] using hp
    rw [Nat.mul_mod, hk]
    simp
  have hrepr : 1 + q = 2 ^ v * r :=
    (Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2).symm
  intro hbad
  change (2 ^ (v % 10) * r) % 11 = 1 at hbad
  have hsucc : (1 + q) % 11 = 1 := by
    calc
      (1 + q) % 11 = (2 ^ v * r) % 11 := congrArg (fun n : ℕ => n % 11) hrepr
      _ = (2 ^ (v % 10) * r) % 11 := by rw [Nat.mul_mod, hperiod, ← Nat.mul_mod]
      _ = 1 := hbad
  have hzero : q % 11 = 0 := by omega
  have hd : 11 ∣ q := Nat.dvd_of_mod_eq_zero hzero
  rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
