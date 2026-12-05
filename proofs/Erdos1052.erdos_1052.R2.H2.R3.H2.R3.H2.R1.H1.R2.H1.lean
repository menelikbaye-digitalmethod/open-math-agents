import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H1.R2.H1
-- Credit: @weed1231
-- Reuses weed1231's general period-obstruction proof from PR 62932 on a distinct parent.
-- Reuses our general modular-obstruction proof on a distinct parent, PR 61671.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2.H1 := by
  intro q m t hq hm hmq hbase
  let v := (1 + q).factorization 2
  let r := ordCompl[2] (1 + q)
  have hperiod : 2 ^ v % m = 2 ^ (v % t) % m := by
    have hv : v = v % t + t * (v / t) := (Nat.mod_add_div v t).symm
    have hp := Nat.ModEq.pow (v / t) hbase
    have hk : (2 ^ t) ^ (v / t) % m = 1 := by
      change (2 ^ t) ^ (v / t) % m = (1 ^ (v / t)) % m at hp
      simpa only [one_pow, Nat.mod_eq_of_lt hm] using hp
    conv_lhs => rw [hv, pow_add, pow_mul]
    rw [Nat.mul_mod, hk]
    simp
  have hrepr : 1 + q = 2 ^ v * r :=
    (Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2).symm
  intro hbad
  change (2 ^ (v % t) * r) % m = 1 at hbad
  have hsucc : (1 + q) % m = 1 := by
    calc
      (1 + q) % m = (2 ^ v * r) % m := congrArg (fun n : ℕ => n % m) hrepr
      _ = (2 ^ (v % t) * r) % m := by rw [Nat.mul_mod, hperiod, ← Nat.mul_mod]
      _ = 1 := hbad
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm] at hsucc
  have hzero : q % m = 0 := by
    have hrem := Nat.mod_lt q (show 0 < m by omega)
    by_cases hlt : 1 + q % m < m
    · rw [Nat.mod_eq_of_lt hlt] at hsucc
      omega
    · have heq : 1 + q % m = m := by omega
      rw [heq, Nat.mod_self] at hsucc
      omega
  have hd : m ∣ q := Nat.dvd_of_mod_eq_zero hzero
  rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
