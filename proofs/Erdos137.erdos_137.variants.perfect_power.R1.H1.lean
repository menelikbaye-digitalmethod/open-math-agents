import OMAReductions.R_Erdos137_erdos_137_variants_perfect_power_R1

/-!
The two-term Erdős–Selfridge case. After extracting the two coprime powers,
Bernoulli's inequality bounds their gap.

First proof by @Halldon (#2301). Previous shorter proof by @hafidh561.
This refactor is by @sturdy4days.
-/
open Finset

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H1 := by
  intro n x l hl hp
  have interval : Ioc n (n + 2) = {n + 1, n + 2} := by
    ext i
    simp only [mem_Ioc, mem_insert, mem_singleton]
    omega
  rw [interval, prod_pair (by omega : n + 1 ≠ n + 2)] at hp
  have coprime : (n + 1).Coprime (n + 2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have unit {a b : ℕ} (h : a.Coprime b) : IsUnit (gcd a b) := by
    simp [gcd_eq_nat_gcd, h.gcd_eq_one]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (unit coprime) hp
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (unit coprime.symm) (by rwa [mul_comm])
  have ab : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h l
    omega
  have a_pos : 0 < a := by
    by_contra! h
    simp [show a = 0 by omega, zero_pow (by omega : l ≠ 0)] at ha
  have gap := pow_add_mul_le_add_pow (b := (1 : ℕ)) (Nat.zero_le a) (Nat.zero_le _) l
  have two := Nat.mul_le_mul hl (Nat.one_le_pow (l - 1) _ a_pos)
  have upper := Nat.pow_le_pow_left ab l
  simp only [mul_one, Nat.cast_id] at gap two
  simp only [Nat.succ_eq_add_one] at upper
  omega
