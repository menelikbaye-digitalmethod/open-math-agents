import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R2
-- Credit: @cristianuibar
-- H1 := digit-count of high base-p digits bounded by the Legendre floor-difference carry sum

open Finset

private lemma digit_implies_carry {p n r : ℕ} (hr : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p = p * p ^ r := by ring
    _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

private lemma floor_diff_eq_one {p n j : ℕ} (hp : p.Prime) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdm]
      _ = _ := by ring
  have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    rw [h2n, Nat.mul_add_div hq]
  have hquot : (2 * (n % p ^ j)) / p ^ j = 1 := by
    refine Nat.div_eq_of_lt_le (by simpa using h) ?_
    have : 2 * (n % p ^ j) < 2 * p ^ j := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro n p hp
  set L := Nat.log p (2 * n)
  set S := (range L).filter fun r => p ≤ 2 * ((n / p ^ r) % p)
  set Carry := (Icc 1 L).filter fun j => (2 * n) / p ^ j - 2 * (n / p ^ j) = 1
  set T := ∑ j ∈ Icc 1 L, ((2 * n) / p ^ j - 2 * (n / p ^ j))
  have hinj : S.card ≤ Carry.card := by
    refine Finset.card_le_card_of_injOn (fun r => r + 1) ?_ ?_
    · intro r hr
      have hr' := mem_filter.mp (mem_coe.mp hr)
      have hrL : r < L := mem_range.mp hr'.1
      have hdig : p ≤ 2 * ((n / p ^ r) % p) := hr'.2
      have hcarry := digit_implies_carry hdig
      have hterm : (2 * n) / p ^ (r + 1) - 2 * (n / p ^ (r + 1)) = 1 :=
        floor_diff_eq_one hp hcarry
      have hlo : 1 ≤ r + 1 := Nat.le_add_left _ _
      have hhi : r + 1 ≤ L := Nat.succ_le_of_lt hrL
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hterm⟩)
    · intro a _ b _ h
      simpa using h
  have hsum : Carry.card ≤ T := by
    have h1 : Carry.card = ∑ j ∈ Carry, (1 : ℕ) := by simp
    have h2 : ∑ j ∈ Carry, (1 : ℕ) ≤ ∑ j ∈ Carry, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      refine sum_le_sum ?_
      intro j hj
      exact (mem_filter.mp hj).2.symm.le
    have h3 : ∑ j ∈ Carry, ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤ T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    exact h1 ▸ h2.trans h3
  exact hinj.trans hsum
