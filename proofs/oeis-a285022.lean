import OMAStatements.S_oeis_a285022
import Mathlib

open OMA.S_oeis_a285022

def a285022_cnt (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => a285022_cnt k i + (Nat.beq (Nat.gcd k i) 1).toNat

def a285022_S : ℕ → ℕ
  | 0 => 0
  | n + 1 => a285022_S n + a285022_cnt (n + 1) (n + 1)

theorem a285022_cnt_eq (k i : ℕ) :
    a285022_cnt k i = ((Finset.range i).filter (fun j => k.Coprime j)).card := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [a285022_cnt, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : k.Coprime i
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      have : Nat.beq (Nat.gcd k i) 1 = true := (Nat.beq_eq ▸ h)
      simp [this]
    · rw [if_neg h]
      have : Nat.beq (Nat.gcd k i) 1 = false := by
        cases hb : Nat.beq (Nat.gcd k i) 1
        · rfl
        · exact absurd (show k.gcd i = 1 from Nat.beq_eq ▸ hb) h
      simp [this]

theorem a285022_S_eq (n : ℕ) : a285022_S n = sumTotient n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a285022_S, ih, sumTotient, sumTotient, Finset.sum_Icc_succ_top (by omega),
      a285022_cnt_eq, Nat.totient]

theorem a285022_val : sumTotient 820 = 204376 := by
  rw [← a285022_S_eq]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285022.main) := by
  intro h
  have h1 := h 820 (by norm_num)
  rw [a285022_val] at h1
  have hp := Real.pi_lt_d6
  have hp0 := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.141593 ^ 2 := by
    exact pow_lt_pow_left₀ hp hp0.le (by norm_num)
  rw [gt_iff_lt, div_lt_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith
