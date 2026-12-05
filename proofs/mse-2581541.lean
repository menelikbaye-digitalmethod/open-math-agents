import OMAStatements.S_mse_2581541
import Mathlib

open OMA.S_mse_2581541 Filter

namespace CollatzDelay

def Reaches (x : ℕ) : Prop := ∃ k, collatzStep^[k] x = 1

lemma hit {x : ℕ} (h : Reaches x) : collatzStep^[delay x] x = 1 := by
  unfold Reaches at h
  unfold delay
  rw [dif_pos h]
  exact Nat.find_spec h

lemma delay_le {x k : ℕ} (h : collatzStep^[k] x = 1) : delay x ≤ k := by
  have hr : Reaches x := ⟨k, h⟩
  unfold Reaches at hr
  unfold delay
  rw [dif_pos hr]
  exact Nat.find_min' hr h

lemma predecessor {x : ℕ} (hx : x ≠ 1) (hr : Reaches (collatzStep x)) :
    Reaches x ∧ delay x = delay (collatzStep x) + 1 := by
  have hh : collatzStep^[delay (collatzStep x) + 1] x = 1 := by
    rw [Function.iterate_succ_apply]
    exact hit hr
  have hreach : Reaches x := ⟨_, hh⟩
  refine ⟨hreach, le_antisymm (delay_le hh) ?_⟩
  have hhit := hit hreach
  cases h : delay x with
  | zero =>
    rw [h] at hhit
    exact (hx hhit).elim
  | succ k =>
    rw [h, Function.iterate_succ_apply] at hhit
    exact Nat.succ_le_succ (delay_le hhit)

lemma double (a k : ℕ) (ha : 0 < a) (hr : Reaches a) :
    Reaches (2^k*a) ∧ delay (2^k*a) = delay a + k := by
  induction k with
  | zero => simpa using hr
  | succ k ih =>
    have hp : 0 < (2 : ℕ)^k*a := by positivity
    have hs : collatzStep (2*(2^k*a)) = 2^k*a := by
      simp [collatzStep]
    have hh := predecessor (x := 2*(2^k*a)) (by omega) (by rw [hs]; exact ih.1)
    rw [hs, ih.2] at hh
    simpa only [pow_succ', Nat.mul_assoc, Nat.add_assoc] using hh

def exponent (a : ℕ) : ℕ := if a % 9 = 1 then 8 else if a % 9 = 4 then 6 else 10

def previous (a : ℕ) : ℕ := (2^exponent a * a - 1) / 3

lemma extend (a : ℕ) (ha : 0 < a) (hm : a % 3 = 1) (hr : Reaches a) :
    0 < previous a ∧ previous a % 3 = 1 ∧ Reaches (previous a) ∧
      Real.logb 2 (previous a : ℝ) + 1 + (delay a : ℝ) ≤
        (delay (previous a) : ℝ) + Real.logb 2 (a : ℝ) := by
  let k := exponent a
  let x := 2^k*a
  let b := previous a
  have hpow : (64 : ℕ) ≤ 2^k := by

    by_cases h1 : a % 9 = 1
    · rw [show k = 8 from if_pos h1]; decide
    by_cases h4 : a % 9 = 4
    · rw [show k = 6 from by simp [k, exponent, h1, h4]]; decide
    · rw [show k = 10 from by simp [k, exponent, h1, h4]]; decide
  have hx : 64 ≤ x := hpow.trans (by
    change 2^k ≤ 2^k*a
    exact Nat.le_mul_of_pos_right _ ha)
  have hr3 : a % 9 % 3 = 1 := by
    simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hm
  have hx9 : x % 9 = 4 := by
    change (2^exponent a*a) % 9 = 4
    rw [Nat.mul_mod]
    unfold exponent
    split
    · rename_i h
      rw [h]
      decide
    · split
      · rename_i h
        rw [h]
        decide
      · rename_i h1 h4
        have h7 : a % 9 = 7 := by omega
        rw [h7]
        decide
  have hx2 : x % 2 = 0 := by
    change (2^exponent a*a) % 2 = 0
    rw [Nat.mul_mod]

    by_cases h1 : a % 9 = 1
    · simp [exponent, h1, show (2 : ℕ)^8 % 2 = 0 by decide]
    by_cases h4 : a % 9 = 4
    · simp [exponent, h1, h4, show (2 : ℕ)^6 % 2 = 0 by decide]
    · simp [exponent, h1, h4, show (2 : ℕ)^10 % 2 = 0 by decide]
  have hbdef : b = (x - 1)/3 := rfl
  have hb : 1 < b := by omega
  have hb3 : b % 3 = 1 := by omega
  have hb2 : b % 2 = 1 := by omega
  have hstep : collatzStep b = x := by
    unfold collatzStep
    rw [if_neg (by omega)]
    omega
  have ⟨hrx, hdx⟩ := double a k ha hr
  have ⟨hrb, hdb⟩ := predecessor (x := b) (by omega) (by rw [hstep]; exact hrx)
  rw [hstep, hdx] at hdb
  have hlog : Real.logb 2 (b : ℝ) ≤ (k : ℝ) + Real.logb 2 (a : ℝ) := by
    calc
      _ ≤ Real.logb 2 ((2 : ℝ)^k * (a : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < b by omega))
          (by exact_mod_cast (show b ≤ 2^k*a by change b ≤ x; omega))
      _ = _ := by
        rw [Real.logb_mul (by positivity) (by exact_mod_cast ha.ne'),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hd : (delay b : ℝ) = (delay a : ℝ) + k + 1 := by exact_mod_cast hdb
  exact ⟨by omega, hb3, hrb, by linarith⟩

def sequence : ℕ → ℕ
  | 0 => 1
  | n + 1 => previous (sequence n)

lemma sequence_spec (n : ℕ) :
    0 < sequence n ∧ sequence n % 3 = 1 ∧ Reaches (sequence n) ∧
      (n : ℝ) ≤ (delay (sequence n) : ℝ) - Real.logb 2 (sequence n : ℝ) := by
  induction n with
  | zero => exact ⟨by decide, by decide, ⟨0, rfl⟩, by simp [sequence]⟩
  | succ n ih =>
    obtain ⟨ha, hm, hr, hd⟩ := ih
    obtain ⟨hb, hm', hr', hd'⟩ := extend _ ha hm hr
    exact ⟨hb, hm', hr', by simp only [sequence, Nat.cast_succ]; linarith⟩

end CollatzDelay

theorem OMA.solution : type_of% @OMA.S_mse_2581541.main := by
  open CollatzDelay in
  exact ⟨sequence, fun n => ⟨(sequence_spec n).1, (sequence_spec n).2.2.1⟩,
    tendsto_atTop_mono (fun n => (sequence_spec n).2.2.2) tendsto_natCast_atTop_atTop⟩