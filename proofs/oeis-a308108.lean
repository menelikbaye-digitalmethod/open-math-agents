import OMAStatements.S_oeis_a308108
import Mathlib

open Finset

namespace OMA.TRI

def P3 (m : ℕ) : ℕ := ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j)

theorem P3_shift (m : ℕ) : P3 (m + 6) = P3 m + m + 3 := by
  unfold P3
  rw [show (m + 6) / 3 = m / 3 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (show 1 ≤ m / 3 + 1 + 1 by omega),
    Finset.sum_Icc_succ_top (show 1 ≤ m / 3 + 1 by omega)]
  have key : ∑ j ∈ Icc 1 (m / 3), ((m + 6 - j) / 2 + 1 - j)
      = ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j) + 3 * (m / 3) := by
    have h3 : 3 * (m / 3) = ∑ _j ∈ Icc 1 (m / 3), 3 := by simp [mul_comm]
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    omega
  rw [key]
  omega

def E6 (m : ℕ) : ℤ :=
  if m % 6 = 0 then 0 else if m % 6 = 1 then -1 else if m % 6 = 2 then -4
  else if m % 6 = 3 then 3 else if m % 6 = 4 then -4 else -1

theorem P3_f (m : ℕ) : 12 * (P3 m : ℤ) = (m : ℤ) ^ 2 + E6 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 6
    · interval_cases m <;> decide
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 6 := ⟨m - 6, by omega⟩
      have h := ih x (by omega)
      have e : E6 (x + 6) = E6 x := by unfold E6; simp only [show (x + 6) % 6 = x % 6 by omega]
      rw [P3_shift, e]
      push_cast
      linarith

def PA (m : ℕ) : ℕ := ∑ u ∈ Icc 1 (m / 3), ((m - u) / 2 + 1 - u) * u

theorem two_sum (m : ℕ) : 2 * ∑ k ∈ Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

theorem PA_shift (n : ℕ) :
    PA (n + 6) = PA n + 3 * ∑ k ∈ Icc 1 (n / 3), k
      + ((n + 6 - (n / 3 + 1)) / 2 + 1 - (n / 3 + 1)) * (n / 3 + 1)
      + ((n + 6 - (n / 3 + 1 + 1)) / 2 + 1 - (n / 3 + 1 + 1)) * (n / 3 + 1 + 1) := by
  unfold PA
  rw [show (n + 6) / 3 = n / 3 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (show 1 ≤ n / 3 + 1 + 1 by omega),
    Finset.sum_Icc_succ_top (show 1 ≤ n / 3 + 1 by omega)]
  have key : ∑ k ∈ Icc 1 (n / 3), ((n + 6 - k) / 2 + 1 - k) * k
      = ∑ k ∈ Icc 1 (n / 3), ((n - k) / 2 + 1 - k) * k + 3 * ∑ k ∈ Icc 1 (n / 3), k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    have h1 : (n + 6 - k) / 2 + 1 - k = (n - k) / 2 + 1 - k + 3 := by omega
    rw [h1]; ring
  rw [key]

theorem PA_step0 (q : ℕ) (ih : 2 * PA (6 * q + 0) = 0 + 1 * q + 3 * q ^ 2 + 4 * q ^ 3) :
    2 * PA (6 * (q + 1) + 0) = 0 + 1 * (q + 1) + 3 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := PA_shift (6 * q + 0)
  have e0 : (6 * q + 0) / 3 = 2 * q + 0 := by omega
  have t1 : (6 * q + 0 + 6 - ((6 * q + 0) / 3 + 1)) / 2 + 1 - ((6 * q + 0) / 3 + 1) = 2 := by omega
  have t2 : (6 * q + 0 + 6 - ((6 * q + 0) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 0) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 0)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 0 = 6 * q + 0 + 6 by ring, h]
  nlinarith [ih, hS]

theorem PA_step1 (q : ℕ) (ih : 2 * PA (6 * q + 1) = 0 + 1 * q + 5 * q ^ 2 + 4 * q ^ 3) :
    2 * PA (6 * (q + 1) + 1) = 0 + 1 * (q + 1) + 5 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := PA_shift (6 * q + 1)
  have e0 : (6 * q + 1) / 3 = 2 * q + 0 := by omega
  have t1 : (6 * q + 1 + 6 - ((6 * q + 1) / 3 + 1)) / 2 + 1 - ((6 * q + 1) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 1 + 6 - ((6 * q + 1) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 1) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 0)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 1 = 6 * q + 1 + 6 by ring, h]
  nlinarith [ih, hS]

theorem PA_step2 (q : ℕ) (ih : 2 * PA (6 * q + 2) = 0 + 3 * q + 7 * q ^ 2 + 4 * q ^ 3) :
    2 * PA (6 * (q + 1) + 2) = 0 + 3 * (q + 1) + 7 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := PA_shift (6 * q + 2)
  have e0 : (6 * q + 2) / 3 = 2 * q + 0 := by omega
  have t1 : (6 * q + 2 + 6 - ((6 * q + 2) / 3 + 1)) / 2 + 1 - ((6 * q + 2) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 2 + 6 - ((6 * q + 2) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 2) / 3 + 1 + 1) = 2 := by omega
  have hS := two_sum (2 * q + 0)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 2 = 6 * q + 2 + 6 by ring, h]
  nlinarith [ih, hS]

theorem PA_step3 (q : ℕ) (ih : 2 * PA (6 * q + 3) = 2 + 7 * q + 9 * q ^ 2 + 4 * q ^ 3) :
    2 * PA (6 * (q + 1) + 3) = 2 + 7 * (q + 1) + 9 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := PA_shift (6 * q + 3)
  have e0 : (6 * q + 3) / 3 = 2 * q + 1 := by omega
  have t1 : (6 * q + 3 + 6 - ((6 * q + 3) / 3 + 1)) / 2 + 1 - ((6 * q + 3) / 3 + 1) = 2 := by omega
  have t2 : (6 * q + 3 + 6 - ((6 * q + 3) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 3) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 1)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 3 = 6 * q + 3 + 6 by ring, h]
  nlinarith [ih, hS]

theorem PA_step4 (q : ℕ) (ih : 2 * PA (6 * q + 4) = 2 + 9 * q + 11 * q ^ 2 + 4 * q ^ 3) :
    2 * PA (6 * (q + 1) + 4) = 2 + 9 * (q + 1) + 11 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := PA_shift (6 * q + 4)
  have e0 : (6 * q + 4) / 3 = 2 * q + 1 := by omega
  have t1 : (6 * q + 4 + 6 - ((6 * q + 4) / 3 + 1)) / 2 + 1 - ((6 * q + 4) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 4 + 6 - ((6 * q + 4) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 4) / 3 + 1 + 1) = 1 := by omega
  have hS := two_sum (2 * q + 1)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 4 = 6 * q + 4 + 6 by ring, h]
  nlinarith [ih, hS]

theorem PA_step5 (q : ℕ) (ih : 2 * PA (6 * q + 5) = 4 + 13 * q + 13 * q ^ 2 + 4 * q ^ 3) :
    2 * PA (6 * (q + 1) + 5) = 4 + 13 * (q + 1) + 13 * (q + 1) ^ 2 + 4 * (q + 1) ^ 3 := by
  have h := PA_shift (6 * q + 5)
  have e0 : (6 * q + 5) / 3 = 2 * q + 1 := by omega
  have t1 : (6 * q + 5 + 6 - ((6 * q + 5) / 3 + 1)) / 2 + 1 - ((6 * q + 5) / 3 + 1) = 3 := by omega
  have t2 : (6 * q + 5 + 6 - ((6 * q + 5) / 3 + 1 + 1)) / 2 + 1 - ((6 * q + 5) / 3 + 1 + 1) = 2 := by omega
  have hS := two_sum (2 * q + 1)
  rw [t1, t2, e0] at h
  rw [show 6 * (q + 1) + 5 = 6 * q + 5 + 6 by ring, h]
  nlinarith [ih, hS]

theorem PA_cf (q : ℕ) :
    2 * PA (6 * q + 0) = 0 + 1 * q + 3 * q ^ 2 + 4 * q ^ 3 ∧
    2 * PA (6 * q + 1) = 0 + 1 * q + 5 * q ^ 2 + 4 * q ^ 3 ∧
    2 * PA (6 * q + 2) = 0 + 3 * q + 7 * q ^ 2 + 4 * q ^ 3 ∧
    2 * PA (6 * q + 3) = 2 + 7 * q + 9 * q ^ 2 + 4 * q ^ 3 ∧
    2 * PA (6 * q + 4) = 2 + 9 * q + 11 * q ^ 2 + 4 * q ^ 3 ∧
    2 * PA (6 * q + 5) = 4 + 13 * q + 13 * q ^ 2 + 4 * q ^ 3 := by
  induction q with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    exact ⟨PA_step0 q h0, PA_step1 q h1, PA_step2 q h2, PA_step3 q h3, PA_step4 q h4, PA_step5 q h5⟩

theorem sign_eq (n i k : ℕ) (h : i + k ≤ n) :
    Int.sign ((((i + k) / (n - i - k + 1) : ℕ)) : ℤ) = if n < 2 * (i + k) then 1 else 0 := by
  by_cases hc : n < 2 * (i + k)
  · rw [if_pos hc]
    have : 0 < (i + k) / (n - i - k + 1) := Nat.div_pos (by omega) (by omega)
    exact Int.sign_eq_one_of_pos (by exact_mod_cast this)
  · rw [if_neg hc, Nat.div_eq_of_lt (by omega)]
    simp

theorem part_sum (m h : ℕ) (hm : m ≤ 3 * h) :
    ∑ u ∈ Icc 1 (m / 3), ∑ _v ∈ Icc u ((m - u) / 2), ((h - u : ℕ) : ℤ)
      = (h : ℤ) * (P3 m : ℤ) - (PA m : ℤ) := by
  unfold P3 PA
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_Icc] at hu
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  rw [Nat.cast_sub (show u ≤ h by omega)]
  ring

theorem scal_part (n : ℕ) (W : ℕ → ℕ → ℤ) :
    ∑ k ∈ Icc 1 ((n - 1) / 3), ∑ i ∈ Icc (k + 1) ((n - k - 1) / 2), (if n < 2 * (i + k) then W k i else 0)
      = ∑ u ∈ Icc 1 ((3 * ((n + 1) / 2) - n - 3) / 3),
          ∑ v ∈ Icc u ((3 * ((n + 1) / 2) - n - 3 - u) / 2),
            W (u + v + n + 1 - 2 * ((n + 1) / 2)) ((n + 1) / 2 - 1 - v) := by
  rw [Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun p _ => (⟨p.1 + p.2 + (n + 1) / 2 - n, (n + 1) / 2 - 1 - p.2⟩ : (_ : ℕ) × ℕ))
    (fun p _ => (⟨p.1 + p.2 + n + 1 - 2 * ((n + 1) / 2), (n + 1) / 2 - 1 - p.2⟩ : (_ : ℕ) × ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · rintro ⟨k, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    omega
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    omega
  · rintro ⟨k, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
    have e1 : k + i + (n + 1) / 2 - n + ((n + 1) / 2 - 1 - i) + n + 1 - 2 * ((n + 1) / 2) = k := by omega
    have e2 : (n + 1) / 2 - 1 - ((n + 1) / 2 - 1 - i) = i := by omega
    simp only [e1, e2]

open OMA.S_oeis_a308108 in
theorem a_eq (n : ℕ) : a n = (((n + 1) / 2 : ℕ) : ℤ) * (P3 (3 * ((n + 1) / 2) - n - 3) : ℤ)
    - (PA (3 * ((n + 1) / 2) - n - 3) : ℤ) := by
  unfold a
  have h1 : ∀ k ∈ Icc 1 ((n - 1) / 3),
      ∑ i ∈ Icc (k + 1) ((n - k - 1) / 2), Int.sign (((i + k) / (n - i - k + 1) : ℕ) : ℤ) * ((n - i - k : ℕ) : ℤ)
        = ∑ i ∈ Icc (k + 1) ((n - k - 1) / 2), (if n < 2 * (i + k) then ((n - i - k : ℕ) : ℤ) else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    rw [sign_eq n i k (by omega)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]
  have ht := scal_part n (fun k i => ((n - i - k : ℕ) : ℤ))
  beta_reduce at ht
  rw [ht, ← part_sum (3 * ((n + 1) / 2) - n - 3) ((n + 1) / 2) (by omega)]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_Icc] at hu
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_Icc] at hv
  congr 1
  omega

set_option maxHeartbeats 8000000 in
theorem a_cf (q : ℕ) :
    2 * OMA.S_oeis_a308108.a (12 * q + 0) = (0 : ℤ) + 11 * (q:ℤ) + -33 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 1) = (0 : ℤ) + -1 * (q:ℤ) + -7 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 2) = (0 : ℤ) + -3 * (q:ℤ) + -17 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 3) = (0 : ℤ) + -1 * (q:ℤ) + 9 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 4) = (0 : ℤ) + -3 * (q:ℤ) + -1 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 5) = (0 : ℤ) + 5 * (q:ℤ) + 25 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 6) = (0 : ℤ) + -1 * (q:ℤ) + 15 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 7) = (0 : ℤ) + 13 * (q:ℤ) + 41 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 8) = (0 : ℤ) + 7 * (q:ℤ) + 31 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 9) = (8 : ℤ) + 35 * (q:ℤ) + 57 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 10) = (0 : ℤ) + 17 * (q:ℤ) + 47 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 ∧
    2 * OMA.S_oeis_a308108.a (12 * q + 11) = (10 : ℤ) + 51 * (q:ℤ) + 73 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · decide
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e := a_eq (12 * (q + 1) + 0)
      have eh : (12 * (q + 1) + 0 + 1) / 2 = 6 * (q + 1) + 0 := by omega
      have em : 3 * (6 * (q + 1) + 0) - (12 * (q + 1) + 0) - 3 = 6 * q + 3 := by omega
      rw [eh] at e
      rw [em] at e
      rw [e]
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf q
      have f1 := P3_f (6 * q + 3)
      have c1 : (6 * q + 3) % 6 = 3 := by omega
      simp only [E6, c1] at f1
      norm_num at f1
      zify at b3
      push_cast
      have key : 6 * (2 * (((6 * ((q:ℤ) + 1) + 0)) * (P3 (6 * q + 3) : ℤ) - (PA (6 * q + 3) : ℤ)))
          = 6 * ((0 : ℤ) + 11 * ((q:ℤ) + 1) + -33 * ((q:ℤ) + 1) ^ 2 + 32 * ((q:ℤ) + 1) ^ 3) := by
        linear_combination (6 * ((q:ℤ) + 1) + 0) * f1 - 6 * b3
      linarith
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · decide
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e := a_eq (12 * (q + 1) + 1)
      have eh : (12 * (q + 1) + 1 + 1) / 2 = 6 * (q + 1) + 1 := by omega
      have em : 3 * (6 * (q + 1) + 1) - (12 * (q + 1) + 1) - 3 = 6 * q + 5 := by omega
      rw [eh] at e
      rw [em] at e
      rw [e]
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf q
      have f1 := P3_f (6 * q + 5)
      have c1 : (6 * q + 5) % 6 = 5 := by omega
      simp only [E6, c1] at f1
      norm_num at f1
      zify at b5
      push_cast
      have key : 6 * (2 * (((6 * ((q:ℤ) + 1) + 1)) * (P3 (6 * q + 5) : ℤ) - (PA (6 * q + 5) : ℤ)))
          = 6 * ((0 : ℤ) + -1 * ((q:ℤ) + 1) + -7 * ((q:ℤ) + 1) ^ 2 + 32 * ((q:ℤ) + 1) ^ 3) := by
        linear_combination (6 * ((q:ℤ) + 1) + 1) * f1 - 6 * b5
      linarith
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · decide
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e := a_eq (12 * (q + 1) + 2)
      have eh : (12 * (q + 1) + 2 + 1) / 2 = 6 * (q + 1) + 1 := by omega
      have em : 3 * (6 * (q + 1) + 1) - (12 * (q + 1) + 2) - 3 = 6 * q + 4 := by omega
      rw [eh] at e
      rw [em] at e
      rw [e]
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf q
      have f1 := P3_f (6 * q + 4)
      have c1 : (6 * q + 4) % 6 = 4 := by omega
      simp only [E6, c1] at f1
      norm_num at f1
      zify at b4
      push_cast
      have key : 6 * (2 * (((6 * ((q:ℤ) + 1) + 1)) * (P3 (6 * q + 4) : ℤ) - (PA (6 * q + 4) : ℤ)))
          = 6 * ((0 : ℤ) + -3 * ((q:ℤ) + 1) + -17 * ((q:ℤ) + 1) ^ 2 + 32 * ((q:ℤ) + 1) ^ 3) := by
        linear_combination (6 * ((q:ℤ) + 1) + 1) * f1 - 6 * b4
      linarith
  · have e := a_eq (12 * q + 3)
    have eh : (12 * q + 3 + 1) / 2 = 6 * q + 2 := by omega
    have em : 3 * (6 * q + 2) - (12 * q + 3) - 3 = 6 * (q + 0) + 0 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 0)
    have c1 : (6 * (q + 0) + 0) % 6 = 0 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b0
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 2)) * (P3 (6 * (q + 0) + 0) : ℤ) - (PA (6 * (q + 0) + 0) : ℤ)))
        = 6 * ((0 : ℤ) + -1 * (q:ℤ) + 9 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 2) * f1 - 6 * b0
    linarith
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · decide
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e := a_eq (12 * (q + 1) + 4)
      have eh : (12 * (q + 1) + 4 + 1) / 2 = 6 * (q + 1) + 2 := by omega
      have em : 3 * (6 * (q + 1) + 2) - (12 * (q + 1) + 4) - 3 = 6 * q + 5 := by omega
      rw [eh] at e
      rw [em] at e
      rw [e]
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf q
      have f1 := P3_f (6 * q + 5)
      have c1 : (6 * q + 5) % 6 = 5 := by omega
      simp only [E6, c1] at f1
      norm_num at f1
      zify at b5
      push_cast
      have key : 6 * (2 * (((6 * ((q:ℤ) + 1) + 2)) * (P3 (6 * q + 5) : ℤ) - (PA (6 * q + 5) : ℤ)))
          = 6 * ((0 : ℤ) + -3 * ((q:ℤ) + 1) + -1 * ((q:ℤ) + 1) ^ 2 + 32 * ((q:ℤ) + 1) ^ 3) := by
        linear_combination (6 * ((q:ℤ) + 1) + 2) * f1 - 6 * b5
      linarith
  · have e := a_eq (12 * q + 5)
    have eh : (12 * q + 5 + 1) / 2 = 6 * q + 3 := by omega
    have em : 3 * (6 * q + 3) - (12 * q + 5) - 3 = 6 * (q + 0) + 1 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 1)
    have c1 : (6 * (q + 0) + 1) % 6 = 1 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b1
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 3)) * (P3 (6 * (q + 0) + 1) : ℤ) - (PA (6 * (q + 0) + 1) : ℤ)))
        = 6 * ((0 : ℤ) + 5 * (q:ℤ) + 25 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 3) * f1 - 6 * b1
    linarith
  · have e := a_eq (12 * q + 6)
    have eh : (12 * q + 6 + 1) / 2 = 6 * q + 3 := by omega
    have em : 3 * (6 * q + 3) - (12 * q + 6) - 3 = 6 * (q + 0) + 0 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 0)
    have c1 : (6 * (q + 0) + 0) % 6 = 0 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b0
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 3)) * (P3 (6 * (q + 0) + 0) : ℤ) - (PA (6 * (q + 0) + 0) : ℤ)))
        = 6 * ((0 : ℤ) + -1 * (q:ℤ) + 15 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 3) * f1 - 6 * b0
    linarith
  · have e := a_eq (12 * q + 7)
    have eh : (12 * q + 7 + 1) / 2 = 6 * q + 4 := by omega
    have em : 3 * (6 * q + 4) - (12 * q + 7) - 3 = 6 * (q + 0) + 2 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 2)
    have c1 : (6 * (q + 0) + 2) % 6 = 2 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b2
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 4)) * (P3 (6 * (q + 0) + 2) : ℤ) - (PA (6 * (q + 0) + 2) : ℤ)))
        = 6 * ((0 : ℤ) + 13 * (q:ℤ) + 41 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 4) * f1 - 6 * b2
    linarith
  · have e := a_eq (12 * q + 8)
    have eh : (12 * q + 8 + 1) / 2 = 6 * q + 4 := by omega
    have em : 3 * (6 * q + 4) - (12 * q + 8) - 3 = 6 * (q + 0) + 1 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 1)
    have c1 : (6 * (q + 0) + 1) % 6 = 1 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b1
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 4)) * (P3 (6 * (q + 0) + 1) : ℤ) - (PA (6 * (q + 0) + 1) : ℤ)))
        = 6 * ((0 : ℤ) + 7 * (q:ℤ) + 31 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 4) * f1 - 6 * b1
    linarith
  · have e := a_eq (12 * q + 9)
    have eh : (12 * q + 9 + 1) / 2 = 6 * q + 5 := by omega
    have em : 3 * (6 * q + 5) - (12 * q + 9) - 3 = 6 * (q + 0) + 3 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 3)
    have c1 : (6 * (q + 0) + 3) % 6 = 3 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b3
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 5)) * (P3 (6 * (q + 0) + 3) : ℤ) - (PA (6 * (q + 0) + 3) : ℤ)))
        = 6 * ((8 : ℤ) + 35 * (q:ℤ) + 57 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 5) * f1 - 6 * b3
    linarith
  · have e := a_eq (12 * q + 10)
    have eh : (12 * q + 10 + 1) / 2 = 6 * q + 5 := by omega
    have em : 3 * (6 * q + 5) - (12 * q + 10) - 3 = 6 * (q + 0) + 2 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 2)
    have c1 : (6 * (q + 0) + 2) % 6 = 2 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b2
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 5)) * (P3 (6 * (q + 0) + 2) : ℤ) - (PA (6 * (q + 0) + 2) : ℤ)))
        = 6 * ((0 : ℤ) + 17 * (q:ℤ) + 47 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 5) * f1 - 6 * b2
    linarith
  · have e := a_eq (12 * q + 11)
    have eh : (12 * q + 11 + 1) / 2 = 6 * q + 6 := by omega
    have em : 3 * (6 * q + 6) - (12 * q + 11) - 3 = 6 * (q + 0) + 4 := by omega
    rw [eh] at e
    rw [em] at e
    rw [e]
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := PA_cf (q + 0)
    have f1 := P3_f (6 * (q + 0) + 4)
    have c1 : (6 * (q + 0) + 4) % 6 = 4 := by omega
    simp only [E6, c1] at f1
    norm_num at f1
    zify at b4
    push_cast
    have key : 6 * (2 * (((6 * (q:ℤ) + 6)) * (P3 (6 * (q + 0) + 4) : ℤ) - (PA (6 * (q + 0) + 4) : ℤ)))
        = 6 * ((10 : ℤ) + 51 * (q:ℤ) + 73 * (q:ℤ) ^ 2 + 32 * (q:ℤ) ^ 3) := by
      linear_combination (6 * (q:ℤ) + 6) * f1 - 6 * b4
    linarith

set_option maxHeartbeats 8000000 in
theorem rec_all : ∀ n : ℕ, 15 < n → OMA.S_oeis_a308108.a n = -OMA.S_oeis_a308108.a (n - 1) + 2 * OMA.S_oeis_a308108.a (n - 3) + 4 * OMA.S_oeis_a308108.a (n - 4) + 2 * OMA.S_oeis_a308108.a (n - 5) -
      OMA.S_oeis_a308108.a (n - 6) - 5 * OMA.S_oeis_a308108.a (n - 7) - 5 * OMA.S_oeis_a308108.a (n - 8) - OMA.S_oeis_a308108.a (n - 9) + 2 * OMA.S_oeis_a308108.a (n - 10) + 4 * OMA.S_oeis_a308108.a (n - 11) +
      2 * OMA.S_oeis_a308108.a (n - 12) - OMA.S_oeis_a308108.a (n - 14) - OMA.S_oeis_a308108.a (n - 15) := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r := ⟨n / 12, n % 12, by omega, by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 12 * (p + 2) + 0 - 1 = 12 * (p + 1) + 11 := by omega
    have k3 : 12 * (p + 2) + 0 - 3 = 12 * (p + 1) + 9 := by omega
    have k4 : 12 * (p + 2) + 0 - 4 = 12 * (p + 1) + 8 := by omega
    have k5 : 12 * (p + 2) + 0 - 5 = 12 * (p + 1) + 7 := by omega
    have k6 : 12 * (p + 2) + 0 - 6 = 12 * (p + 1) + 6 := by omega
    have k7 : 12 * (p + 2) + 0 - 7 = 12 * (p + 1) + 5 := by omega
    have k8 : 12 * (p + 2) + 0 - 8 = 12 * (p + 1) + 4 := by omega
    have k9 : 12 * (p + 2) + 0 - 9 = 12 * (p + 1) + 3 := by omega
    have k10 : 12 * (p + 2) + 0 - 10 = 12 * (p + 1) + 2 := by omega
    have k11 : 12 * (p + 2) + 0 - 11 = 12 * (p + 1) + 1 := by omega
    have k12 : 12 * (p + 2) + 0 - 12 = 12 * (p + 1) + 0 := by omega
    have k14 : 12 * (p + 2) + 0 - 14 = 12 * (p + 0) + 10 := by omega
    have k15 : 12 * (p + 2) + 0 - 15 = 12 * (p + 0) + 9 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := a_cf (p + 2)
    push_cast at u2_0 u1_11 u1_9 u1_8 u1_7 u1_6 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_10 u0_9
    linarith [u2_0, u1_11, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_10, u0_9]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 12 * (p + 2) + 1 - 1 = 12 * (p + 2) + 0 := by omega
    have k3 : 12 * (p + 2) + 1 - 3 = 12 * (p + 1) + 10 := by omega
    have k4 : 12 * (p + 2) + 1 - 4 = 12 * (p + 1) + 9 := by omega
    have k5 : 12 * (p + 2) + 1 - 5 = 12 * (p + 1) + 8 := by omega
    have k6 : 12 * (p + 2) + 1 - 6 = 12 * (p + 1) + 7 := by omega
    have k7 : 12 * (p + 2) + 1 - 7 = 12 * (p + 1) + 6 := by omega
    have k8 : 12 * (p + 2) + 1 - 8 = 12 * (p + 1) + 5 := by omega
    have k9 : 12 * (p + 2) + 1 - 9 = 12 * (p + 1) + 4 := by omega
    have k10 : 12 * (p + 2) + 1 - 10 = 12 * (p + 1) + 3 := by omega
    have k11 : 12 * (p + 2) + 1 - 11 = 12 * (p + 1) + 2 := by omega
    have k12 : 12 * (p + 2) + 1 - 12 = 12 * (p + 1) + 1 := by omega
    have k14 : 12 * (p + 2) + 1 - 14 = 12 * (p + 0) + 11 := by omega
    have k15 : 12 * (p + 2) + 1 - 15 = 12 * (p + 0) + 10 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := a_cf (p + 2)
    push_cast at u2_1 u2_0 u1_10 u1_9 u1_8 u1_7 u1_6 u1_5 u1_4 u1_3 u1_2 u1_1 u0_11 u0_10
    linarith [u2_1, u2_0, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u0_11, u0_10]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 12 * (p + 2) + 2 - 1 = 12 * (p + 2) + 1 := by omega
    have k3 : 12 * (p + 2) + 2 - 3 = 12 * (p + 1) + 11 := by omega
    have k4 : 12 * (p + 2) + 2 - 4 = 12 * (p + 1) + 10 := by omega
    have k5 : 12 * (p + 2) + 2 - 5 = 12 * (p + 1) + 9 := by omega
    have k6 : 12 * (p + 2) + 2 - 6 = 12 * (p + 1) + 8 := by omega
    have k7 : 12 * (p + 2) + 2 - 7 = 12 * (p + 1) + 7 := by omega
    have k8 : 12 * (p + 2) + 2 - 8 = 12 * (p + 1) + 6 := by omega
    have k9 : 12 * (p + 2) + 2 - 9 = 12 * (p + 1) + 5 := by omega
    have k10 : 12 * (p + 2) + 2 - 10 = 12 * (p + 1) + 4 := by omega
    have k11 : 12 * (p + 2) + 2 - 11 = 12 * (p + 1) + 3 := by omega
    have k12 : 12 * (p + 2) + 2 - 12 = 12 * (p + 1) + 2 := by omega
    have k14 : 12 * (p + 2) + 2 - 14 = 12 * (p + 1) + 0 := by omega
    have k15 : 12 * (p + 2) + 2 - 15 = 12 * (p + 0) + 11 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := a_cf (p + 2)
    push_cast at u2_2 u2_1 u1_11 u1_10 u1_9 u1_8 u1_7 u1_6 u1_5 u1_4 u1_3 u1_2 u1_0 u0_11
    linarith [u2_2, u2_1, u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_0, u0_11]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have k1 : 12 * (p + 2) + 3 - 1 = 12 * (p + 2) + 2 := by omega
    have k3 : 12 * (p + 2) + 3 - 3 = 12 * (p + 2) + 0 := by omega
    have k4 : 12 * (p + 2) + 3 - 4 = 12 * (p + 1) + 11 := by omega
    have k5 : 12 * (p + 2) + 3 - 5 = 12 * (p + 1) + 10 := by omega
    have k6 : 12 * (p + 2) + 3 - 6 = 12 * (p + 1) + 9 := by omega
    have k7 : 12 * (p + 2) + 3 - 7 = 12 * (p + 1) + 8 := by omega
    have k8 : 12 * (p + 2) + 3 - 8 = 12 * (p + 1) + 7 := by omega
    have k9 : 12 * (p + 2) + 3 - 9 = 12 * (p + 1) + 6 := by omega
    have k10 : 12 * (p + 2) + 3 - 10 = 12 * (p + 1) + 5 := by omega
    have k11 : 12 * (p + 2) + 3 - 11 = 12 * (p + 1) + 4 := by omega
    have k12 : 12 * (p + 2) + 3 - 12 = 12 * (p + 1) + 3 := by omega
    have k14 : 12 * (p + 2) + 3 - 14 = 12 * (p + 1) + 1 := by omega
    have k15 : 12 * (p + 2) + 3 - 15 = 12 * (p + 1) + 0 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    obtain ⟨u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, u2_7, u2_8, u2_9, u2_10, u2_11⟩ := a_cf (p + 2)
    push_cast at u2_3 u2_2 u2_0 u1_11 u1_10 u1_9 u1_8 u1_7 u1_6 u1_5 u1_4 u1_3 u1_1 u1_0
    linarith [u2_3, u2_2, u2_0, u1_11, u1_10, u1_9, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_1, u1_0]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 4 - 1 = 12 * (p + 1) + 3 := by omega
    have k3 : 12 * (p + 1) + 4 - 3 = 12 * (p + 1) + 1 := by omega
    have k4 : 12 * (p + 1) + 4 - 4 = 12 * (p + 1) + 0 := by omega
    have k5 : 12 * (p + 1) + 4 - 5 = 12 * (p + 0) + 11 := by omega
    have k6 : 12 * (p + 1) + 4 - 6 = 12 * (p + 0) + 10 := by omega
    have k7 : 12 * (p + 1) + 4 - 7 = 12 * (p + 0) + 9 := by omega
    have k8 : 12 * (p + 1) + 4 - 8 = 12 * (p + 0) + 8 := by omega
    have k9 : 12 * (p + 1) + 4 - 9 = 12 * (p + 0) + 7 := by omega
    have k10 : 12 * (p + 1) + 4 - 10 = 12 * (p + 0) + 6 := by omega
    have k11 : 12 * (p + 1) + 4 - 11 = 12 * (p + 0) + 5 := by omega
    have k12 : 12 * (p + 1) + 4 - 12 = 12 * (p + 0) + 4 := by omega
    have k14 : 12 * (p + 1) + 4 - 14 = 12 * (p + 0) + 2 := by omega
    have k15 : 12 * (p + 1) + 4 - 15 = 12 * (p + 0) + 1 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_4 u1_3 u1_1 u1_0 u0_11 u0_10 u0_9 u0_8 u0_7 u0_6 u0_5 u0_4 u0_2 u0_1
    linarith [u1_4, u1_3, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_2, u0_1]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 5 - 1 = 12 * (p + 1) + 4 := by omega
    have k3 : 12 * (p + 1) + 5 - 3 = 12 * (p + 1) + 2 := by omega
    have k4 : 12 * (p + 1) + 5 - 4 = 12 * (p + 1) + 1 := by omega
    have k5 : 12 * (p + 1) + 5 - 5 = 12 * (p + 1) + 0 := by omega
    have k6 : 12 * (p + 1) + 5 - 6 = 12 * (p + 0) + 11 := by omega
    have k7 : 12 * (p + 1) + 5 - 7 = 12 * (p + 0) + 10 := by omega
    have k8 : 12 * (p + 1) + 5 - 8 = 12 * (p + 0) + 9 := by omega
    have k9 : 12 * (p + 1) + 5 - 9 = 12 * (p + 0) + 8 := by omega
    have k10 : 12 * (p + 1) + 5 - 10 = 12 * (p + 0) + 7 := by omega
    have k11 : 12 * (p + 1) + 5 - 11 = 12 * (p + 0) + 6 := by omega
    have k12 : 12 * (p + 1) + 5 - 12 = 12 * (p + 0) + 5 := by omega
    have k14 : 12 * (p + 1) + 5 - 14 = 12 * (p + 0) + 3 := by omega
    have k15 : 12 * (p + 1) + 5 - 15 = 12 * (p + 0) + 2 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_5 u1_4 u1_2 u1_1 u1_0 u0_11 u0_10 u0_9 u0_8 u0_7 u0_6 u0_5 u0_3 u0_2
    linarith [u1_5, u1_4, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_3, u0_2]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 6 - 1 = 12 * (p + 1) + 5 := by omega
    have k3 : 12 * (p + 1) + 6 - 3 = 12 * (p + 1) + 3 := by omega
    have k4 : 12 * (p + 1) + 6 - 4 = 12 * (p + 1) + 2 := by omega
    have k5 : 12 * (p + 1) + 6 - 5 = 12 * (p + 1) + 1 := by omega
    have k6 : 12 * (p + 1) + 6 - 6 = 12 * (p + 1) + 0 := by omega
    have k7 : 12 * (p + 1) + 6 - 7 = 12 * (p + 0) + 11 := by omega
    have k8 : 12 * (p + 1) + 6 - 8 = 12 * (p + 0) + 10 := by omega
    have k9 : 12 * (p + 1) + 6 - 9 = 12 * (p + 0) + 9 := by omega
    have k10 : 12 * (p + 1) + 6 - 10 = 12 * (p + 0) + 8 := by omega
    have k11 : 12 * (p + 1) + 6 - 11 = 12 * (p + 0) + 7 := by omega
    have k12 : 12 * (p + 1) + 6 - 12 = 12 * (p + 0) + 6 := by omega
    have k14 : 12 * (p + 1) + 6 - 14 = 12 * (p + 0) + 4 := by omega
    have k15 : 12 * (p + 1) + 6 - 15 = 12 * (p + 0) + 3 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_6 u1_5 u1_3 u1_2 u1_1 u1_0 u0_11 u0_10 u0_9 u0_8 u0_7 u0_6 u0_4 u0_3
    linarith [u1_6, u1_5, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_4, u0_3]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 7 - 1 = 12 * (p + 1) + 6 := by omega
    have k3 : 12 * (p + 1) + 7 - 3 = 12 * (p + 1) + 4 := by omega
    have k4 : 12 * (p + 1) + 7 - 4 = 12 * (p + 1) + 3 := by omega
    have k5 : 12 * (p + 1) + 7 - 5 = 12 * (p + 1) + 2 := by omega
    have k6 : 12 * (p + 1) + 7 - 6 = 12 * (p + 1) + 1 := by omega
    have k7 : 12 * (p + 1) + 7 - 7 = 12 * (p + 1) + 0 := by omega
    have k8 : 12 * (p + 1) + 7 - 8 = 12 * (p + 0) + 11 := by omega
    have k9 : 12 * (p + 1) + 7 - 9 = 12 * (p + 0) + 10 := by omega
    have k10 : 12 * (p + 1) + 7 - 10 = 12 * (p + 0) + 9 := by omega
    have k11 : 12 * (p + 1) + 7 - 11 = 12 * (p + 0) + 8 := by omega
    have k12 : 12 * (p + 1) + 7 - 12 = 12 * (p + 0) + 7 := by omega
    have k14 : 12 * (p + 1) + 7 - 14 = 12 * (p + 0) + 5 := by omega
    have k15 : 12 * (p + 1) + 7 - 15 = 12 * (p + 0) + 4 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_7 u1_6 u1_4 u1_3 u1_2 u1_1 u1_0 u0_11 u0_10 u0_9 u0_8 u0_7 u0_5 u0_4
    linarith [u1_7, u1_6, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_7, u0_5, u0_4]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 8 - 1 = 12 * (p + 1) + 7 := by omega
    have k3 : 12 * (p + 1) + 8 - 3 = 12 * (p + 1) + 5 := by omega
    have k4 : 12 * (p + 1) + 8 - 4 = 12 * (p + 1) + 4 := by omega
    have k5 : 12 * (p + 1) + 8 - 5 = 12 * (p + 1) + 3 := by omega
    have k6 : 12 * (p + 1) + 8 - 6 = 12 * (p + 1) + 2 := by omega
    have k7 : 12 * (p + 1) + 8 - 7 = 12 * (p + 1) + 1 := by omega
    have k8 : 12 * (p + 1) + 8 - 8 = 12 * (p + 1) + 0 := by omega
    have k9 : 12 * (p + 1) + 8 - 9 = 12 * (p + 0) + 11 := by omega
    have k10 : 12 * (p + 1) + 8 - 10 = 12 * (p + 0) + 10 := by omega
    have k11 : 12 * (p + 1) + 8 - 11 = 12 * (p + 0) + 9 := by omega
    have k12 : 12 * (p + 1) + 8 - 12 = 12 * (p + 0) + 8 := by omega
    have k14 : 12 * (p + 1) + 8 - 14 = 12 * (p + 0) + 6 := by omega
    have k15 : 12 * (p + 1) + 8 - 15 = 12 * (p + 0) + 5 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_8 u1_7 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_11 u0_10 u0_9 u0_8 u0_6 u0_5
    linarith [u1_8, u1_7, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_6, u0_5]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 9 - 1 = 12 * (p + 1) + 8 := by omega
    have k3 : 12 * (p + 1) + 9 - 3 = 12 * (p + 1) + 6 := by omega
    have k4 : 12 * (p + 1) + 9 - 4 = 12 * (p + 1) + 5 := by omega
    have k5 : 12 * (p + 1) + 9 - 5 = 12 * (p + 1) + 4 := by omega
    have k6 : 12 * (p + 1) + 9 - 6 = 12 * (p + 1) + 3 := by omega
    have k7 : 12 * (p + 1) + 9 - 7 = 12 * (p + 1) + 2 := by omega
    have k8 : 12 * (p + 1) + 9 - 8 = 12 * (p + 1) + 1 := by omega
    have k9 : 12 * (p + 1) + 9 - 9 = 12 * (p + 1) + 0 := by omega
    have k10 : 12 * (p + 1) + 9 - 10 = 12 * (p + 0) + 11 := by omega
    have k11 : 12 * (p + 1) + 9 - 11 = 12 * (p + 0) + 10 := by omega
    have k12 : 12 * (p + 1) + 9 - 12 = 12 * (p + 0) + 9 := by omega
    have k14 : 12 * (p + 1) + 9 - 14 = 12 * (p + 0) + 7 := by omega
    have k15 : 12 * (p + 1) + 9 - 15 = 12 * (p + 0) + 6 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_9 u1_8 u1_6 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_11 u0_10 u0_9 u0_7 u0_6
    linarith [u1_9, u1_8, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_7, u0_6]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 10 - 1 = 12 * (p + 1) + 9 := by omega
    have k3 : 12 * (p + 1) + 10 - 3 = 12 * (p + 1) + 7 := by omega
    have k4 : 12 * (p + 1) + 10 - 4 = 12 * (p + 1) + 6 := by omega
    have k5 : 12 * (p + 1) + 10 - 5 = 12 * (p + 1) + 5 := by omega
    have k6 : 12 * (p + 1) + 10 - 6 = 12 * (p + 1) + 4 := by omega
    have k7 : 12 * (p + 1) + 10 - 7 = 12 * (p + 1) + 3 := by omega
    have k8 : 12 * (p + 1) + 10 - 8 = 12 * (p + 1) + 2 := by omega
    have k9 : 12 * (p + 1) + 10 - 9 = 12 * (p + 1) + 1 := by omega
    have k10 : 12 * (p + 1) + 10 - 10 = 12 * (p + 1) + 0 := by omega
    have k11 : 12 * (p + 1) + 10 - 11 = 12 * (p + 0) + 11 := by omega
    have k12 : 12 * (p + 1) + 10 - 12 = 12 * (p + 0) + 10 := by omega
    have k14 : 12 * (p + 1) + 10 - 14 = 12 * (p + 0) + 8 := by omega
    have k15 : 12 * (p + 1) + 10 - 15 = 12 * (p + 0) + 7 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_10 u1_9 u1_7 u1_6 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_11 u0_10 u0_8 u0_7
    linarith [u1_10, u1_9, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_8, u0_7]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k1 : 12 * (p + 1) + 11 - 1 = 12 * (p + 1) + 10 := by omega
    have k3 : 12 * (p + 1) + 11 - 3 = 12 * (p + 1) + 8 := by omega
    have k4 : 12 * (p + 1) + 11 - 4 = 12 * (p + 1) + 7 := by omega
    have k5 : 12 * (p + 1) + 11 - 5 = 12 * (p + 1) + 6 := by omega
    have k6 : 12 * (p + 1) + 11 - 6 = 12 * (p + 1) + 5 := by omega
    have k7 : 12 * (p + 1) + 11 - 7 = 12 * (p + 1) + 4 := by omega
    have k8 : 12 * (p + 1) + 11 - 8 = 12 * (p + 1) + 3 := by omega
    have k9 : 12 * (p + 1) + 11 - 9 = 12 * (p + 1) + 2 := by omega
    have k10 : 12 * (p + 1) + 11 - 10 = 12 * (p + 1) + 1 := by omega
    have k11 : 12 * (p + 1) + 11 - 11 = 12 * (p + 1) + 0 := by omega
    have k12 : 12 * (p + 1) + 11 - 12 = 12 * (p + 0) + 11 := by omega
    have k14 : 12 * (p + 1) + 11 - 14 = 12 * (p + 0) + 9 := by omega
    have k15 : 12 * (p + 1) + 11 - 15 = 12 * (p + 0) + 8 := by omega
    rw [k1, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k14, k15]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf (p + 0)
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_11 u1_10 u1_8 u1_7 u1_6 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_11 u0_9 u0_8
    linarith [u1_11, u1_10, u1_8, u1_7, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_9, u0_8]

end OMA.TRI

open PowerSeries OMA.S_oeis_a308108 OMA.TRI in
theorem OMA.solution : type_of% @OMA.S_oeis_a308108.main := by
  refine ⟨?_, rec_all⟩
  have hP : ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 : ℤ⟦X⟧) = 1 + C 1 * X ^ 1 + C (-2 : ℤ) * X ^ 3 + C (-4 : ℤ) * X ^ 4 + C (-2 : ℤ) * X ^ 5 + C 1 * X ^ 6 + C 5 * X ^ 7 + C 5 * X ^ 8 + C 1 * X ^ 9 + C (-2 : ℤ) * X ^ 10 + C (-4 : ℤ) * X ^ 11 + C (-2 : ℤ) * X ^ 12 + C 1 * X ^ 14 + C 1 * X ^ 15 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hN : (X ^ 9 * (2 + X + X ^ 2) ^ 2 : ℤ⟦X⟧) = C 4 * X ^ 9 + C 4 * X ^ 10 + C 5 * X ^ 11 + C 2 * X ^ 12 + C 1 * X ^ 13 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hP, hN]
  have key : ∀ (c : ℤ) (j n : ℕ),
      coeff n (mk a * (C c * X ^ j)) = c * (if j ≤ n then a (n - j) else 0) := by
    intro c j n
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have key2 : ∀ (c : ℤ) (j n : ℕ), coeff n (C c * X ^ j : ℤ⟦X⟧) = c * (if n = j then 1 else 0) := by
    intro c j n
    rw [coeff_C_mul, coeff_X_pow]
  ext n
  simp only [mul_add, map_add, mul_one, coeff_mk, key, key2]
  by_cases hn : 15 < n
  · rw [if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 14 ≤ n by omega), if_pos (show 15 ≤ n by omega), if_neg (show ¬ n = 9 by omega), if_neg (show ¬ n = 10 by omega), if_neg (show ¬ n = 11 by omega), if_neg (show ¬ n = 12 by omega), if_neg (show ¬ n = 13 by omega)]
    have hr := rec_all n hn
    linarith [hr]
  · have hn' : n ≤ 15 := by omega
    have v0 : a 0 = 0 := by decide
    have v1 : a 1 = 0 := by decide
    have v2 : a 2 = 0 := by decide
    have v3 : a 3 = 0 := by decide
    have v4 : a 4 = 0 := by decide
    have v5 : a 5 = 0 := by decide
    have v6 : a 6 = 0 := by decide
    have v7 : a 7 = 0 := by decide
    have v8 : a 8 = 0 := by decide
    have v9 : a 9 = 4 := by decide
    have v10 : a 10 = 0 := by decide
    have v11 : a 11 = 5 := by decide
    have v12 : a 12 = 5 := by decide
    have v13 : a 13 = 12 := by decide
    have v14 : a 14 = 6 := by decide
    have v15 : a 15 = 20 := by decide
    interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
