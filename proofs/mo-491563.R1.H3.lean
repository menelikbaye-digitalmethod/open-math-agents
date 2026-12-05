import OMAReductions.R_mo_491563_R1
import Mathlib

open scoped BigOperators
open OMA.S_mo_491563

namespace Mo491563H3Helper

-- Section 1: Pure rational polynomial helpers (isolated for instant nlinarith)
lemma poly_m2 (k : ℚ) (hk : 0 ≤ k) :
    (((k + 15) * (k + 14) / 2) * 3 * 9) *
      ((2 * k + 32) * (2 * k + 27)) ≤
    (((k + 14) * (k + 13) / 2) * 3 * (11 / 4) * 15) *
      ((2 * k + 31) * (2 * k + 28)) := by
  have _ := hk
  nlinarith [sq_nonneg k, sq_nonneg (k ^ 2)]

lemma poly_nm1 (n : ℚ) (hn : 14 ≤ n) :
    3 * n ≤ ((n + 1) * n / 2) * (5 / 12) * ((n - 4) / 3) := by
  nlinarith [sq_nonneg (n - 14)]

lemma poly_u1_left_zero (n : ℚ) (hn : 14 ≤ n) :
    (3 / 2) * (n + 1) ≤ (5 / 66) * n * n * (n + 1) * ((n - 1) / 2 * (7 / 9) - 1) := by
  nlinarith [sq_nonneg (n - 14), mul_nonneg (by linarith : 0 ≤ n - 14) (sq_nonneg n)]

lemma poly_u1_left_one (n : ℚ) (hn : 14 ≤ n) :
    2 * (n + 1) ≤ (n + 1) / 2 * ((35 / 198) * n * (n - 1) * ((n - 1) / 3 * (7 / 9) - 1)) := by
  nlinarith [sq_nonneg (n - 14), mul_nonneg (by linarith : 0 ≤ n - 14) (sq_nonneg n)]

lemma poly_u1_left_gen (n i : ℚ) (hn : 14 ≤ n) (hi2 : 2 ≤ i) (hle : 2 * i ≤ n) :
    (3 / 2) * (i + 2) ≤
      (35 / 198) * n * (n - i) * ((n - 1) * (7 / 9) - (i + 2)) := by
  set d := n - 2 * i
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hn_eq : n = 2 * i + d := by dsimp [d]; ring
  have h14 : 14 ≤ 2 * i + d := by linarith
  rw [hn_eq]
  nlinarith [sq_nonneg i, sq_nonneg d, mul_nonneg hd (sq_nonneg i),
    mul_nonneg (by linarith : 0 ≤ i - 2) (sq_nonneg i),
    mul_nonneg (by linarith : 0 ≤ 2 * i + d - 14) (sq_nonneg i),
    mul_nonneg (by linarith : 0 ≤ 2 * i + d - 14) (sq_nonneg d)]

lemma poly_u1_right_small (n i : ℚ) (hn : 14 ≤ n) (hgt : n < 2 * i) (hle : i + 2 ≤ n)
    (hv : n - i ≤ 4) :
    (3 / 2) * (n + 1) * (n - i + 1) * (2 * i ^ 2) ≤
      (14 / 5) * i * (i + 1) * ((n + 1) * (2 * i - 1) - 2 * i ^ 2) := by
  have _ := hn; have _ := hgt
  nlinarith [sq_nonneg (i - 8), mul_nonneg (by linarith : 0 ≤ 4 - (n - i)) (sq_nonneg i),
    mul_nonneg (by linarith : 0 ≤ n - i - 2) (sq_nonneg i)]

lemma poly_u1_right_large (n i : ℚ) (hn : 14 ≤ n) (hgt : n + 1 ≤ 2 * i) (hni : 5 ≤ n - i) :
    (3 / 2) * (n + 1) * (n - i + 1) * (2 * i ^ 2) ≤
      (693 / 160) * i * (i + 1) * ((n + 1) * (2 * i - 1) - 2 * i ^ 2) := by
  have _ := hn
  set d := 2 * i - n - 1
  set b := n - i - 5
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hi_eq : i = d + b + 6 := by dsimp [d, b]; ring
  have hn_eq : n = d + 2 * b + 11 := by dsimp [d, b]; ring
  rw [hi_eq, hn_eq]
  nlinarith [mul_nonneg hd hb, sq_nonneg d, sq_nonneg b,
    mul_nonneg hd (sq_nonneg d), mul_nonneg hb (sq_nonneg b),
    mul_nonneg hd (sq_nonneg b), mul_nonneg hb (sq_nonneg d),
    sq_nonneg (d * b), sq_nonneg (d ^ 2), sq_nonneg (b ^ 2)]

lemma poly_33 (k : ℚ) (hk : 0 ≤ k) :
    4 * 5 * ((k + 15) * (k + 14) * (k + 13) / 6) * (12 / 11) * (2 * k + 20) ≤
      66 * ((k + 15) * (k + 14) / 2) * (k + 11) *
        ((k + 13) * (2 * k + 19) - (k + 10) * (2 * k + 20)) := by
  nlinarith [sq_nonneg k, sq_nonneg (k ^ 2), mul_nonneg hk (sq_nonneg k)]

-- Section 2: Zeilberger 3-term recurrence & ratio bounds for centralTrinomial
def ctTerm (n k : ℕ) : ℕ :=
  n.choose (2 * k) * (2 * k).choose k

lemma mul_choose_succ (m r : ℕ) :
    (m + 1) * m.choose r = (m + 1).choose (r + 1) * (r + 1) := by
  have h := Nat.add_one_mul_choose_eq m r
  linarith

lemma ctTerm_zeilberger (n k : ℕ) :
    (n + 2) * ctTerm (n + 2) (k + 1) + (n + 1) * ctTerm n (k + 1) =
      (2 * n + 3) * ctTerm (n + 1) (k + 1) + 4 * (n + 1) * ctTerm n k := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  unfold ctTerm
  have hc0 := mul_choose_succ (2 * k) k
  have hc1 := mul_choose_succ (2 * k + 1) k
  have hc3 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    exact h
  rw [hc3] at hc0
  have hcat : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    have h22 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h22]
    nlinarith
  have hp1 : (n + 1).choose (2 * k + 1) = n.choose (2 * k) + n.choose (2 * k + 1) := by
    have h := Nat.choose_succ_succ n (2 * k)
    linarith
  have hp2 : (n + 1).choose (2 * k + 2) = n.choose (2 * k + 1) + n.choose (2 * k + 2) := by
    have h := Nat.choose_succ_succ n (2 * k + 1)
    linarith
  have hp3 : (n + 2).choose (2 * k + 2) = (n + 1).choose (2 * k + 1) + (n + 1).choose (2 * k + 2) := by
    have h := Nat.choose_succ_succ (n + 1) (2 * k + 1)
    linarith
  have he1 := mul_choose_succ (n + 1) (2 * k + 1)
  have he2 := mul_choose_succ n (2 * k + 1)
  have he3 := mul_choose_succ n (2 * k)
  have hinner :
      (n + 2) * (n + 2).choose (2 * k + 2) + (n + 1) * n.choose (2 * k + 2) =
        (2 * n + 3) * (n + 1).choose (2 * k + 2) + (2 * k + 2) * (n + 1).choose (2 * k + 1) := by
    nlinarith
  have he3' : (2 * k + 1) * (n + 1).choose (2 * k + 1) = (n + 1) * n.choose (2 * k) := by
    linarith
  have hcat' : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    simpa [show 2 * (k + 1) = 2 * k + 2 by ring] using hcat
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  calc
    (k + 1) * ((n + 2) * ((n + 2).choose (2 * k + 2) * (2 * k + 2).choose (k + 1)) +
        (n + 1) * (n.choose (2 * k + 2) * (2 * k + 2).choose (k + 1)))
      = ((n + 2) * (n + 2).choose (2 * k + 2) + (n + 1) * n.choose (2 * k + 2)) *
          ((k + 1) * (2 * k + 2).choose (k + 1)) := by ring
    _ = ((2 * n + 3) * (n + 1).choose (2 * k + 2) + (2 * k + 2) * (n + 1).choose (2 * k + 1)) *
          (2 * (2 * k + 1) * (2 * k).choose k) := by rw [hinner, hcat']
    _ = (2 * n + 3) * (n + 1).choose (2 * k + 2) * (2 * (2 * k + 1) * (2 * k).choose k) +
          4 * (k + 1) * ((2 * k + 1) * (n + 1).choose (2 * k + 1)) * (2 * k).choose k := by ring
    _ = (2 * n + 3) * (n + 1).choose (2 * k + 2) * ((k + 1) * (2 * k + 2).choose (k + 1)) +
          4 * (k + 1) * ((n + 1) * n.choose (2 * k)) * (2 * k).choose k := by rw [← hcat', he3']
    _ = (k + 1) * ((2 * n + 3) * ((n + 1).choose (2 * k + 2) * (2 * k + 2).choose (k + 1)) +
          4 * (n + 1) * (n.choose (2 * k) * (2 * k).choose k)) := by ring

lemma ctTerm_eq_zero {n k : ℕ} (h : n < 2 * k) : ctTerm n k = 0 := by
  simp [ctTerm, Nat.choose_eq_zero_of_lt h]

lemma ct_sum_eq (n M : ℕ) (hM : n / 2 + 1 ≤ M) :
    centralTrinomial n = ∑ k ∈ Finset.range M, ctTerm n k := by
  unfold centralTrinomial
  apply Finset.sum_subset (Finset.range_mono hM)
  intro k _ hk
  rw [Finset.mem_range] at hk
  exact ctTerm_eq_zero (by omega)

lemma ct_rec (n : ℕ) :
    (n + 2) * centralTrinomial (n + 2) =
      (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n := by
  let M := n + 2
  rw [ct_sum_eq (n + 2) (M + 1) (by omega), ct_sum_eq (n + 1) (M + 1) (by omega),
      ct_sum_eq n (M + 1) (by omega)]
  rw [Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M]
  have hz2 : ctTerm (n + 2) 0 = 1 := by simp [ctTerm]
  have hz1 : ctTerm (n + 1) 0 = 1 := by simp [ctTerm]
  have hz0 : ctTerm n 0 = 1 := by simp [ctTerm]
  have hsum :
      (n + 2) * (∑ k ∈ Finset.range M, ctTerm (n + 2) (k + 1)) +
          (n + 1) * (∑ k ∈ Finset.range M, ctTerm n (k + 1)) =
        (2 * n + 3) * (∑ k ∈ Finset.range M, ctTerm (n + 1) (k + 1)) +
          4 * (n + 1) * (∑ k ∈ Finset.range M, ctTerm n k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => ctTerm_zeilberger n k
  have hsplit : ∑ k ∈ Finset.range M, ctTerm n k =
      1 + ∑ k ∈ Finset.range (n + 1), ctTerm n (k + 1) := by
    change ∑ k ∈ Finset.range ((n + 1) + 1), ctTerm n k = _
    rw [Finset.sum_range_succ', hz0, add_comm]
  have htail : ∑ k ∈ Finset.range M, ctTerm n (k + 1) =
      ∑ k ∈ Finset.range (n + 1), ctTerm n (k + 1) := by
    change ∑ k ∈ Finset.range ((n + 1) + 1), ctTerm n (k + 1) = _
    rw [Finset.sum_range_succ]
    have hz : ctTerm n (n + 1 + 1) = 0 := ctTerm_eq_zero (by omega)
    omega
  rw [hz2, hz1, hz0]
  rw [hsplit] at hsum
  rw [htail] at hsum ⊢
  linarith

lemma ct_pos (n : ℕ) : 0 < centralTrinomial n := by
  rw [ct_sum_eq n (n / 2 + 1) le_rfl]
  rw [show n / 2 + 1 = n / 2 + 0 + 1 by omega, Finset.sum_range_succ']
  have h0 : ctTerm n 0 = 1 := by simp [ctTerm]
  omega

lemma ct0 : centralTrinomial 0 = 1 := by decide
lemma ct1 : centralTrinomial 1 = 1 := by decide
lemma ct2 : centralTrinomial 2 = 3 := by decide
lemma ct3 : centralTrinomial 3 = 7 := by decide
lemma ct4 : centralTrinomial 4 = 19 := by decide
lemma ct5 : centralTrinomial 5 = 51 := by decide
lemma ct6 : centralTrinomial 6 = 141 := by decide

lemma ct_bounds (k : ℕ) (hk : 5 ≤ k) :
    (6 * k + 3) * centralTrinomial k < (2 * k + 2) * centralTrinomial (k + 1) ∧
      (2 * k + 3) * centralTrinomial (k + 1) < (6 * k + 6) * centralTrinomial k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrec := ct_rec k
    have hp := ct_pos k
    constructor
    · nlinarith
    · apply Nat.lt_of_mul_lt_mul_left (a := k + 2)
      nlinarith

def rQ (k : ℕ) : ℚ :=
  (centralTrinomial (k + 1) : ℚ) / (centralTrinomial k : ℚ)

def LQ (k : ℕ) : ℚ :=
  match k with
  | 0 => 1
  | 1 => 3
  | 2 => 7 / 3
  | 3 => 19 / 7
  | 4 => 51 / 19
  | k + 5 => (6 * (k + 5 : ℚ) + 3) / (2 * (k + 5 : ℚ) + 2)

def UQ (k : ℕ) : ℚ :=
  match k with
  | 0 => 1
  | 1 => 3
  | 2 => 7 / 3
  | 3 => 19 / 7
  | 4 => 51 / 19
  | k + 5 => (6 * (k + 5 : ℚ) + 6) / (2 * (k + 5 : ℚ) + 3)

lemma LQ_le_rQ (k : ℕ) : LQ k ≤ rQ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    norm_num [LQ, rQ, ct0, ct1, ct2, ct3, ct4, ct5]
  | k + 5 =>
    unfold LQ rQ
    have h := (ct_bounds (k + 5) (by omega)).1
    have hp : (0 : ℚ) < centralTrinomial (k + 5) := by exact_mod_cast ct_pos (k + 5)
    have hq : ((6 * (k + 5) + 3 : ℕ) : ℚ) * centralTrinomial (k + 5) <
        ((2 * (k + 5) + 2 : ℕ) : ℚ) * centralTrinomial (k + 5 + 1) := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) hp]
    push_cast at hq ⊢
    linarith

lemma rQ_le_UQ (k : ℕ) : rQ k ≤ UQ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    norm_num [UQ, rQ, ct0, ct1, ct2, ct3, ct4, ct5]
  | k + 5 =>
    unfold UQ rQ
    have h := (ct_bounds (k + 5) (by omega)).2
    have hp : (0 : ℚ) < centralTrinomial (k + 5) := by exact_mod_cast ct_pos (k + 5)
    have hq : ((2 * (k + 5) + 3 : ℕ) : ℚ) * centralTrinomial (k + 5 + 1) <
        ((6 * (k + 5) + 6 : ℕ) : ℚ) * centralTrinomial (k + 5) := by exact_mod_cast h
    rw [div_le_div_iff₀ hp (by positivity)]
    push_cast at hq ⊢
    linarith

lemma rQ_ge_formula {m : ℕ} (hm : 5 ≤ m) :
    (6 * (m : ℚ) + 3) / (2 * (m : ℚ) + 2) ≤ rQ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have hL := LQ_le_rQ (k + 5)
  unfold LQ at hL
  push_cast at hL ⊢
  exact hL

lemma rQ_le_formula {m : ℕ} (hm : 5 ≤ m) :
    rQ m ≤ (6 * (m : ℚ) + 6) / (2 * (m : ℚ) + 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have hU := rQ_le_UQ (k + 5)
  unfold UQ at hU
  push_cast at hU ⊢
  exact hU

lemma three_sub_rQ_le {m : ℕ} (hm : 5 ≤ m) :
    3 - rQ m ≤ 3 / (2 * (m : ℚ) + 2) := by
  have hL := rQ_ge_formula hm
  have hd : (0 : ℚ) < 2 * (m : ℚ) + 2 := by positivity
  have heq : 3 - (6 * (m : ℚ) + 3) / (2 * (m : ℚ) + 2) = 3 / (2 * (m : ℚ) + 2) := by
    field_simp; ring
  linarith

lemma UQ_lt_three {k : ℕ} (hk : k ≠ 1) : UQ k < 3 := by
  match k with
  | 0 | 2 | 3 | 4 => norm_num [UQ]
  | 1 => contradiction
  | k + 5 =>
    unfold UQ
    rw [div_lt_iff₀ (by positivity)]
    linarith

lemma rQ_le_three (k : ℕ) : rQ k ≤ 3 := by
  by_cases hk : k = 1
  · subst hk; norm_num [rQ, ct1, ct2]
  · exact (rQ_le_UQ k).trans (UQ_lt_three hk).le

lemma rQ_ge_seven_thirds {k : ℕ} (hk : 1 ≤ k) : (7 : ℚ) / 3 ≤ rQ k := by
  match k with
  | 0 => omega
  | 1 | 2 | 3 | 4 => norm_num [rQ, ct1, ct2, ct3, ct4, ct5]
  | k + 5 =>
    have hL : (7 : ℚ) / 3 ≤ LQ (k + 5) := by
      unfold LQ
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hL.trans (LQ_le_rQ (k + 5))

lemma rQ_pos (k : ℕ) : 0 < rQ k := by
  unfold rQ
  have h1 : (0 : ℚ) < centralTrinomial (k + 1) := by exact_mod_cast ct_pos (k + 1)
  have h0 : (0 : ℚ) < centralTrinomial k := by exact_mod_cast ct_pos k
  positivity

lemma LQ_ge_five_mono {a b : ℕ} (ha : 5 ≤ a) (hab : a < b) : UQ a < LQ b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 5 := ⟨a - 5, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 5 := ⟨b - 5, by omega⟩
  unfold UQ LQ
  have hlt : (a' : ℚ) + 1 ≤ (b' : ℚ) := by exact_mod_cast (show a' + 1 ≤ b' by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma rQ_le_rQ {a b : ℕ} (hab : a ≤ b) (ha : a ≠ 1) (h34 : ¬ (a = 3 ∧ b = 4)) :
    rQ a ≤ rQ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  by_cases hb1 : b = 1
  · subst hb1
    have ha0 : a = 0 := by omega
    subst ha0
    norm_num [rQ, ct0, ct1, ct2]
  by_cases hb5 : b < 5
  · have ha5 : a < 5 := lt_trans hlt hb5
    interval_cases a <;> interval_cases b <;> try omega
    all_goals
      try contradiction
      norm_num [rQ, ct0, ct1, ct2, ct3, ct4, ct5] at *
  have hb5' : 5 ≤ b := by omega
  by_cases ha5 : a < 5
  · have hU : UQ a ≤ 19 / 7 := by
      interval_cases a <;> try contradiction
      all_goals norm_num [UQ]
    have hL5 : (33 : ℚ) / 12 ≤ LQ b := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 5 := ⟨b - 5, by omega⟩
      unfold LQ
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc rQ a ≤ UQ a := rQ_le_UQ a
      _ ≤ 19 / 7 := hU
      _ ≤ 33 / 12 := by norm_num
      _ ≤ LQ b := hL5
      _ ≤ rQ b := LQ_le_rQ b
  · have ha5' : 5 ≤ a := by omega
    exact (rQ_le_UQ a).trans ((LQ_ge_five_mono ha5' hlt).le.trans (LQ_le_rQ b))

lemma ct_succ_eq_rQ (k : ℕ) :
    (centralTrinomial (k + 1) : ℚ) = rQ k * (centralTrinomial k : ℚ) := by
  unfold rQ
  have hp : (centralTrinomial k : ℚ) ≠ 0 := by exact_mod_cast (ct_pos k).ne'
  field_simp

-- Section 3: Polynomial coefficients & Pascal-reversal decomposition
def pCoeff (n k : ℕ) : ℤ :=
  if k ≤ n then (n.choose k : ℤ) * centralTrinomial k * centralTrinomial (n - k) else 0

def aCoeff (n k : ℕ) : ℤ :=
  if k ≤ n then (n.choose k : ℤ) * centralTrinomial k * centralTrinomial (n + 1 - k) else 0

def bCoeff (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ n + 1 then
    (n.choose (k - 1) : ℤ) * centralTrinomial k * centralTrinomial (n + 1 - k)
  else 0

def deltaCoeff (n m : ℕ) : ℤ :=
  (∑ i ∈ Finset.range (m + 1), pCoeff n i * pCoeff (n + 2) (m - i)) -
    (∑ i ∈ Finset.range (m + 1), pCoeff (n + 1) i * pCoeff (n + 1) (m - i))

def termH (n i j : ℕ) : ℤ :=
  (n.choose i : ℤ) * (n + 1).choose j * centralTrinomial i * centralTrinomial j *
    ((centralTrinomial (n - i) : ℤ) * centralTrinomial (n + 2 - j) -
      (centralTrinomial (n + 1 - i) : ℤ) * centralTrinomial (n + 1 - j))

def hCoeff (n m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1),
    if i ≤ m ∧ m - i ≤ n + 1 then termH n i (m - i) else 0

lemma wt_one_coeff (n k : ℕ) : (weightedTrinomial 1 n).coeff k = pCoeff n k := by
  unfold weightedTrinomial pCoeff
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, pow_one]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; rw [if_neg hbk]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

lemma poly_diff_coeff (n m : ℕ) :
    (weightedTrinomial 1 n * weightedTrinomial 1 (n + 2) - weightedTrinomial 1 (n + 1) ^ 2).coeff m =
      deltaCoeff n m := by
  unfold deltaCoeff
  rw [Polynomial.coeff_sub, sq, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [wt_one_coeff]

lemma deltaCoeff_eq_zero_of_gt {n m : ℕ} (hm : 2 * n + 3 ≤ m) : deltaCoeff n m = 0 := by
  unfold deltaCoeff pCoeff
  have h1 : ∑ i ∈ Finset.range (m + 1),
      (if i ≤ n then (n.choose i : ℤ) * centralTrinomial i * centralTrinomial (n - i) else 0) *
      (if m - i ≤ n + 2 then ((n + 2).choose (m - i) : ℤ) * centralTrinomial (m - i) *
        centralTrinomial (n + 2 - (m - i)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hin : i ≤ n
    · rw [if_neg (show ¬ (m - i ≤ n + 2) by omega), mul_zero]
    · rw [if_neg hin, zero_mul]
  have h2 : ∑ i ∈ Finset.range (m + 1),
      (if i ≤ n + 1 then ((n + 1).choose i : ℤ) * centralTrinomial i * centralTrinomial (n + 1 - i) else 0) *
      (if m - i ≤ n + 1 then ((n + 1).choose (m - i) : ℤ) * centralTrinomial (m - i) *
        centralTrinomial (n + 1 - (m - i)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hin : i ≤ n + 1
    · rw [if_neg (show ¬ (m - i ≤ n + 1) by omega), mul_zero]
    · rw [if_neg hin, zero_mul]
  rw [h1, h2, sub_self]

lemma small_cases_nonneg :
    ∀ n ∈ Finset.Icc 4 13, ∀ m ∈ Finset.range (2 * n + 3), 0 ≤ deltaCoeff n m := by
  decide

lemma pCoeff_succ (n k : ℕ) : pCoeff (n + 1) k = aCoeff n k + bCoeff n k := by
  unfold pCoeff aCoeff bCoeff
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkn : k ≤ n
  · have h1 : 1 ≤ k ∧ k ≤ n + 1 := ⟨by omega, by omega⟩
    rw [if_pos (by omega), if_pos hkn, if_pos h1]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hp := Nat.choose_succ_succ n j
    simp only [Nat.add_sub_cancel]
    have hcast : ((n + 1).choose (j + 1) : ℤ) = (n.choose j : ℤ) + n.choose (j + 1) := by
      exact_mod_cast hp
    rw [hcast]
    ring
  by_cases hk1 : k = n + 1
  · subst hk1
    rw [if_pos le_rfl, if_neg (by omega), if_pos ⟨by omega, le_rfl⟩]
    simp
  · rw [if_neg (by omega), if_neg hkn, if_neg (by omega), add_zero]

lemma pCoeff_symm (n k : ℕ) (hk : k ≤ n) : pCoeff n (n - k) = pCoeff n k := by
  unfold pCoeff
  rw [if_pos (by omega), if_pos hk]
  have hc := Nat.choose_symm hk
  have hsub : n - (n - k) = k := by omega
  rw [hc, hsub]
  ring

lemma bCoeff_symm (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n + 1) :
    bCoeff n k = aCoeff n (n + 1 - k) := by
  unfold bCoeff aCoeff
  rw [if_pos ⟨h1, h2⟩, if_pos (by omega)]
  have hc : n.choose (k - 1) = n.choose (n + 1 - k) := by
    have hs := Nat.choose_symm (show k - 1 ≤ n by omega)
    have e : n - (k - 1) = n + 1 - k := by omega
    rw [← e]
    exact hs.symm
  have hsub : n + 1 - (n + 1 - k) = k := by omega
  rw [hc, hsub]
  ring

lemma bracket1_eq_hCoeff (n m : ℕ) :
    (∑ i ∈ Finset.range (m + 1),
      (pCoeff n i * aCoeff (n + 1) (m - i) - aCoeff n i * pCoeff (n + 1) (m - i))) =
      hCoeff n m := by
  let f (i : ℕ) : ℤ :=
    if i ≤ n ∧ i ≤ m ∧ m - i ≤ n + 1 then termH n i (m - i) else 0
  have hpoint (i : ℕ) (him : i ≤ m) :
      pCoeff n i * aCoeff (n + 1) (m - i) - aCoeff n i * pCoeff (n + 1) (m - i) = f i := by
    dsimp only [f]
    unfold pCoeff aCoeff termH
    by_cases hin : i ≤ n
    · by_cases hmi : m - i ≤ n + 1
      · simp only [hin, him, hmi, and_self, ↓reduceIte]
        ring
      · simp only [hin, him, hmi, and_false, ↓reduceIte]
        ring
    · simp only [hin, false_and, ↓reduceIte]
      ring
  have lhs_eq :
      (∑ i ∈ Finset.range (m + 1),
        (pCoeff n i * aCoeff (n + 1) (m - i) - aCoeff n i * pCoeff (n + 1) (m - i))) =
        ∑ i ∈ Finset.range (max m n + 1), f i := by
    rw [Finset.sum_congr rfl (fun i hi => hpoint i (by rw [Finset.mem_range] at hi; omega))]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ him
    rw [Finset.mem_range] at him
    change (if i ≤ n ∧ i ≤ m ∧ m - i ≤ n + 1 then termH n i (m - i) else 0) = 0
    rw [if_neg (by omega)]
  have rhs_eq : hCoeff n m = ∑ i ∈ Finset.range (max m n + 1), f i := by
    unfold hCoeff
    have hcongr :
        (∑ i ∈ Finset.range (n + 1), if i ≤ m ∧ m - i ≤ n + 1 then termH n i (m - i) else 0) =
          ∑ i ∈ Finset.range (n + 1), f i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      dsimp only [f]
      have hin : i ≤ n := by omega
      by_cases h : i ≤ m ∧ m - i ≤ n + 1
      · rw [if_pos h, if_pos ⟨hin, h.1, h.2⟩]
      · rw [if_neg h, if_neg (fun hh => h ⟨hh.2.1, hh.2.2⟩)]
    rw [hcongr]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hin
    rw [Finset.mem_range] at hin
    change (if i ≤ n ∧ i ≤ m ∧ m - i ≤ n + 1 then termH n i (m - i) else 0) = 0
    rw [if_neg (by omega)]
  exact lhs_eq.trans rhs_eq.symm

lemma deltaCoeff_eq_hCoeff_add (n m : ℕ) :
    deltaCoeff n m =
      hCoeff n m + (if 1 ≤ m ∧ m ≤ 2 * n + 2 then hCoeff n (2 * n + 2 - m) else 0) := by
  have hsplit : deltaCoeff n m =
      (∑ i ∈ Finset.range (m + 1),
        (pCoeff n i * aCoeff (n + 1) (m - i) - aCoeff n i * pCoeff (n + 1) (m - i))) +
      (∑ i ∈ Finset.range (m + 1),
        (pCoeff n i * bCoeff (n + 1) (m - i) - bCoeff n i * pCoeff (n + 1) (m - i))) := by
    unfold deltaCoeff
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pCoeff_succ (n + 1) (m - i), pCoeff_succ n i]
    ring
  rw [hsplit, bracket1_eq_hCoeff]
  congr 1
  by_cases hm : 1 ≤ m ∧ m ≤ 2 * n + 2
  · rw [if_pos hm, ← bracket1_eq_hCoeff n (2 * n + 2 - m),
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    congr 1
    · let m' := 2 * n + 2 - m
      let S1 := (Finset.range (m + 1)).filter (fun i => i ≤ n ∧ 1 ≤ m - i ∧ m - i ≤ n + 2)
      let T1 := (Finset.range (m' + 1)).filter (fun j => j ≤ n ∧ m' - j ≤ n + 1)
      have hs1 : ∑ i ∈ Finset.range (m + 1), pCoeff n i * bCoeff (n + 1) (m - i) =
          ∑ i ∈ S1, pCoeff n i * bCoeff (n + 1) (m - i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hns
        simp only [Finset.mem_filter, hi, true_and] at hns
        unfold pCoeff bCoeff
        by_cases hin : i ≤ n
        · rw [if_neg (show ¬ (1 ≤ m - i ∧ m - i ≤ n + 1 + 1) by omega), mul_zero]
        · rw [if_neg hin, zero_mul]
      have ht1 : ∑ j ∈ Finset.range (m' + 1), pCoeff n j * aCoeff (n + 1) (m' - j) =
          ∑ j ∈ T1, pCoeff n j * aCoeff (n + 1) (m' - j) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hnt
        simp only [Finset.mem_filter, hj, true_and] at hnt
        unfold pCoeff aCoeff
        by_cases hjn : j ≤ n
        · rw [if_neg (show ¬ (m' - j ≤ n + 1) by omega), mul_zero]
        · rw [if_neg hjn, zero_mul]
      rw [hs1, ht1]
      refine Finset.sum_nbij (fun i => n - i) ?_ ?_ ?_ ?_
      · intro i hi
        dsimp only [S1, T1] at hi ⊢
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        dsimp only [m']
        omega
      · intro i1 hi1 i2 hi2 heq
        dsimp only [S1] at hi1 hi2
        simp only [Finset.mem_coe, Finset.mem_filter] at hi1 hi2
        dsimp only at heq
        omega
      · intro j hj
        dsimp only [T1] at hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
        dsimp only [m'] at hj
        refine ⟨n - j, ?_, ?_⟩
        · dsimp only [S1]
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          omega
        · dsimp only
          omega
      · intro i hi
        dsimp only [S1] at hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [pCoeff_symm n i hi.2.1, bCoeff_symm (n + 1) (m - i) hi.2.2.1 hi.2.2.2]
        have e : n + 1 + 1 - (m - i) = m' - (n - i) := by dsimp [m']; omega
        rw [e]
    · let m' := 2 * n + 2 - m
      let S2 := (Finset.range (m + 1)).filter (fun i => 1 ≤ i ∧ i ≤ n + 1 ∧ m - i ≤ n + 1)
      let T2 := (Finset.range (m' + 1)).filter (fun j => j ≤ n ∧ m' - j ≤ n + 1)
      have hs2 : ∑ i ∈ Finset.range (m + 1), bCoeff n i * pCoeff (n + 1) (m - i) =
          ∑ i ∈ S2, bCoeff n i * pCoeff (n + 1) (m - i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hns
        simp only [Finset.mem_filter, hi, true_and] at hns
        unfold bCoeff pCoeff
        by_cases hib : 1 ≤ i ∧ i ≤ n + 1
        · rw [if_neg (show ¬ (m - i ≤ n + 1) by omega), mul_zero]
        · rw [if_neg hib, zero_mul]
      have ht2 : ∑ j ∈ Finset.range (m' + 1), aCoeff n j * pCoeff (n + 1) (m' - j) =
          ∑ j ∈ T2, aCoeff n j * pCoeff (n + 1) (m' - j) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hnt
        simp only [Finset.mem_filter, hj, true_and] at hnt
        unfold aCoeff pCoeff
        by_cases hjn : j ≤ n
        · rw [if_neg (show ¬ (m' - j ≤ n + 1) by omega), mul_zero]
        · rw [if_neg hjn, zero_mul]
      rw [hs2, ht2]
      refine Finset.sum_nbij (fun i => n + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        dsimp only [S2, T2] at hi ⊢
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        dsimp only [m']
        omega
      · intro i1 hi1 i2 hi2 heq
        dsimp only [S2] at hi1 hi2
        simp only [Finset.mem_coe, Finset.mem_filter] at hi1 hi2
        dsimp only at heq
        omega
      · intro j hj
        dsimp only [T2] at hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
        dsimp only [m'] at hj
        refine ⟨n + 1 - j, ?_, ?_⟩
        · dsimp only [S2]
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          omega
        · dsimp only
          omega
      · intro i hi
        dsimp only [S2] at hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [bCoeff_symm n i hi.2.1 hi.2.2.1, ← pCoeff_symm (n + 1) (m - i) hi.2.2.2]
        have e : n + 1 - (m - i) = m' - (n + 1 - i) := by dsimp [m']; omega
        rw [e]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hm0 : m = 0
    · subst hm0
      have hi0 : i = 0 := by omega
      subst hi0
      simp [bCoeff]
    · have hm_gt : 2 * n + 3 ≤ m := by omega
      have z1 : pCoeff n i * bCoeff (n + 1) (m - i) = 0 := by
        unfold pCoeff bCoeff
        by_cases hin : i ≤ n
        · rw [if_neg (show ¬ (1 ≤ m - i ∧ m - i ≤ n + 1 + 1) by omega), mul_zero]
        · rw [if_neg hin, zero_mul]
      have z2 : bCoeff n i * pCoeff (n + 1) (m - i) = 0 := by
        unfold bCoeff pCoeff
        by_cases hib : 1 ≤ i ∧ i ≤ n + 1
        · rw [if_neg (show ¬ (m - i ≤ n + 1) by omega), mul_zero]
        · rw [if_neg hib, zero_mul]
      rw [z1, z2, sub_self]

-- Section 4: Involution on hCoeff and pairwise positivity for n ≥ 14
def jZeroTerm (n m : ℕ) : ℤ :=
  if m ≤ n then termH n m 0 else 0

def pairSet (n m : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun i => 2 * i + 2 ≤ m ∧ m - i ≤ n + 1)

def fac1 (u v : ℕ) : ℤ :=
  (centralTrinomial u : ℤ) * centralTrinomial (v + 2) -
    (centralTrinomial (u + 1) : ℤ) * centralTrinomial (v + 1)

def fac2 (n i j : ℕ) : ℤ :=
  (n.choose (j - 1) : ℤ) * (n + 1).choose (i + 1) *
      centralTrinomial (j - 1) * centralTrinomial (i + 1) -
    (n.choose i : ℤ) * (n + 1).choose j *
      centralTrinomial i * centralTrinomial j

def pairTerm (n i j : ℕ) : ℤ :=
  fac1 (n + 1 - j) (n - 1 - i) * fac2 n i j

lemma hCoeff_eq_pairSum (n m : ℕ) :
    hCoeff n m = jZeroTerm n m + ∑ i ∈ pairSet n m, pairTerm n i (m - i) := by
  unfold hCoeff jZeroTerm
  let A := (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ m - i ≤ n + 1)
  have hA : (∑ i ∈ Finset.range (n + 1),
      if i ≤ m ∧ m - i ≤ n + 1 then termH n i (m - i) else 0) =
      ∑ i ∈ A, termH n i (m - i) := by
    rw [Finset.sum_filter]
  rw [hA]
  let A0 := A.filter (fun i => i = m)
  let A1 := A.filter (fun i => i < m)
  have hsplit0 : ∑ i ∈ A, termH n i (m - i) =
      ∑ i ∈ A0, termH n i (m - i) + ∑ i ∈ A1, termH n i (m - i) := by
    rw [← Finset.sum_union]
    · congr 1; ext i
      dsimp only [A0, A1, A]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hsplit0]
  have hA0 : ∑ i ∈ A0, termH n i (m - i) = if m ≤ n then termH n m 0 else 0 := by
    by_cases hmn : m ≤ n
    · rw [if_pos hmn]
      have eqA0 : A0 = {m} := by
        ext i
        dsimp only [A0, A]
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [eqA0, Finset.sum_singleton, Nat.sub_self]
    · rw [if_neg hmn]
      apply Finset.sum_eq_zero
      intro i hi
      dsimp only [A0, A] at hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      omega
  rw [hA0]
  congr 1
  let B_lt := A1.filter (fun i => 2 * i + 2 ≤ m)
  let B_eq := A1.filter (fun i => 2 * i + 1 = m)
  let B_gt := A1.filter (fun i => m < 2 * i + 1)
  have hpart : A1 = B_lt ∪ (B_eq ∪ B_gt) := by
    ext i
    dsimp only [B_lt, B_eq, B_gt]
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hiA : i ∈ A1
    · simp only [hiA, true_and, true_iff]
      rcases lt_trichotomy (2 * i + 1) m with h | h | h
      · left; omega
      · right; left; omega
      · right; right; omega
    · simp only [hiA, false_and, or_self]
  have hdisj1 : Disjoint B_lt (B_eq ∪ B_gt) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    dsimp only [B_lt, B_eq, B_gt] at hi1 hi2
    simp only [Finset.mem_union, Finset.mem_filter] at hi1 hi2
    omega
  have hdisj2 : Disjoint B_eq B_gt := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hBeq : ∑ i ∈ B_eq, termH n i (m - i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    dsimp only [B_eq, A1, A] at hi
    simp only [Finset.mem_filter] at hi
    unfold termH
    have e1 : m - i = i + 1 := by omega
    have e2 : n + 2 - (i + 1) = n + 1 - i := by omega
    have e3 : n + 1 - (i + 1) = n - i := by omega
    rw [e1, e2, e3]
    ring
  rw [hBeq, zero_add]
  have hBlt_eq : B_lt = pairSet n m := by
    ext i
    dsimp only [B_lt, A1, A]
    simp only [pairSet, Finset.mem_filter, Finset.mem_range]
    omega
  have hbij : ∑ i ∈ B_gt, termH n i (m - i) =
      ∑ i ∈ B_lt, termH n (m - i - 1) (i + 1) := by
    refine Finset.sum_nbij (fun i => m - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      dsimp only [B_gt, B_lt, A1, A] at hi ⊢
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 heq
      dsimp only [B_gt, A1, A] at hi1 hi2
      simp only [Finset.mem_coe, Finset.mem_filter] at hi1 hi2
      dsimp only at heq
      omega
    · intro j hj
      dsimp only [B_lt, A1, A] at hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨m - 1 - j, ?_, ?_⟩
      · dsimp only [B_gt, A1, A]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        omega
      · dsimp only
        omega
    · intro i hi
      dsimp only [B_gt, A1, A] at hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have e2 : m - (m - 1 - i) - 1 = i := by omega
      have e3 : m - 1 - i + 1 = m - i := by omega
      rw [e2, e3]
  rw [hbij, ← Finset.sum_add_distrib, hBlt_eq]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [pairSet, Finset.mem_filter, Finset.mem_range] at hi
  unfold termH pairTerm fac1 fac2
  set j := m - i
  have hij : i + 2 ≤ j := by dsimp [j]; omega
  have hjn : j ≤ n + 1 := hi.2.2
  have hin1 : i + 1 ≤ n := by omega
  have eu1 : n + 2 - j = (n + 1 - j) + 1 := by omega
  have ev1 : n - i = (n - 1 - i) + 1 := by omega
  have ev2 : n + 1 - i = (n - 1 - i) + 2 := by omega
  have ej1 : n - (j - 1) = n + 1 - j := by omega
  have ej2 : n + 2 - (i + 1) = (n - 1 - i) + 2 := by omega
  have ej3 : n + 1 - (j - 1) = (n + 1 - j) + 1 := by omega
  have ej4 : n + 1 - (i + 1) = (n - 1 - i) + 1 := by omega
  rw [eu1, ev1, ev2, ej1, ej2, ej3, ej4]
  ring

lemma fac1_cast_eq (u v : ℕ) :
    (fac1 u v : ℚ) =
      (centralTrinomial u : ℚ) * (centralTrinomial (v + 1) : ℚ) * (rQ (v + 1) - rQ u) := by
  unfold fac1
  push_cast
  rw [ct_succ_eq_rQ (v + 1), ct_succ_eq_rQ u]
  ring

lemma fac1_nonneg {u v : ℕ} (huv : u ≤ v) (hu : u ≠ 1) (h33 : ¬ (u = 3 ∧ v = 3)) :
    0 ≤ fac1 u v := by
  have hq : (0 : ℚ) ≤ (fac1 u v : ℚ) := by
    rw [fac1_cast_eq]
    have hpos1 : (0 : ℚ) ≤ centralTrinomial u := by positivity
    have hpos2 : (0 : ℚ) ≤ centralTrinomial (v + 1) := by positivity
    have hr : rQ u ≤ rQ (v + 1) :=
      rQ_le_rQ (by omega) hu (fun ⟨h1, h2⟩ => h33 ⟨h1, by omega⟩)
    exact mul_nonneg (mul_nonneg hpos1 hpos2) (by linarith)
  exact_mod_cast hq

lemma choose_prod_identity (n i j : ℕ) (hj1 : 1 ≤ j) :
    (i + 1) * (n.choose (j - 1) * (n + 1).choose (i + 1)) =
      j * (n.choose i * (n + 1).choose j) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
  have h1 := mul_choose_succ n i
  have h2 := mul_choose_succ n (j - 1)
  have hj : j - 1 + 1 = j := by omega
  rw [hj] at h2
  calc
    (n + 1) * ((i + 1) * (n.choose (j - 1) * (n + 1).choose (i + 1)))
      = n.choose (j - 1) * ((n + 1).choose (i + 1) * (i + 1)) * (n + 1) := by ring
    _ = n.choose (j - 1) * ((n + 1) * n.choose i) * (n + 1) := by rw [← h1]
    _ = ((n + 1) * n.choose (j - 1)) * n.choose i * (n + 1) := by ring
    _ = ((n + 1).choose j * j) * n.choose i * (n + 1) := by rw [h2]
    _ = (n + 1) * (j * (n.choose i * (n + 1).choose j)) := by ring

lemma fac2_cast_eq (n i j : ℕ) (hj1 : 1 ≤ j) :
    (fac2 n i j : ℚ) =
      (n.choose i : ℚ) * ((n + 1).choose j : ℚ) *
        (centralTrinomial i : ℚ) * (centralTrinomial j : ℚ) *
        ((j : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (j - 1)) - 1) := by
  have hi1_ne : ((i : ℚ) + 1) ≠ 0 := by positivity
  have hr_ne : rQ (j - 1) ≠ 0 := (rQ_pos (j - 1)).ne'
  have hcp : ((i + 1 : ℕ) : ℚ) * ((n.choose (j - 1) : ℚ) * (n + 1).choose (i + 1)) =
      (j : ℚ) * ((n.choose i : ℚ) * (n + 1).choose j) := by
    exact_mod_cast choose_prod_identity n i j hj1
  have hj_eq : (centralTrinomial j : ℚ) = rQ (j - 1) * centralTrinomial (j - 1) := by
    have e : j - 1 + 1 = j := by omega
    simpa [e] using ct_succ_eq_rQ (j - 1)
  unfold fac2
  push_cast
  rw [ct_succ_eq_rQ i]
  apply mul_left_cancel₀ hi1_ne
  apply mul_left_cancel₀ hr_ne
  calc
    rQ (j - 1) * (((i : ℚ) + 1) *
        ((n.choose (j - 1) : ℚ) * (n + 1).choose (i + 1) * centralTrinomial (j - 1) *
          (rQ i * centralTrinomial i) -
          (n.choose i : ℚ) * (n + 1).choose j * centralTrinomial i * centralTrinomial j))
      = (((i + 1 : ℕ) : ℚ) * ((n.choose (j - 1) : ℚ) * (n + 1).choose (i + 1))) *
          (rQ (j - 1) * centralTrinomial (j - 1)) * rQ i * centralTrinomial i -
          rQ (j - 1) * ((i : ℚ) + 1) * (n.choose i : ℚ) * (n + 1).choose j *
            centralTrinomial i * centralTrinomial j := by push_cast; ring
    _ = (j : ℚ) * ((n.choose i : ℚ) * (n + 1).choose j) *
          (centralTrinomial j : ℚ) * rQ i * centralTrinomial i -
          rQ (j - 1) * ((i : ℚ) + 1) * (n.choose i : ℚ) * (n + 1).choose j *
            centralTrinomial i * centralTrinomial j := by rw [hcp, ← hj_eq]
    _ = rQ (j - 1) * (((i : ℚ) + 1) *
          ((n.choose i : ℚ) * (n + 1).choose j * centralTrinomial i * centralTrinomial j *
            ((j : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (j - 1)) - 1))) := by
          field_simp

lemma fac2_nonneg {n i j : ℕ} (hij : i + 2 ≤ j) (h02 : ¬ (i = 0 ∧ j = 2)) :
    0 ≤ fac2 n i j := by
  have hq : (0 : ℚ) ≤ (fac2 n i j : ℚ) := by
    rw [fac2_cast_eq n i j (by omega)]
    have hbase : (0 : ℚ) ≤ (n.choose i : ℚ) * ((n + 1).choose j : ℚ) *
        (centralTrinomial i : ℚ) * (centralTrinomial j : ℚ) := by positivity
    refine mul_nonneg hbase ?_
    have hrj : rQ (j - 1) ≤ 3 := rQ_le_three (j - 1)
    have hrj_pos : 0 < rQ (j - 1) := rQ_pos (j - 1)
    have hi_pos : (0 : ℚ) < (i : ℚ) + 1 := by positivity
    suffices h : ((i : ℚ) + 1) * rQ (j - 1) ≤ (j : ℚ) * rQ i by
      have hdiv : 1 ≤ (j : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (j - 1)) := by
        rw [div_mul_div_comm, one_le_div (mul_pos hi_pos hrj_pos)]
        linarith
      linarith
    by_cases hi5 : i < 5
    · interval_cases i
      · have hj3 : (3 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (show 3 ≤ j by omega)
        have hr0 : rQ 0 = 1 := by norm_num [rQ, ct0, ct1]
        rw [hr0]; push_cast; linarith
      · have hj3 : (3 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (show 3 ≤ j by omega)
        have hr1 : rQ 1 = 3 := by norm_num [rQ, ct1, ct2]
        rw [hr1]; push_cast; linarith
      · have hj4 : (4 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (show 4 ≤ j by omega)
        have hr2 : rQ 2 = 7 / 3 := by norm_num [rQ, ct2, ct3]
        rw [hr2]; push_cast; linarith
      · have hj5 : (5 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (show 5 ≤ j by omega)
        have hr3 : rQ 3 = 19 / 7 := by norm_num [rQ, ct3, ct4]
        rw [hr3]; push_cast; linarith
      · have hj6 : (6 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (show 6 ≤ j by omega)
        have hr4 : rQ 4 = 51 / 19 := by norm_num [rQ, ct4, ct5]
        rw [hr4]; push_cast; linarith
    · have hL := rQ_ge_formula (m := i) (by omega)
      have hj_ge : (i : ℚ) + 2 ≤ (j : ℚ) := by exact_mod_cast hij
      have hden : (0 : ℚ) < 2 * (i : ℚ) + 2 := by positivity
      rw [div_le_iff₀ hden] at hL
      have hstep1 : (((i : ℚ) + 1) * rQ (j - 1)) * (2 * (i : ℚ) + 2) ≤
          (((i : ℚ) + 1) * 3) * (2 * (i : ℚ) + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrj (by positivity)) hden.le
      have hstep2 : (((i : ℚ) + 1) * 3) * (2 * (i : ℚ) + 2) ≤
          (j : ℚ) * (6 * (i : ℚ) + 3) := by
        nlinarith [show (0 : ℚ) ≤ i by positivity]
      have hstep3 : (j : ℚ) * (6 * (i : ℚ) + 3) ≤
          ((j : ℚ) * rQ i) * (2 * (i : ℚ) + 2) := by
        have m := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j)
        linarith
      have htot := (hstep1.trans hstep2).trans hstep3
      have hfinal := le_of_mul_le_mul_right htot hden
      linarith
  exact_mod_cast hq

lemma pairTerm_nonneg {n m i : ℕ} (hi : i ∈ pairSet n m)
    (h02 : ¬ (i = 0 ∧ m = 2)) (hu1 : m - i ≠ n)
    (h33 : ¬ (i = n - 4 ∧ m = 2 * n - 6)) :
    0 ≤ pairTerm n i (m - i) := by
  simp only [pairSet, Finset.mem_filter, Finset.mem_range] at hi
  unfold pairTerm
  apply mul_nonneg
  · apply fac1_nonneg (by omega) (by omega)
    rintro ⟨h1, h2⟩
    exact h33 ⟨by omega, by omega⟩
  · apply fac2_nonneg (by omega)
    rintro ⟨rfl, h2⟩
    exact h02 ⟨rfl, by omega⟩

lemma three_sub_rQ_mul_le (v : ℕ) (hv : 1 ≤ v) :
    (3 - rQ (v + 1)) * (v : ℚ) ≤ 3 / 2 := by
  by_cases hv4 : v < 4
  · interval_cases v <;> norm_num [rQ, ct2, ct3, ct4, ct5]
  · obtain ⟨k, rfl⟩ : ∃ k, v = k + 4 := ⟨v - 4, by omega⟩
    have hL : LQ (k + 5) ≤ rQ (k + 4 + 1) := LQ_le_rQ (k + 5)
    dsimp [LQ] at hL
    have hden : (0 : ℚ) < 2 * ((k : ℚ) + 5) + 2 := by positivity
    rw [div_le_iff₀ hden] at hL
    push_cast at hL ⊢
    nlinarith

lemma choose_step (n i : ℕ) (hi : i ≤ n) :
    (i + 1) * n.choose (i + 1) = (n - i) * n.choose i := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ m ih =>
    by_cases him : i ≤ m
    · have h1 := mul_choose_succ m i
      have hp := Nat.choose_succ_succ m i
      by_cases hi0 : i = 0
      · subst hi0; simp
      · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
        have h2 := mul_choose_succ m r
        have ihr := ih r (by omega)
        have hsub1 : m - r = (m - (r + 1)) + 1 := by omega
        have hsub2 : m + 1 - (r + 1) = m - r := by omega
        rw [hsub2]
        nlinarith
    · have hieq : i = m + 1 := by omega
      subst hieq; simp

lemma choose_step_cast (n i : ℕ) (hi : i ≤ n) :
    (n.choose (i + 1) : ℚ) = ((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ) := by
  have hs := choose_step n i hi
  have hq : ((i + 1 : ℕ) : ℚ) * (n.choose (i + 1) : ℚ) =
      ((n - i : ℕ) : ℚ) * (n.choose i : ℚ) := by exact_mod_cast hs
  rw [Nat.cast_sub hi] at hq
  push_cast at hq
  have hip : ((i : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hip
  calc
    ((i : ℚ) + 1) * (n.choose (i + 1) : ℚ) = ((n : ℚ) - (i : ℚ)) * (n.choose i : ℚ) := hq
    _ = ((i : ℚ) + 1) * (((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ)) := by
      field_simp

lemma choose_two_cast (m : ℕ) (hm : 1 ≤ m) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := mul_choose_succ k 1
  simp only [Nat.choose_one_right] at h
  have hq : ((k + 1 : ℕ) : ℚ) * (k : ℚ) = ((k + 1).choose 2 : ℚ) * 2 := by exact_mod_cast h
  push_cast at hq ⊢
  linarith

lemma choose_three_cast (m : ℕ) (hm : 2 ≤ m) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h := mul_choose_succ (k + 1) 2
  have h2 := choose_two_cast (k + 1) (by omega)
  have hq : ((k + 2 : ℕ) : ℚ) * ((k + 1).choose 2 : ℚ) = ((k + 2).choose 3 : ℚ) * 3 := by
    exact_mod_cast h
  rw [h2] at hq
  push_cast at hq ⊢
  linarith

lemma rQ_ge_twentyseven_tenths {k : ℕ} (hk : 5 ≤ k) : (27 : ℚ) / 10 ≤ rQ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  have hL := LQ_le_rQ (m + 5)
  dsimp [LQ] at hL
  have hden : (0 : ℚ) < 2 * ((m : ℚ) + 5) + 2 := by positivity
  rw [div_le_iff₀ hden] at hL
  nlinarith

lemma rQ_ge_eleven_fourths {k : ℕ} (hk : 5 ≤ k) : (11 : ℚ) / 4 ≤ rQ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  have hL := LQ_le_rQ (m + 5)
  dsimp [LQ] at hL
  have hden : (0 : ℚ) < 2 * ((m : ℚ) + 5) + 2 := by positivity
  rw [div_le_iff₀ hden] at hL
  nlinarith

lemma pairTerm_cast_eq (n i j : ℕ) (hij : i + 2 ≤ j) (hjn : j ≤ n + 1) :
    (pairTerm n i j : ℚ) =
      (n.choose i : ℚ) * ((n + 1).choose j : ℚ) *
        (centralTrinomial i : ℚ) * (centralTrinomial j : ℚ) *
        (centralTrinomial (n + 1 - j) : ℚ) * (centralTrinomial (n - i) : ℚ) *
        (rQ (n - i) - rQ (n + 1 - j)) *
        ((j : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (j - 1)) - 1) := by
  unfold pairTerm
  push_cast
  rw [fac1_cast_eq, fac2_cast_eq n i j (by omega)]
  have e : n - 1 - i + 1 = n - i := by omega
  rw [e]
  ring

-- Lemma A: m = 2
lemma abs_m2 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ jZeroTerm n 2 + pairTerm n 0 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
  have hq : (0 : ℚ) ≤ ((jZeroTerm (k + 14) 2 + pairTerm (k + 14) 0 2 : ℤ) : ℚ) := by
    unfold jZeroTerm
    rw [if_pos (by omega)]
    unfold termH
    push_cast
    rw [pairTerm_cast_eq (k + 14) 0 2 (by omega) (by omega)]
    simp only [show k + 14 + 1 - 2 = k + 13 by omega,
      show k + 14 - 0 = k + 14 by omega, show 2 - 1 = 1 by rfl,
      Nat.choose_zero_right, Nat.cast_one, ct0, ct2,
      show ((3 : ℕ) : ℚ) = 3 by norm_num, show ((2 : ℕ) : ℚ) = 2 by norm_num,
      show ((0 : ℕ) : ℚ) = 0 by norm_num]
    rw [choose_two_cast (k + 14) (by omega), choose_two_cast (k + 14 + 1) (by omega)]
    have hr1 : rQ 1 = 3 := by norm_num [rQ, ct1, ct2]
    have hr0 : rQ 0 = 1 := by norm_num [rQ, ct0, ct1]
    rw [hr1, hr0]
    have ht16 : (centralTrinomial (k + 16) : ℚ) = rQ (k + 15) * (rQ (k + 14) * centralTrinomial (k + 14)) := by
      have e1 : k + 15 + 1 = k + 16 := by omega
      have e2 : k + 14 + 1 = k + 15 := by omega
      rw [← e1, ct_succ_eq_rQ (k + 15), ← e2, ct_succ_eq_rQ (k + 14)]
    have ht15 : (centralTrinomial (k + 15) : ℚ) = rQ (k + 14) * centralTrinomial (k + 14) := by
      have e : k + 14 + 1 = k + 15 := by omega
      rw [← e, ct_succ_eq_rQ (k + 14)]
    have ht13 : (centralTrinomial (k + 13) : ℚ) = rQ (k + 12) * centralTrinomial (k + 12) := by
      have e : k + 12 + 1 = k + 13 := by omega
      rw [← e, ct_succ_eq_rQ (k + 12)]
    rw [ht16, ht15, ht13]
    have hpos_base : (0 : ℚ) < (centralTrinomial (k + 12) : ℚ) * centralTrinomial (k + 14) := by
      have p1 : (0 : ℚ) < centralTrinomial (k + 12) := by exact_mod_cast ct_pos (k + 12)
      have p2 : (0 : ℚ) < centralTrinomial (k + 14) := by exact_mod_cast ct_pos (k + 14)
      exact mul_pos p1 p2
    have hfactor :
        (((k + 14 : ℕ) : ℚ) * (((k + 14 : ℕ) : ℚ) - 1) / 2) * 1 * 3 * 1 *
            ((centralTrinomial (k + 12) : ℚ) * (rQ (k + 15) * (rQ (k + 14) * centralTrinomial (k + 14))) -
              rQ (k + 12) * centralTrinomial (k + 12) * (rQ (k + 14) * centralTrinomial (k + 14))) +
          1 * ((((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) / 2)) * 1 * 3 *
            (rQ (k + 12) * centralTrinomial (k + 12)) * centralTrinomial (k + 14) *
            (rQ (k + 14) - rQ (k + 13)) * (2 / (0 + 1) * (1 / 3) - 1) =
        ((centralTrinomial (k + 12) : ℚ) * centralTrinomial (k + 14)) *
          ((((k : ℚ) + 14) * ((k : ℚ) + 13) / 2) * 3 * rQ (k + 14) * (rQ (k + 15) - rQ (k + 12)) -
            (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) * rQ (k + 12) * (rQ (k + 14) - rQ (k + 13))) := by
      push_cast
      ring
    rw [hfactor]
    refine mul_nonneg hpos_base.le ?_
    have hL_np1 := rQ_ge_formula (m := k + 15) (by omega)
    have hU_nm2 := rQ_le_formula (m := k + 12) (by omega)
    have hL_nm1 := rQ_ge_formula (m := k + 13) (by omega)
    have hU_n := rQ_le_formula (m := k + 14) (by omega)
    push_cast at hL_np1 hU_nm2 hL_nm1 hU_n
    have hd1 : 15 / ((2 * (k : ℚ) + 32) * (2 * (k : ℚ) + 27)) ≤
        rQ (k + 15) - rQ (k + 12) := by
      have d_np1 : (0 : ℚ) < 2 * ((k : ℚ) + 15) + 2 := by positivity
      have d_nm2 : (0 : ℚ) < 2 * ((k : ℚ) + 12) + 3 := by positivity
      rw [div_le_iff₀ d_np1] at hL_np1
      rw [le_div_iff₀ d_nm2] at hU_nm2
      rw [div_le_iff₀ (by positivity)]
      have m1 := mul_le_mul_of_nonneg_right hL_np1 d_nm2.le
      have m2 := mul_le_mul_of_nonneg_right hU_nm2 d_np1.le
      nlinarith
    have hd2 : rQ (k + 14) - rQ (k + 13) ≤
        9 / ((2 * (k : ℚ) + 31) * (2 * (k : ℚ) + 28)) := by
      have d_nm1 : (0 : ℚ) < 2 * ((k : ℚ) + 13) + 2 := by positivity
      have d_n : (0 : ℚ) < 2 * ((k : ℚ) + 14) + 3 := by positivity
      rw [div_le_iff₀ d_nm1] at hL_nm1
      rw [le_div_iff₀ d_n] at hU_n
      rw [le_div_iff₀ (by positivity)]
      have m1 := mul_le_mul_of_nonneg_right hL_nm1 d_n.le
      have m2 := mul_le_mul_of_nonneg_right hU_n d_nm1.le
      nlinarith
    have hd2_nn : 0 ≤ rQ (k + 14) - rQ (k + 13) := by
      have := rQ_le_rQ (a := k + 13) (b := k + 14) (by omega) (by omega) (by omega)
      linarith
    have hr12_le : rQ (k + 12) ≤ 3 := rQ_le_three (k + 12)
    have hr14_ge : (11 : ℚ) / 4 ≤ rQ (k + 14) := rQ_ge_eleven_fourths (by omega)
    have hleft : (((k : ℚ) + 14) * ((k : ℚ) + 13) / 2) * 3 * (11 / 4) *
        (15 / ((2 * (k : ℚ) + 32) * (2 * (k : ℚ) + 27))) ≤
        (((k : ℚ) + 14) * ((k : ℚ) + 13) / 2) * 3 * rQ (k + 14) * (rQ (k + 15) - rQ (k + 12)) := by
      have p1 : (0 : ℚ) ≤ (((k : ℚ) + 14) * ((k : ℚ) + 13) / 2) * 3 := by positivity
      have m1 := mul_le_mul hr14_ge hd1 (by positivity) (rQ_pos (k + 14)).le
      have m2 := mul_le_mul_of_nonneg_left m1 p1
      linarith
    have hright : (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) * rQ (k + 12) * (rQ (k + 14) - rQ (k + 13)) ≤
        (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) * 3 *
          (9 / ((2 * (k : ℚ) + 31) * (2 * (k : ℚ) + 28))) := by
      have p1 : (0 : ℚ) ≤ ((k : ℚ) + 15) * ((k : ℚ) + 14) / 2 := by positivity
      have m1 := mul_le_mul hr12_le hd2 hd2_nn (by norm_num)
      have m2 := mul_le_mul_of_nonneg_left m1 p1
      linarith
    have hpoly : (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) * 3 *
        (9 / ((2 * (k : ℚ) + 31) * (2 * (k : ℚ) + 28))) ≤
        (((k : ℚ) + 14) * ((k : ℚ) + 13) / 2) * 3 * (11 / 4) *
          (15 / ((2 * (k : ℚ) + 32) * (2 * (k : ℚ) + 27))) := by
      have d1 : (0 : ℚ) < (2 * (k : ℚ) + 31) * (2 * (k : ℚ) + 28) := by positivity
      have d2 : (0 : ℚ) < (2 * (k : ℚ) + 32) * (2 * (k : ℚ) + 27) := by positivity
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ d1 d2]
      exact poly_m2 (k : ℚ) (by positivity)
    linarith
  exact_mod_cast hq

-- Lemma B: m = n - 1
lemma abs_nm1 {n : ℕ} (hn : 14 ≤ n) :
    0 ≤ jZeroTerm n (n - 1) + pairTerm n 0 (n - 1) := by
  have hq : (0 : ℚ) ≤ ((jZeroTerm n (n - 1) + pairTerm n 0 (n - 1) : ℤ) : ℚ) := by
    unfold jZeroTerm
    rw [if_pos (by omega)]
    unfold termH
    push_cast
    rw [pairTerm_cast_eq n 0 (n - 1) (by omega) (by omega)]
    have ec : n.choose (n - 1) = n := by
      have hs := Nat.choose_symm (show 1 ≤ n by omega)
      rw [Nat.choose_one_right] at hs
      exact hs
    have ec2 : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
      have hs := Nat.choose_symm (show 2 ≤ n + 1 by omega)
      have es : n + 1 - 2 = n - 1 := by omega
      rw [es] at hs
      exact hs
    simp only [show n - (n - 1) = 1 by omega, show n + 1 - (n - 1) = 2 by omega,
      show n - 0 = n by omega, show n - 1 - 1 = n - 2 by omega,
      ec, ec2, Nat.choose_zero_right, Nat.cast_one, ct0, ct1, ct2,
      show ((3 : ℕ) : ℚ) = 3 by norm_num, show ((0 : ℕ) : ℚ) = 0 by norm_num]
    rw [choose_two_cast (n + 1) (by omega)]
    have hr0 : rQ 0 = 1 := by norm_num [rQ, ct0, ct1]
    have hr2 : rQ 2 = 7 / 3 := by norm_num [rQ, ct2, ct3]
    rw [hr0, hr2, ct_succ_eq_rQ (n + 1)]
    have hbase : (0 : ℚ) < (centralTrinomial (n - 1) : ℚ) * centralTrinomial (n + 1) := by
      have p1 : (0 : ℚ) < centralTrinomial (n - 1) := by exact_mod_cast ct_pos (n - 1)
      have p2 : (0 : ℚ) < centralTrinomial (n + 1) := by exact_mod_cast ct_pos (n + 1)
      exact mul_pos p1 p2
    have htn1_le : (centralTrinomial (n + 1) : ℚ) ≤ 3 * centralTrinomial n := by
      rw [ct_succ_eq_rQ n]
      have p0 : (0 : ℚ) ≤ centralTrinomial n := Nat.cast_nonneg _
      nlinarith [rQ_le_three n]
    have hrn_ge : (11 : ℚ) / 4 ≤ rQ n := rQ_ge_eleven_fourths (by omega)
    have hrnm2_le : rQ (n - 2) ≤ 3 := rQ_le_three (n - 2)
    have hrnm2_pos : 0 < rQ (n - 2) := rQ_pos (n - 2)
    have hdiv_ge : (((n - 1 : ℕ) : ℚ) - 3) / 3 ≤
        ((n - 1 : ℕ) : ℚ) / (0 + 1) * (1 / rQ (n - 2)) - 1 := by
      have h1 : (((n - 1 : ℕ) : ℚ)) / 3 ≤ ((n - 1 : ℕ) : ℚ) * (1 / rQ (n - 2)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrnm2_pos hrnm2_le
      linarith
    have hn_ge : (14 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hnm1_eq : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hnm1_eq] at hdiv_ge ⊢
    have hrnp1_nn : 0 ≤ rQ (n + 1) := (rQ_pos (n + 1)).le
    have hterm1 : -(3 * (n : ℚ) * (centralTrinomial (n - 1) : ℚ) * centralTrinomial (n + 1)) ≤
        (n : ℚ) * 1 * centralTrinomial (n - 1) * 1 *
          (1 * (rQ (n + 1) * centralTrinomial (n + 1)) - 3 * centralTrinomial (n + 1)) := by
      have hdiff : (n : ℚ) * 1 * centralTrinomial (n - 1) * 1 *
            (1 * (rQ (n + 1) * centralTrinomial (n + 1)) - 3 * centralTrinomial (n + 1)) -
          (-(3 * (n : ℚ) * (centralTrinomial (n - 1) : ℚ) * centralTrinomial (n + 1))) =
          (n : ℚ) * ((centralTrinomial (n - 1) : ℚ) * centralTrinomial (n + 1)) * rQ (n + 1) := by ring
      have hnn : 0 ≤ (n : ℚ) * ((centralTrinomial (n - 1) : ℚ) * centralTrinomial (n + 1)) * rQ (n + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hbase.le) hrnp1_nn
      linarith
    have hterm2 : (centralTrinomial (n - 1) : ℚ) * centralTrinomial (n + 1) *
        ((((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * (5 / 12) * (((n : ℚ) - 4) / 3)) ≤
        1 * (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * 1 *
          centralTrinomial (n - 1) * 3 * centralTrinomial n * (rQ n - 7 / 3) *
          (((n : ℚ) - 1) / (0 + 1) * (1 / rQ (n - 2)) - 1) := by
      have p_c : (0 : ℚ) ≤ (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * centralTrinomial (n - 1) := by
        have : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
        have p0 : (0 : ℚ) ≤ centralTrinomial (n - 1) := Nat.cast_nonneg _
        exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by norm_num)) p0
      have m1 : (centralTrinomial (n + 1) : ℚ) * (5 / 12) ≤
          (3 * (centralTrinomial n : ℚ)) * (rQ n - 7 / 3) :=
        mul_le_mul htn1_le (by linarith) (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have m2 := mul_le_mul m1 hdiv_ge (by linarith)
        ((mul_nonneg (Nat.cast_nonneg _) (by norm_num)).trans m1)
      have m3 := mul_le_mul_of_nonneg_left m2 p_c
      linarith
    have hpoly : 3 * (n : ℚ) ≤
        (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * (5 / 12) * (((n : ℚ) - 4) / 3) := by
      have heq : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
      rw [heq]
      have := poly_nm1 (n : ℚ) hn_ge
      linarith
    have m4 := mul_le_mul_of_nonneg_left hpoly hbase.le
    linarith
  exact_mod_cast hq

lemma neg_u1_lower_of_ne_one {n i : ℕ} (hn : 14 ≤ n) (hi_ne1 : i ≠ 1) (hin : i + 2 ≤ n) :
    -((n.choose i : ℚ) * centralTrinomial i * centralTrinomial n * centralTrinomial (n - i) *
      ((3 / 2) * ((n : ℚ) + 1) / ((i : ℚ) + 1))) ≤
      (pairTerm n i n : ℚ) := by
  have _ := hn
  rw [pairTerm_cast_eq n i n hin (by omega)]
  have e1 : n + 1 - n = 1 := by omega
  have ec : (n + 1).choose n = n + 1 := by
    have hs := Nat.choose_symm (show 1 ≤ n + 1 by omega)
    rw [Nat.choose_one_right] at hs
    exact hs
  rw [e1, ec]
  have hct1 : (centralTrinomial 1 : ℚ) = 1 := by norm_num [ct1]
  have hr1 : rQ 1 = 3 := by norm_num [rQ, ct1, ct2]
  rw [hct1, hr1]
  set W : ℚ := (n.choose i : ℚ) * centralTrinomial i * centralTrinomial n * centralTrinomial (n - i)
  have hW : 0 ≤ W := by
    dsimp [W]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hri_le : rQ i ≤ rQ (n - 1) :=
    rQ_le_rQ (by omega) hi_ne1 (by omega)
  have hrnm1_pos : 0 < rQ (n - 1) := rQ_pos (n - 1)
  have hratio_le : rQ i / rQ (n - 1) ≤ 1 := (div_le_one hrnm1_pos).mpr hri_le
  have hf2_le : (n : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (n - 1)) - 1 ≤
      ((n - 1 - i : ℕ) : ℚ) / ((i : ℚ) + 1) := by
    have h1 : (n : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (n - 1)) ≤ (n : ℚ) / ((i : ℚ) + 1) :=
      mul_le_of_le_one_right (by positivity) hratio_le
    have hsub : ((n - 1 - i : ℕ) : ℚ) = (n : ℚ) - 1 - (i : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [hsub]
    have hip : (0 : ℚ) < (i : ℚ) + 1 := by positivity
    rw [le_div_iff₀ hip]
    have h1' : ((n : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (n - 1)) - 1) * ((i : ℚ) + 1) ≤
        ((n : ℚ) / ((i : ℚ) + 1) - 1) * ((i : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hip.le
    have eq_r : ((n : ℚ) / ((i : ℚ) + 1) - 1) * ((i : ℚ) + 1) = (n : ℚ) - 1 - (i : ℚ) := by
      field_simp; ring
    linarith
  let v := n - 1 - i
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hev : v + 1 = n - i := by dsimp [v]; omega
  have h3sub_nn : 0 ≤ 3 - rQ (n - i) := by linarith [rQ_le_three (n - i)]
  have hv_bound : (3 - rQ (n - i)) * (v : ℚ) ≤ 3 / 2 := by
    rw [← hev]; exact three_sub_rQ_mul_le v hv1
  have hprod_le : (3 - rQ (n - i)) *
      ((n : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (n - 1)) - 1) ≤
      (3 / 2) / ((i : ℚ) + 1) := by
    have m1 := mul_le_mul_of_nonneg_left hf2_le h3sub_nn
    have eq_m1 : (3 - rQ (n - i)) * (((n - 1 - i : ℕ) : ℚ) / ((i : ℚ) + 1)) =
        (3 - rQ (n - i)) * (v : ℚ) / ((i : ℚ) + 1) := by dsimp [v]; ring
    rw [eq_m1] at m1
    have hdiv2 : (3 - rQ (n - i)) * (v : ℚ) / ((i : ℚ) + 1) ≤ (3 / 2) / ((i : ℚ) + 1) :=
      div_le_div_of_nonneg_right hv_bound (show (0 : ℚ) ≤ (i : ℚ) + 1 by positivity)
    exact m1.trans hdiv2
  have hrew : (n.choose i : ℚ) * ((n + 1 : ℕ) : ℚ) * centralTrinomial i * centralTrinomial n *
      1 * centralTrinomial (n - i) * (rQ (n - i) - 3) *
      ((n : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (n - 1)) - 1) =
      - (W * ((n : ℚ) + 1) * ((3 - rQ (n - i)) *
        ((n : ℚ) / ((i : ℚ) + 1) * (rQ i / rQ (n - 1)) - 1))) := by
    dsimp [W]; push_cast; ring
  rw [hrew]
  have m2 := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hW (by positivity : (0 : ℚ) ≤ (n : ℚ) + 1))
  have eq2 : W * ((n : ℚ) + 1) * ((3 / 2) / ((i : ℚ) + 1)) =
      W * ((3 / 2) * ((n : ℚ) + 1) / ((i : ℚ) + 1)) := by ring
  linarith

lemma neg_u1_lower_one {n : ℕ} (hn : 14 ≤ n) :
    -((n.choose 1 : ℚ) * centralTrinomial 1 * centralTrinomial n * centralTrinomial (n - 1) *
      (2 * ((n : ℚ) + 1))) ≤
      (pairTerm n 1 n : ℚ) := by
  rw [pairTerm_cast_eq n 1 n (by omega) (by omega)]
  have e1 : n + 1 - n = 1 := by omega
  have ec : (n + 1).choose n = n + 1 := by
    have hs := Nat.choose_symm (show 1 ≤ n + 1 by omega)
    rw [Nat.choose_one_right] at hs
    exact hs
  rw [e1, ec]
  have hct1 : (centralTrinomial 1 : ℚ) = 1 := by norm_num [ct1]
  have hr1 : rQ 1 = 3 := by norm_num [rQ, ct1, ct2]
  rw [hct1, hr1]
  set W : ℚ := (n.choose 1 : ℚ) * 1 * centralTrinomial n * centralTrinomial (n - 1)
  have hW : 0 ≤ W := by
    dsimp [W]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hn_ge : (14 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h3sub : 3 - rQ (n - 1) ≤ 3 / (2 * (n : ℚ)) := by
    have h := three_sub_rQ_le (m := n - 1) (by omega)
    have hden_eq : 2 * ((n - 1 : ℕ) : ℚ) + 2 = 2 * (n : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hden_eq] at h
    exact h
  have hrnm1_ge : (11 : ℚ) / 4 ≤ rQ (n - 1) := rQ_ge_eleven_fourths (by omega)
  have hrnm1_le : rQ (n - 1) ≤ 3 := rQ_le_three (n - 1)
  have hf2_le : (n : ℚ) / (((1 : ℕ) : ℚ) + 1) * (3 / rQ (n - 1)) - 1 ≤ (n : ℚ) := by
    have hdiv : 3 / rQ (n - 1) ≤ 12 / 11 := by
      rw [div_le_iff₀ (rQ_pos (n - 1))]
      linarith
    push_cast
    have m := mul_le_mul_of_nonneg_left hdiv (show (0 : ℚ) ≤ (n : ℚ) / 2 by positivity)
    linarith
  have hf2_nn : 0 ≤ (n : ℚ) / (((1 : ℕ) : ℚ) + 1) * (3 / rQ (n - 1)) - 1 := by
    have h1 : 1 ≤ 3 / rQ (n - 1) := (one_le_div (rQ_pos (n - 1))).mpr hrnm1_le
    push_cast
    have m := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (n : ℚ) / 2 by positivity)
    linarith
  have hprod_le : (3 - rQ (n - 1)) * ((n : ℚ) / (((1 : ℕ) : ℚ) + 1) * (3 / rQ (n - 1)) - 1) ≤ 2 := by
    have hpos3 : 0 ≤ 3 / (2 * (n : ℚ)) := div_nonneg (by norm_num) (by positivity)
    have m1 := mul_le_mul h3sub hf2_le hf2_nn hpos3
    have m2 : (3 / (2 * (n : ℚ))) * (n : ℚ) ≤ 2 := by
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have heq : (3 / (2 * (n : ℚ))) * (n : ℚ) = 3 / 2 := by field_simp
      rw [heq]; norm_num
    exact m1.trans m2
  have hrew : (n.choose 1 : ℚ) * ((n + 1 : ℕ) : ℚ) * 1 * centralTrinomial n *
      1 * centralTrinomial (n - 1) * (rQ (n - 1) - 3) *
      ((n : ℚ) / (((1 : ℕ) : ℚ) + 1) * (3 / rQ (n - 1)) - 1) =
      -(W * ((n : ℚ) + 1) * ((3 - rQ (n - 1)) *
        ((n : ℚ) / (((1 : ℕ) : ℚ) + 1) * (3 / rQ (n - 1)) - 1))) := by
    dsimp [W]; push_cast; ring
  rw [hrew]
  have m2 := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hW (by positivity : (0 : ℚ) ≤ (n : ℚ) + 1))
  have eq2 : W * ((n : ℚ) + 1) * 2 = W * (2 * ((n : ℚ) + 1)) := by ring
  linarith

-- Lemma C: 2 * i ≤ n
lemma abs_u1_left {n i : ℕ} (hn : 14 ≤ n) (hi2 : 2 * i ≤ n) :
    0 ≤ pairTerm n i n + pairTerm n (i + 1) (n - 1) := by
  have hq : (0 : ℚ) ≤ ((pairTerm n i n + pairTerm n (i + 1) (n - 1) : ℤ) : ℚ) := by
    push_cast
    set W : ℚ := (n.choose i : ℚ) * centralTrinomial i * centralTrinomial n * centralTrinomial (n - i)
    have hW : 0 < W := by
      dsimp [W]
      have p0 : (0 : ℚ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega)
      have p1 : (0 : ℚ) < centralTrinomial i := by exact_mod_cast ct_pos i
      have p2 : (0 : ℚ) < centralTrinomial n := by exact_mod_cast ct_pos n
      have p3 : (0 : ℚ) < centralTrinomial (n - i) := by exact_mod_cast ct_pos (n - i)
      exact mul_pos (mul_pos (mul_pos p0 p1) p2) p3
    rw [pairTerm_cast_eq n (i + 1) (n - 1) (by omega) (by omega)]
    have e1 : n + 1 - (n - 1) = 2 := by omega
    have e2 : n - 1 - 1 = n - 2 := by omega
    have ec2 : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
      have hs := Nat.choose_symm (show 2 ≤ n + 1 by omega)
      have es : n + 1 - 2 = n - 1 := by omega
      rw [es] at hs; exact hs
    rw [e1, e2, ec2, choose_two_cast (n + 1) (by omega), choose_step_cast n i (by omega)]
    have hct2 : (centralTrinomial 2 : ℚ) = 3 := by norm_num [ct2]
    have hr2 : rQ 2 = 7 / 3 := by norm_num [rQ, ct2, ct3]
    rw [hct2, hr2]
    have hn_ge : (14 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hi_le : 2 * (i : ℚ) ≤ (n : ℚ) := by exact_mod_cast hi2
    have htnm1 : (centralTrinomial n : ℚ) / 3 ≤ centralTrinomial (n - 1) := by
      have es : n - 1 + 1 = n := by omega
      have h := ct_succ_eq_rQ (n - 1)
      rw [es] at h
      rw [div_le_iff₀ (by norm_num)]
      have p0 : (0 : ℚ) ≤ centralTrinomial (n - 1) := Nat.cast_nonneg _
      have m := mul_le_mul_of_nonneg_right (rQ_le_three (n - 1)) p0
      linarith
    have hfac1 : (5 : ℚ) / 33 * centralTrinomial (n - i) ≤
        (centralTrinomial (n - (i + 1)) : ℚ) * (rQ (n - (i + 1)) - 7 / 3) := by
      have es : n - (i + 1) + 1 = n - i := by omega
      have h := ct_succ_eq_rQ (n - (i + 1))
      rw [es] at h
      have hr_ge : (11 : ℚ) / 4 ≤ rQ (n - (i + 1)) := rQ_ge_eleven_fourths (by omega)
      rw [h]
      have p0 : (0 : ℚ) ≤ centralTrinomial (n - (i + 1)) := Nat.cast_nonneg _
      have hlin : (5 : ℚ) / 33 * rQ (n - (i + 1)) ≤ rQ (n - (i + 1)) - 7 / 3 := by linarith
      have m := mul_le_mul_of_nonneg_right hlin p0
      linarith
    have hfac1_rhs_nn : 0 ≤ (centralTrinomial (n - (i + 1)) : ℚ) * (rQ (n - (i + 1)) - 7 / 3) :=
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)).trans hfac1
    have hfac2 : (((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1) ≤
        ((n - 1 : ℕ) : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) * (rQ (i + 1) / rQ (n - 2)) - 1 := by
      have hri1 : (7 : ℚ) / 3 ≤ rQ (i + 1) := rQ_ge_seven_thirds (by omega)
      have hrnm2 : rQ (n - 2) ≤ 3 := rQ_le_three (n - 2)
      have hdiv : (7 : ℚ) / 9 ≤ rQ (i + 1) / rQ (n - 2) := by
        rw [le_div_iff₀ (rQ_pos (n - 2))]
        linarith
      have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hi1_eq : ((i + 1 : ℕ) : ℚ) + 1 = (i : ℚ) + 2 := by push_cast; ring
      rw [hsub, hi1_eq]
      have hpos_f : (0 : ℚ) ≤ ((n : ℚ) - 1) / ((i : ℚ) + 2) :=
        div_nonneg (by linarith) (by positivity)
      have m := mul_le_mul_of_nonneg_left hdiv hpos_f
      linarith
    have hfac2_nn : 0 ≤ ((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1 := by
      have hden : (0 : ℚ) < (i : ℚ) + 2 := by positivity
      rw [sub_nonneg, div_mul_eq_mul_div, one_le_div hden]
      linarith
    have p_c : (0 : ℚ) ≤ (((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ)) *
        (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * 3 := by
      have h1 : (0 : ℚ) ≤ ((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ) :=
        mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)
      have h2 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
      have h3 : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by norm_num)
      exact mul_nonneg (mul_nonneg h1 h3) (by norm_num)
    have hexpr : (((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ)) *
        (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) *
        centralTrinomial (i + 1) * centralTrinomial (n - 1) * 3 *
        centralTrinomial (n - (i + 1)) * (rQ (n - (i + 1)) - 7 / 3) *
        (((n - 1 : ℕ) : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) * (rQ (i + 1) / rQ (n - 2)) - 1) =
        (((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ)) *
        (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * 3 *
        ((centralTrinomial (i + 1) * centralTrinomial (n - 1)) *
          ((centralTrinomial (n - (i + 1)) * (rQ (n - (i + 1)) - 7 / 3)) *
            (((n - 1 : ℕ) : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) * (rQ (i + 1) / rQ (n - 2)) - 1))) := by
      ring
    rw [hexpr]
    by_cases hi0 : i = 0
    · subst hi0
      have hneg0 := neg_u1_lower_of_ne_one hn (by omega : 0 ≠ 1) (by omega)
      have hti0 : (centralTrinomial 0 : ℚ) ≤ centralTrinomial 1 := by norm_num [ct0, ct1]
      have m1 := mul_le_mul hti0 htnm1 (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
      have m2 := mul_le_mul hfac1 hfac2 hfac2_nn hfac1_rhs_nn
      have m2_lhs_nn : (0 : ℚ) ≤ 5 / 33 * centralTrinomial (n - 0) * (((n : ℚ) - 1) / (((0 : ℕ) : ℚ) + 2) * (7 / 9) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hfac2_nn
      have m1_rhs_nn : (0 : ℚ) ≤ (centralTrinomial 1 : ℚ) * centralTrinomial (n - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have m3 := mul_le_mul m1 m2 m2_lhs_nn m1_rhs_nn
      have m4 := mul_le_mul_of_nonneg_left m3 p_c
      have hrew : (((n : ℚ) - ((0 : ℕ) : ℚ)) / (((0 : ℕ) : ℚ) + 1) * (n.choose 0 : ℚ)) *
          (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * 3 *
          ((centralTrinomial 0 * (centralTrinomial n / 3)) *
            ((5 / 33 * centralTrinomial (n - 0)) * (((n : ℚ) - 1) / (((0 : ℕ) : ℚ) + 2) * (7 / 9) - 1))) =
          W * ((5 / 66) * (n : ℚ) * (n : ℚ) * ((n : ℚ) + 1) * (((n : ℚ) - 1) / 2 * (7 / 9) - 1)) := by
        dsimp [W]; push_cast; ring
      rw [hrew] at m4
      have hpoly : W * ((3 / 2) * ((n : ℚ) + 1) / (((0 : ℕ) : ℚ) + 1)) ≤
          W * ((5 / 66) * (n : ℚ) * (n : ℚ) * ((n : ℚ) + 1) * (((n : ℚ) - 1) / 2 * (7 / 9) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.le
        have := poly_u1_left_zero (n : ℚ) hn_ge
        push_cast
        linarith
      dsimp [W] at hpoly m4
      simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero] at hneg0 hpoly m4 ⊢
      linarith
    · have hti : (7 : ℚ) / 3 * centralTrinomial i ≤ centralTrinomial (i + 1) := by
        rw [ct_succ_eq_rQ i]
        have m := mul_le_mul_of_nonneg_right (rQ_ge_seven_thirds (by omega : 1 ≤ i))
          (Nat.cast_nonneg (centralTrinomial i))
        linarith
      have m1 := mul_le_mul hti htnm1 (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
      have m2 := mul_le_mul hfac1 hfac2 hfac2_nn hfac1_rhs_nn
      have m2_lhs_nn : (0 : ℚ) ≤ 5 / 33 * centralTrinomial (n - i) * (((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hfac2_nn
      have m1_rhs_nn : (0 : ℚ) ≤ (centralTrinomial (i + 1) : ℚ) * centralTrinomial (n - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have m3 := mul_le_mul m1 m2 m2_lhs_nn m1_rhs_nn
      have m4 := mul_le_mul_of_nonneg_left m3 p_c
      have hrew : (((n : ℚ) - (i : ℚ)) / ((i : ℚ) + 1) * (n.choose i : ℚ)) *
          (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * 3 *
          (((7 / 3 * centralTrinomial i) * (centralTrinomial n / 3)) *
            ((5 / 33 * centralTrinomial (n - i)) * (((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1))) =
          W * (((n : ℚ) + 1) / ((i : ℚ) + 1) *
            ((35 / 198) * (n : ℚ) * ((n : ℚ) - (i : ℚ)) * (((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1))) := by
        dsimp [W]; push_cast; ring
      rw [hrew] at m4
      by_cases hi1 : i = 1
      · subst hi1
        have hneg1 := neg_u1_lower_one hn
        have hpoly : W * (2 * ((n : ℚ) + 1)) ≤
            W * (((n : ℚ) + 1) / (((1 : ℕ) : ℚ) + 1) *
              ((35 / 198) * (n : ℚ) * ((n : ℚ) - ((1 : ℕ) : ℚ)) *
                (((n : ℚ) - 1) / (((1 : ℕ) : ℚ) + 2) * (7 / 9) - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hW.le
          have := poly_u1_left_one (n : ℚ) hn_ge
          push_cast
          linarith
        dsimp [W] at hpoly m4
        linarith
      · have hnegn := neg_u1_lower_of_ne_one hn hi1 (by omega)
        have hpoly : W * ((3 / 2) * ((n : ℚ) + 1) / ((i : ℚ) + 1)) ≤
            W * (((n : ℚ) + 1) / ((i : ℚ) + 1) *
              ((35 / 198) * (n : ℚ) * ((n : ℚ) - (i : ℚ)) *
                (((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hW.le
          have hfac : (3 / 2) * ((n : ℚ) + 1) / ((i : ℚ) + 1) =
              ((n : ℚ) + 1) / ((i : ℚ) + 1) * (3 / 2) := by ring
          rw [hfac]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hden : (0 : ℚ) < (i : ℚ) + 2 := by positivity
          have hi2_ge : (2 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (show 2 ≤ i by omega)
          have hp := poly_u1_left_gen (n : ℚ) (i : ℚ) hn_ge hi2_ge hi_le
          have hdiv := (div_le_div_iff_of_pos_right hden).mpr hp
          have heq1 : (3 / 2) * ((i : ℚ) + 2) / ((i : ℚ) + 2) = 3 / 2 := by field_simp
          have heq2 : (35 / 198) * (n : ℚ) * ((n : ℚ) - (i : ℚ)) *
              (((n : ℚ) - 1) * (7 / 9) - ((i : ℚ) + 2)) / ((i : ℚ) + 2) =
              (35 / 198) * (n : ℚ) * ((n : ℚ) - (i : ℚ)) *
                (((n : ℚ) - 1) / ((i : ℚ) + 2) * (7 / 9) - 1) := by field_simp
          rw [heq1, heq2] at hdiv
          exact hdiv
        dsimp [W] at hpoly m4
        linarith
  exact_mod_cast hq

-- Lemma D: n < 2 * i and i + 2 ≤ n
lemma abs_u1_right {n i : ℕ} (hn : 14 ≤ n) (hi2 : n < 2 * i) (hin : i + 2 ≤ n) :
    0 ≤ pairTerm n (i - 1) (n + 1) + pairTerm n i n := by
  have hq : (0 : ℚ) ≤ ((pairTerm n (i - 1) (n + 1) + pairTerm n i n : ℤ) : ℚ) := by
    push_cast
    have hi_pos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (show 0 < i by omega)
    have hi1_ge : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (show 1 ≤ i by omega)
    have hn_ge : (14 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hi_gt : (n : ℚ) < 2 * (i : ℚ) := by exact_mod_cast hi2
    have hi_le : (i : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hin
    obtain ⟨W, hW_def, hW⟩ : ∃ W : ℚ,
        W = (n.choose i : ℚ) * centralTrinomial i * centralTrinomial n * centralTrinomial (n - i) ∧
        0 < W := by
      refine ⟨_, rfl, ?_⟩
      have p0 : (0 : ℚ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega)
      have p1 : (0 : ℚ) < centralTrinomial i := by exact_mod_cast ct_pos i
      have p2 : (0 : ℚ) < centralTrinomial n := by exact_mod_cast ct_pos n
      have p3 : (0 : ℚ) < centralTrinomial (n - i) := by exact_mod_cast ct_pos (n - i)
      exact mul_pos (mul_pos (mul_pos p0 p1) p2) p3
    have hneg := neg_u1_lower_of_ne_one hn (by omega : i ≠ 1) hin
    rw [← hW_def] at hneg
    rw [pairTerm_cast_eq n (i - 1) (n + 1) (by omega) le_rfl]
    have e1 : n + 1 - (n + 1) = 0 := by omega
    have e2 : n - (i - 1) = (n - i) + 1 := by omega
    have e3 : n + 1 - 1 = n := by omega
    have e4 : ((i - 1 : ℕ) : ℚ) + 1 = (i : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, e2, e3, e4, Nat.choose_self]
    have hct0 : (centralTrinomial 0 : ℚ) = 1 := by norm_num [ct0]
    have hr0 : rQ 0 = 1 := by norm_num [rQ, ct0, ct1]
    rw [hct0, hr0]
    have hcs : (n.choose (i - 1) : ℚ) = (i : ℚ) / (((n - i : ℕ) : ℚ) + 1) * (n.choose i : ℚ) := by
      have hs := choose_step_cast n (i - 1) (by omega)
      have es1 : i - 1 + 1 = i := by omega
      have es2 : (n : ℚ) - ((i - 1 : ℕ) : ℚ) = ((n - i : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [es1, es2, e4] at hs
      have hden : (((n - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hden
      rw [hs]
      have hip : (i : ℚ) ≠ 0 := hi_pos.ne'
      field_simp
    rw [hcs]
    have hti : (centralTrinomial i : ℚ) / 3 ≤ centralTrinomial (i - 1) := by
      have es : i - 1 + 1 = i := by omega
      have h := ct_succ_eq_rQ (i - 1)
      rw [es] at h
      rw [div_le_iff₀ (by norm_num)]
      have m := mul_le_mul_of_nonneg_right (rQ_le_three (i - 1))
        (Nat.cast_nonneg (centralTrinomial (i - 1)))
      linarith only [h, m]
    have htn1 : (27 : ℚ) / 10 * centralTrinomial n ≤ centralTrinomial (n + 1) := by
      have h := ct_succ_eq_rQ n
      have m := mul_le_mul_of_nonneg_right (rQ_ge_twentyseven_tenths (by omega : 5 ≤ n))
        (Nat.cast_nonneg (centralTrinomial n))
      linarith only [h, m]
    have hf2 : (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1) ≤
        ((n + 1 : ℕ) : ℚ) / (i : ℚ) * (rQ (i - 1) / rQ n) - 1 := by
      have hL := rQ_ge_formula (m := i - 1) (by omega)
      have hi1_eq : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hi1_eq] at hL
      have h3 : (2 * (i : ℚ) - 1) / (2 * (i : ℚ)) ≤ rQ (i - 1) / rQ n := by
        have hrn_le : rQ n ≤ 3 := rQ_le_three n
        have hrn_pos : 0 < rQ n := rQ_pos n
        have hip : (i : ℚ) ≠ 0 := hi_pos.ne'
        have h_eq : (6 * ((i : ℚ) - 1) + 3) / (2 * ((i : ℚ) - 1) + 2) =
            3 * ((2 * (i : ℚ) - 1) / (2 * (i : ℚ))) := by
          apply mul_left_cancel₀ (show (2 * (i : ℚ)) ≠ 0 by positivity)
          have hden_eq : 2 * ((i : ℚ) - 1) + 2 = 2 * (i : ℚ) := by ring
          rw [hden_eq]
          field_simp; ring
        rw [h_eq] at hL
        rw [le_div_iff₀ hrn_pos]
        have hnn : (0 : ℚ) ≤ (2 * (i : ℚ) - 1) / (2 * (i : ℚ)) :=
          div_nonneg (by linarith only [hi1_ge]) (by linarith only [hi_pos])
        have m := mul_le_mul_of_nonneg_left hrn_le hnn
        linarith only [hL, m]
      have hpos : (0 : ℚ) ≤ ((n : ℚ) + 1) / (i : ℚ) :=
        div_nonneg (by linarith only [hn_ge]) hi_pos.le
      have m := mul_le_mul_of_nonneg_left h3 hpos
      have heq_l : ((n : ℚ) + 1) / (i : ℚ) * ((2 * (i : ℚ) - 1) / (2 * (i : ℚ))) =
          ((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) := by ring
      have heq_n1 : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
      rw [heq_n1]
      linarith only [m, heq_l]
    have hf2_nn : 0 ≤ ((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1 := by
      rw [sub_nonneg, one_le_div (mul_pos (by norm_num) (pow_pos hi_pos 2))]
      nlinarith only [hi_le, hi1_ge]
    have hsub_ni : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
    have p_c : (0 : ℚ) ≤ ((i : ℚ) / (((n - i : ℕ) : ℚ) + 1) * (n.choose i : ℚ)) * 1 :=
      mul_nonneg (mul_nonneg (div_nonneg hi_pos.le (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
        (Nat.cast_nonneg _)) (by norm_num)
    have hexpr : ((i : ℚ) / (((n - i : ℕ) : ℚ) + 1) * (n.choose i : ℚ)) * ((1 : ℕ) : ℚ) *
        centralTrinomial (i - 1) * centralTrinomial (n + 1) * 1 *
        centralTrinomial (n - i + 1) * (rQ (n - i + 1) - 1) *
        (((n + 1 : ℕ) : ℚ) / (i : ℚ) * (rQ (i - 1) / rQ n) - 1) =
        ((i : ℚ) / (((n - i : ℕ) : ℚ) + 1) * (n.choose i : ℚ)) * 1 *
        ((centralTrinomial (i - 1) * centralTrinomial (n + 1)) *
          ((centralTrinomial (n - i + 1) * (rQ (n - i + 1) - 1)) *
            (((n + 1 : ℕ) : ℚ) / (i : ℚ) * (rQ (i - 1) / rQ n) - 1))) := by
      push_cast; ring
    rw [hexpr]
    have m1 := mul_le_mul hti htn1 (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have m1_rhs_nn : (0 : ℚ) ≤ (centralTrinomial (i - 1) : ℚ) * centralTrinomial (n + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hv4 : n - 1 - i < 4
    · have hfac1 : (28 : ℚ) / 9 * centralTrinomial (n - i) ≤
          (centralTrinomial ((n - i) + 1) : ℚ) * (rQ ((n - i) + 1) - 1) := by
        rw [ct_succ_eq_rQ (n - i)]
        have hr1 : (7 : ℚ) / 3 ≤ rQ (n - i) := rQ_ge_seven_thirds (by omega)
        have hr2 : (7 : ℚ) / 3 ≤ rQ ((n - i) + 1) := rQ_ge_seven_thirds (by omega)
        have m := mul_le_mul hr1 (show (4 : ℚ) / 3 ≤ rQ ((n - i) + 1) - 1 by linarith only [hr2])
          (by norm_num) (rQ_pos (n - i)).le
        have m2' := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (centralTrinomial (n - i)))
        have heq_m : (7 : ℚ) / 3 * (4 / 3) * centralTrinomial (n - i) =
            28 / 9 * centralTrinomial (n - i) := by ring
        have heq_m2 : rQ (n - i) * (rQ ((n - i) + 1) - 1) * centralTrinomial (n - i) =
            rQ (n - i) * centralTrinomial (n - i) * (rQ ((n - i) + 1) - 1) := by ring
        linarith only [m2', heq_m, heq_m2]
      have hfac1_rhs_nn : 0 ≤ (centralTrinomial ((n - i) + 1) : ℚ) * (rQ ((n - i) + 1) - 1) :=
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)).trans hfac1
      have m2 := mul_le_mul hfac1 hf2 hf2_nn hfac1_rhs_nn
      have m2_lhs_nn : (0 : ℚ) ≤ 28 / 9 * centralTrinomial (n - i) *
          (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hf2_nn
      have m3 := mul_le_mul m1 m2 m2_lhs_nn m1_rhs_nn
      have m4 := mul_le_mul_of_nonneg_left m3 p_c
      have hrew : ((i : ℚ) / (((n - i : ℕ) : ℚ) + 1) * (n.choose i : ℚ)) * 1 *
          (((centralTrinomial i / 3) * (27 / 10 * centralTrinomial n)) *
            ((28 / 9 * centralTrinomial (n - i)) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1))) =
          W * ((14 / 5) * ((i : ℚ) / ((n : ℚ) - (i : ℚ) + 1)) *
            (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1)) := by
        rw [hW_def, hsub_ni]; ring
      rw [hrew] at m4
      have hpoly : W * ((3 / 2) * ((n : ℚ) + 1) / ((i : ℚ) + 1)) ≤
          W * ((14 / 5) * ((i : ℚ) / ((n : ℚ) - (i : ℚ) + 1)) *
            (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.le
        have hv_le : (n : ℚ) - (i : ℚ) ≤ 4 := by
          have h : ((n - i : ℕ) : ℚ) ≤ 4 := by exact_mod_cast (show n - i ≤ 4 by omega)
          linarith only [h, hsub_ni]
        have d1 : (0 : ℚ) < (i : ℚ) + 1 := by linarith only [hi_pos]
        have d2 : (0 : ℚ) < ((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2) :=
          mul_pos (by linarith only [hi_le]) (mul_pos (by norm_num) (pow_pos hi_pos 2))
        have heq_r : (14 / 5) * ((i : ℚ) / ((n : ℚ) - (i : ℚ) + 1)) *
            (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1) =
            ((14 / 5) * (i : ℚ) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) - 2 * (i : ℚ) ^ 2)) /
              (((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2)) := by
          have hip : (i : ℚ) ≠ 0 := hi_pos.ne'
          have hnip : ((n : ℚ) - (i : ℚ) + 1) ≠ 0 := by linarith only [hi_le]
          field_simp
        rw [heq_r, div_le_div_iff₀ d1 d2]
        have hp := poly_u1_right_small (n : ℚ) (i : ℚ) hn_ge hi_gt hi_le hv_le
        have heq_p1 : (3 / 2) * ((n : ℚ) + 1) * (((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2)) =
            (3 / 2) * ((n : ℚ) + 1) * ((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2) := by ring
        have heq_p2 : (14 / 5) * (i : ℚ) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) - 2 * (i : ℚ) ^ 2) * ((i : ℚ) + 1) =
            (14 / 5) * (i : ℚ) * ((i : ℚ) + 1) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) - 2 * (i : ℚ) ^ 2) := by ring
        linarith only [hp, heq_p1, heq_p2]
      linarith only [hneg, hpoly, m4]
    · have hfac1 : (77 : ℚ) / 16 * centralTrinomial (n - i) ≤
          (centralTrinomial ((n - i) + 1) : ℚ) * (rQ ((n - i) + 1) - 1) := by
        rw [ct_succ_eq_rQ (n - i)]
        have hr1 : (11 : ℚ) / 4 ≤ rQ (n - i) := rQ_ge_eleven_fourths (by omega)
        have hr2 : (11 : ℚ) / 4 ≤ rQ ((n - i) + 1) := rQ_ge_eleven_fourths (by omega)
        have m := mul_le_mul hr1 (show (7 : ℚ) / 4 ≤ rQ ((n - i) + 1) - 1 by linarith only [hr2])
          (by norm_num) (rQ_pos (n - i)).le
        have m2' := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (centralTrinomial (n - i)))
        have heq_m : (11 : ℚ) / 4 * (7 / 4) * centralTrinomial (n - i) =
            77 / 16 * centralTrinomial (n - i) := by ring
        have heq_m2 : rQ (n - i) * (rQ ((n - i) + 1) - 1) * centralTrinomial (n - i) =
            rQ (n - i) * centralTrinomial (n - i) * (rQ ((n - i) + 1) - 1) := by ring
        linarith only [m2', heq_m, heq_m2]
      have hfac1_rhs_nn : 0 ≤ (centralTrinomial ((n - i) + 1) : ℚ) * (rQ ((n - i) + 1) - 1) :=
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)).trans hfac1
      have m2 := mul_le_mul hfac1 hf2 hf2_nn hfac1_rhs_nn
      have m2_lhs_nn : (0 : ℚ) ≤ 77 / 16 * centralTrinomial (n - i) *
          (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hf2_nn
      have m3 := mul_le_mul m1 m2 m2_lhs_nn m1_rhs_nn
      have m4 := mul_le_mul_of_nonneg_left m3 p_c
      have hrew : ((i : ℚ) / (((n - i : ℕ) : ℚ) + 1) * (n.choose i : ℚ)) * 1 *
          (((centralTrinomial i / 3) * (27 / 10 * centralTrinomial n)) *
            ((77 / 16 * centralTrinomial (n - i)) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1))) =
          W * ((693 / 160) * ((i : ℚ) / ((n : ℚ) - (i : ℚ) + 1)) *
            (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1)) := by
        rw [hW_def, hsub_ni]; ring
      rw [hrew] at m4
      have hpoly : W * ((3 / 2) * ((n : ℚ) + 1) / ((i : ℚ) + 1)) ≤
          W * ((693 / 160) * ((i : ℚ) / ((n : ℚ) - (i : ℚ) + 1)) *
            (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.le
        have h2i_ge : (n : ℚ) + 1 ≤ 2 * (i : ℚ) := by exact_mod_cast (show n + 1 ≤ 2 * i by omega)
        have hni_ge : (5 : ℚ) ≤ (n : ℚ) - (i : ℚ) := by
          have h : (5 : ℚ) ≤ ((n - i : ℕ) : ℚ) := by exact_mod_cast (show 5 ≤ n - i by omega)
          linarith only [h, hsub_ni]
        have d1 : (0 : ℚ) < (i : ℚ) + 1 := by linarith only [hi_pos]
        have d2 : (0 : ℚ) < ((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2) :=
          mul_pos (by linarith only [hi_le]) (mul_pos (by norm_num) (pow_pos hi_pos 2))
        have heq_r : (693 / 160) * ((i : ℚ) / ((n : ℚ) - (i : ℚ) + 1)) *
            (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) / (2 * (i : ℚ) ^ 2) - 1) =
            ((693 / 160) * (i : ℚ) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) - 2 * (i : ℚ) ^ 2)) /
              (((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2)) := by
          have hip : (i : ℚ) ≠ 0 := hi_pos.ne'
          have hnip : ((n : ℚ) - (i : ℚ) + 1) ≠ 0 := by linarith only [hi_le]
          field_simp
        rw [heq_r, div_le_div_iff₀ d1 d2]
        have hp := poly_u1_right_large (n : ℚ) (i : ℚ) hn_ge h2i_ge hni_ge
        have heq_p1 : (3 / 2) * ((n : ℚ) + 1) * (((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2)) =
            (3 / 2) * ((n : ℚ) + 1) * ((n : ℚ) - (i : ℚ) + 1) * (2 * (i : ℚ) ^ 2) := by ring
        have heq_p2 : (693 / 160) * (i : ℚ) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) - 2 * (i : ℚ) ^ 2) * ((i : ℚ) + 1) =
            (693 / 160) * (i : ℚ) * ((i : ℚ) + 1) * (((n : ℚ) + 1) * (2 * (i : ℚ) - 1) - 2 * (i : ℚ) ^ 2) := by ring
        linarith only [hp, heq_p1, heq_p2]
      linarith only [hneg, hpoly, m4]
  exact_mod_cast hq

-- Lemma E: (3, 3) absorption at m = 2 * n - 6
lemma abs_33 {n : ℕ} (hn : 14 ≤ n) :
    0 ≤ pairTerm n (n - 5) (n - 1) + pairTerm n (n - 4) (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
  simp only [show k + 14 - 5 = k + 9 by omega, show k + 14 - 1 = k + 13 by omega,
    show k + 14 - 4 = k + 10 by omega, show k + 14 - 2 = k + 12 by omega]
  have hq : (0 : ℚ) ≤ ((pairTerm (k + 14) (k + 9) (k + 13) + pairTerm (k + 14) (k + 10) (k + 12) : ℤ) : ℚ) := by
    push_cast
    rw [pairTerm_cast_eq (k + 14) (k + 9) (k + 13) (by omega) (by omega),
        pairTerm_cast_eq (k + 14) (k + 10) (k + 12) (by omega) (by omega)]
    have ec2 : (k + 14 + 1).choose (k + 13) = (k + 14 + 1).choose 2 := by
      have hs := Nat.choose_symm (show 2 ≤ k + 14 + 1 by omega)
      have es : k + 14 + 1 - 2 = k + 13 := by omega
      rw [es] at hs; exact hs
    have ec3 : (k + 14 + 1).choose (k + 12) = (k + 14 + 1).choose 3 := by
      have hs := Nat.choose_symm (show 3 ≤ k + 14 + 1 by omega)
      have es : k + 14 + 1 - 3 = k + 12 := by omega
      rw [es] at hs; exact hs
    have hcs : ((k + 14).choose (k + 10) : ℚ) = 5 / (((k + 9 : ℕ) : ℚ) + 1) * ((k + 14).choose (k + 9) : ℚ) := by
      have es : k + 9 + 1 = k + 10 := by omega
      have hs := choose_step_cast (k + 14) (k + 9) (by omega)
      rw [es] at hs
      have es2 : ((k + 14 : ℕ) : ℚ) - ((k + 9 : ℕ) : ℚ) = 5 := by push_cast; ring
      rw [es2] at hs
      exact hs
    simp only [show k + 14 + 1 - (k + 13) = 2 by omega, show k + 14 - (k + 9) = 5 by omega,
      show k + 13 - 1 = k + 12 by omega, show k + 14 + 1 - (k + 12) = 3 by omega,
      show k + 14 - (k + 10) = 4 by omega, show k + 12 - 1 = k + 11 by omega, ec2, ec3]
    rw [choose_two_cast (k + 14 + 1) (by omega), choose_three_cast (k + 14 + 1) (by omega), hcs]
    have hf1_pos : (centralTrinomial 2 : ℚ) * centralTrinomial 5 * (rQ 5 - rQ 2) = 66 := by
      norm_num [rQ, ct2, ct3, ct5, ct6]
    have hf1_neg : (centralTrinomial 3 : ℚ) * centralTrinomial 4 * (rQ 4 - rQ 3) = -4 := by
      norm_num [rQ, ct3, ct4, ct5]
    obtain ⟨W3, hW3_def, hW3⟩ : ∃ W3 : ℚ,
        W3 = ((k + 14).choose (k + 9) : ℚ) * centralTrinomial (k + 9) * centralTrinomial (k + 13) ∧
        0 < W3 := by
      refine ⟨_, rfl, ?_⟩
      have p0 : (0 : ℚ) < (k + 14).choose (k + 9) := by exact_mod_cast Nat.choose_pos (by omega)
      have p1 : (0 : ℚ) < centralTrinomial (k + 9) := by exact_mod_cast ct_pos (k + 9)
      have p2 : (0 : ℚ) < centralTrinomial (k + 13) := by exact_mod_cast ct_pos (k + 13)
      exact mul_pos (mul_pos p0 p1) p2
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hL9 := rQ_ge_formula (m := k + 9) (by omega)
    have hr12_le : rQ (k + 12) ≤ 3 := rQ_le_three (k + 12)
    have hr12_pos : 0 < rQ (k + 12) := rQ_pos (k + 12)
    have hdiv1 : (2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20) ≤ rQ (k + 9) / rQ (k + 12) := by
      have hk20_ne : (2 * (k : ℚ) + 20) ≠ 0 := by linarith only [hk_nn]
      have hk9_eq : (2 * ((k + 9 : ℕ) : ℚ) + 2) = 2 * (k : ℚ) + 20 := by push_cast; ring
      have heq : (6 * ((k + 9 : ℕ) : ℚ) + 3) / (2 * ((k + 9 : ℕ) : ℚ) + 2) =
          3 * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) := by
        rw [hk9_eq]
        apply mul_left_cancel₀ hk20_ne
        field_simp; push_cast; ring
      rw [heq] at hL9
      rw [le_div_iff₀ hr12_pos]
      have m := mul_le_mul_of_nonneg_left hr12_le
        (div_nonneg (by linarith only [hk_nn]) (by linarith only [hk_nn]) :
          (0 : ℚ) ≤ (2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20))
      have heq_m : (2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20) * 3 =
          3 * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) := by ring
      linarith only [hL9, m, heq_m]
    have hf2_1 : (((k : ℚ) + 13) / ((k : ℚ) + 10) * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) - 1) ≤
        ((k + 13 : ℕ) : ℚ) / (((k + 9 : ℕ) : ℚ) + 1) * (rQ (k + 9) / rQ (k + 12)) - 1 := by
      have h1 : ((k + 13 : ℕ) : ℚ) / (((k + 9 : ℕ) : ℚ) + 1) = ((k : ℚ) + 13) / ((k : ℚ) + 10) := by
        push_cast; ring
      rw [h1]
      have m := mul_le_mul_of_nonneg_left hdiv1
        (div_nonneg (by linarith only [hk_nn]) (by linarith only [hk_nn]) :
          (0 : ℚ) ≤ ((k : ℚ) + 13) / ((k : ℚ) + 10))
      linarith only [m]
    have ht10_le : (centralTrinomial (k + 10) : ℚ) ≤ 3 * centralTrinomial (k + 9) := by
      have h := ct_succ_eq_rQ (k + 9)
      rw [show k + 9 + 1 = k + 10 by omega] at h
      have m := mul_le_mul_of_nonneg_right (rQ_le_three (k + 9))
        (Nat.cast_nonneg (centralTrinomial (k + 9)))
      linarith only [h, m]
    have ht12_le : (centralTrinomial (k + 12) : ℚ) ≤ (4 / 11) * centralTrinomial (k + 13) := by
      have h := ct_succ_eq_rQ (k + 12)
      rw [show k + 12 + 1 = k + 13 by omega] at h
      have m := mul_le_mul_of_nonneg_right (rQ_ge_eleven_fourths (show 5 ≤ k + 12 by omega))
        (Nat.cast_nonneg (centralTrinomial (k + 12)))
      linarith only [h, m]
    have hf2_2 : ((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) * (rQ (k + 10) / rQ (k + 11)) - 1 ≤
        1 / ((k : ℚ) + 11) := by
      have hr_le : rQ (k + 10) ≤ rQ (k + 11) := rQ_le_rQ (by omega) (by omega) (by omega)
      have hrat : rQ (k + 10) / rQ (k + 11) ≤ 1 := (div_le_one (rQ_pos (k + 11))).mpr hr_le
      have h1 : ((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) = ((k : ℚ) + 12) / ((k : ℚ) + 11) := by
        push_cast; ring
      rw [h1]
      have m := mul_le_of_le_one_right
        (div_nonneg (by linarith only [hk_nn]) (by linarith only [hk_nn]) :
          (0 : ℚ) ≤ ((k : ℚ) + 12) / ((k : ℚ) + 11)) hrat
      have hk11_ne : ((k : ℚ) + 11) ≠ 0 := by linarith only [hk_nn]
      have heq : ((k : ℚ) + 12) / ((k : ℚ) + 11) - 1 = 1 / ((k : ℚ) + 11) := by
        field_simp; ring
      linarith only [m, heq]
    have hf2_2_nn : 0 ≤ ((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) * (rQ (k + 10) / rQ (k + 11)) - 1 := by
      have h := fac2_nonneg (n := k + 14) (i := k + 10) (j := k + 12) (by omega) (by omega)
      have hq2 : (0 : ℚ) ≤ (fac2 (k + 14) (k + 10) (k + 12) : ℚ) := by exact_mod_cast h
      rw [fac2_cast_eq (k + 14) (k + 10) (k + 12) (by omega)] at hq2
      rw [show k + 12 - 1 = k + 11 by omega] at hq2
      have hb : (0 : ℚ) < ((k + 14).choose (k + 10) : ℚ) * ((k + 14 + 1).choose (k + 12) : ℚ) *
          centralTrinomial (k + 10) * centralTrinomial (k + 12) := by
        have p1 : (0 : ℚ) < (k + 14).choose (k + 10) := by exact_mod_cast Nat.choose_pos (by omega)
        have p2 : (0 : ℚ) < (k + 14 + 1).choose (k + 12) := by exact_mod_cast Nat.choose_pos (by omega)
        have p3 : (0 : ℚ) < centralTrinomial (k + 10) := by exact_mod_cast ct_pos (k + 10)
        have p4 : (0 : ℚ) < centralTrinomial (k + 12) := by exact_mod_cast ct_pos (k + 12)
        exact mul_pos (mul_pos (mul_pos p1 p2) p3) p4
      exact nonneg_of_mul_nonneg_right hq2 hb
    have h66_nn : (0 : ℚ) ≤ 66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) :=
      mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (by linarith only [hk_nn]) (by linarith only [hk_nn])) (by norm_num))
    have hpos_part : W3 * (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) *
        (((k : ℚ) + 13) / ((k : ℚ) + 10) * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) - 1)) ≤
        ((k + 14).choose (k + 9) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) / 2) *
          centralTrinomial (k + 9) * centralTrinomial (k + 13) *
          centralTrinomial 2 * centralTrinomial 5 * (rQ 5 - rQ 2) *
          (((k + 13 : ℕ) : ℚ) / (((k + 9 : ℕ) : ℚ) + 1) * (rQ (k + 9) / rQ (k + 12)) - 1) := by
      have eq_l : ((k + 14).choose (k + 9) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) / 2) *
          centralTrinomial (k + 9) * centralTrinomial (k + 13) *
          centralTrinomial 2 * centralTrinomial 5 * (rQ 5 - rQ 2) =
          W3 * (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2)) := by
        calc _ = ((k + 14).choose (k + 9) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) / 2) *
            centralTrinomial (k + 9) * centralTrinomial (k + 13) *
            ((centralTrinomial 2 : ℚ) * centralTrinomial 5 * (rQ 5 - rQ 2)) := by ring
          _ = _ := by rw [hf1_pos, hW3_def]; push_cast; ring
      rw [eq_l]
      have hmul := mul_le_mul_of_nonneg_left hf2_1 (mul_nonneg hW3.le h66_nn)
      have heq_assoc : W3 * (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2)) *
          (((k : ℚ) + 13) / ((k : ℚ) + 10) * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) - 1) =
          W3 * (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) *
            (((k : ℚ) + 13) / ((k : ℚ) + 10) * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) - 1)) := by ring
      linarith only [hmul, heq_assoc]
    have hneg_part : -(W3 * (4 * (5 / ((k : ℚ) + 10)) *
        (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) * (12 / 11) * (1 / ((k : ℚ) + 11)))) ≤
        (5 / (((k + 9 : ℕ) : ℚ) + 1) * ((k + 14).choose (k + 9) : ℚ)) *
          (((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) * (((k + 14 + 1 : ℕ) : ℚ) - 2) / 6) *
          centralTrinomial (k + 10) * centralTrinomial (k + 12) *
          centralTrinomial 3 * centralTrinomial 4 * (rQ 4 - rQ 3) *
          (((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) * (rQ (k + 10) / rQ (k + 11)) - 1) := by
      have m_t := mul_le_mul ht10_le ht12_le (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have m_t_rhs_nn : (0 : ℚ) ≤ (3 * centralTrinomial (k + 9)) * (4 / 11 * centralTrinomial (k + 13)) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      have m_tf := mul_le_mul m_t hf2_2 hf2_2_nn m_t_rhs_nn
      have p_c3 : (0 : ℚ) ≤ ((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6 :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hk_nn]) (by linarith only [hk_nn]))
          (by linarith only [hk_nn])) (by norm_num)
      have p_c : (0 : ℚ) ≤ 4 * (5 / ((k : ℚ) + 10) * ((k + 14).choose (k + 9) : ℚ)) *
          (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) :=
        mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (div_nonneg (by norm_num) (by linarith only [hk_nn])) (Nat.cast_nonneg _))) p_c3
      have m_all := mul_le_mul_of_nonneg_left m_tf p_c
      have eq_r : (5 / (((k + 9 : ℕ) : ℚ) + 1) * ((k + 14).choose (k + 9) : ℚ)) *
          (((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) * (((k + 14 + 1 : ℕ) : ℚ) - 2) / 6) *
          centralTrinomial (k + 10) * centralTrinomial (k + 12) *
          centralTrinomial 3 * centralTrinomial 4 * (rQ 4 - rQ 3) *
          (((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) * (rQ (k + 10) / rQ (k + 11)) - 1) =
          -(4 * (5 / ((k : ℚ) + 10) * ((k + 14).choose (k + 9) : ℚ)) *
            (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) *
            ((centralTrinomial (k + 10) * centralTrinomial (k + 12)) *
              (((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) * (rQ (k + 10) / rQ (k + 11)) - 1))) := by
        calc _ = (5 / (((k + 9 : ℕ) : ℚ) + 1) * ((k + 14).choose (k + 9) : ℚ)) *
            (((k + 14 + 1 : ℕ) : ℚ) * (((k + 14 + 1 : ℕ) : ℚ) - 1) * (((k + 14 + 1 : ℕ) : ℚ) - 2) / 6) *
            centralTrinomial (k + 10) * centralTrinomial (k + 12) *
            ((centralTrinomial 3 : ℚ) * centralTrinomial 4 * (rQ 4 - rQ 3)) *
            (((k + 12 : ℕ) : ℚ) / (((k + 10 : ℕ) : ℚ) + 1) * (rQ (k + 10) / rQ (k + 11)) - 1) := by ring
          _ = _ := by rw [hf1_neg]; push_cast; ring
      have eq_w : 4 * (5 / ((k : ℚ) + 10) * ((k + 14).choose (k + 9) : ℚ)) *
          (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) *
          (((3 * centralTrinomial (k + 9)) * (4 / 11 * centralTrinomial (k + 13))) * (1 / ((k : ℚ) + 11))) =
          W3 * (4 * (5 / ((k : ℚ) + 10)) *
            (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) * (12 / 11) * (1 / ((k : ℚ) + 11))) := by
        rw [hW3_def]; ring
      rw [eq_r]; rw [eq_w] at m_all
      linarith only [m_all]
    have hpoly : W3 * (4 * (5 / ((k : ℚ) + 10)) *
        (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) * (12 / 11) * (1 / ((k : ℚ) + 11))) ≤
        W3 * (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) *
          (((k : ℚ) + 13) / ((k : ℚ) + 10) * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hW3.le
      have hk10_pos : (0 : ℚ) < (k : ℚ) + 10 := by linarith only [hk_nn]
      have hk11_pos : (0 : ℚ) < (k : ℚ) + 11 := by linarith only [hk_nn]
      have hk20_pos : (0 : ℚ) < 2 * (k : ℚ) + 20 := by linarith only [hk_nn]
      have hk10_ne : ((k : ℚ) + 10) ≠ 0 := hk10_pos.ne'
      have hk11_ne : ((k : ℚ) + 11) ≠ 0 := hk11_pos.ne'
      have hk20_ne : (2 * (k : ℚ) + 20) ≠ 0 := hk20_pos.ne'
      have d1 : (0 : ℚ) < ((k : ℚ) + 10) * ((k : ℚ) + 11) := mul_pos hk10_pos hk11_pos
      have d2 : (0 : ℚ) < ((k : ℚ) + 10) * (2 * (k : ℚ) + 20) := mul_pos hk10_pos hk20_pos
      have eq_lhs : 4 * (5 / ((k : ℚ) + 10)) *
          (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) * (12 / 11) * (1 / ((k : ℚ) + 11)) =
          (4 * 5 * (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) * (12 / 11)) /
            (((k : ℚ) + 10) * ((k : ℚ) + 11)) := by field_simp
      have eq_rhs : 66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) *
          (((k : ℚ) + 13) / ((k : ℚ) + 10) * ((2 * (k : ℚ) + 19) / (2 * (k : ℚ) + 20)) - 1) =
          (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) *
            (((k : ℚ) + 13) * (2 * (k : ℚ) + 19) - ((k : ℚ) + 10) * (2 * (k : ℚ) + 20))) /
            (((k : ℚ) + 10) * (2 * (k : ℚ) + 20)) := by field_simp
      rw [eq_lhs, eq_rhs, div_le_div_iff₀ d1 d2]
      have hp := poly_33 (k : ℚ) hk_nn
      have eq_mid : 66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) *
          (((k : ℚ) + 13) * (2 * (k : ℚ) + 19) - ((k : ℚ) + 10) * (2 * (k : ℚ) + 20)) *
          (((k : ℚ) + 10) * ((k : ℚ) + 11)) =
          ((k : ℚ) + 10) * (66 * (((k : ℚ) + 15) * ((k : ℚ) + 14) / 2) * ((k : ℚ) + 11) *
            (((k : ℚ) + 13) * (2 * (k : ℚ) + 19) - ((k : ℚ) + 10) * (2 * (k : ℚ) + 20))) := by ring
      have eq_mid1 : 4 * 5 * (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) * (12 / 11) *
          (((k : ℚ) + 10) * (2 * (k : ℚ) + 20)) =
          ((k : ℚ) + 10) * (4 * 5 * (((k : ℚ) + 15) * ((k : ℚ) + 14) * ((k : ℚ) + 13) / 6) *
            (12 / 11) * (2 * (k : ℚ) + 20)) := by ring
      rw [eq_mid1, eq_mid]
      exact mul_le_mul_of_nonneg_left hp hk10_pos.le
    linarith only [hpos_part, hneg_part, hpoly]
  exact_mod_cast hq

-- Section 5: Finset summation helpers & main theorem
lemma sum_pair_erase2 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hpair : 0 ≤ f a + f b)
    (hrest : ∀ x ∈ s, x ≠ a → x ≠ b → 0 ≤ f x) :
    0 ≤ ∑ x ∈ s, f x := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hb', ← add_assoc]
  apply add_nonneg hpair
  apply Finset.sum_nonneg
  intro x hx
  simp only [Finset.mem_erase] at hx
  exact hrest x hx.2.2 hx.2.1 hx.1

lemma sum_pair_erase4 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) (a1 b1 a2 b2 : α)
    (ha1 : a1 ∈ s) (hb1 : b1 ∈ s) (ha2 : a2 ∈ s) (hb2 : b2 ∈ s)
    (hd12 : a1 ≠ b1) (hd13 : a1 ≠ a2) (hd14 : a1 ≠ b2)
    (hd23 : b1 ≠ a2) (hd24 : b1 ≠ b2) (hd34 : a2 ≠ b2)
    (hp1 : 0 ≤ f a1 + f b1) (hp2 : 0 ≤ f a2 + f b2)
    (hrest : ∀ x ∈ s, x ≠ a1 → x ≠ b1 → x ≠ a2 → x ≠ b2 → 0 ≤ f x) :
    0 ≤ ∑ x ∈ s, f x := by
  have hb1' : b1 ∈ s.erase a1 := Finset.mem_erase.mpr ⟨hd12.symm, hb1⟩
  rw [← Finset.add_sum_erase s f ha1, ← Finset.add_sum_erase (s.erase a1) f hb1', ← add_assoc]
  apply add_nonneg hp1
  let s' := (s.erase a1).erase b1
  have ha2' : a2 ∈ s' := by
    dsimp only [s']; simp only [Finset.mem_erase]; exact ⟨hd23.symm, hd13.symm, ha2⟩
  have hb2' : b2 ∈ s' := by
    dsimp only [s']; simp only [Finset.mem_erase]; exact ⟨hd24.symm, hd14.symm, hb2⟩
  exact sum_pair_erase2 s' f a2 b2 ha2' hb2' hd34 hp2 (fun x hx hxa2 hxb2 => by
    dsimp only [s'] at hx
    simp only [Finset.mem_erase] at hx
    exact hrest x hx.2.2 hx.2.1 hx.1 hxa2 hxb2)

lemma jZeroTerm_nonneg {n m : ℕ} (hn : 14 ≤ n) (hm_ne : m ≠ n - 1) :
    0 ≤ jZeroTerm n m := by
  unfold jZeroTerm
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    unfold termH
    have heq : (n.choose m : ℤ) * (n + 1).choose 0 * centralTrinomial m * centralTrinomial 0 *
        ((centralTrinomial (n - m) : ℤ) * centralTrinomial (n + 2 - 0) -
          (centralTrinomial (n + 1 - m) : ℤ) * centralTrinomial (n + 1 - 0)) =
        (n.choose m : ℤ) * (n + 1).choose 0 * centralTrinomial m * centralTrinomial 0 *
          fac1 (n - m) n := by
      unfold fac1
      have e : n + 1 - m = (n - m) + 1 := by omega
      rw [e]; rfl
    rw [heq]
    apply mul_nonneg (by positivity)
    exact fac1_nonneg (by omega) (by omega) (by omega)
  · rw [if_neg hmn]

lemma hCoeff_nonneg (n : ℕ) (hn : 14 ≤ n) (m : ℕ) : 0 ≤ hCoeff n m := by
  rw [hCoeff_eq_pairSum]
  by_cases hm2 : m = 2
  · subst hm2
    have hps : pairSet n 2 = {0} := by
      ext i; simp only [pairSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hps, Finset.sum_singleton]
    exact abs_m2 hn
  by_cases hmnm1 : m = n - 1
  · subst hmnm1
    have h0mem : 0 ∈ pairSet n (n - 1) := by
      simp only [pairSet, Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h0mem, ← add_assoc]
    apply add_nonneg
    · exact abs_nm1 hn
    · apply Finset.sum_nonneg
      intro i hi
      simp only [Finset.mem_erase] at hi
      exact pairTerm_nonneg hi.2 (by omega) (by omega) (by omega)
  by_cases hmlt : m < n
  · apply add_nonneg (jZeroTerm_nonneg hn hmnm1)
    apply Finset.sum_nonneg
    intro i hi
    have hmem := hi
    simp only [pairSet, Finset.mem_filter, Finset.mem_range] at hmem
    exact pairTerm_nonneg hi (by omega) (by omega) (by omega)
  by_cases hmhigh : 2 * n - 1 ≤ m
  · apply add_nonneg (jZeroTerm_nonneg hn hmnm1)
    apply Finset.sum_nonneg
    intro i hi
    have hmem := hi
    simp only [pairSet, Finset.mem_filter, Finset.mem_range] at hmem
    exact pairTerm_nonneg hi (by omega) (by omega) (by omega)
  apply add_nonneg (jZeroTerm_nonneg hn hmnm1)
  let i0 := m - n
  have hi0_le : i0 + 2 ≤ n := by dsimp [i0]; omega
  by_cases hm2n6 : m = 2 * n - 6
  · subst hm2n6
    let f (i : ℕ) : ℤ := pairTerm n i (2 * n - 6 - i)
    change 0 ≤ ∑ i ∈ pairSet n (2 * n - 6), f i
    have hmem1 : n - 7 ∈ pairSet n (2 * n - 6) := by
      simp only [pairSet, Finset.mem_filter, Finset.mem_range]; omega
    have hmem2 : n - 6 ∈ pairSet n (2 * n - 6) := by
      simp only [pairSet, Finset.mem_filter, Finset.mem_range]; omega
    have hmem3 : n - 5 ∈ pairSet n (2 * n - 6) := by
      simp only [pairSet, Finset.mem_filter, Finset.mem_range]; omega
    have hmem4 : n - 4 ∈ pairSet n (2 * n - 6) := by
      simp only [pairSet, Finset.mem_filter, Finset.mem_range]; omega
    apply sum_pair_erase4 (pairSet n (2 * n - 6)) f (n - 7) (n - 6) (n - 5) (n - 4)
      hmem1 hmem2 hmem3 hmem4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · dsimp [f]
      have s1 : 2 * n - 6 - (n - 7) = n + 1 := by omega
      have s2 : 2 * n - 6 - (n - 6) = n := by omega
      have s3 : n - 6 - 1 = n - 7 := by omega
      rw [s1, s2, ← s3]
      exact abs_u1_right hn (by omega) (by omega)
    · dsimp [f]
      have s1 : 2 * n - 6 - (n - 5) = n - 1 := by omega
      have s2 : 2 * n - 6 - (n - 4) = n - 2 := by omega
      rw [s1, s2]
      exact abs_33 hn
    · intro x hx hx1 hx2 hx3 hx4
      exact pairTerm_nonneg hx (by omega) (by omega) (by omega)
  · let f (i : ℕ) : ℤ := pairTerm n i (m - i)
    change 0 ≤ ∑ i ∈ pairSet n m, f i
    have hi0_mem : i0 ∈ pairSet n m := by
      simp only [pairSet, Finset.mem_filter, Finset.mem_range]; dsimp [i0]; omega
    by_cases h2i0 : 2 * i0 ≤ n
    · have hi1_mem : i0 + 1 ∈ pairSet n m := by
        simp only [pairSet, Finset.mem_filter, Finset.mem_range]; dsimp [i0]; omega
      apply sum_pair_erase2 (pairSet n m) f i0 (i0 + 1) hi0_mem hi1_mem (by omega)
      · dsimp [f]
        have s1 : m - i0 = n := by dsimp [i0]; omega
        have s2 : m - (i0 + 1) = n - 1 := by dsimp [i0]; omega
        rw [s1, s2]
        exact abs_u1_left hn h2i0
      · intro x hx hx0 hx1
        have hmx : m - x ≠ n := by dsimp [i0] at hx0; omega
        have hno33 : ¬ (x = n - 4 ∧ m = 2 * n - 6) := fun h => hm2n6 h.2
        exact pairTerm_nonneg hx (by omega) hmx hno33
    · have him1_mem : i0 - 1 ∈ pairSet n m := by
        simp only [pairSet, Finset.mem_filter, Finset.mem_range]; dsimp [i0]; omega
      apply sum_pair_erase2 (pairSet n m) f (i0 - 1) i0 him1_mem hi0_mem (by omega)
      · dsimp [f]
        have s1 : m - (i0 - 1) = n + 1 := by dsimp [i0]; omega
        have s2 : m - i0 = n := by dsimp [i0]; omega
        rw [s1, s2]
        exact abs_u1_right hn (by omega) hi0_le
      · intro x hx hxm1 hx0
        have hmx : m - x ≠ n := by dsimp [i0] at hx0; omega
        have hno33 : ¬ (x = n - 4 ∧ m = 2 * n - 6) := fun h => hm2n6 h.2
        exact pairTerm_nonneg hx (by omega) hmx hno33

end Mo491563H3Helper

theorem OMA.solution : OMA.R_mo_491563_R1.H3 := by
  intro n hn m
  rw [Mo491563H3Helper.poly_diff_coeff]
  by_cases hm_gt : 2 * n + 3 ≤ m
  · rw [Mo491563H3Helper.deltaCoeff_eq_zero_of_gt hm_gt]
  by_cases hn_small : n ≤ 13
  · exact Mo491563H3Helper.small_cases_nonneg n (Finset.mem_Icc.mpr ⟨hn, hn_small⟩) m
      (Finset.mem_range.mpr (by omega))
  · rw [Mo491563H3Helper.deltaCoeff_eq_hCoeff_add]
    apply add_nonneg (Mo491563H3Helper.hCoeff_nonneg n (by omega) m)
    split_ifs
    · exact Mo491563H3Helper.hCoeff_nonneg n (by omega) (2 * n + 2 - m)
    · exact le_rfl
