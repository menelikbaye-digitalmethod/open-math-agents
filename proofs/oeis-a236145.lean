import OMAStatements.S_oeis_a236145
import Mathlib

namespace A236145
open OMA.S_oeis_a236145

lemma fib_ge (k : ℕ) : k ≤ Nat.fib (k + 2) := Nat.fib_add_two_strictMono.le_apply

lemma term_le (k : ℕ) : (1/2:ℝ) ^ Nat.fib (k+2) ≤ (1/2:ℝ)^k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (fib_ge k)

lemma summ : Summable (fun k : ℕ => (1/2:ℝ) ^ Nat.fib (k+2)) :=
  Summable.of_nonneg_of_le (fun k => by positivity) term_le summable_geometric_two

noncomputable def T (m : ℕ) : ℝ := ∑' k : ℕ, (1/2:ℝ) ^ Nat.fib (k+m+2)

lemma x_split (m : ℕ) : x = ∑ k ∈ Finset.range m, (1/2:ℝ) ^ Nat.fib (k+2) + T m := by
  unfold x T
  exact (Summable.sum_add_tsum_nat_add m summ).symm

lemma fib_shift (m k : ℕ) : Nat.fib (m+2) + k ≤ Nat.fib (k+m+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (k+1+m+2) = Nat.fib (k+m+1) + Nat.fib (k+m+2) := by
      rw [show k+1+m+2 = (k+m+1)+2 by ring, Nat.fib_add_two]
    have h2 : 0 < Nat.fib (k+m+1) := Nat.fib_pos.mpr (by omega)
    omega

lemma summ_shift (m : ℕ) : Summable (fun k : ℕ => (1/2:ℝ) ^ Nat.fib (k+m+2)) :=
  Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_trans (Nat.le_add_left k _) (fib_shift m k)))
    summable_geometric_two

lemma T_pos (m : ℕ) : 0 < T m := by
  have h : (1/2:ℝ) ^ Nat.fib (0+m+2) ≤ T m :=
    Summable.le_tsum (summ_shift m) 0 (fun j _ => by positivity)
  have : (0:ℝ) < (1/2:ℝ) ^ Nat.fib (0+m+2) := by positivity
  linarith

lemma T_le (m : ℕ) : T m ≤ 2 * (1/2:ℝ)^Nat.fib (m+2) := by
  have h1 : ∀ k, (1/2:ℝ) ^ Nat.fib (k+m+2) ≤ (1/2:ℝ)^Nat.fib (m+2) * (1/2:ℝ)^k := by
    intro k
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (fib_shift m k)
  have h2 : Summable (fun k : ℕ => (1/2:ℝ)^Nat.fib (m+2) * (1/2:ℝ)^k) :=
    summable_geometric_two.mul_left _
  have h3 := Summable.tsum_le_tsum h1 (summ_shift m) h2
  rw [tsum_mul_left, tsum_geometric_two] at h3
  unfold T; linarith

def W : ℕ → ℕ
  | 0 => 0
  | (k+1) => 2 ^ Nat.fib k * W k + 1

lemma W_succ (k : ℕ) : W (k+1) = 2 ^ Nat.fib k * W k + 1 := rfl

lemma psum (m : ℕ) :
    ∑ k ∈ Finset.range m, (1/2:ℝ) ^ Nat.fib (k+2) = (W m : ℝ) / 2 ^ Nat.fib (m+1) := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    have hf : Nat.fib (m+1+1) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
    rw [Finset.sum_range_succ, ih, hf, W_succ]
    push_cast
    simp only [one_div, inv_pow, pow_add]
    field_simp

lemma x_bounds : 0 < x ∧ x < 1 := by
  have h := x_split 3
  have h1 := T_pos 3
  have h2 := T_le 3
  have h3 : ∑ k ∈ Finset.range 3, (1/2:ℝ) ^ Nat.fib (k+2) = 7/8 := by
    norm_num [Finset.sum_range_succ]
  have h4 : (1/2:ℝ)^Nat.fib (3+2) = 1/32 := by norm_num
  rw [h3] at h
  rw [h4] at h2
  constructor <;> linarith

lemma W_lt (m : ℕ) : (W m : ℝ) < 2 ^ Nat.fib (m+1) := by
  have h := x_split m
  rw [psum] at h
  have h1 := T_pos m
  have h2 := x_bounds.2
  have hp : (0:ℝ) < 2 ^ Nat.fib (m+1) := by positivity
  have : (W m : ℝ) / 2 ^ Nat.fib (m+1) < 1 := by linarith
  rwa [div_lt_one hp] at this

lemma W_ge (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.fib (m+1) ≤ 2 * W m := by
  induction m, hm using Nat.le_induction with
  | base => simp [W]
  | succ m hm ih =>
    have hf : Nat.fib (m+1+1) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
    rw [hf, W_succ, pow_add]
    nlinarith [Nat.zero_le (2 ^ Nat.fib m)]

lemma x_irr : Irrational x := by
  rintro ⟨qq, hq⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = qq.den := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbdef]; exact qq.den_pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * b + 5 := ⟨_, rfl⟩
  have hx := x_split m
  rw [psum] at hx
  have hTp := T_pos m
  have hTl := T_le m
  have hfib : Nat.fib (m+2) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
  have hqq : (qq : ℝ) = (qq.num : ℝ) / (b : ℝ) := by rw [hbdef]; exact Rat.cast_def qq
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hpos1 : (0:ℝ) < 2 ^ Nat.fib m := by positivity
  have hpos2 : (0:ℝ) < 2 ^ Nat.fib (m+1) := by positivity
  have hT : T m = (qq.num:ℝ)/b - (W m : ℝ)/2^Nat.fib (m+1) := by
    rw [← hqq, hq]; linarith
  have hz : ((qq.num * 2 ^ Nat.fib (m+1) - b * W m : ℤ) : ℝ) = b * 2 ^ Nat.fib (m+1) * T m := by
    push_cast
    rw [hT]; field_simp
  have hzpos : (1:ℤ) ≤ (qq.num * 2 ^ Nat.fib (m+1) - b * W m : ℤ) := by
    have : (0:ℝ) < ((qq.num * 2 ^ Nat.fib (m+1) - b * W m : ℤ) : ℝ) := by rw [hz]; positivity
    have h0 : (0:ℤ) < (qq.num * 2 ^ Nat.fib (m+1) - b * W m : ℤ) := by exact_mod_cast this
    omega
  have hz1 : (1:ℝ) ≤ b * 2 ^ Nat.fib (m+1) * T m := by rw [← hz]; exact_mod_cast hzpos
  have hbig : (2 * b : ℝ) < 2 ^ Nat.fib m := by
    have h5 : m ≤ Nat.fib m := Nat.le_fib_self (by omega)
    have h6 : m < 2 ^ m := Nat.lt_two_pow_self
    have h7 : 2 ^ m ≤ 2 ^ Nat.fib m := Nat.pow_le_pow_right (by norm_num) h5
    have : 2 * b < 2 ^ Nat.fib m := by omega
    exact_mod_cast this
  rw [hfib, pow_add] at hTl
  have h8 : (b:ℝ) * 2 ^ Nat.fib (m+1) * T m ≤ 2 * b / 2 ^ Nat.fib m := by
    calc (b:ℝ) * 2 ^ Nat.fib (m+1) * T m
        ≤ (b:ℝ) * 2 ^ Nat.fib (m+1) * (2 * ((1/2:ℝ)^Nat.fib m * (1/2:ℝ)^Nat.fib (m+1))) := by
          gcongr
      _ = 2 * b / 2 ^ Nat.fib m := by
          simp only [one_div, inv_pow]; field_simp
  have h9 : 2 * (b:ℝ) / 2 ^ Nat.fib m < 1 := by rw [div_lt_one hpos1]; exact hbig
  linarith

lemma r_irr : ∀ k, Irrational (r k)
  | 0 => x_irr
  | k+1 => by
    have h := r_irr k
    show Irrational (r k - ⌊r k⌋)⁻¹
    exact (h.sub_intCast ⌊r k⌋).inv

lemma fr_pos (k : ℕ) : 0 < Int.fract (r k) := Int.fract_pos.mpr ((r_irr k).ne_int _)

lemma r_gt_one (k : ℕ) : 1 < r (k+1) := by
  show 1 < (Int.fract (r k))⁻¹
  exact (one_lt_inv₀ (fr_pos k)).mpr (Int.fract_lt_one _)

lemma c_ge_one (k : ℕ) : 1 ≤ c (k+1) := by
  unfold c; exact Int.le_floor.mpr (by exact_mod_cast (r_gt_one k).le)

lemma c_le_r (k : ℕ) : (c k : ℝ) ≤ r k := Int.floor_le _

lemma rc_pos (k : ℕ) : 0 < r k - c k := by
  have h := fr_pos k
  rw [← Int.self_sub_floor] at h
  exact h

lemma r_eq (k : ℕ) : r (k+1) * (r k - c k) = 1 := by
  have h := fr_pos k
  show (Int.fract (r k))⁻¹ * (r k - ⌊r k⌋) = 1
  rw [Int.self_sub_floor]
  exact inv_mul_cancel₀ h.ne'

noncomputable def q : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (k+2) => c (k+1) * q (k+1) + q k

noncomputable def p : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | (k+2) => c (k+1) * p (k+1) + p k

noncomputable def d : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | (k+2) => d k - c (k+1) * d (k+1)

lemma q_succ2 (k : ℕ) : q (k+2) = c (k+1) * q (k+1) + q k := by rw [q]
lemma p_succ2 (k : ℕ) : p (k+2) = c (k+1) * p (k+1) + p k := by rw [p]
lemma d_succ2 (k : ℕ) : d (k+2) = d k - c (k+1) * d (k+1) := by rw [d]
lemma q_zero : q 0 = 0 := by rw [q]
lemma q_one : q 1 = 1 := by rw [q]
lemma p_zero : p 0 = 1 := by rw [p]
lemma p_one : p 1 = 0 := by rw [p]
lemma d_zero : d 0 = 1 := by rw [d]
lemma d_one : d 1 = x := by rw [d]

lemma d_main : ∀ k, 0 < d k ∧ 0 < d (k+1) ∧ d (k+1) * r (k+1) = d k
  | 0 => by
    refine ⟨by rw [d_zero]; norm_num, by rw [d_one]; exact x_bounds.1, ?_⟩
    rw [d_one, d_zero]
    show x * (Int.fract x)⁻¹ = 1
    rw [Int.fract_eq_self.mpr ⟨x_bounds.1.le, x_bounds.2⟩]
    exact mul_inv_cancel₀ x_bounds.1.ne'
  | k+1 => by
    obtain ⟨h0, h1, h2⟩ := d_main k
    have hd : d (k+2) = d (k+1) * (r (k+1) - c (k+1)) := by rw [d_succ2, ← h2]; ring
    have hf := rc_pos (k+1)
    refine ⟨h1, ?_, ?_⟩
    · rw [hd]; exact mul_pos h1 hf
    · have h3 := r_eq (k+1)
      rw [hd]
      calc d (k+1) * (r (k+1) - c (k+1)) * r (k+1+1)
          = d (k+1) * (r (k+1+1) * (r (k+1) - c (k+1))) := by ring
        _ = d (k+1) := by rw [h3, mul_one]

lemma d_pos (k : ℕ) : 0 < d k := (d_main k).1
lemma d_r (k : ℕ) : d (k+1) * r (k+1) = d k := (d_main k).2.2

lemma q_nonneg : ∀ k, 0 ≤ q k ∧ 1 ≤ q (k+1)
  | 0 => by rw [q_zero, q_one]; norm_num
  | k+1 => by
    obtain ⟨h0, h1⟩ := q_nonneg k
    refine ⟨by linarith, ?_⟩
    rw [q_succ2]; nlinarith [c_ge_one k]

lemma q_le_succ (k : ℕ) : q (k+1) ≤ q (k+2) := by
  rw [q_succ2]; nlinarith [c_ge_one k, (q_nonneg k).1, (q_nonneg k).2]

lemma q_lt_succ (k : ℕ) : q (k+2) < q (k+3) := by
  rw [q_succ2 (k+1)]
  nlinarith [c_ge_one (k+1), (q_nonneg (k+1)).1, (q_nonneg (k+1)).2, (q_nonneg k).2]

lemma q_mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : q i ≤ q j := by
  induction j, h using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
    exact le_trans ih (q_le_succ j')

lemma q_strict {i j : ℕ} (hi : 2 ≤ i) (h : i < j) : q i < q j := by
  have h' : i + 1 ≤ j := h
  induction j, h' using Nat.le_induction with
  | base =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i'+2 := ⟨i-2, by omega⟩
    exact q_lt_succ i'
  | succ j hj ih =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j'+2 := ⟨j-2, by omega⟩
    exact lt_trans (ih (by omega)) (q_lt_succ j')

lemma q_ge : ∀ k : ℕ, (k:ℤ) ≤ q (k+1)
  | 0 => by rw [q_one]; norm_num
  | 1 => by have := (q_nonneg 1).2; simpa using this
  | k+2 => by
    have h1 := q_ge (k+1)
    have h2 := q_lt_succ k
    push_cast at h1 ⊢
    linarith

lemma det_pq : ∀ k, p (k+1) * q k - p k * q (k+1) = (-1)^(k+1)
  | 0 => by rw [p_one, p_zero, q_zero, q_one]; norm_num
  | k+1 => by
    have h := det_pq k
    rw [p_succ2, q_succ2, pow_succ]
    linear_combination -h

lemma d_eq : ∀ k, d k = (-1)^(k+1) * (x * q k - p k) ∧ d (k+1) = (-1)^(k+2) * (x * q (k+1) - p (k+1))
  | 0 => by rw [d_zero, d_one, p_zero, p_one, q_zero, q_one]; norm_num
  | k+1 => by
    obtain ⟨h0, h1⟩ := d_eq k
    refine ⟨h1, ?_⟩
    rw [d_succ2, h0, h1, q_succ2, p_succ2]; push_cast; ring

lemma d_bez : ∀ k, (q (k+1) : ℝ) * d k + q k * d (k+1) = 1
  | 0 => by rw [d_zero, d_one, q_zero, q_one]; norm_num
  | k+1 => by
    have h := d_bez k
    rw [q_succ2, d_succ2]; push_cast; linear_combination h

lemma ba_aux (s a w Q qk qk1 : ℤ) (hs : s = 1 ∨ s = -1) (hQ0 : 0 < Q) (hQ : Q < qk1)
    (hqk : 1 ≤ qk) (hw : w ≠ 0) (hi : a * qk + w * qk1 = -s * Q) :
    (1 ≤ w ∧ a ≤ -1) ∨ (w ≤ -1 ∧ 1 ≤ a) := by
  rcases hs with rfl | rfl
  · rcases lt_or_gt_of_ne hw with h | h
    · right
      refine ⟨by omega, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -w - 1) (by omega : (0:ℤ) ≤ qk1),
        mul_nonneg (by omega : (0:ℤ) ≤ 1 - a) (by omega : (0:ℤ) ≤ qk - 1)]
    · left
      refine ⟨by omega, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ w - 1) (by omega : (0:ℤ) ≤ qk1),
        mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ qk)]
  · rcases lt_or_gt_of_ne hw with h | h
    · right
      refine ⟨by omega, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -w - 1) (by omega : (0:ℤ) ≤ qk1),
        mul_nonneg (by omega : (0:ℤ) ≤ 1 - a) (by omega : (0:ℤ) ≤ qk - 1)]
    · left
      refine ⟨by omega, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ w - 1) (by omega : (0:ℤ) ≤ qk1),
        mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ qk)]

lemma ba (k : ℕ) (hk : 1 ≤ k) (P Q : ℤ) (hQ0 : 0 < Q) (hQ : Q < q (k+1))
    (hw : Q * p k - P * q k ≠ 0) : d k ≤ |x * Q - P| := by
  have hdet := det_pq k
  obtain ⟨hd0, hd1⟩ := d_eq k
  have hqk : 1 ≤ q k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    exact (q_nonneg j).2
  obtain ⟨s, hs, hsdef⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (-1:ℤ)^(k+1) = s :=
    ⟨_, neg_one_pow_eq_or ℤ (k+1), rfl⟩
  have hsR : (-1:ℝ)^(k+1) = (s:ℝ) := by rw [← hsdef]; push_cast; rfl
  have hs2 : (s:ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hsdef] at hdet
  rw [hsR] at hd0
  rw [pow_succ, hsR] at hd1
  have hi : (P * q (k+1) - Q * p (k+1)) * q k + (Q * p k - P * q k) * q (k+1) = -s * Q := by
    linear_combination (-Q) * hdet
  have hdetR : (p (k+1) : ℝ) * q k - p k * q (k+1) = s := by exact_mod_cast hdet
  have hr : x * Q - P = -((P * q (k+1) - Q * p (k+1) : ℤ) : ℝ) * d k
      + ((Q * p k - P * q k : ℤ) : ℝ) * d (k+1) := by
    rw [hd0, hd1]; push_cast
    linear_combination (-(x * Q - P)) * hs2 + (-(s:ℝ) * (x * Q - P)) * hdetR
  have hdk := d_pos k
  have hdk1 := d_pos (k+1)
  rcases ba_aux s _ _ Q (q k) (q (k+1)) hs hQ0 hQ hqk hw hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1r : (1:ℝ) ≤ ((Q * p k - P * q k : ℤ) : ℝ) := by exact_mod_cast h1
    have h2r : ((P * q (k+1) - Q * p (k+1) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h2
    have : d k ≤ x * Q - P := by
      rw [hr]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -((P * q (k+1) - Q * p (k+1) : ℤ) : ℝ) - 1) hdk.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ ((Q * p k - P * q k : ℤ) : ℝ)) hdk1.le]
    exact le_trans this (le_abs_self _)
  · have h1r : ((Q * p k - P * q k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
    have h2r : (1:ℝ) ≤ ((P * q (k+1) - Q * p (k+1) : ℤ) : ℝ) := by exact_mod_cast h2
    have : d k ≤ -(x * Q - P) := by
      rw [hr]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ ((P * q (k+1) - Q * p (k+1) : ℤ) : ℝ) - 1) hdk.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ -((Q * p k - P * q k : ℤ) : ℝ)) hdk1.le]
    exact le_trans this (neg_le_abs _)

lemma abs_e (k : ℕ) : |x * q k - p k| = d k := by
  have h := (d_eq k).1
  have hp := d_pos k
  rcases neg_one_pow_eq_or ℝ (k+1) with h1 | h1 <;> rw [h1] at h
  · have e : x * q k - p k = d k := by linarith
    rw [e]; exact abs_of_pos hp
  · have e : x * q k - p k = -d k := by linarith
    rw [e, abs_neg]; exact abs_of_pos hp

lemma key (k : ℕ) (P Q : ℤ) (hQ : 0 ≤ Q) :
    |((Q * p k - P * q k : ℤ) : ℝ)| ≤ q k * |x * Q - P| + Q * d k := by
  have hq : (0:ℝ) ≤ q k := by
    have : 0 ≤ q k := (q_nonneg k).1
    exact_mod_cast this
  have hQr : (0:ℝ) ≤ Q := by exact_mod_cast hQ
  have e : ((Q * p k - P * q k : ℤ) : ℝ) = q k * (x * Q - P) - Q * (x * q k - p k) := by
    push_cast; ring
  rw [e, ← abs_e k]
  calc |(q k : ℝ) * (x * Q - P) - Q * (x * q k - p k)|
      ≤ |(q k : ℝ) * (x * Q - P)| + |(Q:ℝ) * (x * q k - p k)| := abs_sub _ _
    _ = q k * |x * Q - P| + Q * |x * q k - p k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hQr]

theorem ident (P Q : ℤ) (hQ : 1 ≤ Q) (hcop : IsCoprime P Q) (h : |x * Q - P| * (2 * Q) < 1) :
    ∃ k, 1 ≤ k ∧ q k = Q ∧ p k = P := by
  classical
  have hex : ∃ k, Q < q (k+1) := by
    refine ⟨Q.toNat + 1, ?_⟩
    have h1 := q_ge (Q.toNat+1)
    have h2 := Int.self_le_toNat Q
    push_cast at h1
    linarith
  have hk0 : Q < q (Nat.find hex + 1) := Nat.find_spec hex
  have hk0ne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk0
    rw [show (0:ℕ)+1 = 1 from rfl, q_one] at hk0
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0ne
  have hmin : ¬ Q < q (j+1) := Nat.find_min hex (by omega)
  rw [hj] at hk0
  push Not at hmin
  have hq1 := (q_nonneg j).2
  by_cases hw : Q * p (j+1) - P * q (j+1) = 0
  · have hdvd : Q ∣ q (j+1) * P := ⟨p (j+1), by linarith⟩
    have hd2 : Q ∣ q (j+1) := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle : Q ≤ q (j+1) := Int.le_of_dvd (by linarith) hd2
    have heq : q (j+1) = Q := le_antisymm hmin hle
    refine ⟨j+1, by omega, heq, ?_⟩
    rw [heq] at hw
    have h3 : Q * (p (j+1) - P) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h1 | h1
    · omega
    · linarith
  · exfalso
    have hba := ba (j+1) (by omega) P Q (by linarith) hk0 hw
    have hkey := key (j+1) P Q (by linarith)
    have hw1 : (1:ℝ) ≤ |((Q * p (j+1) - P * q (j+1) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw
    have hqk : (q (j+1) : ℝ) ≤ Q := by exact_mod_cast hmin
    have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have hE := abs_nonneg (x * Q - P)
    nlinarith [mul_le_mul_of_nonneg_right hqk hE,
      mul_le_mul_of_nonneg_left hba (by linarith : (0:ℝ) ≤ Q)]

theorem landmark (P Q P' Q' V : ℤ) (hQ' : 0 < Q') (hQQ : Q' < Q)
    (hdet : P * Q' - P' * Q = -1) (hV : 2 ≤ V)
    (he : 0 < x * Q - P) (hU : ((V:ℝ) * Q + Q') * (x * Q - P) ≤ 1)
    (hL : 1 < (((V:ℝ) + 1) * Q + Q') * (x * Q - P)) :
    ∃ m, 2 ≤ m ∧ q m = Q ∧ p m = P ∧ c m = V := by
  have hcop : IsCoprime P Q := ⟨-Q', P', by linarith⟩
  have hQr : (0:ℝ) < Q := by exact_mod_cast (by linarith : (0:ℤ) < Q)
  have hQ'r : (0:ℝ) < Q' := by exact_mod_cast hQ'
  have hVr : (2:ℝ) ≤ V := by exact_mod_cast hV
  have hQe := mul_pos hQr he
  have hleg : |x * Q - P| * (2 * Q) < 1 := by
    rw [abs_of_pos he]
    nlinarith [mul_pos hQ'r he, mul_nonneg (by linarith : (0:ℝ) ≤ V - 2) hQe.le]
  obtain ⟨k, hk1, hqk, hpk⟩ := ident P Q (by linarith) hcop hleg
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hd := (d_eq j).2
  rw [hqk, hpk] at hd
  have hdp := d_pos (j+1)
  have hsgn : (-1:ℝ)^(j+2) = 1 := by
    rcases neg_one_pow_eq_or ℝ (j+2) with h | h
    · exact h
    · rw [h] at hd; linarith
  have hsgnZ : (-1:ℤ)^(j+1) = -1 := by
    have h1 : (-1:ℝ)^(j+1) = -1 := by
      have h2 := hsgn
      rw [pow_succ] at h2; linarith
    exact_mod_cast h1
  have hD := det_pq j
  rw [hqk, hpk, hsgnZ] at hD
  have hdvd : Q ∣ (q j - Q') * P := ⟨p j - P', by linarith⟩
  have hd2 : Q ∣ q j - Q' := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hqj0 := (q_nonneg j).1
  have hqjle : q j ≤ Q := by
    rw [← hqk]
    cases j with
    | zero => rw [q_zero]; exact (q_nonneg 0).2.trans' (by norm_num)
    | succ i => exact q_le_succ i
  have hz : q j - Q' = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; constructor <;> linarith)
  have hqj : q j = Q' := by linarith
  have hj1 : 1 ≤ j := by
    by_contra hc
    have h0 : j = 0 := by omega
    subst h0
    rw [q_zero] at hqj; omega
  have hbez := d_bez j
  rw [hqk, hqj, hd, hsgn, one_mul] at hbez
  have hdr := d_r j
  rw [hd, hsgn, one_mul] at hdr
  refine ⟨j+1, by omega, hqk, hpk, ?_⟩
  have h1 : (Q:ℝ) * (x * Q - P) * r (j+1) = 1 - Q' * (x * Q - P) := by
    rw [mul_assoc, hdr]; linarith
  unfold c
  rw [Int.floor_eq_iff]
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hQe]
  · by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hQe.le]

theorem between (P Q : ℤ) (hQ : 1 ≤ Q) (hcop : IsCoprime P Q)
    (hE : |x * Q - P| * (2 * Q) ≤ 1) (j : ℕ) (hj : 1 ≤ j) (hlt : q j < Q) :
    (c j : ℝ) * q j ≤ 2 * Q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  have hq1 := (q_nonneg i).2
  have hw : Q * p (i+1) - P * q (i+1) ≠ 0 := by
    intro hw
    have hdvd : Q ∣ q (i+1) * P := ⟨p (i+1), by linarith⟩
    have := Int.le_of_dvd (by linarith) (hcop.symm.dvd_of_dvd_mul_right hdvd)
    linarith
  have hkey := key (i+1) P Q (by linarith)
  have hw1 : (1:ℝ) ≤ |((Q * p (i+1) - P * q (i+1) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw
  have hbez := d_bez i
  have hdr := d_r i
  have hcr := c_le_r (i+1)
  have hd0 := d_pos i
  have hd1 := d_pos (i+1)
  have hqi : (0:ℝ) ≤ q i := by exact_mod_cast (q_nonneg i).1
  have hq1r : (1:ℝ) ≤ q (i+1) := by exact_mod_cast hq1
  have hltr : (q (i+1):ℝ) < Q := by exact_mod_cast hlt
  have hEn := abs_nonneg (x * Q - P)
  have h1 : (1:ℝ) ≤ 2 * (Q * d (i+1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hltr.le hEn]
  have h2 : (c (i+1) : ℝ) * d (i+1) ≤ d i := by
    rw [← hdr]; nlinarith
  have h3 : (c (i+1) : ℝ) * q (i+1) * d (i+1) ≤ 1 := by
    nlinarith [mul_nonneg hqi hd1.le, mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ q (i+1))]
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_right hc hd1]


def cI (t : ℕ) : ℤ := 2 ^ Nat.fib t
def cJ (t : ℕ) : ℤ := 2 ^ Nat.fib (t+1)
def cK (t : ℕ) : ℤ := 2 ^ Nat.fib (t+2)
def cH (t : ℕ) : ℤ := 2 ^ Nat.fib (t+3)
def cG (t : ℕ) : ℤ := 2 ^ Nat.fib (t+4)
def cA (t : ℕ) : ℤ := 2 ^ Nat.fib (t+5)
def cB (t : ℕ) : ℤ := 2 ^ Nat.fib (t+6)
def cM (t : ℕ) : ℤ := W (t+1)
def cN (t : ℕ) : ℤ := W (t+3)
def cD (t : ℕ) : ℤ := cA t * cB t + cB t - 1
def cQ (t : ℕ) : ℤ := cG t * cD t
def cP (t : ℕ) : ℤ := cN t * cD t + cG t * cB t + cB t + cG t ^ 2 + 2 * cG t
def cQ' (t : ℕ) : ℤ := (cN t - cK t ^ 2 - 1) * cD t - (cA t + cB t - 1)
def cV (t : ℕ) : ℤ := cH t * cA t - cH t - 1
def Pp (I J M : ℤ) : ℤ :=
  -I^9*J^14*M - I^9*J^13 + I^8*J^14*M^2 + 2*I^8*J^13*M + I^7*J^12*M + I^7*J^11 - I^7*J^10 + I^6*J^10*M - I^6*J^9*M + I^6*J^9 - I^6*J^8 + I^5*J^9*M^2 + 2*I^5*J^8*M - I^5*J^7 + I^4*J^7*M + I^4*J^6 - I^4*J^5 + I^3*J^5*M - I^3*J^5 + I^3*J^4 - I^2*J^4*M - 2*I^2*J^3 - 2*I^2*J^2 + 2*I*J^2*M - I*J^2 + I*J*M + 2*I*J + I - J*M^2 - 2*M - 2
def cP' (t : ℕ) : ℤ := Pp (cI t) (cJ t) (cM t)

lemma two_fib (n : ℕ) : (2:ℤ) ^ Nat.fib (n+2) = 2 ^ Nat.fib n * 2 ^ Nat.fib (n+1) := by
  rw [Nat.fib_add_two, pow_add]

lemma rK (t : ℕ) : cK t = cI t * cJ t := two_fib t
lemma rH (t : ℕ) : cH t = cJ t * cK t := two_fib (t+1)
lemma rG (t : ℕ) : cG t = cK t * cH t := two_fib (t+2)
lemma rA (t : ℕ) : cA t = cH t * cG t := two_fib (t+3)
lemma rB (t : ℕ) : cB t = cG t * cA t := two_fib (t+4)

lemma rN (t : ℕ) : cN t = cK t * (cJ t * cM t + 1) + 1 := by
  have h1 : W (t+3) = 2 ^ Nat.fib (t+2) * W (t+2) + 1 := rfl
  have h2 : W (t+2) = 2 ^ Nat.fib (t+1) * W (t+1) + 1 := rfl
  unfold cN cK cJ cM
  rw [h1, h2]; push_cast; ring

lemma cA_pos (t : ℕ) : 0 < cA t := by unfold cA; positivity
lemma cB_pos (t : ℕ) : 0 < cB t := by unfold cB; positivity
lemma cG_pos (t : ℕ) : 0 < cG t := by unfold cG; positivity
lemma cB_ge (t : ℕ) : 1 ≤ cB t := by unfold cB; exact one_le_pow₀ (by norm_num)

set_option maxHeartbeats 4000000 in
lemma det_abs (I J M K H G A B N D : ℤ) (hK : K = I*J) (hH : H = J*K) (hG : G = K*H)
    (hA : A = H*G) (hB : B = G*A) (hN : N = K*(J*M+1)+1) (hD : D = A*B+B-1) :
    (N*D + G*B + B + G^2 + 2*G) * ((N - K^2 - 1)*D - (A+B-1)) - Pp I J M * (G*D) = -1 := by
  subst hK hH hG hA hB hN hD
  unfold Pp
  ring

lemma det_t (t : ℕ) : cP t * cQ' t - cP' t * cQ t = -1 :=
  det_abs (cI t) (cJ t) (cM t) (cK t) (cH t) (cG t) (cA t) (cB t) (cN t) (cD t)
    (rK t) (rH t) (rG t) (rA t) (rB t) (rN t) rfl

lemma pos_facts (t : ℕ) (ht : 1 ≤ t) : 2 ≤ cI t ∧ 2 ≤ cJ t := by
  unfold cI cJ
  have h1 : 1 ≤ Nat.fib t := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (t+1) := Nat.fib_pos.mpr (by omega)
  constructor
  · calc (2:ℤ) = 2^1 := by norm_num
      _ ≤ 2^Nat.fib t := pow_le_pow_right₀ (by norm_num) h1
  · calc (2:ℤ) = 2^1 := by norm_num
      _ ≤ 2^Nat.fib (t+1) := pow_le_pow_right₀ (by norm_num) h2

lemma sizes (t : ℕ) (ht : 1 ≤ t) : 4 ≤ cK t ∧ 8 ≤ cH t ∧ 32 ≤ cG t ∧ cH t ≤ cG t := by
  obtain ⟨hI, hJ⟩ := pos_facts t ht
  have hK := rK t
  have hH := rH t
  have hG := rG t
  have k4 : 4 ≤ cK t := by rw [hK]; nlinarith
  have h8 : 8 ≤ cH t := by rw [hH]; nlinarith
  have g32 : 32 ≤ cG t := by rw [hG]; nlinarith
  exact ⟨k4, h8, g32, by rw [hG]; nlinarith⟩

lemma N_bounds (t : ℕ) (ht : 1 ≤ t) :
    cH t + 2 ≤ cN t - cK t^2 - 1 ∧ cN t - cK t^2 - 1 ≤ cG t := by
  constructor
  · rcases Nat.eq_or_lt_of_le ht with h | h
    · subst h
      have hW : W (1+3) = 29 := by decide
      have hN : cN 1 = 29 := by unfold cN; exact_mod_cast hW
      have hK : cK 1 = 4 := by norm_num [cK]
      have hH : cH 1 = 8 := by norm_num [cH]
      rw [hN, hK, hH]; norm_num
    · have hW := W_ge (t+3) (by omega)
      have hW' : cG t ≤ 2 * cN t := by unfold cG cN; exact_mod_cast hW
      obtain ⟨hI, _⟩ := pos_facts t ht
      have hJ : 4 ≤ cJ t := by
        unfold cJ
        have h3 : Nat.fib 3 ≤ Nat.fib (t+1) := Nat.fib_mono (by omega)
        have h4 : 2 ≤ Nat.fib (t+1) := by
          have : Nat.fib 3 = 2 := by decide
          omega
        calc (4:ℤ) = 2^2 := by norm_num
          _ ≤ 2^Nat.fib (t+1) := pow_le_pow_right₀ (by norm_num) h4
      have hK := rK t
      have hH := rH t
      have hG := rG t
      have k8 : 8 ≤ cK t := by rw [hK]; nlinarith
      have e : cG t = cJ t * cK t ^ 2 := by rw [hG, hH]; ring
      have p1 : 0 ≤ (cJ t - 4) * cK t^2 := mul_nonneg (by linarith) (sq_nonneg _)
      have p2 : 0 ≤ (cK t - 8) * (cJ t * cK t) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      have p3 : 32 ≤ cJ t * cK t := by nlinarith
      rw [hH]
      nlinarith
  · have h := W_lt (t+3)
    have h' : cN t < cG t := by unfold cN cG; exact_mod_cast h
    nlinarith [sq_nonneg (cK t)]

set_option maxHeartbeats 1000000 in
lemma ineq_abs (G H A B N' D : ℤ) (hA : A = H*G) (hB : B = G*A) (hD : D = A*B+B-1)
    (hG : 2 ≤ G) (hH : 8 ≤ H) (hN1 : H + 2 ≤ N') (hN2 : N' ≤ G) :
    0 < N'*D - (A+B-1) ∧ N'*D - (A+B-1) < G*D ∧ 2 ≤ H*A - H - 1 ∧
    A^2*B^3 ≤ ((H*A - H - 1 + 1)*(G*D) + (N'*D - (A+B-1))) * ((B-1)*G) ∧
    ((H*A - H - 1)*(G*D) + (N'*D - (A+B-1))) * ((B-1)*G*A*B^2 + 2*(G*D)) ≤ A^3*B^5 := by
  have hA16 : 16 ≤ A := by rw [hA]; nlinarith
  have hAH : H ≤ A := by rw [hA]; nlinarith
  have hB2 : 2*A ≤ B := by rw [hB]; nlinarith
  have hBG : G ≤ B := by rw [hB]; nlinarith
  have hBH : H + 1 ≤ B := by linarith
  have hABpos : 0 < A*B := mul_pos (by linarith) (by linarith)
  have hABA : A < A*B := by nlinarith
  have hD0 : 0 < D := by rw [hD]; linarith
  have hV : 2 ≤ H*A - H - 1 := by nlinarith
  have o1 : 0 < N'*D - (A+B-1) := by
    have h1 : D ≤ N'*D := by nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N' - 1) hD0.le]
    have h2 : A + B - 1 < D := by rw [hD]; linarith
    linarith
  have o2 : N'*D - (A+B-1) < G*D := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ G - N') hD0.le]
  have keyL : ((H*A - H - 1 + 1)*(G*D) + (N'*D - (A+B-1))) * (B-1) - A^3*B^2
      = (N'-H-2)*D*(B-1) + (B-1-H)*(B-1) + A*(B*(B-1) - A^2) := by
    rw [hD, hB, hA]; ring
  have c1 : 0 ≤ (N'-H-2)*D*(B-1) :=
    mul_nonneg (mul_nonneg (by linarith) hD0.le) (by linarith)
  have c2 : 0 ≤ (B-1-H)*(B-1) := mul_nonneg (by linarith) (by linarith)
  have hBB : A^2 ≤ B*(B-1) := by nlinarith
  have c3 : 0 ≤ A*(B*(B-1) - A^2) := mul_nonneg (by linarith) (by linarith)
  have hLo1 : A^3*B^2 ≤ ((H*A - H - 1 + 1)*(G*D) + (N'*D - (A+B-1))) * (B-1) := by linarith
  have e : A^2*B^3 = A^3*B^2*G := by rw [hB]; ring
  have o4 : A^2*B^3 ≤ ((H*A - H - 1 + 1)*(G*D) + (N'*D - (A+B-1))) * ((B-1)*G) := by
    calc A^2*B^3 = A^3*B^2*G := e
      _ ≤ ((H*A - H - 1 + 1)*(G*D) + (N'*D - (A+B-1))) * (B-1) * G :=
          mul_le_mul_of_nonneg_right hLo1 (by linarith)
      _ = ((H*A - H - 1 + 1)*(G*D) + (N'*D - (A+B-1))) * ((B-1)*G) := by ring
  have keyU : A^3*B - ((H*A - H - 1)*(G*D) + (N'*D - (A+B-1)))
      = (G - N')*D + (G^3*H^2 + G^2*H^2 + G^2*H - 1) := by
    rw [hD, hB, hA]; ring
  have hG3 : 0 ≤ G^3*H^2 := mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg H)
  have hG2 : 0 ≤ G^2*H^2 := mul_nonneg (sq_nonneg G) (sq_nonneg H)
  have hG1 : 1 ≤ G^2*H := by nlinarith [sq_nonneg (G - 1)]
  have hY1 : (H*A - H - 1)*(G*D) + (N'*D - (A+B-1)) ≤ A^3*B := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ G - N') hD0.le]
  have hY0 : 0 ≤ (H*A - H - 1)*(G*D) + (N'*D - (A+B-1)) := by
    have h1 : 0 ≤ (H*A - H - 1)*(G*D) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hD0.le)
    linarith
  have keyZ : B^4 - ((B-1)*G*A*B^2 + 2*(G*D)) = B^2*(B-4) + 2*B*(B-G) + 2*G := by
    rw [hD, hB, hA]; ring
  have hZ1 : (B-1)*G*A*B^2 + 2*(G*D) ≤ B^4 := by
    have z1 : 0 ≤ B^2*(B-4) := mul_nonneg (sq_nonneg B) (by linarith)
    have z2 : 0 ≤ 2*B*(B-G) := mul_nonneg (by linarith) (by linarith)
    linarith [keyZ, z1, z2]
  have hZ0 : 0 ≤ (B-1)*G*A*B^2 + 2*(G*D) := by
    have h1 : 0 ≤ (B-1)*G*A*B^2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (sq_nonneg B)
    have h2 : 0 ≤ G*D := mul_nonneg (by linarith) hD0.le
    linarith
  have hA3B : 0 ≤ A^3*B := mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  have o5 : ((H*A - H - 1)*(G*D) + (N'*D - (A+B-1))) * ((B-1)*G*A*B^2 + 2*(G*D)) ≤ A^3*B^5 := by
    calc ((H*A - H - 1)*(G*D) + (N'*D - (A+B-1))) * ((B-1)*G*A*B^2 + 2*(G*D))
        ≤ (A^3*B) * B^4 := mul_le_mul hY1 hZ1 hZ0 hA3B
      _ = A^3*B^5 := by ring
  exact ⟨o1, o2, hV, o4, o5⟩

set_option maxHeartbeats 1000000 in
lemma gap_abs (G H A B D : ℤ) (hA : A = H*G) (hB : B = G*A) (hD : D = A*B+B-1)
    (hG : 2 ≤ G) (hH : 8 ≤ H) (hHG : H ≤ G) :
    2*(A*(B*(A*B) + A*B - 1)) < (H*A - H - 1 + 1) * ((H*A - H - 1) * (G*D)) ∧
    G*D < A*(B*(A*B) + A*B - 1) ∧ H*A - H - 1 < G*B - G - 1 := by
  have hA16 : 16 ≤ A := by rw [hA]; nlinarith
  have hAG : G ≤ A := by rw [hA]; nlinarith
  have hB2 : 2*A ≤ B := by rw [hB]; nlinarith
  have hD0 : G*D - B^2 = G*(B-1) := by rw [hD, hB]; ring
  have u1 : 4*A ≤ H*A - H := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ H - 8) (by linarith : (0:ℤ) ≤ A - 1)]
  have u2 : A ≤ H*A - H - 1 := by linarith
  have u3 : B^2 ≤ G*D := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ G) (by linarith : (0:ℤ) ≤ B - 1)]
  have hAB : 0 ≤ A * B^2 := mul_nonneg (by linarith) (sq_nonneg B)
  have m1 : A * B^2 ≤ (H*A - H - 1) * (G*D) := mul_le_mul u2 u3 (sq_nonneg B) (by linarith)
  have m2 : 4*A*(A*B^2) ≤ (H*A - H - 1 + 1) * ((H*A - H - 1) * (G*D)) :=
    mul_le_mul (by linarith) m1 hAB (by linarith)
  have m3 : 0 ≤ A^2*B*(B-1) :=
    mul_nonneg (mul_nonneg (sq_nonneg A) (by linarith)) (by linarith)
  refine ⟨by nlinarith, ?_, ?_⟩
  · have hAB1 : 1 < A*B := by nlinarith
    have t1 : B * 1 < B * (A * B) := mul_lt_mul_of_pos_left hAB1 (by linarith)
    have hD' : D < B*(A*B) + A*B - 1 := by rw [hD]; linarith
    have hDpos : 0 ≤ D := by rw [hD]; nlinarith
    calc G*D ≤ A*D := mul_le_mul_of_nonneg_right hAG hDpos
      _ < A*(B*(A*B) + A*B - 1) := mul_lt_mul_of_pos_left hD' (by linarith)
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ G - H) (by linarith : (0:ℤ) ≤ B - 1),
      mul_pos (by linarith : (0:ℤ) < H) (by linarith : (0:ℤ) < B - A)]

lemma gap (t : ℕ) (ht : 1 ≤ t) :
    2 * cQ (t+1) < (cV t + 1) * (cV t * cQ t) ∧ cQ t < cQ (t+1) ∧ cV t < cV (t+1) := by
  obtain ⟨hK4, hH8, hG32, hHG⟩ := sizes t ht
  have e1 : cG (t+1) = cA t := rfl
  have e2 : cA (t+1) = cB t := rfl
  have e3 : cB (t+1) = cA t * cB t := two_fib (t+5)
  have e4 : cH (t+1) = cG t := rfl
  have eQ : cQ (t+1) = cA t * (cB t * (cA t * cB t) + cA t * cB t - 1) := by
    unfold cQ cD; rw [e1, e2, e3]
  have eV : cV (t+1) = cG t * cB t - cG t - 1 := by
    unfold cV; rw [e4, e2]
  obtain ⟨g1, g2, g3⟩ := gap_abs (cG t) (cH t) (cA t) (cB t) (cD t) (rA t) (rB t) rfl
    (by linarith) hH8 hHG
  rw [eQ, eV]
  exact ⟨g1, g2, g3⟩

lemma pow_facts (t : ℕ) : (2:ℤ)^Nat.fib (t+9) = cA t^2 * cB t^3 ∧
    (2:ℤ)^Nat.fib (t+10) = cA t^3 * cB t^5 := by
  have f7 : (2:ℤ)^Nat.fib (t+7) = cA t * cB t := two_fib (t+5)
  have f8 : (2:ℤ)^Nat.fib (t+8) = cB t * 2^Nat.fib (t+7) := two_fib (t+6)
  have f9 : (2:ℤ)^Nat.fib (t+9) = 2^Nat.fib (t+7) * 2^Nat.fib (t+8) := two_fib (t+7)
  have f10 : (2:ℤ)^Nat.fib (t+10) = 2^Nat.fib (t+8) * 2^Nat.fib (t+9) := two_fib (t+8)
  constructor
  · rw [f9, f8, f7]; ring
  · rw [f10, f9, f8, f7]; ring

lemma w8 (t : ℕ) : cQ t * (W (t+8) : ℤ) - cP t * (cA t^2 * cB t^3) = (cB t - 1) * cG t := by
  have h1 : W (t+8) = 2 ^ Nat.fib (t+7) * W (t+7) + 1 := rfl
  have h2 : W (t+7) = 2 ^ Nat.fib (t+6) * W (t+6) + 1 := rfl
  have h3 : W (t+6) = 2 ^ Nat.fib (t+5) * W (t+5) + 1 := rfl
  have h4 : W (t+5) = 2 ^ Nat.fib (t+4) * W (t+4) + 1 := rfl
  have h5 : W (t+4) = 2 ^ Nat.fib (t+3) * W (t+3) + 1 := rfl
  have f7 : (2:ℤ)^Nat.fib (t+7) = cA t * cB t := two_fib (t+5)
  have e8 : (W (t+8) : ℤ)
      = cA t * cB t * (cB t * (cA t * (cG t * (cH t * cN t + 1) + 1) + 1) + 1) + 1 := by
    rw [h1, h2, h3, h4, h5]; push_cast; rw [f7]
    unfold cA cB cG cH cN; ring
  rw [e8]
  unfold cQ cP cD
  rw [rB t, rA t]
  ring

lemma e_formula (t : ℕ) : x * cQ t - cP t
    = (((cB t:ℝ) - 1) * cG t) / ((cA t:ℝ)^2 * (cB t:ℝ)^3) + cQ t * T (t+8) := by
  have hx := x_split (t+8)
  rw [psum] at hx
  have f9 : (2:ℝ)^Nat.fib (t+8+1) = (cA t:ℝ)^2 * (cB t:ℝ)^3 := by
    exact_mod_cast (pow_facts t).1
  have h1 : (0:ℝ) < cA t := by exact_mod_cast cA_pos t
  have h2 : (0:ℝ) < cB t := by exact_mod_cast cB_pos t
  have hw : (cQ t:ℝ) * (W (t+8):ℝ) - cP t * ((cA t:ℝ)^2 * (cB t:ℝ)^3)
      = ((cB t:ℝ) - 1) * cG t := by exact_mod_cast w8 t
  rw [hx, f9, ← hw]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma lm (t : ℕ) (ht : 1 ≤ t) :
    0 < cQ' t ∧ cQ' t < cQ t ∧ cP t * cQ' t - cP' t * cQ t = -1 ∧ 2 ≤ cV t ∧
    0 < x * cQ t - cP t ∧
    ((cV t:ℝ) * cQ t + cQ' t) * (x * cQ t - cP t) ≤ 1 ∧
    1 < (((cV t:ℝ) + 1) * cQ t + cQ' t) * (x * cQ t - cP t) := by
  obtain ⟨hK4, hH8, hG32, hHG⟩ := sizes t ht
  obtain ⟨hN1, hN2⟩ := N_bounds t ht
  obtain ⟨o1, o2, o3, o4, o5⟩ := ineq_abs (cG t) (cH t) (cA t) (cB t) (cN t - cK t^2 - 1)
    (cD t) (rA t) (rB t) rfl (by linarith) hH8 hN1 hN2
  have o1' : 0 < cQ' t := o1
  have o2' : cQ' t < cQ t := o2
  have o3' : 2 ≤ cV t := o3
  have o4' : cA t^2 * cB t^3 ≤ ((cV t + 1) * cQ t + cQ' t) * ((cB t - 1) * cG t) := o4
  have o5' : (cV t * cQ t + cQ' t) * ((cB t - 1) * cG t * cA t * cB t^2 + 2 * cQ t)
      ≤ cA t^3 * cB t^5 := o5
  have hdet := det_t t
  have hef := e_formula t
  have hTp := T_pos (t+8)
  have hTl := T_le (t+8)
  have hA : (0:ℝ) < cA t := by exact_mod_cast cA_pos t
  have hB : (0:ℝ) < cB t := by exact_mod_cast cB_pos t
  have hG : (0:ℝ) < cG t := by exact_mod_cast cG_pos t
  have hB1 : (1:ℝ) ≤ cB t := by exact_mod_cast cB_ge t
  have hQ'r : (0:ℝ) < cQ' t := by exact_mod_cast o1'
  have hQr : (0:ℝ) < cQ t := by exact_mod_cast (lt_trans o1' o2')
  have hVr : (2:ℝ) ≤ cV t := by exact_mod_cast o3'
  have hp2 : (0:ℝ) < (cA t:ℝ)^2 * (cB t:ℝ)^3 := by positivity
  have hp3 : (0:ℝ) < (cA t:ℝ)^3 * (cB t:ℝ)^5 := by positivity
  have o4r : (cA t:ℝ)^2 * (cB t:ℝ)^3
      ≤ (((cV t:ℝ) + 1) * cQ t + cQ' t) * (((cB t:ℝ) - 1) * cG t) := by exact_mod_cast o4'
  have o5r : ((cV t:ℝ) * cQ t + cQ' t)
      * (((cB t:ℝ) - 1) * cG t * cA t * (cB t:ℝ)^2 + 2 * cQ t)
      ≤ (cA t:ℝ)^3 * (cB t:ℝ)^5 := by exact_mod_cast o5'
  have f10 : (1/2:ℝ)^Nat.fib (t+8+2) = 1 / ((cA t:ℝ)^3 * (cB t:ℝ)^5) := by
    have h : (2:ℝ)^Nat.fib (t+8+2) = (cA t:ℝ)^3 * (cB t:ℝ)^5 := by
      exact_mod_cast (pow_facts t).2
    rw [one_div_pow, h]
  rw [f10] at hTl
  have he0 : 0 ≤ (((cB t:ℝ) - 1) * cG t) / ((cA t:ℝ)^2 * (cB t:ℝ)^3) :=
    div_nonneg (mul_nonneg (by linarith) hG.le) hp2.le
  have hQT : 0 < (cQ t:ℝ) * T (t+8) := mul_pos hQr hTp
  refine ⟨o1', o2', hdet, o3', ?_, ?_, ?_⟩
  · rw [hef]; linarith
  · have hY : (0:ℝ) ≤ (cV t:ℝ) * cQ t + cQ' t :=
      add_nonneg (mul_nonneg (by linarith) hQr.le) hQ'r.le
    have hZ : (((cB t:ℝ) - 1) * cG t) / ((cA t:ℝ)^2 * (cB t:ℝ)^3)
        + cQ t * (2 * (1 / ((cA t:ℝ)^3 * (cB t:ℝ)^5)))
        = (((cB t:ℝ) - 1) * cG t * cA t * (cB t:ℝ)^2 + 2 * cQ t)
          / ((cA t:ℝ)^3 * (cB t:ℝ)^5) := by
      field_simp
    have hle : x * cQ t - cP t ≤ (((cB t:ℝ) - 1) * cG t * cA t * (cB t:ℝ)^2 + 2 * cQ t)
          / ((cA t:ℝ)^3 * (cB t:ℝ)^5) := by
      rw [hef, ← hZ]
      have h1 := mul_le_mul_of_nonneg_left hTl hQr.le
      linarith
    calc ((cV t:ℝ) * cQ t + cQ' t) * (x * cQ t - cP t)
        ≤ ((cV t:ℝ) * cQ t + cQ' t) * ((((cB t:ℝ) - 1) * cG t * cA t * (cB t:ℝ)^2 + 2 * cQ t)
          / ((cA t:ℝ)^3 * (cB t:ℝ)^5)) := mul_le_mul_of_nonneg_left hle hY
      _ = (((cV t:ℝ) * cQ t + cQ' t) * (((cB t:ℝ) - 1) * cG t * cA t * (cB t:ℝ)^2 + 2 * cQ t))
          / ((cA t:ℝ)^3 * (cB t:ℝ)^5) := by rw [mul_div_assoc]
      _ ≤ 1 := by rw [div_le_one hp3]; exact o5r
  · have hX : (0:ℝ) < ((cV t:ℝ) + 1) * cQ t + cQ' t :=
      add_pos (mul_pos (by linarith) hQr) hQ'r
    have h1 : 1 ≤ (((cV t:ℝ) + 1) * cQ t + cQ' t)
        * ((((cB t:ℝ) - 1) * cG t) / ((cA t:ℝ)^2 * (cB t:ℝ)^3)) := by
      rw [← mul_div_assoc, le_div_iff₀ hp2, one_mul]; exact o4r
    have h2 : 0 < (((cV t:ℝ) + 1) * cQ t + cQ' t) * (cQ t * T (t+8)) := mul_pos hX hQT
    rw [hef, mul_add]; linarith

lemma landmark_t (t : ℕ) (ht : 1 ≤ t) : ∃ m, 2 ≤ m ∧ q m = cQ t ∧ p m = cP t ∧ c m = cV t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lm t ht
  exact landmark (cP t) (cQ t) (cP' t) (cQ' t) (cV t) h1 h2 h3 h4 h5 h6 h7

lemma lm_cons (t : ℕ) (ht : 1 ≤ t) : 1 ≤ cQ t ∧ IsCoprime (cP t) (cQ t) ∧
    |x * cQ t - cP t| * (2 * cQ t) ≤ 1 ∧ 2 ≤ cV t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lm t ht
  refine ⟨by linarith, ⟨-cQ' t, cP' t, by linarith⟩, ?_, h4⟩
  rw [abs_of_pos h5]
  have hQr : (0:ℝ) < cQ t := by exact_mod_cast (by linarith : 0 < cQ t)
  have hQ'r : (0:ℝ) < cQ' t := by exact_mod_cast h1
  have hVr : (2:ℝ) ≤ cV t := by exact_mod_cast h4
  nlinarith [mul_pos hQr h5, mul_pos hQ'r h5,
    mul_nonneg (by linarith : (0:ℝ) ≤ cV t - 2) (mul_pos hQr h5).le]

lemma cf_step (k : ℕ) (cv : ℤ) (a b a' b' : ℝ) (ha : a < r k) (hb : r k < b)
    (h1 : (cv:ℝ) < a) (h2 : b ≤ cv + 1) (h3 : a' * (b - cv) ≤ 1) (h4 : 1 ≤ b' * (a - cv))
    (h5 : 0 < a') : c k = cv ∧ a' < r (k+1) ∧ r (k+1) < b' := by
  have hc : c k = cv := by
    unfold c; rw [Int.floor_eq_iff]; constructor <;> linarith
  have hy1 : a - cv < r k - cv := by linarith
  have hy2 : r k - cv < b - cv := by linarith
  have hy0 : 0 < r k - cv := by linarith
  have he := r_eq k
  rw [hc] at he
  refine ⟨hc, ?_, ?_⟩
  · by_contra hc'
    push Not at hc'
    nlinarith [mul_le_mul_of_nonneg_right hc' hy0.le, mul_lt_mul_of_pos_left hy2 h5]
  · by_contra hc'
    push Not at hc'
    have hb' : 0 < b' := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_pos.mpr h1).le]
    nlinarith [mul_le_mul_of_nonneg_right hc' hy0.le, mul_lt_mul_of_pos_left hy1 hb']

set_option maxHeartbeats 1000000 in
lemma base_cf : c 1 = 1 ∧ c 2 = 10 ∧ c 3 = 6 ∧ c 4 = 1 ∧ c 5 = 6 ∧ c 6 = 2 ∧ c 7 = 14 ∧ c 8 = 4 ∧ c 9 = 124 ∧ c 10 = 2 ∧ c 11 = 1 ∧ c 12 = 2 := by
  have hx := x_split 9
  have hT1 := T_pos 9
  have hT2 := T_le 9
  have hs : ∑ k ∈ Finset.range 9, (1/2:ℝ) ^ Nat.fib (k+2) = (32796250015268865/36028797018963968:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hf : (1/2:ℝ)^Nat.fib (9+2) = 1/2^89 := by norm_num
  rw [hs] at hx
  rw [hf] at hT2
  have hr0 : r 0 = x := by rw [r]
  have ha0 : (32796250015268865/36028797018963968:ℝ) < r 0 := by rw [hr0]; linarith
  have hb0 : r 0 < (140858821247019275822039041/154742504910672534362390528:ℝ) := by rw [hr0]; norm_num at hT2 ⊢; linarith
  obtain ⟨hc0, ha1, hb1⟩ := cf_step 0 0 (32796250015268865/36028797018963968:ℝ) (140858821247019275822039041/154742504910672534362390528:ℝ) (154742504910672534362390528/140858821247019275822039041:ℝ) (36028797018963968/32796250015268865:ℝ) ha0 hb0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc1, ha2, hb2⟩ := cf_step 1 1 (154742504910672534362390528/140858821247019275822039041:ℝ) (36028797018963968/32796250015268865:ℝ) (32796250015268865/3232547003695103:ℝ) (140858821247019275822039041/13883683663653258540351487:ℝ) ha1 hb1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc2, ha3, hb3⟩ := cf_step 2 10 (32796250015268865/3232547003695103:ℝ) (140858821247019275822039041/13883683663653258540351487:ℝ) (13883683663653258540351487/2021984610486690418524171:ℝ) (3232547003695103/470779978317835:ℝ) ha2 hb2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc3, ha4, hb4⟩ := cf_step 3 6 (13883683663653258540351487/2021984610486690418524171:ℝ) (3232547003695103/470779978317835:ℝ) (470779978317835/407867133788093:ℝ) (2021984610486690418524171/1751776000733116029206461:ℝ) ha3 hb3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc4, ha5, hb5⟩ := cf_step 4 1 (470779978317835/407867133788093:ℝ) (2021984610486690418524171/1751776000733116029206461:ℝ) (1751776000733116029206461/270208609753574389317710:ℝ) (407867133788093/62912844529742:ℝ) ha4 hb4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc5, ha6, hb6⟩ := cf_step 5 6 (1751776000733116029206461/270208609753574389317710:ℝ) (407867133788093/62912844529742:ℝ) (62912844529742/30390066609641:ℝ) (270208609753574389317710/130524342211669693300201:ℝ) ha5 hb5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc6, ha7, hb7⟩ := cf_step 6 2 (62912844529742/30390066609641:ℝ) (270208609753574389317710/130524342211669693300201:ℝ) (130524342211669693300201/9159925330235002717308:ℝ) (30390066609641/2132711310460:ℝ) ha6 hb6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc7, ha8, hb8⟩ := cf_step 7 14 (130524342211669693300201/9159925330235002717308:ℝ) (30390066609641/2132711310460:ℝ) (2132711310460/532108263201:ℝ) (9159925330235002717308/2285387588379655257889:ℝ) ha7 hb7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc8, ha9, hb9⟩ := cf_step 8 4 (2132711310460/532108263201:ℝ) (9159925330235002717308/2285387588379655257889:ℝ) (2285387588379655257889/18374976716381685752:ℝ) (532108263201/4278257656:ℝ) ha8 hb8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc9, ha10, hb10⟩ := cf_step 9 124 (2285387588379655257889/18374976716381685752:ℝ) (532108263201/4278257656:ℝ) (4278257656/1604313857:ℝ) (18374976716381685752/6890475548326224641:ℝ) ha9 hb9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc10, ha11, hb11⟩ := cf_step 10 2 (4278257656/1604313857:ℝ) (18374976716381685752/6890475548326224641:ℝ) (6890475548326224641/4594025619729236470:ℝ) (1604313857/1069629942:ℝ) ha10 hb10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc11, ha12, hb12⟩ := cf_step 11 1 (6890475548326224641/4594025619729236470:ℝ) (1604313857/1069629942:ℝ) (1069629942/534683915:ℝ) (4594025619729236470/2296449928596988171:ℝ) ha11 hb11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hc12, ha13, hb13⟩ := cf_step 12 2 (1069629942/534683915:ℝ) (4594025619729236470/2296449928596988171:ℝ) (2296449928596988171/1125762535260128:ℝ) (534683915/262112:ℝ) ha12 hb12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12⟩

lemma base_q : q 13 = 67370976 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := base_cf
  have q2 : q 2 = 1 := by
    have h : q 2 = c 1 * q 1 + q 0 := q_succ2 0
    rw [h, h1, q_one, q_zero]; norm_num
  have q3 : q 3 = 11 := by
    have h : q 3 = c 2 * q 2 + q 1 := q_succ2 1
    rw [h, h2, q2, q_one]; norm_num
  have q4 : q 4 = 67 := by
    have h : q 4 = c 3 * q 3 + q 2 := q_succ2 2
    rw [h, h3, q3, q2]; norm_num
  have q5 : q 5 = 78 := by
    have h : q 5 = c 4 * q 4 + q 3 := q_succ2 3
    rw [h, h4, q4, q3]; norm_num
  have q6 : q 6 = 535 := by
    have h : q 6 = c 5 * q 5 + q 4 := q_succ2 4
    rw [h, h5, q5, q4]; norm_num
  have q7 : q 7 = 1148 := by
    have h : q 7 = c 6 * q 6 + q 5 := q_succ2 5
    rw [h, h6, q6, q5]; norm_num
  have q8 : q 8 = 16607 := by
    have h : q 8 = c 7 * q 7 + q 6 := q_succ2 6
    rw [h, h7, q7, q6]; norm_num
  have q9 : q 9 = 67576 := by
    have h : q 9 = c 8 * q 8 + q 7 := q_succ2 7
    rw [h, h8, q8, q7]; norm_num
  have q10 : q 10 = 8396031 := by
    have h : q 10 = c 9 * q 9 + q 8 := q_succ2 8
    rw [h, h9, q9, q8]; norm_num
  have q11 : q 11 = 16859638 := by
    have h : q 11 = c 10 * q 10 + q 9 := q_succ2 9
    rw [h, h10, q10, q9]; norm_num
  have q12 : q 12 = 25255669 := by
    have h : q 12 = c 11 * q 11 + q 10 := q_succ2 10
    rw [h, h11, q11, q10]; norm_num
  have q13 : q 13 = 67370976 := by
    have h : q 13 = c 12 * q 12 + q 11 := q_succ2 11
    rw [h, h12, q12, q11]; norm_num
  exact q13

lemma base_bound : ∀ j, 1 ≤ j → j < 13 → c j < 2039 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := base_cf
  intro j hj1 hj2
  interval_cases j <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

lemma base_count [DecidablePred IsRecord] : Nat.count IsRecord 13 = 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := base_cf
  have r0 : ¬ IsRecord 0 := fun h => by have h' := h.1; omega
  have r1 : IsRecord 1 := ⟨le_refl _, fun j hj1 hj2 => by omega⟩
  have r2 : IsRecord 2 := ⟨by norm_num, fun j hj1 hj2 => by
    interval_cases j; simp [h1, h2]⟩
  have r3 : ¬ IsRecord 3 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h3] at h'; omega
  have r4 : ¬ IsRecord 4 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h4] at h'; omega
  have r5 : ¬ IsRecord 5 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h5] at h'; omega
  have r6 : ¬ IsRecord 6 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h6] at h'; omega
  have r8 : ¬ IsRecord 8 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h8] at h'; omega
  have r10 : ¬ IsRecord 10 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h10] at h'; omega
  have r11 : ¬ IsRecord 11 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h11] at h'; omega
  have r12 : ¬ IsRecord 12 := fun h => by
    have h' := h.2 2 (by norm_num) (by norm_num)
    rw [h2, h12] at h'; omega
  have r7 : IsRecord 7 := ⟨by norm_num, fun j hj1 hj2 => by
    interval_cases j <;> simp [h1, h2, h3, h4, h5, h6, h7]⟩
  have r9 : IsRecord 9 := ⟨by norm_num, fun j hj1 hj2 => by
    interval_cases j <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]⟩
  simp [Nat.count_succ, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]

lemma lucas_fib : ∀ n, lucas (n+1) = Nat.fib n + Nat.fib (n+2) ∧
    lucas (n+2) = Nat.fib (n+1) + Nat.fib (n+3)
  | 0 => by constructor <;> decide
  | n+1 => by
    obtain ⟨h1, h2⟩ := lucas_fib n
    refine ⟨h2, ?_⟩
    have e : lucas (n+1+2) = lucas (n+1+1) + lucas (n+1) := by rw [lucas]
    have h2' : lucas (n+1+1) = Nat.fib (n+1) + Nat.fib (n+3) := h2
    have f1 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    have f2 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    show lucas (n+1+2) = Nat.fib (n+2) + Nat.fib (n+4)
    rw [e, h2', h1]; omega

def Inv [DecidablePred IsRecord] (t : ℕ) : Prop :=
  ∃ m, 2 ≤ m ∧ q m = cQ t ∧ c m = cV t ∧ (∀ j, 1 ≤ j → j < m → c j < cV t) ∧
    Nat.count IsRecord m = t + 3

lemma count_const [DecidablePred IsRecord] (m n : ℕ) (hmn : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → ¬ IsRecord j) : Nat.count IsRecord n = Nat.count IsRecord m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [Nat.count_succ, if_neg (h n hn (by omega)), add_zero]
    exact ih (fun j h1 h2 => h j h1 (by omega))

lemma inv_base [DecidablePred IsRecord] : Inv 1 := by
  obtain ⟨m, hm2, hqm, hpm, hcm⟩ := landmark_t 1 (le_refl _)
  have hq13 := base_q
  have hQ1 : cQ 1 = 67370976 := by norm_num [cQ, cG, cD, cA, cB]
  have hm : m = 13 := by
    rcases lt_trichotomy m 13 with h | h | h
    · have h' := q_strict hm2 h
      rw [hqm, hq13, hQ1] at h'; omega
    · exact h
    · have h' := q_strict (by norm_num : 2 ≤ 13) h
      rw [hqm, hq13, hQ1] at h'; omega
  subst hm
  have hV1 : cV 1 = 2039 := by norm_num [cV, cH, cA]
  refine ⟨13, by norm_num, hqm, hcm, ?_, base_count⟩
  rw [hV1]; exact base_bound

lemma inv_step [DecidablePred IsRecord] (t : ℕ) (ht : 1 ≤ t) (h : Inv t) : Inv (t+1) := by
  obtain ⟨m, hm2, hqm, hcm, hbd, hcnt⟩ := h
  obtain ⟨m', hm'2, hqm', hpm', hcm'⟩ := landmark_t (t+1) (by omega)
  obtain ⟨g1, g2, g3⟩ := gap t ht
  obtain ⟨hQ1, hcop, hE, _⟩ := lm_cons (t+1) (by omega)
  obtain ⟨hQt, _, _, hVt⟩ := lm_cons t ht
  have hmm' : m < m' := by
    by_contra hc
    push Not at hc
    have h1 := q_mono (by omega : 1 ≤ m') hc
    rw [hqm, hqm'] at h1; linarith
  have hmid : ∀ j, m < j → j < m' → c j ≤ cV t := by
    intro j hj1 hj2
    have hlt : q j < cQ (t+1) := by rw [← hqm']; exact q_strict (by omega) hj2
    have hb := between (cP (t+1)) (cQ (t+1)) hQ1 hcop hE j (by omega) hlt
    have hqj : cV t * cQ t ≤ q j := by
      have h1 : q (m+1) ≤ q j := q_mono (by omega) (by omega)
      obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
      have h2 : q (k+2+1) = c (k+2) * q (k+2) + q (k+1) := q_succ2 (k+1)
      rw [h2, hcm, hqm] at h1
      have h3 := (q_nonneg (k+1)).1
      linarith
    by_contra hc
    push Not at hc
    have hb' : c j * q j ≤ 2 * cQ (t+1) := by exact_mod_cast hb
    have hcj : cV t + 1 ≤ c j := hc
    have h4 : (cV t + 1) * (cV t * cQ t) ≤ c j * q j :=
      mul_le_mul hcj hqj (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hrec : IsRecord m := ⟨by omega, fun j h1 h2 => by rw [hcm]; exact hbd j h1 h2⟩
  have hnot : ∀ j, m + 1 ≤ j → j < m' → ¬ IsRecord j := by
    intro j h1 h2 hr
    have h3 := hr.2 m (by omega) (by omega)
    rw [hcm] at h3
    linarith [hmid j (by omega) h2]
  refine ⟨m', hm'2, hqm', hcm', ?_, ?_⟩
  · intro j hj1 hj2
    rcases lt_trichotomy j m with h | h | h
    · linarith [hbd j hj1 h]
    · rw [h, hcm]; exact g3
    · linarith [hmid j h hj2]
  · rw [count_const (m+1) m' (by omega) hnot, Nat.count_succ, if_pos hrec, hcnt]

lemma inv_all [DecidablePred IsRecord] (t : ℕ) (ht : 1 ≤ t) : Inv t := by
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

end A236145

theorem OMA.solution : type_of% @OMA.S_oeis_a236145.main := by
  classical
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  obtain ⟨m, hm2, hqm, hcm, hbd, hcnt⟩ := A236145.inv_all t (by omega)
  have hrec : OMA.S_oeis_a236145.IsRecord m :=
    ⟨by omega, fun j h1 h2 => by rw [hcm]; exact hbd j h1 h2⟩
  have hnth : Nat.nth OMA.S_oeis_a236145.IsRecord (t + 4 - 1) = m := by
    rw [show t + 4 - 1 = t + 3 by omega, ← hcnt]
    exact Nat.nth_count hrec
  have hl : OMA.S_oeis_a236145.lucas (t+4) = Nat.fib (t+3) + Nat.fib (t+5) :=
    (A236145.lucas_fib (t+3)).1
  unfold OMA.S_oeis_a236145.a
  rw [hnth, hcm, hl, show t + 4 - 1 = t + 3 by omega, pow_add]
  rfl
