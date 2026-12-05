import OMAStatements.S_mo_321676

namespace PohstAux

open Finset
open OMA.S_mo_321676

lemma interval_succ (x : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    intervalProduct x i (j + 1) = intervalProduct x i j * x j :=
  Finset.prod_Ico_succ_top h x

lemma interval_extend_left (x : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    intervalProduct x i j = x i * intervalProduct x (i + 1) j :=
  Finset.prod_eq_prod_Ico_succ_bot h x

lemma interval_mem {x : ℕ → ℝ} {n i j : ℕ} (hx : ∀ k < n, x k ∈ Set.Icc (-1 : ℝ) 1)
    (hj : j ≤ n) : intervalProduct x i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h : |intervalProduct x i j| ≤ 1 := by
    rw [intervalProduct, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k hk =>
      abs_le.mpr (hx k ((Finset.mem_Ico.mp hk).2.trans_le hj))
  exact abs_le.mp h

lemma interval_mag_mem {q : ℕ → ℝ} {n i j : ℕ} (hq : ∀ k < n, q k ∈ Set.Icc (0 : ℝ) 1)
    (hj : j ≤ n) : intervalProduct q i j ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨Finset.prod_nonneg (fun k hk => (hq k ((mem_Ico.mp hk).2.trans_le hj)).1),
    Finset.prod_le_one (fun k hk => (hq k ((mem_Ico.mp hk).2.trans_le hj)).1)
      (fun k hk => (hq k ((mem_Ico.mp hk).2.trans_le hj)).2)⟩

lemma all_factors_nonneg {n : ℕ} {x : ℕ → ℝ} (hx : ∀ k < n, x k ∈ Set.Icc (-1 : ℝ) 1)
    {i j : ℕ} (hj : j ≤ n) : 0 ≤ 1 - intervalProduct x i j :=
  sub_nonneg.mpr (interval_mem hx hj).2

lemma pohst_succ (n : ℕ) (x : ℕ → ℝ) :
    pohstProduct (n + 1) x =
      pohstProduct n x * ∏ i ∈ range (n + 1), (1 - intervalProduct x i (n + 1)) := by
  unfold pohstProduct
  rw [Finset.prod_range_succ]

lemma neg_interval (q : ℕ → ℝ) (i j : ℕ) :
    intervalProduct (fun k => -q k) i j = (-1 : ℝ) ^ (j - i) * intervalProduct q i j := by
  unfold intervalProduct
  calc
    _ = ∏ k ∈ Ico i j, ((-1 : ℝ) * q k) := by simp only [neg_one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]

lemma neg_interval_even (q : ℕ → ℝ) (i j : ℕ) (h : (j - i) % 2 = 0) :
    intervalProduct (fun k => -q k) i j = intervalProduct q i j := by
  rw [neg_interval, (Nat.even_iff.mpr h).neg_one_pow, one_mul]

lemma neg_interval_odd (q : ℕ → ℝ) (i j : ℕ) (h : (j - i) % 2 = 1) :
    intervalProduct (fun k => -q k) i j = -intervalProduct q i j := by
  rw [neg_interval, (Nat.odd_iff.mpr h).neg_one_pow, neg_one_mul]

lemma single_square_bound {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (1 + a) * (1 + b) * (1 - a * b) ≤ 2 := by
  have h₁ : (1 + a) * (1 + b) ≤ 2 * (1 + a * b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
  have h₂ : a * b ≤ 1 := mul_le_one₀ ha.2 hb.1 hb.2
  calc
    _ ≤ 2 * (1 + a * b) * (1 - a * b) :=
      mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₂)
    _ ≤ 2 := by nlinarith [sq_nonneg (a * b)]

lemma vertical_bound {b c : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (1 - b) * (1 + b * c) ≤ 1 := by
  calc
    _ ≤ (1 - b) * (1 + b) := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_of_le_one_right hb.1 hc.2) 1) (sub_nonneg.mpr hb.2)
    _ ≤ 1 := by nlinarith [sq_nonneg b]

lemma rectangle_bound {a b c : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (1 + a * b) * (1 - a * b * c) * ((1 - b) * (1 + b * c)) ≤ 1 := by
  let t := (1 - a) * b
  have h₁ : (1 - b) * (1 + a * b) ≤ 1 - t := by
    dsimp [t]
    nlinarith [mul_nonneg ha.1 (sq_nonneg b)]
  have h₂ : (1 + b * c) * (1 - a * b * c) ≤ 1 + t := by
    have htc : t * c ≤ t := mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) hc.2
    dsimp [t] at htc ⊢
    nlinarith [mul_nonneg ha.1 (sq_nonneg (b * c))]
  have h₃ : 0 ≤ 1 - a * b * c := sub_nonneg.mpr
    (mul_le_one₀ (mul_le_one₀ ha.2 hb.1 hb.2) hc.1 hc.2)
  calc
    _ = ((1 - b) * (1 + a * b)) * ((1 + b * c) * (1 - a * b * c)) := by ring
    _ ≤ (1 - t) * (1 + t) := mul_le_mul h₁ h₂
      (mul_nonneg (by nlinarith [mul_nonneg hb.1 hc.1]) h₃)
      (h₁.trans' (mul_nonneg (sub_nonneg.mpr hb.2) (by nlinarith [mul_nonneg ha.1 hb.1])))
    _ ≤ 1 := by nlinarith [sq_nonneg t]

def crossFactor (q : ℕ → ℝ) (j i : ℕ) : ℝ :=
  (1 - intervalProduct (fun k => -q k) i j) *
    (1 - intervalProduct (fun k => -q k) i (j + 1))

lemma cross_nonneg (q : ℕ → ℝ) (j : ℕ) (hq : ∀ k < j + 1, q k ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) : 0 ≤ crossFactor q j i := by
  have hq' (k : ℕ) (hk : k < j + 1) : -q k ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(hq k hk).2], by linarith [(hq k hk).1]⟩
  exact mul_nonneg (all_factors_nonneg hq' (Nat.le_succ j)) (all_factors_nonneg hq' le_rfl)

lemma cross_one (q : ℕ → ℝ) (j i : ℕ) (hi : i < j)
    (hq : ∀ k < j + 1, q k ∈ Set.Icc (0 : ℝ) 1) (hpar : (j - i) % 2 = 0) :
    crossFactor q j i ≤ 1 := by
  unfold crossFactor
  rw [neg_interval_even q i j hpar, neg_interval_odd q i (j + 1) (by omega),
    interval_succ q hi.le]
  simpa only [sub_neg_eq_add] using vertical_bound (interval_mag_mem hq (Nat.le_succ j)
    (i := i)) (hq j (by omega))

lemma cross_two (q : ℕ → ℝ) (j i : ℕ) (hi : i + 1 < j)
    (hq : ∀ k < j + 1, q k ∈ Set.Icc (0 : ℝ) 1) (hpar : (j - (i + 1)) % 2 = 0) :
    crossFactor q j i * crossFactor q j (i + 1) ≤ 1 := by
  unfold crossFactor
  rw [neg_interval_odd q i j (by omega), neg_interval_even q i (j + 1) (by omega),
    neg_interval_even q (i + 1) j hpar, neg_interval_odd q (i + 1) (j + 1) (by omega),
    interval_succ q (show i ≤ j by omega), interval_succ q (show i + 1 ≤ j by omega),
    interval_extend_left q (show i < j by omega)]
  have h := rectangle_bound (hq i (by omega)) (interval_mag_mem hq (Nat.le_succ j)
    (i := i + 1)) (hq j (by omega))
  simpa only [sub_neg_eq_add] using h

lemma cross_product (q : ℕ → ℝ) (j : ℕ) (hq : ∀ k < j + 1, q k ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : m < j) (hpar : (j - m) % 2 = 1) :
    (∏ i ∈ range m, crossFactor q j i) ≤ 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa using cross_one q j 0 (by omega) hq (by omega)
  | more m ih _ =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
    have h₁ := ih (by omega) (by omega)
    have h₂ := cross_two q j m (by omega) hq (by omega)
    have h₀ := mul_nonneg (cross_nonneg q j hq m) (cross_nonneg q j hq (m + 1))
    exact mul_le_one₀ h₁ h₀ h₂

lemma pohst_alt_split (n : ℕ) (q : ℕ → ℝ) :
    pohstProduct (n + 2) (fun k => -q k) =
      pohstProduct n (fun k => -q k) *
      ((∏ i ∈ range n, crossFactor q (n + 1) i) *
        ((1 + q n) * (1 + q (n + 1)) * (1 - q n * q (n + 1)))) := by
  rw [pohst_succ (n + 1), pohst_succ n]
  rw [Finset.prod_range_succ _ (n + 1), Finset.prod_range_succ _ n, Finset.prod_range_succ _ n]
  have h₁ : intervalProduct (fun k => -q k) n (n + 1) = -q n := by
    simp [intervalProduct, Nat.Ico_succ_singleton]
  have h₂ : intervalProduct (fun k => -q k) (n + 1) (n + 2) = -q (n + 1) := by
    simp [intervalProduct, Nat.Ico_succ_singleton]
  have h₃ : intervalProduct (fun k => -q k) n (n + 2) = q n * q (n + 1) := by
    rw [interval_succ _ (Nat.le_succ n), h₁, neg_mul_neg]
  unfold crossFactor
  rw [Finset.prod_mul_distrib, h₁, h₂, h₃]
  ring

lemma pohst_alt_bound (q : ℕ → ℝ) (n : ℕ) (hq : ∀ k < n, q k ∈ Set.Icc (0 : ℝ) 1) :
    pohstProduct n (fun k => -q k) ≤ 2 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pohstProduct]
  | one =>
    rw [pohst_succ 0]
    simp [pohstProduct, intervalProduct, Nat.Ico_succ_singleton]
    linarith [(hq 0 Nat.zero_lt_one).2]
  | more n ih _ =>
    rw [pohst_alt_split]
    have ha := ih (fun k hk => hq k (by omega))
    have hb := cross_product q (n + 1) hq n (by omega) (by omega)
    have hc := single_square_bound (hq n (by omega)) (hq (n + 1) (by omega))
    have hc₀ : 0 ≤ (1 + q n) * (1 + q (n + 1)) * (1 - q n * q (n + 1)) := by
      have hi := (hq n (by omega)).1
      have hj := (hq (n + 1) (by omega)).1
      have hle := mul_le_one₀ (hq n (by omega)).2 hj (hq (n + 1) (by omega)).2
      positivity
    have hbc : (∏ i ∈ range n, crossFactor q (n + 1) i) *
        ((1 + q n) * (1 + q (n + 1)) * (1 - q n * q (n + 1))) ≤ 2 := by
      exact (mul_le_mul_of_nonneg_right hb hc₀).trans (by simpa using hc)
    have hbc₀ : 0 ≤ (∏ i ∈ range n, crossFactor q (n + 1) i) *
        ((1 + q n) * (1 + q (n + 1)) * (1 - q n * q (n + 1))) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => cross_nonneg q (n + 1) hq i) hc₀
    have hexp : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    rw [hexp, pow_succ]
    exact mul_le_mul ha hbc hbc₀ (by positivity)

def witness (i : ℕ) : ℝ := if i % 2 = 0 then -1 else 0

lemma witness_zero_interval {i j : ℕ} (h : i + 1 < j) : intervalProduct witness i j = 0 := by
  unfold intervalProduct
  by_cases he : i % 2 = 0
  · have hm : i + 1 ∈ Ico i j := mem_Ico.mpr ⟨by omega, h⟩
    exact Finset.prod_eq_zero hm (by simp [witness, show (i + 1) % 2 ≠ 0 by omega])
  · have hm : i ∈ Ico i j := mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact Finset.prod_eq_zero hm (by simp [witness, he])

lemma witness_attains (n : ℕ) : pohstProduct n witness = 2 ^ ((n + 1) / 2) := by
  induction n with
  | zero => simp [pohstProduct]
  | succ n ih =>
    rw [pohst_succ, Finset.prod_range_succ, ih]
    have h₁ : (∏ i ∈ range n, (1 - intervalProduct witness i (n + 1))) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [witness_zero_interval (by have := mem_range.mp hi; omega), sub_zero]
    have h₂ : intervalProduct witness n (n + 1) = witness n := by
      simp [intervalProduct, Nat.Ico_succ_singleton]
    rw [h₁, h₂, one_mul]
    unfold witness
    split
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega, pow_succ]
      norm_num
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega, sub_zero, mul_one]

def pairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc a b) ×ˢ (Icc a b)).filter fun ij => ij.1 < ij.2

lemma mem_pairs {a b : ℕ} {ij : ℕ × ℕ} :
    ij ∈ pairs a b ↔ a ≤ ij.1 ∧ ij.1 < ij.2 ∧ ij.2 ≤ b := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  omega

def alternating (i : ℕ) : Bool := decide (i % 2 = 0)

def signValue (s : ℕ → Bool) (i : ℕ) : ℤ := if s i then 1 else -1

lemma alternating_next (i : ℕ) : signValue alternating (i + 1) = -signValue alternating i := by
  by_cases h : i % 2 = 0
  · have hn : (i + 1) % 2 ≠ 0 := by omega
    simp [signValue, alternating, h, hn]
  · have hn : (i + 1) % 2 = 0 := by omega
    simp [signValue, alternating, h, hn]

lemma alternating_sum_range (a n : ℕ) :
    |∑ i ∈ range n, signValue alternating (a + i)| ≤ 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => cases h : alternating a <;> simp [signValue, h]
  | more n ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc a n 1, alternating_next, add_neg_cancel_right]
    exact ih

lemma sign_sum_minimal (s : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Icc a b, (signValue alternating i : ℝ)) ^ 2 ≤
      (∑ i ∈ Icc a b, (signValue s i : ℝ)) ^ 2 := by
  have ha : |∑ i ∈ Icc a b, signValue alternating i| ≤ 1 := by
    have h := alternating_sum_range a (b + 1 - a)
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add, zero_add,
      show b + 1 - a + a = b + 1 by omega, Finset.Ico_add_one_right_eq_Icc] at h
    exact h
  have hm : (∑ i ∈ Icc a b, signValue s i) ≡
      (∑ i ∈ Icc a b, signValue alternating i) [ZMOD 2] := by
    apply Int.ModEq.sum
    intro i hi
    unfold signValue
    split <;> split <;> decide
  have hmin : |∑ i ∈ Icc a b, signValue alternating i| ≤ |∑ i ∈ Icc a b, signValue s i| := by
    let A := ∑ i ∈ Icc a b, signValue alternating i
    let B := ∑ i ∈ Icc a b, signValue s i
    change |A| ≤ |B|
    change |A| ≤ 1 at ha
    change B % 2 = A % 2 at hm
    by_contra! h
    have hnonneg := abs_nonneg B
    have hB : B = 0 := abs_eq_zero.mp (by omega)
    have hA : A = 1 ∨ A = -1 := by
      rcases abs_cases A with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
    omega
  exact_mod_cast (sq_le_sq.mpr hmin)

def opposite (s : ℕ → Bool) (i j : ℕ) : ℝ := if s i = s j then 0 else 1

def oppDifference (s : ℕ → Bool) (i j : ℕ) : ℝ :=
  opposite s i j - opposite alternating i j

lemma oppDifference_eq (s : ℕ → Bool) (i j : ℕ) :
    oppDifference s i j = ((signValue alternating i : ℝ) * (signValue alternating j : ℝ) -
      (signValue s i : ℝ) * (signValue s j : ℝ)) / 2 := by
  cases hs₁ : s i <;> cases hs₂ : s j <;> cases ha₁ : alternating i <;> cases ha₂ : alternating j <;>
    norm_num [oppDifference, opposite, signValue, hs₁, hs₂, ha₁, ha₂]

lemma twice_upper_sum (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    2 * (∑ i ∈ S, ∑ j ∈ S, if i < j then f i j else 0) = ∑ i ∈ S, ∑ j ∈ S, f i j := by
  have hswap : (∑ i ∈ S, ∑ j ∈ S, if i < j then f i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hs j i]))
  rw [two_mul]
  nth_rw 2 [hswap]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_ge hij.le]
  · simp [hd]
  · simp [hji, not_lt_of_ge hji.le]

/-- Alternation maximizes opposite-sign pairs within each integer interval. -/
lemma interval_opposites (s : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) :
    ∑ ij ∈ pairs a b, oppDifference s ij.1 ij.2 ≤ 0 := by
  have hsym (i j : ℕ) : oppDifference s i j = oppDifference s j i := by
    simp [oppDifference, opposite, eq_comm]
  have hdiag (i : ℕ) : oppDifference s i i = 0 := by simp [oppDifference, opposite]
  have h := twice_upper_sum (Icc a b) (oppDifference s) hsym hdiag
  have hq :
      (∑ i ∈ Icc a b, ∑ j ∈ Icc a b, oppDifference s i j) =
        ((∑ i ∈ Icc a b, (signValue alternating i : ℝ)) ^ 2 -
          (∑ i ∈ Icc a b, (signValue s i : ℝ)) ^ 2) / 2 := by
    simp_rw [oppDifference_eq, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sq, ← sq]
  rw [hq] at h
  rw [pairs, sum_filter, sum_product]
  linarith [sign_sum_minimal s a b hab]

noncomputable def logOdds (t : ℝ) : ℝ := Real.log (1 + t) - Real.log (1 - t)

lemma logOdds_zero : logOdds 0 = 0 := by simp [logOdds]

lemma odds_difference {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    logOdds t - logOdds (a * t) =
      Real.log (1 + 2 * (1 - a) * t / ((1 - t) * (1 + a * t))) := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have ha₁ := ha.1
  have hat : a * t < 1 := (mul_le_of_le_one_left ht₀ ha.2).trans_lt ht₁
  have h₁ : 0 < 1 + t := by linarith
  have h₂ : 0 < 1 - t := by linarith
  have h₃ : 0 < 1 + a * t := by positivity
  have h₄ : 0 < 1 - a * t := by linarith
  have heq :
      (1 + t) * (1 - a * t) / ((1 - t) * (1 + a * t)) =
        1 + 2 * (1 - a) * t / ((1 - t) * (1 + a * t)) := by
    field_simp
    ring
  rw [← heq, Real.log_div (mul_ne_zero h₁.ne' h₄.ne') (mul_ne_zero h₂.ne' h₃.ne'),
    Real.log_mul h₁.ne' h₄.ne', Real.log_mul h₂.ne' h₃.ne', logOdds, logOdds]
  ring

lemma odds_gain_mono {a x y : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (h : x ≤ y) :
    logOdds x - logOdds (a * x) ≤ logOdds y - logOdds (a * y) := by
  rw [odds_difference ha hx, odds_difference ha hy]
  have ha₀ := ha.1
  have hna := sub_nonneg.mpr ha.2
  have hx₀ := hx.1
  have hy₀ := hy.1
  have hdx : 0 < (1 - x) * (1 + a * x) := mul_pos (sub_pos.mpr hx.2) (by positivity)
  have hdy : 0 < (1 - y) * (1 + a * y) := mul_pos (sub_pos.mpr hy.2) (by positivity)
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  have hsq : x ^ 2 ≤ y ^ 2 := by gcongr
  have hd : (1 - y) * (1 + a * y) ≤ (1 - x) * (1 + a * x) := by
    nlinarith [mul_le_mul_of_nonneg_left h hna, mul_le_mul_of_nonneg_left hsq ha₀]
  exact div_le_div_of_nonneg_left (by positivity) hdy hd |>.trans
    (div_le_div_of_nonneg_right (by gcongr) hdy.le)

def coefficient (W : ℕ → ℕ → ℝ) (ab : ℕ × ℕ) : ℝ :=
  (W (ab.1 + 1) ab.2 - W ab.1 ab.2) -
    (W (ab.1 + 1) (ab.2 + 1) - W ab.1 (ab.2 + 1))

/-- A pair weight is the sum of the mixed differences over intervals containing the pair. -/
lemma expand_weight (n : ℕ) (W : ℕ → ℕ → ℝ)
    (hleft : ∀ j, W 0 j = 0) (hright : ∀ a ≤ n + 1, W a (n + 1) = 0)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    W (i + 1) j =
      ∑ ab ∈ pairs 0 n, if ab.1 ≤ i ∧ j ≤ ab.2 then coefficient W ab else 0 := by
  rw [← sum_filter]
  have he : (pairs 0 n).filter (fun ab => ab.1 ≤ i ∧ j ≤ ab.2) =
      (Icc 0 i) ×ˢ (Icc j n) := by
    ext ab
    simp only [mem_filter, mem_pairs, mem_product, mem_Icc]
    omega
  rw [he, sum_product]
  have hinner {a : ℕ} (ha : a ≤ i) :
      (∑ b ∈ Icc j n, coefficient W (a, b)) = W (a + 1) j - W a j := by
    calc
      _ = -∑ b ∈ Icc j n, ((W (a + 1) (b + 1) - W a (b + 1)) -
            (W (a + 1) b - W a b)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro b _
        simp only [coefficient]
        ring
      _ = _ := by
        rw [Finset.sum_Icc_sub hj (fun b => W (a + 1) b - W a b),
          hright (a + 1) (by omega), hright a (by omega)]
        ring
  calc
    _ = ∑ a ∈ Icc 0 i, (W (a + 1) j - W a j) := by
      rw [Finset.sum_Icc_sub (Nat.zero_le i) (fun a => W a j), hleft, sub_zero]
    _ = _ := sum_congr rfl fun a ha => (hinner (mem_Icc.mp ha).2).symm

lemma weighted_opposites (s : ℕ → Bool) (n : ℕ) (W : ℕ → ℕ → ℝ)
    (hleft : ∀ j, W 0 j = 0) (hright : ∀ a ≤ n + 1, W a (n + 1) = 0)
    (hnonneg : ∀ ab ∈ pairs 0 n, 0 ≤ coefficient W ab) :
    ∑ ij ∈ pairs 0 n, W (ij.1 + 1) ij.2 * oppDifference s ij.1 ij.2 ≤ 0 := by
  have he :
      (∑ ij ∈ pairs 0 n, W (ij.1 + 1) ij.2 * oppDifference s ij.1 ij.2) =
        ∑ ab ∈ pairs 0 n, coefficient W ab * (∑ ij ∈ pairs ab.1 ab.2, oppDifference s ij.1 ij.2) := by
    calc
      _ = ∑ ij ∈ pairs 0 n, ∑ ab ∈ pairs 0 n,
            if ab.1 ≤ ij.1 ∧ ij.2 ≤ ab.2 then coefficient W ab * oppDifference s ij.1 ij.2 else 0 := by
        refine sum_congr rfl fun ij hij => ?_
        have hi := mem_pairs.mp hij
        rw [expand_weight n W hleft hright hi.2.1 hi.2.2, sum_mul]
        refine sum_congr rfl fun ab _ => ?_
        split <;> simp
      _ = ∑ ab ∈ pairs 0 n, ∑ ij ∈ pairs 0 n,
            if ab.1 ≤ ij.1 ∧ ij.2 ≤ ab.2 then coefficient W ab * oppDifference s ij.1 ij.2 else 0 :=
        Finset.sum_comm
      _ = _ := by
        refine sum_congr rfl fun ab hab => ?_
        have hA := mem_pairs.mp hab
        rw [mul_sum, ← sum_filter]
        congr 1
        ext ij
        simp only [mem_filter, mem_pairs]
        omega
  rw [he]
  exact sum_nonpos fun ab hab =>
    mul_nonpos_of_nonneg_of_nonpos (hnonneg ab hab)
      (interval_opposites s _ _ (mem_pairs.mp hab).2.1.le)

lemma interval_mag_strict {q : ℕ → ℝ} {n i j : ℕ}
    (hq : ∀ k < n, q k ∈ Set.Ico (0 : ℝ) 1) (hi : i < j) (hj : j ≤ n) :
    intervalProduct q i j ∈ Set.Ico (0 : ℝ) 1 := by
  have hweak (k : ℕ) (hk : k < n) : q k ∈ Set.Icc (0 : ℝ) 1 := ⟨(hq k hk).1, (hq k hk).2.le⟩
  refine ⟨(interval_mag_mem hweak hj).1, ?_⟩
  have hit := hq i (hi.trans_le hj)
  rw [interval_extend_left q hi]
  exact (mul_le_of_le_one_right hit.1 (interval_mag_mem hweak hj (i := i + 1)).2).trans_lt hit.2

def extendCoords (n : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 0 < i ∧ i ≤ n then q (i - 1) else 0

lemma extend_mem (n : ℕ) (q : ℕ → ℝ) (hq : ∀ k < n, q k ∈ Set.Ico (0 : ℝ) 1)
    (i : ℕ) : extendCoords n q i ∈ Set.Ico (0 : ℝ) 1 := by
  unfold extendCoords
  split
  · rename_i hi
    exact hq _ (by omega)
  · exact ⟨le_rfl, zero_lt_one⟩

noncomputable def weights (n : ℕ) (q : ℕ → ℝ) (a b : ℕ) : ℝ :=
  logOdds (intervalProduct (extendCoords n q) a (b + 1))

lemma weights_left (n : ℕ) (q : ℕ → ℝ) (j : ℕ) : weights n q 0 j = 0 := by
  have hz : intervalProduct (extendCoords n q) 0 (j + 1) = 0 :=
    Finset.prod_eq_zero (mem_Ico.mpr ⟨le_rfl, Nat.zero_lt_succ _⟩)
      (by simp [extendCoords])
  rw [weights, hz, logOdds_zero]

lemma weights_right (n : ℕ) (q : ℕ → ℝ) (a : ℕ) (ha : a ≤ n + 1) :
    weights n q a (n + 1) = 0 := by
  have hz : intervalProduct (extendCoords n q) a (n + 1 + 1) = 0 :=
    Finset.prod_eq_zero (mem_Ico.mpr ⟨ha, Nat.lt_succ_self _⟩)
      (by simp [extendCoords])
  rw [weights, hz, logOdds_zero]

lemma weights_inside (n : ℕ) (q : ℕ → ℝ) {i j : ℕ} (hj : j ≤ n) :
    weights n q (i + 1) j = logOdds (intervalProduct q i j) := by
  unfold weights intervalProduct
  rw [← Finset.prod_Ico_add']
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := mem_Ico.mp hk
  simp [extendCoords, show k + 1 ≤ n by omega]

/-- The mixed differences of the logarithmic odds are nonnegative. -/
lemma weights_nonneg_coeff (n : ℕ) (q : ℕ → ℝ) (hq : ∀ k < n, q k ∈ Set.Ico (0 : ℝ) 1)
    (ab : ℕ × ℕ) (hab : ab ∈ pairs 0 n) : 0 ≤ coefficient (weights n q) ab := by
  obtain ⟨a, b⟩ := ab
  have hlt := (mem_pairs.mp hab).2.1
  let e := extendCoords n q
  have he (k : ℕ) := extend_mem n q hq k
  let r := intervalProduct e (a + 1) (b + 1)
  have hr : r ∈ Set.Ico (0 : ℝ) 1 :=
    interval_mag_strict (fun k _ => he k) (by omega) le_rfl
  have hr' : r * e (b + 1) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hr.1 (he _).1, ?_⟩
    exact (mul_le_of_le_one_right hr.1 (he _).2.le).trans_lt hr.2
  have hL : intervalProduct e a (b + 1) = e a * r :=
    interval_extend_left _ (by omega)
  have hR : intervalProduct e (a + 1) (b + 1 + 1) = r * e (b + 1) :=
    interval_succ _ (by omega)
  have hLR : intervalProduct e a (b + 1 + 1) = e a * (r * e (b + 1)) := by
    rw [interval_succ _ (show a ≤ b + 1 by omega), hL, mul_assoc]
  change 0 ≤ (logOdds r - logOdds (intervalProduct e a (b + 1))) -
    (logOdds (intervalProduct e (a + 1) (b + 1 + 1)) -
      logOdds (intervalProduct e a (b + 1 + 1)))
  rw [hL, hR, hLR]
  exact sub_nonneg.mpr (odds_gain_mono ⟨(he a).1, (he a).2.le⟩ hr' hr
    (mul_le_of_le_one_right hr.1 (he _).2.le))

noncomputable def prefixSign (x : ℕ → ℝ) : ℕ → Bool
  | 0 => false
  | k + 1 => if x k < 0 then !(prefixSign x k) else prefixSign x k

lemma interval_sign (x : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j) :
    intervalProduct x i j =
      if prefixSign x i = prefixSign x j then intervalProduct (fun i => |x i|) i j
        else -intervalProduct (fun i => |x i|) i j := by
  induction j, hij using Nat.le_induction with
  | base => simp [intervalProduct]
  | succ j hle ih =>
    rw [interval_succ x hle, interval_succ (fun k => |x k|) hle, ih]
    by_cases hx : x j < 0
    · cases hi : prefixSign x i <;> cases hj : prefixSign x j <;>
        simp [prefixSign, hx, hj, abs_of_neg hx]
    · rw [prefixSign, if_neg hx, abs_of_nonneg (le_of_not_gt hx)]
      split <;> simp

lemma alternating_parity {i j : ℕ} (hij : i ≤ j) :
    alternating i = alternating j ↔ (j - i) % 2 = 0 := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp [alternating, hi, hj] <;> omega

lemma interval_alt_sign (q : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j) :
    intervalProduct (fun k => -q k) i j =
      if alternating i = alternating j then intervalProduct q i j else -intervalProduct q i j := by
  by_cases h : alternating i = alternating j
  · rw [if_pos h, neg_interval_even q i j ((alternating_parity hij).mp h)]
  · rw [if_neg h, neg_interval_odd q i j (by
      have := mt (alternating_parity hij).mpr h
      omega)]

lemma pohst_positive (n : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i j, i < j → j ≤ n → intervalProduct x i j < 1) :
    0 < pohstProduct n x := by
  unfold pohstProduct
  apply Finset.prod_pos
  intro j hj
  apply Finset.prod_pos
  intro i hi
  exact sub_pos.mpr (hx i j (mem_range.mp hi) (by have := mem_range.mp hj; omega))

lemma pohst_log (n : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i j, i < j → j ≤ n → intervalProduct x i j < 1) :
    Real.log (pohstProduct n x) =
      ∑ ij ∈ pairs 0 n, Real.log (1 - intervalProduct x ij.1 ij.2) := by
  unfold pohstProduct
  have hp (j : ℕ) (hj : j < n + 1) (i : ℕ) (hi : i < j) :
      1 - intervalProduct x i j ≠ 0 := (sub_pos.mpr (hx i j hi (by omega))).ne'
  rw [Real.log_prod (fun j hj => Finset.prod_ne_zero_iff.mpr fun i hi =>
    hp j (mem_range.mp hj) i (mem_range.mp hi))]
  calc
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range j, Real.log (1 - intervalProduct x i j) := by
      refine sum_congr rfl fun j hj => ?_
      exact Real.log_prod (fun i hi => hp j (mem_range.mp hj) i (mem_range.mp hi))
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          if i < j then Real.log (1 - intervalProduct x i j) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_range, mem_filter]
      have := mem_range.mp hj
      omega
    _ = _ := by
      rw [Finset.sum_comm, pairs, sum_filter, sum_product, ← Finset.Ico_add_one_right_eq_Icc,
        Nat.Ico_zero_eq_range]

lemma log_factor_diff (n : ℕ) (x : ℕ → ℝ) {i j : ℕ} (hi : i < j) (hj : j ≤ n) :
    Real.log (1 - intervalProduct x i j) -
        Real.log (1 - intervalProduct (fun k => -|x k|) i j) =
      weights n (fun k => |x k|) (i + 1) j * oppDifference (prefixSign x) i j := by
  rw [interval_sign x i j hi.le, interval_alt_sign _ i j hi.le, weights_inside n _ hj]
  unfold oppDifference opposite logOdds
  by_cases hs : prefixSign x i = prefixSign x j <;> by_cases ha : alternating i = alternating j <;>
    simp [hs, ha, sub_neg_eq_add]

lemma strict_bound (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i < n, |x i| < 1) :
    pohstProduct n x ≤ 2 ^ ((n + 1) / 2) := by
  let q := fun k => |x k|
  have hq (i : ℕ) (hi : i < n) : q i ∈ Set.Ico (0 : ℝ) 1 := ⟨abs_nonneg _, hx i hi⟩
  have hq' (i : ℕ) (hi : i < n) : q i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hq i hi).1, (hq i hi).2.le⟩
  have hpos (i j : ℕ) (hi : i < j) (hj : j ≤ n) : intervalProduct x i j < 1 := by
    have hmag := interval_mag_strict hq hi hj
    rw [interval_sign x i j hi.le]
    split
    · exact hmag.2
    · linarith [hmag.1]
  have hpos' (i j : ℕ) (hi : i < j) (hj : j ≤ n) :
      intervalProduct (fun k => -q k) i j < 1 := by
    have hmag := interval_mag_strict hq hi hj
    rw [interval_alt_sign q i j hi.le]
    split
    · exact hmag.2
    · linarith [hmag.1]
  have hc : pohstProduct n x ≤ pohstProduct n (fun k => -q k) := by
    apply (Real.log_le_log_iff (pohst_positive n x hpos) (pohst_positive n _ hpos')).mp
    apply sub_nonpos.mp
    rw [pohst_log n x hpos, pohst_log n _ hpos', ← Finset.sum_sub_distrib]
    have he : (∑ ij ∈ pairs 0 n, (Real.log (1 - intervalProduct x ij.1 ij.2) -
        Real.log (1 - intervalProduct (fun k => -q k) ij.1 ij.2))) =
        ∑ ij ∈ pairs 0 n, weights n q (ij.1 + 1) ij.2 * oppDifference (prefixSign x) ij.1 ij.2 := by
      refine sum_congr rfl fun ij h => ?_
      exact log_factor_diff n x (mem_pairs.mp h).2.1 (mem_pairs.mp h).2.2
    rw [he]
    exact weighted_opposites _ n _ (weights_left n q) (weights_right n q) (weights_nonneg_coeff n q hq)
  exact hc.trans (pohst_alt_bound q n hq')

lemma bound (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i < n, x i ∈ Set.Icc (-1 : ℝ) 1) :
    pohstProduct n x ≤ 2 ^ ((n + 1) / 2) := by
  let S : Set ℝ := {t | pohstProduct n (fun i => t * x i) ≤ 2 ^ ((n + 1) / 2)}
  have hcont : Continuous fun t : ℝ => pohstProduct n (fun i => t * x i) := by
    unfold pohstProduct intervalProduct
    fun_prop
  have hS : IsClosed S := isClosed_le hcont continuous_const
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ S := by
    intro t ht
    apply strict_bound
    intro i hi
    have ht₀ : 0 < t := ht.1
    have ht₁ : t < 1 := ht.2
    rw [abs_mul, abs_of_pos ht₀]
    exact (mul_le_of_le_one_right ht₀.le (abs_le.mpr (hx i hi))).trans_lt ht₁
  have hm : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have h := closure_minimal hs hS hm
  change pohstProduct n (fun i => 1 * x i) ≤ _ at h
  simpa only [one_mul] using h

end PohstAux

theorem OMA.solution : type_of% @OMA.S_mo_321676.main := by
  intro n
  refine ⟨PohstAux.bound n, PohstAux.witness, ?_, PohstAux.witness_attains n⟩
  intro i _
  unfold PohstAux.witness
  split <;> simp
