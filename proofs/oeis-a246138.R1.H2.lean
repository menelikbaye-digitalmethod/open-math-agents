import OMAReductions.R_oeis_a246138_R1
import Mathlib

/-!
# Ratio and root-ratio monotonicity for A246138

The binomial telescoper for A246065 is the negated second difference of the
weighted residual of a three-term recurrence for A246138. The recurrence
traps the successive ratios between rational bounds, giving their strict
increase and strict log-concavity. The latter propagates strict concavity
of the logarithms of the roots.
-/

namespace OMA.A246138

open OMA.S_oeis_a246138 Filter Topology

/- The binomial telescoping certificate for `u` is from
   proofs/oeis-a246065.lean. -/

private def summand (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) / (2 * (k : ℚ) - 1)

private def certificatePoly (n k : ℕ) : ℚ :=
  4 * ((n : ℚ) + 3) + (2 * (n : ℚ) + 3) * (4 * (n : ℚ) + 13) * (k : ℚ) -
    2 * (5 * (n : ℚ) + 11) * (k : ℚ) ^ 2 + 3 * (k : ℚ) ^ 3

private def certificate (n k : ℕ) : ℚ :=
  ((n + 3).choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) / (2 * (k : ℚ) - 1) * (k : ℚ) ^ 3 *
    certificatePoly n k / (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2)

private lemma two_mul_sub_one_ne_zero (k : ℕ) : 2 * (k : ℚ) - 1 ≠ 0 := by
  cases k with
  | zero => norm_num
  | succ k =>
    push_cast
    have : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
    linarith

private lemma sum_to_range (m N : ℕ) (hm : m ≤ N) :
    u m = ∑ k ∈ Finset.range (N + 1), summand m k := by
  change (∑ k ∈ Finset.range (m + 1), summand m k) = _
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  simp [summand, Nat.choose_eq_zero_of_lt hk]

private lemma choose_prev (n k : ℕ) :
    (n.choose k : ℚ) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) / ((n : ℚ) + 1) := by
  by_cases hk : k ≤ n + 1
  · have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h
    push_cast at h
    rw [eq_div_iff (by positivity)]
    exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]

private lemma choose_col_shift (n k : ℕ) (hk : k ≤ n + 3) :
    ((n + 3).choose (k + 1) : ℚ) =
      ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) / ((k : ℚ) + 1) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (n + 3) k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

private lemma centralBinom_succ (k : ℕ) :
    ((k + 1).centralBinom : ℚ) =
      (k.centralBinom : ℚ) * (2 * (2 * (k : ℚ) + 1)) / ((k : ℚ) + 1) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

private lemma summand_mul (m k : ℕ) :
    summand m k * (2 * (k : ℚ) - 1) = (m.choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) := by
  unfold summand
  exact div_mul_cancel₀ _ (two_mul_sub_one_ne_zero k)

private lemma certificate_mul (n k : ℕ) :
    certificate n k * (2 * (k : ℚ) - 1) =
      ((n + 3).choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) * (k : ℚ) ^ 3 * certificatePoly n k /
        (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2) := by
  unfold certificate
  have h2k : 2 * (k : ℚ) - 1 ≠ 0 := two_mul_sub_one_ne_zero k
  have hd : ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 ≠ 0 := by positivity
  field_simp

private lemma certificate_succ (n k : ℕ) (hk : k ≤ n + 3) :
    certificate n (k + 1) =
      ((n + 3).choose k : ℚ) ^ 2 * ((n : ℚ) + 3 - k) ^ 2 * (Nat.centralBinom k : ℚ) * 2 *
        certificatePoly n (k + 1) / (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2) := by
  unfold certificate
  rw [choose_col_shift n k hk, centralBinom_succ k]
  push_cast
  have h2k1 : 2 * ((k : ℚ) + 1) - 1 = 2 * (k : ℚ) + 1 := by ring
  rw [h2k1]
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2k1_ne : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℚ) + 3 ≠ 0 := by positivity
  field_simp

private lemma certificate_identity (n k : ℕ) (hk : k ≤ n + 3) :
    9 * ((n : ℚ) + 1) ^ 2 * summand n k
      - (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * summand (n + 1) k
      + (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * summand (n + 2) k
      - ((n : ℚ) + 3) ^ 2 * summand (n + 3) k
    = certificate n (k + 1) - certificate n k := by
  apply mul_right_cancel₀ (two_mul_sub_one_ne_zero k)
  simp only [sub_mul, add_mul, mul_assoc, summand_mul]
  rw [certificate_mul n k, certificate_succ n k hk]
  simp only [certificatePoly]
  rw [choose_prev n k, choose_prev (n + 1) k, choose_prev (n + 2) k]
  push_cast
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  ring

private def telescoper (n : ℕ) : ℚ :=
  9 * ((n : ℚ) + 1) ^ 2 * u n
    - (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * u (n + 1)
    + (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * u (n + 2)
    - ((n : ℚ) + 3) ^ 2 * u (n + 3)

private lemma telescoper_zero (n : ℕ) : telescoper n = 0 := by
  unfold telescoper
  rw [sum_to_range n (n + 3) (by omega),
    sum_to_range (n + 1) (n + 3) (by omega),
    sum_to_range (n + 2) (n + 3) (by omega),
    sum_to_range (n + 3) (n + 3) (by omega)]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ x ∈ Finset.range (n + 4),
        (9 * ((n : ℚ) + 1) ^ 2 * summand n x
          - (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * summand (n + 1) x
          + (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * summand (n + 2) x
          - ((n : ℚ) + 3) ^ 2 * summand (n + 3) x)
      = ∑ x ∈ Finset.range (n + 4), (certificate n (x + 1) - certificate n x) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    exact certificate_identity n k (by omega)
  rw [hsum, Finset.sum_range_sub (certificate n) (n + 4)]
  have hG0 : certificate n 0 = 0 := by simp [certificate]
  have hGend : certificate n (n + 4) = 0 := by simp [certificate]
  rw [hG0, hGend, sub_zero]

private lemma u_zero : u 0 = -1 := by
  simp [u, Nat.choose]

private lemma u_one : u 1 = 1 := by
  simp [u, Finset.sum_range_succ, Nat.choose]
  norm_num

private lemma u_two : u 2 = 9 := by
  simp [u, Finset.sum_range_succ, Nat.choose]
  norm_num

private def S (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, u k

private lemma S_step (n : ℕ) : S (n + 1) = S n + u n :=
  Finset.sum_range_succ _ _

private def A (n : ℕ) : ℚ := S n / (n : ℚ) ^ 2

private lemma a_eq (n : ℕ) : a n = (A n : ℝ) := rfl

private lemma S_eq (n : ℕ) : S n = (n : ℚ) ^ 2 * A n := by
  cases n with
  | zero => simp [S]
  | succ n =>
    symm
    rw [mul_comm, A, div_mul_cancel₀ _ (by positivity)]

/-- The telescoper for u is the negated second difference of this weighted residual. -/
private def residual (n : ℕ) : ℚ :=
  ((n : ℚ) + 1)^2 * (S (n + 2) + 9 * S n) - (10 * (n : ℚ)^2 + 4 * n) * S (n + 1)

private lemma residual_step (n : ℕ) :
    2 * residual (n + 1) - residual n - residual (n + 2) = telescoper n := by
  have diff (k : ℕ) : u k = S (k + 1) - S k := by rw [S_step]; ring
  unfold residual telescoper
  rw [diff n, diff (n + 1), diff (n + 2), diff (n + 3)]
  push_cast
  ring

private lemma residual_zero (n : ℕ) : residual n = 0 ∧ residual (n + 1) = 0 := by
  induction n with
  | zero =>
    norm_num [residual, S, Finset.sum_range_succ, u_zero, u_one, u_two]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    linarith only [ih.1, ih.2, residual_step n, telescoper_zero n]

private lemma recA (n : ℕ) :
    ((n : ℚ) + 2)^2 * A (n + 2) =
      (10 * (n : ℚ)^2 + 4 * n) * A (n + 1) - 9 * (n : ℚ)^2 * A n := by
  have h := (residual_zero n).1
  unfold residual at h
  rw [S_eq n, S_eq (n + 1), S_eq (n + 2)] at h
  push_cast at h
  apply mul_left_cancel₀ (a := ((n : ℚ) + 1)^2) (by positivity)
  linear_combination h

private lemma recA_div (n : ℕ) :
    A (n + 2) = ((10 * (n : ℚ)^2 + 4 * n) * A (n + 1) - 9 * (n : ℚ)^2 * A n) /
      ((n : ℚ) + 2)^2 := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact recA n

private lemma A2 : A 2 = 0 := by
  norm_num [A, S, u_zero, u_one, Finset.sum_range_succ]

private lemma A3 : A 3 = 1 := by
  norm_num [A, S, u_zero, u_one, u_two, Finset.sum_range_succ]

private lemma A4 : A 4 = 3 := by rw [recA_div 2, A3, A2]; norm_num
private lemma A5 : A 5 = 9 := by rw [recA_div 3, A4, A3]; norm_num
private lemma A6 : A 6 = 32 := by rw [recA_div 4, A5, A4]; norm_num
private lemma A7 : A 7 = 135 := by rw [recA_div 5, A6, A5]; norm_num
private lemma A8 : A 8 = 648 := by rw [recA_div 6, A7, A6]; norm_num
private lemma A9 : A 9 = 3409 := by rw [recA_div 7, A8, A7]; norm_num

private lemma rec_real (n : ℕ) :
    ((n : ℝ) + 2)^2 * a (n + 2) =
      (10 * (n : ℝ)^2 + 4 * n) * a (n + 1) - 9 * (n : ℝ)^2 * a n := by
  simp only [a_eq]
  exact_mod_cast recA n

private lemma positive_pair (n : ℕ) (hn : 3 ≤ n) :
    0 < a n ∧ 3 * a n ≤ a (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [a_eq, A3, A4]
  | succ n hn ih =>
    obtain ⟨ha, hstep⟩ := ih
    have ha' : 0 < a (n + 1) := (mul_pos (by norm_num) ha).trans_le hstep
    refine ⟨ha', le_of_sub_nonneg ?_⟩
    have hx : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 < ((n : ℝ) + 2)^2 := by positivity
    apply nonneg_of_mul_nonneg_left _ hd
    calc
      (a (n + 1 + 1) - 3 * a (n + 1)) * ((n : ℝ) + 2)^2 =
          3 * (n : ℝ)^2 * (a (n + 1) - 3 * a n) +
            4 * ((n : ℝ) - 3) * ((n : ℝ) + 1) * a (n + 1) := by
        linear_combination rec_real n
      _ ≥ 0 := add_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr hstep))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx))
          (by positivity)) ha'.le)

private lemma apos {n : ℕ} (hn : 3 ≤ n) : 0 < a n := (positive_pair n hn).1

private noncomputable def ratio (n : ℕ) : ℝ := a (n + 1) / a n

private lemma ratio_pos {n : ℕ} (hn : 3 ≤ n) : 0 < ratio n :=
  div_pos (apos (by omega)) (apos hn)

private noncomputable def step (x z : ℝ) : ℝ :=
  (10 * x^2 + 4 * x - 9 * x^2 / z) / (x + 2)^2

private lemma ratio_step (n : ℕ) (hn : 3 ≤ n) : ratio (n + 1) = step n (ratio n) := by
  have ha := (apos hn).ne'
  have ha' := (apos (show 3 ≤ n + 1 by omega)).ne'
  have hx : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold ratio step
  field_simp
  linear_combination rec_real n

private lemma step_lt {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hyz : y < z) :
    step x y < step x z := by
  unfold step
  exact div_lt_div_of_pos_right
    (sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) hy hyz) _) (by positivity)

/- For n ≥ 7 the ratio lies between 9(4n−9)/(4n+7) − 208/n⁴ and
   9(4n−9)/(4n+7). The two bounds agree through order n⁻³. -/
private def upperNum (x : ℝ) : ℝ := 9 * (4 * x - 9)
private def upperDen (x : ℝ) : ℝ := 4 * x + 7
private def lowerNum (x : ℝ) : ℝ := upperNum x * x^4 - 208 * upperDen x
private def lowerDen (x : ℝ) : ℝ := upperDen x * x^4

private noncomputable def upper (x : ℝ) : ℝ := upperNum x / upperDen x
private noncomputable def lower (x : ℝ) : ℝ := lowerNum x / lowerDen x

private lemma upperDen_pos {x : ℝ} (hx : 0 < x) : 0 < upperDen x := by
  unfold upperDen
  positivity

private lemma lowerDen_pos {x : ℝ} (hx : 0 < x) : 0 < lowerDen x := by
  unfold lowerDen
  exact mul_pos (upperDen_pos hx) (by positivity)

private lemma upperNum_pos {x : ℝ} (hx : 7 ≤ x) : 0 < upperNum x := by
  unfold upperNum
  linarith

private lemma lowerNum_pos {x : ℝ} (hx : 7 ≤ x) : 0 < lowerNum x := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ x = t + 7 :=
    ⟨x - 7, sub_nonneg.mpr hx, by ring⟩
  unfold lowerNum upperNum upperDen
  ring_nf
  positivity

private lemma step_fraction {x p q : ℝ} (hx : 0 < x) (hp : 0 < p) :
    step x (p / q) = ((10 * x^2 + 4 * x) * p - 9 * x^2 * q) / ((x + 2)^2 * p) := by
  have h : x + 2 ≠ 0 := by positivity
  unfold step
  field_simp [hp.ne', h]

private lemma step_upper {x : ℝ} (hx : 7 ≤ x) : step x (upper x) < upper (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  have hp := upperNum_pos hx
  unfold upper
  rw [step_fraction hx0 hp]
  apply (div_lt_div_iff₀ (by positivity) (upperDen_pos hx1)).mpr
  apply lt_of_sub_pos
  unfold upperNum upperDen
  ring_nf
  norm_num

private lemma step_lower {x : ℝ} (hx : 7 ≤ x) : lower (x + 1) < step x (lower x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  have hp := lowerNum_pos hx
  unfold lower
  rw [step_fraction hx0 hp]
  apply (div_lt_div_iff₀ (lowerDen_pos hx1) (by positivity)).mpr
  apply lt_of_sub_pos
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ x = t + 7 :=
    ⟨x - 7, sub_nonneg.mpr hx, by ring⟩
  unfold lowerNum lowerDen upperNum upperDen
  ring_nf
  positivity

private lemma envelope_rise {x : ℝ} (hx : 7 ≤ x) : upper x < lower (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  unfold upper lower
  apply (div_lt_div_iff₀ (upperDen_pos hx0) (lowerDen_pos hx1)).mpr
  apply lt_of_sub_pos
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ x = t + 7 :=
    ⟨x - 7, sub_nonneg.mpr hx, by ring⟩
  unfold lowerNum lowerDen upperNum upperDen
  ring_nf
  positivity

private lemma envelope_concave {x : ℝ} (hx : 7 ≤ x) :
    upper x * upper (x + 2) < lower (x + 1)^2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  have hx2 : 0 < x + 2 := by positivity
  unfold upper lower
  rw [div_mul_div_comm, div_pow]
  apply (div_lt_div_iff₀ (mul_pos (upperDen_pos hx0) (upperDen_pos hx2))
    (pow_pos (lowerDen_pos hx1) _)).mpr
  apply lt_of_sub_pos
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ x = t + 7 :=
    ⟨x - 7, sub_nonneg.mpr hx, by ring⟩
  unfold lowerNum lowerDen upperNum upperDen
  ring_nf
  positivity

private lemma envelope (n : ℕ) (hn : 7 ≤ n) : lower n < ratio n ∧ ratio n < upper n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ratio, a_eq, A7, A8, lower, upper, lowerNum, lowerDen, upperNum, upperDen]
  | succ n hn ih =>
    have hx : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have hx0 : (0 : ℝ) < n := by linarith
    have hl := div_pos (lowerNum_pos hx) (lowerDen_pos hx0)
    push_cast
    rw [ratio_step n (by omega)]
    exact ⟨(step_lower hx).trans (step_lt hx0 hl ih.1),
      (step_lt hx0 (ratio_pos (by omega)) ih.2).trans (step_upper hx)⟩

private lemma ratio_rises (n : ℕ) (hn : 4 ≤ n) : ratio n < ratio (n + 1) := by
  by_cases h : 7 ≤ n
  · have hx : (7 : ℝ) ≤ n := by exact_mod_cast h
    have hl := (envelope (n + 1) (by omega)).1
    push_cast at hl
    exact (envelope n h).2.trans ((envelope_rise hx).trans hl)
  · interval_cases n <;> norm_num [ratio, a_eq, A4, A5, A6, A7, A8]

private lemma ratio_log_concave (n : ℕ) (hn : 5 ≤ n) :
    ratio n * ratio (n + 2) < ratio (n + 1)^2 := by
  by_cases h : 7 ≤ n
  · have hx : (7 : ℝ) ≤ n := by exact_mod_cast h
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hu := (envelope (n + 2) (by omega)).2
    have hl := (envelope (n + 1) (by omega)).1
    push_cast at hu hl
    have hr := ratio_pos (show 3 ≤ n + 2 by omega)
    have hlpos : 0 < lower ((n : ℝ) + 1) :=
      div_pos (lowerNum_pos (by linarith)) (lowerDen_pos hp)
    calc
      ratio n * ratio (n + 2) < upper n * upper ((n : ℝ) + 2) :=
        mul_lt_mul_of_pos_left hu (ratio_pos (by omega)) |>.trans_le
          (mul_le_mul_of_nonneg_right (envelope n h).2.le (hr.trans hu).le)
      _ < lower ((n : ℝ) + 1)^2 := envelope_concave hx
      _ < ratio (n + 1)^2 := by gcongr
  · interval_cases n <;> norm_num [ratio, a_eq, A5, A6, A7, A8, A9]

private lemma ratio_limit : Tendsto ratio atTop (𝓝 9) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => upperDen n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hn
    have : 0 ≤ (n : ℝ) := by positivity
    unfold upperDen
    linarith
  have hsmall : Tendsto (fun n : ℕ => 144 / upperDen n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hd).const_mul 144
  have hu : Tendsto (fun n : ℕ => upper n) atTop (𝓝 9) := by
    have hconst : Tendsto (fun _ : ℕ => (9 : ℝ)) atTop (𝓝 9) := tendsto_const_nhds
    have hsub : Tendsto (fun n : ℕ => 9 - 144 / upperDen n) atTop (𝓝 9) := by
      simpa using hconst.sub hsmall
    apply hsub.congr
    intro n
    have hden : 0 < upperDen n := by unfold upperDen; positivity
    unfold upper upperNum
    field_simp
    unfold upperDen
    ring
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have herr : Tendsto (fun n : ℕ => 208 / (n : ℝ)^4) atTop (𝓝 0) := by
    simpa [div_pow, div_eq_mul_inv, inv_pow] using (hinv.pow 4).const_mul 208
  have hl : Tendsto (fun n : ℕ => lower n) atTop (𝓝 9) := by
    have hsub : Tendsto (fun n : ℕ => upper n - 208 / (n : ℝ)^4) atTop (𝓝 9) := by
      simpa using hu.sub herr
    apply hsub.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hden := (upperDen_pos hx).ne'
    unfold lower lowerNum lowerDen upper
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_ge_atTop 7).mono fun n hn => (envelope n hn).1.le)
    ((eventually_ge_atTop 7).mono fun n hn => (envelope n hn).2.le)

/- As in proofs/oeis-a245769.lean, log-concavity of the successive ratios
   propagates concavity of the logarithms of the roots via curvature. -/
private noncomputable def logA (n : ℕ) : ℝ := Real.log (a n)
private noncomputable def logRatio (n : ℕ) : ℝ := Real.log (ratio n)

/-- The negated second difference of the log roots, multiplied by n(n+1)(n+2). -/
private noncomputable def curvature (n : ℕ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) + 2) * logA (n + 1) -
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * logA n -
    (n : ℝ) * ((n : ℝ) + 1) * logA (n + 2)

private lemma log_step (n : ℕ) (hn : 3 ≤ n) : logA (n + 1) = logA n + logRatio n := by
  unfold logA logRatio ratio
  rw [Real.log_div (apos (by omega : 3 ≤ n + 1)).ne' (apos hn).ne']
  ring

private lemma log_concave (n : ℕ) (hn : 5 ≤ n) :
    logRatio n + logRatio (n + 2) < 2 * logRatio (n + 1) := by
  have h0 := ratio_pos (show 3 ≤ n by omega)
  have h2 := ratio_pos (show 3 ≤ n + 2 by omega)
  have h := Real.log_lt_log (mul_pos h0 h2) (ratio_log_concave n hn)
  rwa [Real.log_mul h0.ne' h2.ne', Real.log_pow, Nat.cast_ofNat] at h

private lemma curvature_step (n : ℕ) (hn : 5 ≤ n) :
    curvature (n + 1) - curvature n =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) *
        (2 * logRatio (n + 1) - logRatio n - logRatio (n + 2)) := by
  unfold curvature
  push_cast
  rw [show n + 1 + 2 = n + 2 + 1 by omega, show n + 1 + 1 = n + 2 by omega,
    log_step (n + 2) (by omega), log_step (n + 1) (by omega), log_step n (by omega)]
  ring

private lemma curvature_of_powers (n : ℕ) (hn : 3 ≤ n)
    (h : a n ^ ((n + 1) * (n + 2)) * a (n + 2) ^ (n * (n + 1)) <
      a (n + 1) ^ (2 * n * (n + 2))) : 0 < curvature n := by
  have h0 := pow_pos (apos hn) ((n + 1) * (n + 2))
  have h2 := pow_pos (apos (show 3 ≤ n + 2 by omega)) (n * (n + 1))
  have hlog := Real.log_lt_log (mul_pos h0 h2) h
  rw [Real.log_mul h0.ne' h2.ne', Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  unfold curvature logA
  linarith only [hlog]

private lemma curvature_small (n : ℕ) (hn : 3 ≤ n) (hm : n ≤ 5) : 0 < curvature n := by
  apply curvature_of_powers n hn
  interval_cases n <;> norm_num [a_eq, A3, A4, A5, A6, A7]

private lemma curvature_pos (n : ℕ) (hn : 3 ≤ n) : 0 < curvature n := by
  by_cases h : 5 ≤ n
  · clear hn
    induction n, h using Nat.le_induction with
    | base => exact curvature_small 5 (by omega) (by omega)
    | succ n hn ih =>
      have hinc : 0 < curvature (n + 1) - curvature n := by
        rw [curvature_step n hn]
        exact mul_pos (by positivity) (by linarith only [log_concave n hn])
      linarith
  · exact curvature_small n hn (by omega)

private noncomputable def rootRatio (n : ℕ) : ℝ :=
  a (n + 1) ^ (1 / ((n : ℝ) + 1)) / a n ^ (1 / (n : ℝ))

private lemma root_as_exp (n : ℕ) (hn : 3 ≤ n) :
    rootRatio n = Real.exp (logA (n + 1) / ((n : ℝ) + 1) - logA n / (n : ℝ)) := by
  simp only [rootRatio, logA, Real.rpow_def_of_pos (apos hn),
    Real.rpow_def_of_pos (apos (show 3 ≤ n + 1 by omega)), Real.exp_sub, mul_one_div]

private lemma root_falls (n : ℕ) (hn : 3 ≤ n) : rootRatio (n + 1) < rootRatio n := by
  rw [root_as_exp (n + 1) (by omega), root_as_exp n hn, Real.exp_lt_exp]
  push_cast
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  field_simp
  have h := curvature_pos n hn
  unfold curvature at h
  linarith only [h]

private lemma result : OMA.R_oeis_a246138_R1.H2 := by
  refine ⟨?_, ratio_limit, ?_, (eventually_ge_atTop 3).mono fun _ hn => apos hn⟩
  · exact strictMonoOn_of_lt_add_one (Set.ordConnected_Ici (a := 4))
      fun n _ hn _ => ratio_rises n hn
  · exact strictAntiOn_of_add_one_lt (Set.ordConnected_Ici (a := 3))
      fun n _ hn _ => root_falls n hn

end OMA.A246138

theorem OMA.solution : OMA.R_oeis_a246138_R1.H2 := OMA.A246138.result
