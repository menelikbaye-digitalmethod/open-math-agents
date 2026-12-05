import OMAStatements.S_oeis_a245769

/-!
# Ratio and root-ratio monotonicity for A245769

Zhi-Wei Sun conjectured in OEIS A245769 that `a(n+1)/a(n)` is strictly
increasing to `3 + 2 * sqrt 2` for `n ≥ 3` and that
`a(n+1)^(1/(n+1)) / a(n)^(1/n)` is strictly decreasing to `1` for `n ≥ 5`.
We prove the four-term Zeilberger recurrence using a rational telescoping
certificate, enclose `a(n+1)/a(n)` between explicit cubic polynomials in `1/n`
for `n ≥ 8`, deduce strict ratio monotonicity and strict log-concavity, and
transfer these via concave log-average curvature to the root ratios for `n ≥ 5`.
-/

section A245769Part1

namespace OMA.A245769.Recurrence
open Finset

noncomputable def U (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((n + k).choose k : ℝ)

private lemma shiftN (n k : ℕ) :
    (n.choose k : ℝ) * (n + 1) = ((n + 1).choose k : ℝ) * (n + 1 - (k : ℝ)) := by
  by_cases h : k ≤ n + 1
  · have eq := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using eq
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < k by omega)]

private lemma shiftK (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (n.choose k : ℝ) * (n - (k : ℝ)) := by
  by_cases h : k ≤ n
  · have z := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at z
    linarith
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]

lemma row_shift (n k : ℕ) :
    U n k = U (n + 1) k * ((n : ℝ) + 1 - k) / (n + k + 1) := by
  apply (eq_div_iff (by positivity)).mpr
  unfold U
  rw [show n + 1 + k = n + k + 1 by omega]
  have h := shiftN (n + k) k
  push_cast at h
  linear_combination (n.choose k : ℝ) * h + (((n + k + 1).choose k : ℕ) : ℝ) * shiftN n k

lemma col_shift (n k : ℕ) :
    U n (k + 1) = U n k * ((n : ℝ) - k) * (n + k + 1) / (k + 1) ^ 2 := by
  apply (eq_div_iff (by positivity)).mpr
  unfold U
  rw [show n + (k + 1) = n + k + 1 by omega]
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.add_one_mul_choose_eq (n + k) k)
  push_cast at h
  linear_combination ((k : ℝ) + 1) * (((n + k + 1).choose (k + 1) : ℕ) : ℝ) * shiftK n k -
    (n.choose k : ℝ) * ((n : ℝ) - k) * h

noncomputable def R (n k : ℝ) : ℝ :=
  -4 * (n + 2) * k ^ 2 / ((k + n + 1) * (k + n + 2) * (k + n + 3))

noncomputable def T (n k : ℕ) : ℝ := U n k / (2 * (k : ℝ) - 1)
noncomputable def G (n k : ℕ) : ℝ := U (n + 3) k * R n k

private lemma certificate (n k : ℕ) :
    ((n : ℝ) + 3) * T (n + 3) k - (7 * (n : ℝ) + 13) * T (n + 2) k +
      (7 * (n : ℝ) + 15) * T (n + 1) k - ((n : ℝ) + 1) * T n k =
      G n (k + 1) - G n k := by
  have hk : (2 * (k : ℝ) - 1) ≠ 0 := by
    cases k with
    | zero => norm_num
    | succ m => push_cast; linarith
  unfold T G
  rw [row_shift n k, row_shift (n + 1) k, row_shift (n + 2) k, col_shift (n + 3) k]
  unfold R
  push_cast
  field_simp [hk]
  ring

noncomputable def seq (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), T n k

theorem recurrence (n : ℕ) :
    ((n : ℝ) + 3) * seq (n + 3) =
      (7 * (n : ℝ) + 13) * seq (n + 2) - (7 * (n : ℝ) + 15) * seq (n + 1) +
        ((n : ℝ) + 1) * seq n := by
  have hz {m k : ℕ} (h : m < k) : T m k = 0 := by
    simp [T, U, Nat.choose_eq_zero_of_lt h]
  have e0 : (∑ k ∈ range (n + 4), T n k) = seq n := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    simp [hz (show n < n + 1 by omega), hz (show n < n + 2 by omega),
      hz (show n < n + 3 by omega), seq]
  have e1 : (∑ k ∈ range (n + 4), T (n + 1) k) = seq (n + 1) := by
    rw [sum_range_succ, sum_range_succ]
    simp [hz (show n + 1 < n + 2 by omega), hz (show n + 1 < n + 3 by omega), seq]
  have e2 : (∑ k ∈ range (n + 4), T (n + 2) k) = seq (n + 2) := by
    rw [sum_range_succ]
    simp [hz (show n + 2 < n + 3 by omega), seq]
  have eq := sum_congr (s₁ := range (n + 4)) rfl (fun k _ => certificate n k)
  have tel : (∑ k ∈ range (n + 4), (G n (k + 1) - G n k)) = G n (n + 4) - G n 0 :=
    sum_range_sub _ _
  have hi : G n (n + 4) = 0 := by simp [G, U]
  have lo : G n 0 = 0 := by simp [G, R]
  rw [tel, hi, lo, sub_zero] at eq
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, e0, e1, e2] at eq
  have e3 : (∑ k ∈ range (n + 4), T (n + 3) k) = seq (n + 3) := rfl
  rw [e3] at eq
  linarith only [eq]

end OMA.A245769.Recurrence

end A245769Part1

section A245769Part2

namespace OMA.A245769.Recurrence

open OMA.S_oeis_a245769

private lemma seq_eq (n : ℕ) : seq n = ((a n : ℚ) : ℝ) := by
  simp [seq, T, U, a, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_sub]

theorem registered (n : ℕ) :
    ((n : ℝ) + 3) * ((a (n + 3) : ℚ) : ℝ) =
      (7 * (n : ℝ) + 13) * ((a (n + 2) : ℚ) : ℝ) -
        (7 * (n : ℝ) + 15) * ((a (n + 1) : ℚ) : ℝ) +
        ((n : ℝ) + 1) * ((a n : ℚ) : ℝ) := by
  simpa only [seq_eq] using recurrence n

end OMA.A245769.Recurrence

end A245769Part2

section A245769Part3

namespace OMA.A245769

noncomputable def loNum (x : ℝ) : ℝ :=
  (192 + 128 * Real.sqrt 2) * x ^ 3 - (288 + 192 * Real.sqrt 2) * x ^ 2 +
    (192 + 102 * Real.sqrt 2) * x - (900 + 255 * Real.sqrt 2)

noncomputable def hiNum (x : ℝ) : ℝ := loNum x + 400
def den (x : ℝ) : ℝ := 64 * x ^ 3


private lemma sqrt2_bounds :
(1414213 : ℝ) / 1000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1414214 / 1000000 := by
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  exact ⟨by nlinarith only [sq, Real.sqrt_nonneg 2],
    by nlinarith only [sq, Real.sqrt_nonneg 2]⟩
private theorem lo_gt_den (x : ℝ) (hx : 8 ≤ x) : 0 < loNum x - den x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 8 := ⟨x - 8, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  obtain ⟨lb, ub⟩ := sqrt2_bounds
  have hc0 : 0 < (128 + 128 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc1 : 0 < (2784 + 2880 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc2 : 0 < (20160 + 21606 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc3 : 0 < (47740 + 53809 * Real.sqrt 2) := by linarith only [lb, ub]
  have key : ((((128 + 128 * Real.sqrt 2) * y + (2784 + 2880 * Real.sqrt 2)) * y +
      (20160 + 21606 * Real.sqrt 2)) * y + (47740 + 53809 * Real.sqrt 2)) = loNum (y + 8) - den (y + 8) := by
    unfold loNum den
    ring
  rw [← key]
  positivity

private theorem next_lo_pos (x : ℝ) (hx : 8 ≤ x) :
    0 < (7 * x + 13) * hiNum x * loNum (x + 1) * den (x + 2) -
      (7 * x + 15) * hiNum x * den (x + 1) * den (x + 2) +
      (x + 1) * den x * den (x + 1) * den (x + 2) -
      (x + 3) * hiNum x * loNum (x + 1) * loNum (x + 2) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 8 := ⟨x - 8, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  obtain ⟨lb, ub⟩ := sqrt2_bounds
  have hc0 : 0 < (20054016 + 15761408 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc1 : 0 < (1108761600 + 876100608 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc2 : 0 < (25844134656 + 20536951296 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc3 : 0 < (328362106368 + 262436725328 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc4 : 0 < (2446503056928 + 1965901396872 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc5 : 0 < (10627018368192 + 8574537769716 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc6 : 0 < (24695691969720 + 19940062073022 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc7 : 0 < (23339936436360 + 18697159159710 * Real.sqrt 2) := by linarith only [lb, ub]
  have key : ((((((((20054016 + 15761408 * Real.sqrt 2) * y +
      (1108761600 + 876100608 * Real.sqrt 2)) * y +
      (25844134656 + 20536951296 * Real.sqrt 2)) * y +
      (328362106368 + 262436725328 * Real.sqrt 2)) * y +
      (2446503056928 + 1965901396872 * Real.sqrt 2)) * y +
      (10627018368192 + 8574537769716 * Real.sqrt 2)) * y +
      (24695691969720 + 19940062073022 * Real.sqrt 2)) * y +
      (23339936436360 + 18697159159710 * Real.sqrt 2)) = (7 * (y + 8) + 13) * hiNum (y + 8) * loNum (y + 8 + 1) * den (y + 8 + 2) -
        (7 * (y + 8) + 15) * hiNum (y + 8) * den (y + 8 + 1) * den (y + 8 + 2) +
        ((y + 8) + 1) * den (y + 8) * den (y + 8 + 1) * den (y + 8 + 2) -
        ((y + 8) + 3) * hiNum (y + 8) * loNum (y + 8 + 1) * loNum (y + 8 + 2) := by
    unfold hiNum loNum den
    linear_combination -((((((((((((-2097152) * y + (-180879360)) * y + (-7005732864)) * y +
        (-160433324032)) * y + (-2405180805632)) * y + (-24660678942336)) * y +
        (-175095254342912)) * y + (-849904689265136)) * y + (-2698499354555040)) * y +
        (-5059595237936196)) * y + (-4253042390951580)) +
        (((((((((((-2097152) * y + (-183500800)) * y + (-7213449216)) * y +
        (-167751991296)) * y + (-2555651200512)) * y + (-26649686098176)) * y +
        (-192621118601944)) * y + (-952816781323964)) * y + (-3086720238678006)) * y +
        (-5913059072130249)) * y + (-5085842435024505)) * Real.sqrt 2) * sq
  rw [← key]
  positivity

private theorem next_hi_pos (x : ℝ) (hx : 8 ≤ x) :
    0 < (x + 3) * loNum x * hiNum (x + 1) * hiNum (x + 2) -
      (7 * x + 13) * loNum x * hiNum (x + 1) * den (x + 2) +
      (7 * x + 15) * loNum x * den (x + 1) * den (x + 2) -
      (x + 1) * den x * den (x + 1) * den (x + 2) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 8 := ⟨x - 8, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  obtain ⟨lb, ub⟩ := sqrt2_bounds
  have hc0 : 0 < ((-3670016) + 3899392 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc1 : 0 < ((-215833600) + 293716992 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc2 : 0 < ((-5431309056) + 9279573504 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc3 : 0 < ((-76487802368) + 159779517872 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc4 : 0 < ((-657338381728) + 1623297783928 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc5 : 0 < ((-3481028409792) + 9752135427084 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc6 : 0 < ((-10604463908120) + 32134567773378 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc7 : 0 < ((-14406190149160) + 44864390750690 * Real.sqrt 2) := by linarith only [lb, ub]
  have key : (((((((((-3670016) + 3899392 * Real.sqrt 2) * y +
      ((-215833600) + 293716992 * Real.sqrt 2)) * y +
      ((-5431309056) + 9279573504 * Real.sqrt 2)) * y +
      ((-76487802368) + 159779517872 * Real.sqrt 2)) * y +
      ((-657338381728) + 1623297783928 * Real.sqrt 2)) * y +
      ((-3481028409792) + 9752135427084 * Real.sqrt 2)) * y +
      ((-10604463908120) + 32134567773378 * Real.sqrt 2)) * y +
      ((-14406190149160) + 44864390750690 * Real.sqrt 2)) = ((y + 8) + 3) * loNum (y + 8) * hiNum (y + 8 + 1) * hiNum (y + 8 + 2) -
        (7 * (y + 8) + 13) * loNum (y + 8) * hiNum (y + 8 + 1) * den (y + 8 + 2) +
        (7 * (y + 8) + 15) * loNum (y + 8) * den (y + 8 + 1) * den (y + 8 + 2) -
        ((y + 8) + 1) * den (y + 8) * den (y + 8 + 1) * den (y + 8 + 2) := by
    unfold hiNum loNum den
    linear_combination -(((((((((((2097152 * y + 180879360) * y + 7005732864) * y +
        160439877632) * y + 2405547807232) * y + 24669335223936) * y +
        175206186515712) * y + 850732552626736) * y + 2702051270545440) * y +
        5067514034798996) * y + 4259743724258380) +
        ((((((((((2097152 * y + 183500800) * y + 7213449216) * y +
        167751991296) * y + 2555651200512) * y + 26649686098176) * y +
        192621118601944) * y + 952816781323964) * y + 3086720238678006) * y +
        5913059072130249) * y + 5085842435024505) * Real.sqrt 2) * sq
  rw [← key]
  positivity

private theorem rise_pos (x : ℝ) (hx : 8 ≤ x) :
    0 < loNum (x + 1) * den x - hiNum x * den (x + 1) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 8 := ⟨x - 8, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  obtain ⟨lb, ub⟩ := sqrt2_bounds
  have hc0 : 0 < (18432 + 12288 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc1 : 0 < (576512 + 404736 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc2 : 0 < (6835968 + 5036736 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc3 : 0 < (36517632 + 28086720 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc4 : 0 < (74347776 + 59252160 * Real.sqrt 2) := by linarith only [lb, ub]
  have key : (((((18432 + 12288 * Real.sqrt 2) * y + (576512 + 404736 * Real.sqrt 2)) * y +
      (6835968 + 5036736 * Real.sqrt 2)) * y + (36517632 + 28086720 * Real.sqrt 2)) * y +
      (74347776 + 59252160 * Real.sqrt 2)) = loNum (y + 8 + 1) * den (y + 8) - hiNum (y + 8) * den (y + 8 + 1) := by
    unfold hiNum loNum den
    ring
  rw [← key]
  positivity

private theorem concave_pos (x : ℝ) (hx : 8 ≤ x) :
    0 < loNum (x + 1) ^ 2 * den x * den (x + 2) -
      hiNum x * hiNum (x + 2) * den (x + 1) ^ 2 := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 8 := ⟨x - 8, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  obtain ⟨lb, ub⟩ := sqrt2_bounds
  have hc0 : 0 < (226492416 + 184549376 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc1 : 0 < (17100177408 + 14039384064 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc2 : 0 < (579782836224 + 479043256320 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc3 : 0 < (11607015882752 + 9634895757312 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc4 : 0 < (151425994555392 + 126009622462464 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc5 : 0 < (1336345806544896 + 1112034978594816 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc6 : 0 < (7980301753516032 + 6623317642641408 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc7 : 0 < (31085089249370112 + 25666053523144704 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc8 : 0 < (71595540959182848 + 58675577839681536 * Real.sqrt 2) := by linarith only [lb, ub]
  have hc9 : 0 < (74176770931384320 + 60228296169062400 * Real.sqrt 2) := by linarith only [lb, ub]
  have key : ((((((((((226492416 + 184549376 * Real.sqrt 2) * y +
      (17100177408 + 14039384064 * Real.sqrt 2)) * y +
      (579782836224 + 479043256320 * Real.sqrt 2)) * y +
      (11607015882752 + 9634895757312 * Real.sqrt 2)) * y +
      (151425994555392 + 126009622462464 * Real.sqrt 2)) * y +
      (1336345806544896 + 1112034978594816 * Real.sqrt 2)) * y +
      (7980301753516032 + 6623317642641408 * Real.sqrt 2)) * y +
      (31085089249370112 + 25666053523144704 * Real.sqrt 2)) * y +
      (71595540959182848 + 58675577839681536 * Real.sqrt 2)) * y +
      (74176770931384320 + 60228296169062400 * Real.sqrt 2)) = loNum (y + 8 + 1) ^ 2 * den (y + 8) * den (y + 8 + 2) -
        hiNum (y + 8) * hiNum (y + 8 + 2) * den (y + 8 + 1) ^ 2 := by
    unfold hiNum loNum den
    linear_combination -(((((((((201326592 * y + 15835594752) * y + 554617012224) * y +
        11353218318336) * y + 149708253609984) * y + 1318855770230784) * y +
        7762396252864512) * y + 29434799765458944) * y + 65253090227576832) * y +
        64433755637821440) * sq
  rw [← key]
  positivity

end OMA.A245769

namespace OMA.A245769
open Filter Topology OMA.S_oeis_a245769

noncomputable def lo (x : ℝ) : ℝ := loNum x / den x
noncomputable def hi (x : ℝ) : ℝ := hiNum x / den x

private noncomputable def advance (x z0 z1 : ℝ) : ℝ :=
  ((7 * x + 13) - ((7 * x + 15) - (x + 1) / z0) / z1) / (x + 3)

private theorem den_pos {x : ℝ} (h : 0 < x) : 0 < den x := by unfold den; positivity

private theorem one_lt_lo {x : ℝ} (hx : 8 ≤ x) : 1 < lo x := by
  unfold lo
  rw [one_lt_div (den_pos (by linarith))]
  linarith only [lo_gt_den x hx]

private theorem lo_pos {x : ℝ} (hx : 8 ≤ x) : 0 < lo x :=
  zero_lt_one.trans (one_lt_lo hx)

private theorem loNum_pos {x : ℝ} (hx : 8 ≤ x) : 0 < loNum x := by
  have := lo_gt_den x hx
  have := den_pos (show 0 < x by linarith)
  linarith

private theorem hiNum_pos {x : ℝ} (hx : 8 ≤ x) : 0 < hiNum x := by
  have := loNum_pos hx
  unfold hiNum
  linarith

private theorem hi_pos {x : ℝ} (hx : 8 ≤ x) : 0 < hi x :=
  div_pos (hiNum_pos hx) (den_pos (by linarith))

private theorem envelope_step {x z0 z1 : ℝ} (hx : 8 ≤ x)
    (hz0 : lo x ≤ z0 ∧ z0 ≤ hi x) (hz1 : lo (x + 1) ≤ z1 ∧ z1 ≤ hi (x + 1)) :
    lo (x + 2) ≤ advance x z0 z1 ∧ advance x z0 z1 ≤ hi (x + 2) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 8 ≤ x + 1 := by linarith
  have hx2 : 0 < x + 2 := by linarith
  have hx3 : 0 < x + 3 := by linarith
  have hd0 := den_pos hx0
  have hd1 := den_pos (show 0 < x + 1 by linarith)
  have hd2 := den_pos hx2
  have hl0p := loNum_pos hx
  have hh0p := hiNum_pos hx
  have hl1p := loNum_pos hx1
  have hh1p := hiNum_pos hx1
  have hl2p := loNum_pos (show 8 ≤ x + 2 by linarith)
  have hh2p := hiNum_pos (show 8 ≤ x + 2 by linarith)
  have hz0_gt1 : 1 < z0 := (one_lt_lo hx).trans_le hz0.1
  have hz0_pos : 0 < z0 := zero_lt_one.trans hz0_gt1
  have hz1_pos : 0 < z1 := (lo_pos hx1).trans_le hz1.1
  have hnum_pos : ∀ u, 1 ≤ u → 0 < (7 * x + 15) - (x + 1) / u := by
    intro u hu
    have hdiv : (x + 1) / u ≤ x + 1 := div_le_self (by linarith) hu
    linarith
  have anti0 : ∀ {a b v : ℝ}, 0 < a → a ≤ b → 0 < v →
      advance x b v ≤ advance x a v := by
    intro a b v ha hab hv
    apply div_le_div_of_nonneg_right _ hx3.le
    have hdiv : (x + 1) / b ≤ (x + 1) / a := div_le_div_of_nonneg_left (by linarith) ha hab
    have hsub : (7 * x + 15) - (x + 1) / a ≤ (7 * x + 15) - (x + 1) / b := by linarith
    linarith [div_le_div_of_nonneg_right hsub hv.le]
  have mono1 : ∀ {u c d : ℝ}, 1 ≤ u → 0 < c → c ≤ d →
      advance x u c ≤ advance x u d := by
    intro u c d hu hc hcd
    apply div_le_div_of_nonneg_right _ hx3.le
    have hdiv := div_le_div_of_nonneg_left (hnum_pos u hu).le hc hcd
    linarith
  have hlo_edge : lo (x + 2) ≤ advance x (hi x) (lo (x + 1)) := by
    unfold lo hi advance
    rw [div_div_eq_mul_div]
    field_simp [hd0, hd1, hd2, hh0p, hl1p, hx3]
    nlinarith only [next_lo_pos x hx]
  have hhi_edge : advance x (lo x) (hi (x + 1)) ≤ hi (x + 2) := by
    unfold hi lo advance
    rw [div_div_eq_mul_div]
    field_simp [hd0, hd1, hd2, hl0p, hh1p, hx3]
    nlinarith only [next_hi_pos x hx]
  refine ⟨?_, ?_⟩
  · calc lo (x + 2) ≤ advance x (hi x) (lo (x + 1)) := hlo_edge
      _ ≤ advance x z0 (lo (x + 1)) := anti0 hz0_pos hz0.2 (lo_pos hx1)
      _ ≤ advance x z0 z1 := mono1 hz0_gt1.le (lo_pos hx1) hz1.1
  · calc advance x z0 z1 ≤ advance x z0 (hi (x + 1)) := mono1 hz0_gt1.le hz1_pos hz1.2
      _ ≤ advance x (lo x) (hi (x + 1)) := anti0 (lo_pos hx) hz0.1 (hi_pos hx1)
      _ ≤ hi (x + 2) := hhi_edge

private theorem envelope_rise {x : ℝ} (hx : 8 ≤ x) : hi x < lo (x + 1) := by
  unfold hi lo
  rw [div_lt_div_iff₀ (den_pos (by linarith)) (den_pos (by linarith))]
  linarith only [rise_pos x hx]

private theorem envelope_concave {x : ℝ} (hx : 8 ≤ x) :
    hi x * hi (x + 2) < lo (x + 1) ^ 2 := by
  unfold hi lo
  rw [div_pow, div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos (den_pos (by linarith)) (den_pos (by linarith)))
      (pow_pos (den_pos (by linarith)) _)]
  nlinarith only [concave_pos x hx]

theorem one_le_a {n : ℕ} (hn : 1 ≤ n) : (1 : ℚ) ≤ a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : (0 : ℚ) ≤ ∑ x ∈ Finset.range m,
      ((m + 1).choose (x + 2) : ℚ) * ((m + 1 + (x + 2)).choose (x + 2) : ℚ) /
        (2 * ((x + 2 : ℕ) : ℚ) - 1) := by
    apply Finset.sum_nonneg
    intro x _
    apply div_nonneg (by positivity)
    push_cast
    linarith
  have h0 : ((m + 1).choose 0 : ℚ) * ((m + 1 + 0).choose 0 : ℚ) / (2 * ((0 : ℕ) : ℚ) - 1) = -1 := by
    norm_num
  have h1 : (2 : ℚ) ≤ ((m + 1).choose 1 : ℚ) * ((m + 1 + 1).choose 1 : ℚ) /
      (2 * ((1 : ℕ) : ℚ) - 1) := by
    simp only [Nat.choose_one_right, Nat.cast_one, mul_one]
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    push_cast
    nlinarith
  linarith

theorem apos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < ((a n : ℚ) : ℝ) := by
  have h : (1 : ℝ) ≤ ((a n : ℚ) : ℝ) := by exact_mod_cast one_le_a hn
  linarith

theorem rpos {n : ℕ} (hn : 1 ≤ n) : 0 < ratio n :=
  div_pos (apos (by omega)) (apos hn)

def RatRec : Prop := ∀ n : ℕ,
  ((n : ℝ) + 3) * ((a (n + 3) : ℚ) : ℝ) =
    (7 * (n : ℝ) + 13) * ((a (n + 2) : ℚ) : ℝ) -
      (7 * (n : ℝ) + 15) * ((a (n + 1) : ℚ) : ℝ) +
      ((n : ℝ) + 1) * ((a n : ℚ) : ℝ)

private theorem ratio_step (rec : RatRec) {n : ℕ} (hn : 1 ≤ n) :
    ratio (n + 2) = advance n (ratio n) (ratio (n + 1)) := by
  have ha0 : (0 : ℝ) < ((a n : ℚ) : ℝ) := apos hn
  have ha1 : (0 : ℝ) < ((a (n + 1) : ℚ) : ℝ) := apos (by omega)
  have ha2 : (0 : ℝ) < ((a (n + 2) : ℚ) : ℝ) := apos (by omega)
  have hx3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hr := rec n
  unfold ratio advance
  rw [show n + 2 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
  field_simp [ha0.ne', ha1.ne', ha2.ne', hx3.ne']
  linear_combination hr

private theorem base_vals :
    a 0 = -1 ∧ a 1 = 1 ∧ a 2 = 7 ∧ a 3 = 25 := by
  decide +kernel

private theorem first_vals :
    a 0 = -1 ∧ a 1 = 1 ∧ a 2 = 7 ∧ a 3 = 25 ∧
      a 4 = 87 ∧ a 5 = 329 ∧ a 6 = 1359 ∧ a 7 = 6001 ∧
      a 8 = 27759 ∧ a 9 = 132689 ∧ a 10 = 649815 := by
  obtain ⟨v0, v1, v2, v3⟩ := base_vals
  have h0r : ((a 0 : ℚ) : ℝ) = -1 := by exact_mod_cast v0
  have h1r : ((a 1 : ℚ) : ℝ) = 1 := by exact_mod_cast v1
  have h2r : ((a 2 : ℚ) : ℝ) = 7 := by exact_mod_cast v2
  have h3r : ((a 3 : ℚ) : ℝ) = 25 := by exact_mod_cast v3
  have h4r : ((a 4 : ℚ) : ℝ) = 87 := by
    have hr := Recurrence.registered 1
    push_cast at hr
    linarith [h1r, h2r, h3r]
  have h5r : ((a 5 : ℚ) : ℝ) = 329 := by
    have hr := Recurrence.registered 2
    push_cast at hr
    linarith [h2r, h3r, h4r]
  have h6r : ((a 6 : ℚ) : ℝ) = 1359 := by
    have hr := Recurrence.registered 3
    push_cast at hr
    linarith [h3r, h4r, h5r]
  have h7r : ((a 7 : ℚ) : ℝ) = 6001 := by
    have hr := Recurrence.registered 4
    push_cast at hr
    linarith [h4r, h5r, h6r]
  have h8r : ((a 8 : ℚ) : ℝ) = 27759 := by
    have hr := Recurrence.registered 5
    push_cast at hr
    linarith [h5r, h6r, h7r]
  have h9r : ((a 9 : ℚ) : ℝ) = 132689 := by
    have hr := Recurrence.registered 6
    push_cast at hr
    linarith [h6r, h7r, h8r]
  have h10r : ((a 10 : ℚ) : ℝ) = 649815 := by
    have hr := Recurrence.registered 7
    push_cast at hr
    linarith [h7r, h8r, h9r]
  refine ⟨v0, v1, v2, v3,
    by exact_mod_cast h4r, by exact_mod_cast h5r, by exact_mod_cast h6r,
    by exact_mod_cast h7r, by exact_mod_cast h8r, by exact_mod_cast h9r,
    by exact_mod_cast h10r⟩

private theorem envelope_pair (rec : RatRec) {n : ℕ} (hn : 8 ≤ n) :
    (lo n ≤ ratio n ∧ ratio n ≤ hi n) ∧
      (lo (n + 1) ≤ ratio (n + 1) ∧ ratio (n + 1) ≤ hi (n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨_, _, _, _, _, _, _, _, v8, v9, v10⟩ := first_vals
    have v8r : ((a 8 : ℚ) : ℝ) = 27759 := by exact_mod_cast v8
    have v9r : ((a 9 : ℚ) : ℝ) = 132689 := by exact_mod_cast v9
    have v10r : ((a 10 : ℚ) : ℝ) = 649815 := by exact_mod_cast v10
    have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    have lb : 1414213 / 1000000 < Real.sqrt 2 := by nlinarith only [sq, Real.sqrt_nonneg 2]
    have ub : Real.sqrt 2 < 1414214 / 1000000 := by nlinarith only [sq, Real.sqrt_nonneg 2]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [lo, hi, loNum, hiNum, den, ratio, v8r, v9r, v10r] <;>
      linarith only [lb, ub]
  | succ n hn ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    have hstep := envelope_step (by exact_mod_cast hn) ih.1 ih.2
    rw [show n + 1 + 1 = n + 2 by omega, ratio_step rec (by omega)]
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    exact hstep

theorem envelope (rec : RatRec) {n : ℕ} (hn : 8 ≤ n) :
    lo n ≤ ratio n ∧ ratio n ≤ hi n :=
  (envelope_pair rec hn).1

theorem ratio_increases (rec : RatRec) (n : ℕ) (hn : 3 ≤ n) :
    ratio n < ratio (n + 1) := by
  by_cases h : 8 ≤ n
  · have big : (8 : ℝ) ≤ n := by exact_mod_cast h
    have h0 := (envelope rec h).2
    have h1 := (envelope rec (n := n + 1) (by omega)).1
    push_cast at h1
    exact (h0.trans_lt (envelope_rise big)).trans_le h1
  · obtain ⟨_, _, _, v3, v4, v5, v6, v7, v8, v9, _⟩ := first_vals
    have v3r : ((a 3 : ℚ) : ℝ) = 25 := by exact_mod_cast v3
    have v4r : ((a 4 : ℚ) : ℝ) = 87 := by exact_mod_cast v4
    have v5r : ((a 5 : ℚ) : ℝ) = 329 := by exact_mod_cast v5
    have v6r : ((a 6 : ℚ) : ℝ) = 1359 := by exact_mod_cast v6
    have v7r : ((a 7 : ℚ) : ℝ) = 6001 := by exact_mod_cast v7
    have v8r : ((a 8 : ℚ) : ℝ) = 27759 := by exact_mod_cast v8
    have v9r : ((a 9 : ℚ) : ℝ) = 132689 := by exact_mod_cast v9
    have hn' : n ≤ 7 := by omega
    interval_cases n <;> norm_num [ratio, v3r, v4r, v5r, v6r, v7r, v8r, v9r]

theorem ratio_log_concave (rec : RatRec) (n : ℕ) (hn : 5 ≤ n) :
    ratio n * ratio (n + 2) < ratio (n + 1) ^ 2 := by
  by_cases h : 8 ≤ n
  · have big : (8 : ℝ) ≤ n := by exact_mod_cast h
    have h0 := (envelope rec h).2
    have h2 := (envelope rec (n := n + 2) (by omega)).2
    have h1 := (envelope rec (n := n + 1) (by omega)).1
    push_cast at h1 h2
    have hprod : ratio n * ratio (n + 2) ≤ hi n * hi (n + 2) :=
      mul_le_mul h0 h2 (rpos (by omega)).le (hi_pos big).le
    have hsq : lo (n + 1) ^ 2 ≤ ratio (n + 1) ^ 2 :=
      pow_le_pow_left₀ (lo_pos (by linarith)).le h1 2
    exact (hprod.trans_lt (envelope_concave big)).trans_le hsq
  · obtain ⟨_, _, _, _, _, v5, v6, v7, v8, v9, v10⟩ := first_vals
    have v5r : ((a 5 : ℚ) : ℝ) = 329 := by exact_mod_cast v5
    have v6r : ((a 6 : ℚ) : ℝ) = 1359 := by exact_mod_cast v6
    have v7r : ((a 7 : ℚ) : ℝ) = 6001 := by exact_mod_cast v7
    have v8r : ((a 8 : ℚ) : ℝ) = 27759 := by exact_mod_cast v8
    have v9r : ((a 9 : ℚ) : ℝ) = 132689 := by exact_mod_cast v9
    have v10r : ((a 10 : ℚ) : ℝ) = 649815 := by exact_mod_cast v10
    have hn' : n ≤ 7 := by omega
    interval_cases n <;> norm_num [ratio, v5r, v6r, v7r, v8r, v9r, v10r]

end OMA.A245769

end A245769Part3

section A245769Part4

namespace OMA.A245769
open Filter Topology OMA.S_oeis_a245769

private noncomputable def envelopePoly (c t : ℝ) : ℝ :=
  (192 + 128 * Real.sqrt 2 - (288 + 192 * Real.sqrt 2) * t +
    (192 + 102 * Real.sqrt 2) * t ^ 2 + (-(900 + 255 * Real.sqrt 2) + c) * t ^ 3) / 64

private theorem bound_limit (c : ℝ) :
    Tendsto (fun n : ℕ => (loNum n + c) / den n) atTop (𝓝 (3 + 2 * Real.sqrt 2)) := by
  have inv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have cont : Continuous (envelopePoly c) := by unfold envelopePoly; fun_prop
  have h := (cont.tendsto 0).comp inv
  have e : envelopePoly c 0 = 3 + 2 * Real.sqrt 2 := by unfold envelopePoly; ring
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change envelopePoly c (1 / (n : ℝ)) = _
  unfold envelopePoly loNum den
  have hpos : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem registered_ratio_limit (rec : RatRec) :
    Tendsto ratio atTop (𝓝 (3 + 2 * Real.sqrt 2)) := by
  have hlow : Tendsto (fun n : ℕ => lo n) atTop (𝓝 (3 + 2 * Real.sqrt 2)) := by
    simpa [lo] using bound_limit 0
  have hhigh : Tendsto (fun n : ℕ => hi n) atTop (𝓝 (3 + 2 * Real.sqrt 2)) := by
    simpa [hi, hiNum] using bound_limit 400
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    ((eventually_ge_atTop 8).mono fun _ hn => (envelope rec hn).1)
    ((eventually_ge_atTop 8).mono fun _ hn => (envelope rec hn).2)

end OMA.A245769

end A245769Part4

section A245769Part5

open Filter Topology Finset

namespace OMA.A245769

private def curvature (b x : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * (n * x n - b n) + n * ((n : ℝ) + 1) * (x n - x (n + 1))

theorem concave_averages (b x : ℕ → ℝ)
    (hb : ∀ n, 5 ≤ n → b (n + 1) = b n + x n)
    (hx : ∀ n, 5 ≤ n → x n + x (n + 2) < 2 * x (n + 1))
    (h5 : 0 < curvature b x 5)
    (n : ℕ) (hn : 5 ≤ n) :
    b (n + 2) / ((n : ℝ) + 2) - b (n + 1) / ((n : ℝ) + 1) <
      b (n + 1) / ((n : ℝ) + 1) - b n / n := by
  have hcurv : 0 < curvature b x n := by
    induction n, hn using Nat.le_induction with
    | base => exact h5
    | succ j hj ih =>
      have hpos : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) * (2 * x (j + 1) - x j - x (j + 2)) :=
        mul_pos (by positivity) (by linarith [hx j hj])
      have step : curvature b x j < curvature b x (j + 1) := by
        simp only [curvature, Nat.cast_add, Nat.cast_one, hb j hj]
        linarith only [hpos]
      exact ih.trans step
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnext1 : b (n + 1) = b n + x n := hb n hn
  have hnext2 : b (n + 2) = b n + x n + x (n + 1) := by rw [hb (n + 1) (by omega), hnext1]
  rw [hnext2, hnext1]
  field_simp [hn0.ne']
  unfold curvature at hcurv
  linarith only [hcurv]

theorem root_conclusions (A r s : ℕ → ℝ) (L : ℝ)
    (ha : ∀ n, 1 ≤ n → 0 < A n)
    (hr : ∀ n, 1 ≤ n → r n = A (n + 1) / A n)
    (hs : ∀ n, 1 ≤ n → s n = A (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / A n ^ ((1 : ℝ) / n))
    (ha1 : A 1 = 1)
    (hL : 0 < L)
    (lim : Tendsto r atTop (𝓝 L))
    (concave : ∀ n, 5 ≤ n → r n * r (n + 2) < r (n + 1) ^ 2)
    (hbase5 : A 5 ^ 21 * A 7 ^ 15 < A 6 ^ 35) :
    (∀ n : ℕ, 5 ≤ n → s (n + 1) < s n) ∧ Tendsto s atTop (𝓝 1) := by
  let b (n : ℕ) := Real.log (A n)
  let x (n : ℕ) := Real.log (r n)
  have rp {n} (hn : 1 ≤ n) : 0 < r n := by rw [hr n hn]; exact div_pos (ha _ (by omega)) (ha _ hn)
  have hb {n} (hn : 1 ≤ n) : b (n + 1) = b n + x n := by
    simp only [b, x, hr n hn, Real.log_div (ha (n + 1) (by omega)).ne' (ha n hn).ne']
    ring
  have hx {n} (hn : 5 ≤ n) : x n + x (n + 2) < 2 * x (n + 1) := by
    have h := Real.log_lt_log
      (mul_pos (rp (show 1 ≤ n by omega)) (rp (show 1 ≤ n + 2 by omega))) (concave n hn)
    rw [Real.log_mul (rp (show 1 ≤ n by omega)).ne' (rp (show 1 ≤ n + 2 by omega)).ne',
      Real.log_pow] at h
    push_cast at h
    simpa [x] using h
  have h5 : 0 < curvature b x 5 := by
    have hlog5 := Real.log_lt_log (mul_pos (pow_pos (ha 5 (by omega)) 21)
      (pow_pos (ha 7 (by omega)) 15)) hbase5
    rw [Real.log_mul (pow_pos (ha 5 (by omega)) 21).ne' (pow_pos (ha 7 (by omega)) 15).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog5
    change 21 * b 5 + 15 * b 7 < 35 * b 6 at hlog5
    have hb5 : b 6 = b 5 + x 5 := hb (by omega)
    have hb6 : b 7 = b 6 + x 6 := hb (by omega)
    unfold curvature
    norm_num
    linarith [hlog5, hb5, hb6]
  let avg (n : ℕ) := b n / (n : ℝ)
  have root {n} (hn : 1 ≤ n) : s n = Real.exp (avg (n + 1) - avg n) := by
    rw [hs n hn]
    simp only [avg, b, Real.rpow_def_of_pos (ha (n + 1) (by omega)),
      Real.rpow_def_of_pos (ha n hn), Nat.cast_add, Nat.cast_one, Real.exp_sub, mul_one_div]
  constructor
  · intro n hn
    rw [root (show 1 ≤ n + 1 by omega), root (show 1 ≤ n by omega), Real.exp_lt_exp]
    simpa [avg, Nat.cast_add, add_assoc] using
      concave_averages b x (fun k hk => hb (n := k) (by omega)) (fun k hk => hx (n := k) hk) h5 n hn
  · let x' (n : ℕ) := if n = 0 then 0 else x n
    have hsum {n} (hn : 1 ≤ n) : (∑ j ∈ range n, x' j) = b n := by
      induction n, hn using Nat.le_induction with
      | base => simp [x', b, ha1]
      | succ k hk ih =>
        rw [sum_range_succ, ih, hb hk]
        simp [x', show k ≠ 0 by omega]
    have hlog : Tendsto x atTop (𝓝 (Real.log L)) := (Real.continuousAt_log hL.ne').tendsto.comp lim
    have hlog' : Tendsto x' atTop (𝓝 (Real.log L)) := by
      apply hlog.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [x', show n ≠ 0 by omega]
    have havg' : Tendsto (fun n : ℕ => (∑ j ∈ range n, x' j) / (n : ℝ)) atTop (𝓝 (Real.log L)) := by
      simpa only [div_eq_inv_mul] using hlog'.cesaro
    have havg : Tendsto avg atTop (𝓝 (Real.log L)) := by
      apply havg'.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [avg, hsum hn]
    have hshift := havg.comp (tendsto_add_atTop_nat 1)
    have hd := (Real.continuous_exp.tendsto _).comp (hshift.sub havg)
    have hs_exp : Tendsto (fun n : ℕ => Real.exp (avg (n + 1) - avg n)) atTop (𝓝 1) := by
      simpa [Function.comp_def, sub_self] using hd
    apply hs_exp.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (root hn).symm

end OMA.A245769

end A245769Part5

section A245769Part6

namespace OMA.A245769
open Filter Topology OMA.S_oeis_a245769

theorem registered_root_conclusions
    (lim : Tendsto ratio atTop (𝓝 (3 + 2 * Real.sqrt 2)))
    (concave : ∀ n, 5 ≤ n → ratio n * ratio (n + 2) < ratio (n + 1) ^ 2) :
    (∀ n : ℕ, 5 ≤ n → rootRatio (n + 1) < rootRatio n) ∧
      Tendsto rootRatio atTop (𝓝 1) := by
  obtain ⟨_, v1, _, _, _, v5, v6, v7, _, _, _⟩ := first_vals
  have v1r : ((a 1 : ℚ) : ℝ) = 1 := by exact_mod_cast v1
  have v5r : ((a 5 : ℚ) : ℝ) = 329 := by exact_mod_cast v5
  have v6r : ((a 6 : ℚ) : ℝ) = 1359 := by exact_mod_cast v6
  have v7r : ((a 7 : ℚ) : ℝ) = 6001 := by exact_mod_cast v7
  have hbase5 : ((a 5 : ℚ) : ℝ) ^ 21 * ((a 7 : ℚ) : ℝ) ^ 15 < ((a 6 : ℚ) : ℝ) ^ 35 := by
    rw [v5r, v6r, v7r]
    norm_num
  exact root_conclusions (fun n => ((a n : ℚ) : ℝ)) ratio rootRatio (3 + 2 * Real.sqrt 2)
    (fun _ hn => apos hn) (fun _ _ => rfl) (fun _ _ => rfl) v1r (by positivity) lim concave hbase5

end OMA.A245769

end A245769Part6

theorem OMA.solution : type_of% @OMA.S_oeis_a245769.main := by
  have lim := OMA.A245769.registered_ratio_limit OMA.A245769.Recurrence.registered
  exact ⟨OMA.A245769.ratio_increases OMA.A245769.Recurrence.registered, lim,
    OMA.A245769.registered_root_conclusions lim
      (OMA.A245769.ratio_log_concave OMA.A245769.Recurrence.registered)⟩
