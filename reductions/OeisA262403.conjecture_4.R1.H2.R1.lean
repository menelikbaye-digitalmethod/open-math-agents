import OMAReductions.R_OeisA262403_conjecture_4_R1
import Mathlib.Data.Nat.Choose.Factorization

/-!
On every dyadic interval, the central binomial coefficient gives a lower
bound for the triangular prime counts. The resulting reciprocal sums
telescope. From forty onward, every interval sum is below one, and
distinct nested intervals give different sums.
-/

namespace OMA.R_OeisA262403_conjecture_4_R1_H2_R1

open Finset OeisA262403

private def reciprocal (n : ℕ) : ℚ := (primeCountTriangular n : ℚ)⁻¹
private def intervalSum (j k : ℕ) : ℚ := ∑ n ∈ Icc j k, reciprocal n

private theorem count_monotone : Monotone primeCountTriangular := by
  intro i j hij
  unfold primeCountTriangular
  apply Nat.monotone_primeCounting
  change i * (i + 1) / 2 ≤ j * (j + 1) / 2
  exact Nat.div_le_div_right (Nat.mul_le_mul hij (by omega))

private theorem choose_upper {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.primeCounting (2 * n) := by
  let B := n.centralBinom
  have sub : B.primeFactors ⊆ Nat.primesLE (2 * n) := by
    intro p hp
    have ppos : 0 < B.factorization p := by
      rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_two_mul_of_factorization_centralBinom_pos ppos,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∏ p ∈ B.primeFactors, p ^ B.factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne'
    _ ≤ ∏ _ ∈ B.primeFactors, 2 * n := by
      exact prod_le_prod' (fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2 * n))
    _ = (2 * n) ^ B.primeFactors.card := by simp
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by omega)
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card sub

private theorem exponent_small (t : ℕ) : t + 7 ≤ (2 : ℕ) ^ (t + 3) := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
      omega

private theorem prime_count_power (d : ℕ) (hd : 7 ≤ d) :
    15 * (2 : ℕ) ^ (d - 4) ≤ d * Nat.primeCounting (2 ^ d) := by
  let n := (2 : ℕ) ^ (d - 1)
  have nbig : 4 ≤ n := by
    change 2 ^ 2 ≤ (2 : ℕ) ^ (d - 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2 * n = (2 : ℕ) ^ d := by
    dsimp [n]
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have bound := (Nat.four_pow_lt_mul_centralBinom n nbig).trans_le
    (Nat.mul_le_mul_left n (choose_upper (by omega : 0 < n)))
  rw [eq] at bound
  have exp : (2 : ℕ) ^ (2 * n) < (2 : ℕ) ^ (d - 1 + d * Nat.primeCounting (2 ^ d)) := by
    rw [pow_add, pow_mul, pow_mul]
    rw [show (2 : ℕ) ^ 2 = 4 by rfl]
    exact bound
  have degrees := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp exp
  have dSmall : d ≤ 2 ^ (d - 4) := by
    simpa only [show d - 7 + 7 = d by omega, show d - 7 + 3 = d - 4 by omega]
      using exponent_small (d - 7)
  have extend : (2 : ℕ) ^ d = 16 * 2 ^ (d - 4) := by
    nth_rewrite 1 [show d = 4 + (d - 4) by omega]
    rw [pow_add]
    rfl
  rw [eq] at degrees
  have large : 16 * 2 ^ (d - 4) < d - 1 + d * Nat.primeCounting (2 ^ d) :=
    extend.symm.trans_lt degrees
  omega

private theorem at_power_triangular {j n : ℕ} (j6 : 6 ≤ j) (lo : 2 ^ j ≤ n) :
    2 ^ (2 * j - 1) ≤ Nat.triangular n := by
  change (2 : ℕ) ^ (2 * j - 1) ≤ n * (n + 1) / 2
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [← pow_succ, show 2 * j - 1 + 1 = j + j by omega, pow_add]
  exact Nat.mul_le_mul lo (lo.trans (Nat.le_succ _))

private theorem reciprocal_dyadic {j n : ℕ} (j6 : 6 ≤ j) (lo : 2 ^ j ≤ n) :
    reciprocal n ≤ (2 * (j : ℚ) - 1) / (15 * (2 : ℚ) ^ (2 * j - 5)) := by
  have count := (prime_count_power (2 * j - 1) (by omega)).trans
    (Nat.mul_le_mul_left (2 * j - 1) (Nat.monotone_primeCounting (at_power_triangular j6 lo)))
  change 15 * (2 : ℕ) ^ (2 * j - 1 - 4) ≤ (2 * j - 1) * primeCountTriangular n at count
  rw [show 2 * j - 1 - 4 = 2 * j - 5 by omega] at count
  have pos : 0 < primeCountTriangular n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at count
    have positive : 0 < 15 * (2 : ℕ) ^ (2 * j - 5) := by positivity
    omega
  have cast : (15 : ℚ) * (2 : ℚ) ^ (2 * j - 5) ≤ ((2 * j - 1 : ℕ) : ℚ) * primeCountTriangular n := by
    exact_mod_cast count
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)] at cast
  push_cast at cast
  unfold reciprocal
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)).mpr
  simpa [mul_comm] using cast

private def boundAt (j : ℕ) : ℚ := (32 / 15) * (4 * (j : ℚ) + 2) / (2 : ℚ) ^ j

private theorem reciprocal_block (j : ℕ) (j6 : 6 ≤ j) :
    (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), reciprocal n) ≤ boundAt j - boundAt (j + 1) := by
  have point : (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), reciprocal n) ≤
      ∑ _ ∈ Ico (2 ^ j) (2 ^ (j + 1)), (2 * (j : ℚ) - 1) / (15 * (2 : ℚ) ^ (2 * j - 5)) :=
    sum_le_sum (fun n hn => reciprocal_dyadic j6 (mem_Ico.mp hn).1)
  refine point.trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]
  push_cast
  unfold boundAt
  rw [Nat.cast_add, Nat.cast_one, pow_succ,
    show 2 * j - 5 = j + (j - 5) by omega, pow_add]
  have powSplit : (2 : ℚ) ^ j = 32 * (2 : ℚ) ^ (j - 5) := by
    nth_rewrite 1 [show j = 5 + (j - 5) by omega]
    rw [pow_add]
    norm_num
  rw [powSplit]
  field_simp
  <;> ring

private theorem dyadic_sum {start finish : ℕ} (h : start ≤ finish) (start6 : 6 ≤ start) :
    (∑ n ∈ Ico (2 ^ start) (2 ^ finish), reciprocal n) ≤ boundAt start - boundAt finish := by
  induction finish, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
      have hlow : (2 : ℕ) ^ start ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      have hhigh : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← sum_Ico_consecutive _ hlow hhigh]
      have hs := reciprocal_block j (by omega : 6 ≤ j)
      linarith

-- Begin prime count certificates
private def primeCard (lo hi : ℕ) : ℕ := ((Ico lo hi).filter Nat.Prime).card

private theorem primeCard_split {lo mid hi : ℕ} (left : lo ≤ mid) (right : mid ≤ hi) :
    primeCard lo hi = primeCard lo mid + primeCard mid hi := by
  unfold primeCard
  rw [← Ico_union_Ico_eq_Ico left right, filter_union, card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive lo mid hi).mono (filter_subset _ _) (filter_subset _ _)

private theorem primeCard_append {lo mid hi a b : ℕ}
    (left : lo ≤ mid) (right : mid ≤ hi)
    (h1 : primeCard lo mid = a) (h2 : primeCard mid hi = b) :
    primeCard lo hi = a + b := by
  rw [primeCard_split left right, h1, h2]

set_option maxRecDepth 5000 in
private theorem prime_card_0_30 : primeCard 0 30 = 10 := by decide +kernel

private theorem prime_count_30 : primeCard 0 30 = 10 := prime_card_0_30

set_option maxRecDepth 5000 in
private theorem prime_card_30_60 : primeCard 30 60 = 7 := by decide +kernel

private theorem prime_count_60 : primeCard 0 60 = 17 :=
  primeCard_append (by decide) (by decide) prime_count_30 prime_card_30_60

set_option maxRecDepth 5000 in
private theorem prime_card_60_90 : primeCard 60 90 = 7 := by decide +kernel

private theorem prime_count_90 : primeCard 0 90 = 24 :=
  primeCard_append (by decide) (by decide) prime_count_60 prime_card_60_90

set_option maxRecDepth 5000 in
private theorem prime_card_90_120 : primeCard 90 120 = 6 := by decide +kernel

private theorem prime_count_120 : primeCard 0 120 = 30 :=
  primeCard_append (by decide) (by decide) prime_count_90 prime_card_90_120

set_option maxRecDepth 5000 in
private theorem prime_card_120_150 : primeCard 120 150 = 5 := by decide +kernel

private theorem prime_count_150 : primeCard 0 150 = 35 :=
  primeCard_append (by decide) (by decide) prime_count_120 prime_card_120_150

set_option maxRecDepth 5000 in
private theorem prime_card_150_180 : primeCard 150 180 = 6 := by decide +kernel

private theorem prime_count_180 : primeCard 0 180 = 41 :=
  primeCard_append (by decide) (by decide) prime_count_150 prime_card_150_180

set_option maxRecDepth 5000 in
private theorem prime_card_180_210 : primeCard 180 210 = 5 := by decide +kernel

private theorem prime_count_210 : primeCard 0 210 = 46 :=
  primeCard_append (by decide) (by decide) prime_count_180 prime_card_180_210

set_option maxRecDepth 5000 in
private theorem prime_card_210_240 : primeCard 210 240 = 6 := by decide +kernel

private theorem prime_count_240 : primeCard 0 240 = 52 :=
  primeCard_append (by decide) (by decide) prime_count_210 prime_card_210_240

set_option maxRecDepth 5000 in
private theorem prime_card_240_270 : primeCard 240 270 = 5 := by decide +kernel

private theorem prime_count_270 : primeCard 0 270 = 57 :=
  primeCard_append (by decide) (by decide) prime_count_240 prime_card_240_270

set_option maxRecDepth 5000 in
private theorem prime_card_270_300 : primeCard 270 300 = 5 := by decide +kernel

private theorem prime_count_300 : primeCard 0 300 = 62 :=
  primeCard_append (by decide) (by decide) prime_count_270 prime_card_270_300

set_option maxRecDepth 5000 in
private theorem prime_card_300_330 : primeCard 300 330 = 4 := by decide +kernel

private theorem prime_count_330 : primeCard 0 330 = 66 :=
  primeCard_append (by decide) (by decide) prime_count_300 prime_card_300_330

set_option maxRecDepth 5000 in
private theorem prime_card_330_360 : primeCard 330 360 = 6 := by decide +kernel

private theorem prime_count_360 : primeCard 0 360 = 72 :=
  primeCard_append (by decide) (by decide) prime_count_330 prime_card_330_360

set_option maxRecDepth 5000 in
private theorem prime_card_360_390 : primeCard 360 390 = 5 := by decide +kernel

private theorem prime_count_390 : primeCard 0 390 = 77 :=
  primeCard_append (by decide) (by decide) prime_count_360 prime_card_360_390

set_option maxRecDepth 5000 in
private theorem prime_card_390_420 : primeCard 390 420 = 4 := by decide +kernel

private theorem prime_count_420 : primeCard 0 420 = 81 :=
  primeCard_append (by decide) (by decide) prime_count_390 prime_card_390_420

set_option maxRecDepth 5000 in
private theorem prime_card_420_450 : primeCard 420 450 = 6 := by decide +kernel

private theorem prime_count_450 : primeCard 0 450 = 87 :=
  primeCard_append (by decide) (by decide) prime_count_420 prime_card_420_450

set_option maxRecDepth 5000 in
private theorem prime_card_450_480 : primeCard 450 480 = 5 := by decide +kernel

private theorem prime_count_480 : primeCard 0 480 = 92 :=
  primeCard_append (by decide) (by decide) prime_count_450 prime_card_450_480

set_option maxRecDepth 5000 in
private theorem prime_card_480_510 : primeCard 480 510 = 5 := by decide +kernel

private theorem prime_count_510 : primeCard 0 510 = 97 :=
  primeCard_append (by decide) (by decide) prime_count_480 prime_card_480_510

set_option maxRecDepth 5000 in
private theorem prime_card_510_540 : primeCard 510 540 = 2 := by decide +kernel

private theorem prime_count_540 : primeCard 0 540 = 99 :=
  primeCard_append (by decide) (by decide) prime_count_510 prime_card_510_540

set_option maxRecDepth 5000 in
private theorem prime_card_540_570 : primeCard 540 570 = 5 := by decide +kernel

private theorem prime_count_570 : primeCard 0 570 = 104 :=
  primeCard_append (by decide) (by decide) prime_count_540 prime_card_540_570

set_option maxRecDepth 5000 in
private theorem prime_card_570_600 : primeCard 570 600 = 5 := by decide +kernel

private theorem prime_count_600 : primeCard 0 600 = 109 :=
  primeCard_append (by decide) (by decide) prime_count_570 prime_card_570_600

set_option maxRecDepth 5000 in
private theorem prime_card_600_630 : primeCard 600 630 = 5 := by decide +kernel

private theorem prime_count_630 : primeCard 0 630 = 114 :=
  primeCard_append (by decide) (by decide) prime_count_600 prime_card_600_630

set_option maxRecDepth 5000 in
private theorem prime_card_630_660 : primeCard 630 660 = 6 := by decide +kernel

private theorem prime_count_660 : primeCard 0 660 = 120 :=
  primeCard_append (by decide) (by decide) prime_count_630 prime_card_630_660

set_option maxRecDepth 5000 in
private theorem prime_card_660_690 : primeCard 660 690 = 4 := by decide +kernel

private theorem prime_count_690 : primeCard 0 690 = 124 :=
  primeCard_append (by decide) (by decide) prime_count_660 prime_card_660_690

set_option maxRecDepth 5000 in
private theorem prime_card_690_720 : primeCard 690 720 = 4 := by decide +kernel

private theorem prime_count_720 : primeCard 0 720 = 128 :=
  primeCard_append (by decide) (by decide) prime_count_690 prime_card_690_720

set_option maxRecDepth 5000 in
private theorem prime_card_720_750 : primeCard 720 750 = 4 := by decide +kernel

private theorem prime_count_750 : primeCard 0 750 = 132 :=
  primeCard_append (by decide) (by decide) prime_count_720 prime_card_720_750

set_option maxRecDepth 5000 in
private theorem prime_card_750_780 : primeCard 750 780 = 5 := by decide +kernel

private theorem prime_count_780 : primeCard 0 780 = 137 :=
  primeCard_append (by decide) (by decide) prime_count_750 prime_card_750_780

set_option maxRecDepth 5000 in
private theorem prime_card_780_810 : primeCard 780 810 = 3 := by decide +kernel

private theorem prime_count_810 : primeCard 0 810 = 140 :=
  primeCard_append (by decide) (by decide) prime_count_780 prime_card_780_810

set_option maxRecDepth 5000 in
private theorem prime_card_810_821 : primeCard 810 821 = 1 := by decide +kernel

private theorem prime_count_821 : primeCard 0 821 = 141 :=
  primeCard_append (by decide) (by decide) prime_count_810 prime_card_810_821

private theorem count40 : primeCountTriangular 40 = 141 := by
  unfold primeCountTriangular
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, ← Nat.Ico_zero_eq_range]
  exact prime_count_821

set_option maxRecDepth 5000 in
private theorem prime_card_821_851 : primeCard 821 851 = 5 := by decide +kernel

private theorem prime_count_851 : primeCard 0 851 = 146 :=
  primeCard_append (by decide) (by decide) prime_count_821 prime_card_821_851

set_option maxRecDepth 5000 in
private theorem prime_card_851_881 : primeCard 851 881 = 5 := by decide +kernel

private theorem prime_count_881 : primeCard 0 881 = 151 :=
  primeCard_append (by decide) (by decide) prime_count_851 prime_card_851_881

set_option maxRecDepth 5000 in
private theorem prime_card_881_911 : primeCard 881 911 = 4 := by decide +kernel

private theorem prime_count_911 : primeCard 0 911 = 155 :=
  primeCard_append (by decide) (by decide) prime_count_881 prime_card_881_911

set_option maxRecDepth 5000 in
private theorem prime_card_911_941 : primeCard 911 941 = 4 := by decide +kernel

private theorem prime_count_941 : primeCard 0 941 = 159 :=
  primeCard_append (by decide) (by decide) prime_count_911 prime_card_911_941

set_option maxRecDepth 5000 in
private theorem prime_card_941_971 : primeCard 941 971 = 4 := by decide +kernel

private theorem prime_count_971 : primeCard 0 971 = 163 :=
  primeCard_append (by decide) (by decide) prime_count_941 prime_card_941_971

set_option maxRecDepth 5000 in
private theorem prime_card_971_1001 : primeCard 971 1001 = 5 := by decide +kernel

private theorem prime_count_1001 : primeCard 0 1001 = 168 :=
  primeCard_append (by decide) (by decide) prime_count_971 prime_card_971_1001

set_option maxRecDepth 5000 in
private theorem prime_card_1001_1031 : primeCard 1001 1031 = 4 := by decide +kernel

private theorem prime_count_1031 : primeCard 0 1031 = 172 :=
  primeCard_append (by decide) (by decide) prime_count_1001 prime_card_1001_1031

set_option maxRecDepth 5000 in
private theorem prime_card_1031_1061 : primeCard 1031 1061 = 5 := by decide +kernel

private theorem prime_count_1061 : primeCard 0 1061 = 177 :=
  primeCard_append (by decide) (by decide) prime_count_1031 prime_card_1031_1061

set_option maxRecDepth 5000 in
private theorem prime_card_1061_1091 : primeCard 1061 1091 = 4 := by decide +kernel

private theorem prime_count_1091 : primeCard 0 1091 = 181 :=
  primeCard_append (by decide) (by decide) prime_count_1061 prime_card_1061_1091

set_option maxRecDepth 5000 in
private theorem prime_card_1091_1121 : primeCard 1091 1121 = 6 := by decide +kernel

private theorem prime_count_1121 : primeCard 0 1121 = 187 :=
  primeCard_append (by decide) (by decide) prime_count_1091 prime_card_1091_1121

set_option maxRecDepth 5000 in
private theorem prime_card_1121_1151 : primeCard 1121 1151 = 2 := by decide +kernel

private theorem prime_count_1151 : primeCard 0 1151 = 189 :=
  primeCard_append (by decide) (by decide) prime_count_1121 prime_card_1121_1151

set_option maxRecDepth 5000 in
private theorem prime_card_1151_1177 : primeCard 1151 1177 = 4 := by decide +kernel

private theorem prime_count_1177 : primeCard 0 1177 = 193 :=
  primeCard_append (by decide) (by decide) prime_count_1151 prime_card_1151_1177

private theorem count48 : primeCountTriangular 48 = 193 := by
  unfold primeCountTriangular
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, ← Nat.Ico_zero_eq_range]
  exact prime_count_1177

set_option maxRecDepth 5000 in
private theorem prime_card_1177_1207 : primeCard 1177 1207 = 4 := by decide +kernel

private theorem prime_count_1207 : primeCard 0 1207 = 197 :=
  primeCard_append (by decide) (by decide) prime_count_1177 prime_card_1177_1207

set_option maxRecDepth 5000 in
private theorem prime_card_1207_1237 : primeCard 1207 1237 = 5 := by decide +kernel

private theorem prime_count_1237 : primeCard 0 1237 = 202 :=
  primeCard_append (by decide) (by decide) prime_count_1207 prime_card_1207_1237

set_option maxRecDepth 5000 in
private theorem prime_card_1237_1267 : primeCard 1237 1267 = 3 := by decide +kernel

private theorem prime_count_1267 : primeCard 0 1267 = 205 :=
  primeCard_append (by decide) (by decide) prime_count_1237 prime_card_1237_1267

set_option maxRecDepth 5000 in
private theorem prime_card_1267_1297 : primeCard 1267 1297 = 5 := by decide +kernel

private theorem prime_count_1297 : primeCard 0 1297 = 210 :=
  primeCard_append (by decide) (by decide) prime_count_1267 prime_card_1267_1297

set_option maxRecDepth 5000 in
private theorem prime_card_1297_1327 : primeCard 1297 1327 = 6 := by decide +kernel

private theorem prime_count_1327 : primeCard 0 1327 = 216 :=
  primeCard_append (by decide) (by decide) prime_count_1297 prime_card_1297_1327

set_option maxRecDepth 5000 in
private theorem prime_card_1327_1357 : primeCard 1327 1357 = 1 := by decide +kernel

private theorem prime_count_1357 : primeCard 0 1357 = 217 :=
  primeCard_append (by decide) (by decide) prime_count_1327 prime_card_1327_1357

set_option maxRecDepth 5000 in
private theorem prime_card_1357_1387 : primeCard 1357 1387 = 4 := by decide +kernel

private theorem prime_count_1387 : primeCard 0 1387 = 221 :=
  primeCard_append (by decide) (by decide) prime_count_1357 prime_card_1357_1387

set_option maxRecDepth 5000 in
private theorem prime_card_1387_1417 : primeCard 1387 1417 = 2 := by decide +kernel

private theorem prime_count_1417 : primeCard 0 1417 = 223 :=
  primeCard_append (by decide) (by decide) prime_count_1387 prime_card_1387_1417

set_option maxRecDepth 5000 in
private theorem prime_card_1417_1447 : primeCard 1417 1447 = 5 := by decide +kernel

private theorem prime_count_1447 : primeCard 0 1447 = 228 :=
  primeCard_append (by decide) (by decide) prime_count_1417 prime_card_1417_1447

set_option maxRecDepth 5000 in
private theorem prime_card_1447_1477 : primeCard 1447 1477 = 5 := by decide +kernel

private theorem prime_count_1477 : primeCard 0 1477 = 233 :=
  primeCard_append (by decide) (by decide) prime_count_1447 prime_card_1447_1477

set_option maxRecDepth 5000 in
private theorem prime_card_1477_1507 : primeCard 1477 1507 = 6 := by decide +kernel

private theorem prime_count_1507 : primeCard 0 1507 = 239 :=
  primeCard_append (by decide) (by decide) prime_count_1477 prime_card_1477_1507

set_option maxRecDepth 5000 in
private theorem prime_card_1507_1537 : primeCard 1507 1537 = 3 := by decide +kernel

private theorem prime_count_1537 : primeCard 0 1537 = 242 :=
  primeCard_append (by decide) (by decide) prime_count_1507 prime_card_1507_1537

set_option maxRecDepth 5000 in
private theorem prime_card_1537_1567 : primeCard 1537 1567 = 4 := by decide +kernel

private theorem prime_count_1567 : primeCard 0 1567 = 246 :=
  primeCard_append (by decide) (by decide) prime_count_1537 prime_card_1537_1567

set_option maxRecDepth 5000 in
private theorem prime_card_1567_1597 : primeCard 1567 1597 = 4 := by decide +kernel

private theorem prime_count_1597 : primeCard 0 1597 = 250 :=
  primeCard_append (by decide) (by decide) prime_count_1567 prime_card_1567_1597

private theorem count56 : primeCountTriangular 56 = 250 := by
  unfold primeCountTriangular
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, ← Nat.Ico_zero_eq_range]
  exact prime_count_1597

private theorem fixed_block {a b c : ℕ} (hc : 0 < c) (lower : c ≤ primeCountTriangular a) :
    (∑ n ∈ Ico a b, reciprocal n) ≤ ((b - a : ℕ) : ℚ) / (c : ℚ) := by
  calc
    _ ≤ ∑ _ ∈ Ico a b, (1 : ℚ) / c := by
      apply sum_le_sum
      intro n hn
      have count := lower.trans (count_monotone (mem_Ico.mp hn).1)
      unfold reciprocal
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hc) (by exact_mod_cast count)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, mul_one_div]

private theorem short_sum :
    (∑ n ∈ Ico 40 64, reciprocal n) ≤ (8 / 141 : ℚ) + 8 / 193 + 8 / 250 := by
  have b1 := fixed_block (a := 40) (b := 48) (c := 141) (by decide) (by rw [count40])
  have b2 := fixed_block (a := 48) (b := 56) (c := 193) (by decide) (by rw [count48])
  have b3 := fixed_block (a := 56) (b := 64) (c := 250) (by decide) (by rw [count56])
  rw [← sum_Ico_consecutive reciprocal (m := 40) (n := 56) (k := 64) (by decide) (by decide),
    ← sum_Ico_consecutive reciprocal (m := 40) (n := 48) (k := 56) (by decide) (by decide)]
  norm_num at b1 b2 b3
  linarith

private theorem reciprocal_nonnegative (n : ℕ) : 0 ≤ reciprocal n := by
  unfold reciprocal
  positivity

private theorem reciprocal_positive {n : ℕ} (large : 40 ≤ n) : 0 < reciprocal n := by
  have count : 141 ≤ primeCountTriangular n := count40 ▸ count_monotone large
  unfold reciprocal
  exact inv_pos.mpr (by exact_mod_cast (show 0 < primeCountTriangular n by omega))

private theorem interval_lt_one {j k : ℕ} (large : 40 ≤ j) : intervalSum j k < 1 := by
  let finish := k + 6
  have finish6 : 6 ≤ finish := by dsimp [finish]; omega
  have size : k < (2 : ℕ) ^ finish := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [finish]; omega))
  have sub : Icc j k ⊆ Ico 40 (2 ^ finish) := by
    intro n hn
    obtain ⟨atLeast, atMost⟩ := mem_Icc.mp hn
    exact mem_Ico.mpr ⟨large.trans atLeast, atMost.trans_lt size⟩
  have tail := dyadic_sum finish6 (by decide : 6 ≤ 6)
  have left : 64 ≤ (2 : ℕ) ^ finish := by
    change (2 : ℕ) ^ 6 ≤ (2 : ℕ) ^ finish
    exact Nat.pow_le_pow_right (by decide) finish6
  calc
    _ ≤ ∑ n ∈ Ico 40 (2 ^ finish), reciprocal n :=
      sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => reciprocal_nonnegative n)
    _ = (∑ n ∈ Ico 40 64, reciprocal n) + ∑ n ∈ Ico 64 (2 ^ finish), reciprocal n :=
      (sum_Ico_consecutive reciprocal (by decide : 40 ≤ 64) left).symm
    _ ≤ ((8 / 141 : ℚ) + 8 / 193 + 8 / 250) + (boundAt 6 - boundAt finish) :=
      add_le_add short_sum tail
    _ < _ := by
      have nonnegative : 0 ≤ boundAt finish := by unfold boundAt; positivity
      norm_num [boundAt] at *
      linarith

private theorem interval_fract {j k : ℕ} (large : 40 ≤ j) :
    Int.fract (intervalSum j k) = intervalSum j k :=
  Int.fract_eq_self.mpr ⟨sum_nonneg (fun i _ => reciprocal_nonnegative i), interval_lt_one large⟩

private theorem nested_strict {a b c d : ℕ}
    (hc : 40 ≤ c) (lo : c ≤ a) (ordered : a ≤ b) (hi : b ≤ d)
    (different : (a, b) ≠ (c, d)) : intervalSum a b < intervalSum c d := by
  have sub : Icc a b ⊆ Icc c d := by
    intro i h
    obtain ⟨atLeast, atMost⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨lo.trans atLeast, atMost.trans hi⟩
  have hcd : c ≤ d := lo.trans (ordered.trans hi)
  by_cases left : c < a
  · apply sum_lt_sum_of_subset sub (mem_Icc.mpr ⟨le_rfl, hcd⟩)
      (fun h => left.not_ge (mem_Icc.mp h).1) (reciprocal_positive hc)
    exact fun i _ _ => reciprocal_nonnegative i
  have equal : a = c := by omega
  have right : b < d := by
    by_contra! nlt
    exact different (Prod.ext equal (by omega))
  apply sum_lt_sum_of_subset sub (mem_Icc.mpr ⟨hcd, le_rfl⟩)
    (fun h => right.not_ge (mem_Icc.mp h).2) (reciprocal_positive (hc.trans hcd))
  exact fun i _ _ => reciprocal_nonnegative i

/-- One interval starts before forty and some index exceeds forty. -/
def H1 : Prop :=
  ∀ j k s t : ℕ, 1 < j → j < 40 → j ≤ k → j ≤ s → s ≤ t → (j, k) ≠ (s, t) →
    ¬ (j ≤ 40 ∧ k ≤ 40 ∧ s ≤ 40 ∧ t ≤ 40) →
    Int.fract (intervalSum j k) ≠ Int.fract (intervalSum s t)

/-- For the large-start case, neither interval contains the other. -/
def H2 : Prop :=
  ∀ j k s t : ℕ, 40 ≤ j → j ≤ k → s ≤ t → j < s → k < t →
    intervalSum j k ≠ intervalSum s t

theorem main : H1 → H2 → OMA.R_OeisA262403_conjecture_4_R1.H2 := by
  intro early crossed j k s t j1 jk js st different same beyond
  change Int.fract (intervalSum j k) = Int.fract (intervalSum s t) at same
  by_cases small : j < 40
  · exact (early j k s t j1 small jk js st different beyond same).elim
  have large : 40 ≤ j := by omega
  have largeS : 40 ≤ s := large.trans js
  rw [interval_fract large, interval_fract largeS] at same
  by_cases containing : t ≤ k
  · exact (nested_strict large js st containing different.symm).ne same.symm |>.elim
  by_cases equal : j = s
  · exact (nested_strict largeS equal.ge jk (by omega) different).ne same |>.elim
  exact (crossed j k s t large jk st (by omega) (by omega) same).elim

end OMA.R_OeisA262403_conjecture_4_R1_H2_R1
