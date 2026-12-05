import OMAStatements.S_oeis_a060011
import Mathlib

open OMA.S_oeis_a060011

/-- `4^j` times the coefficient of `z^j` in `sqrt (1 - z)`: `1` for `j = 0`, `-2 * catalan (j - 1)` otherwise. -/
def OMA.cc (j : ℕ) : ℤ := if j = 0 then 1 else -(2 * (catalan (j - 1) : ℤ))

/-- The Taylor polynomial of `sqrt (1 - z)` of degree `k`. -/
noncomputable def OMA.T (k : ℕ) (z : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (OMA.cc j : ℝ) * (z / 4) ^ j

/-- `10 ^ p * OMA.T k (10 ^ (-n))` as an integer, valid when `p - j * n ≥ 2 * j` for `j ≤ k`. -/
def OMA.Sint (k n p : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), OMA.cc j * 5 ^ (p - j * n) * 2 ^ (p - j * n - 2 * j)


lemma OMA.A_catalan_le (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h1 : catalan n ≤ 4 ^ n := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
  exact_mod_cast h1

lemma OMA.A_catalan_pos (n : ℕ) : 0 < catalan n := by
  have h : 0 < (n + 1) * catalan n := by
    rw [succ_mul_catalan_eq_centralBinom]; exact Nat.centralBinom_pos n
  rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
  · simp [h0] at h
  · exact h0

lemma OMA.sqrt_bound (k : ℕ) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1 / 10) :
    0 < OMA.T k z - Real.sqrt (1 - z) ∧ OMA.T k z - Real.sqrt (1 - z) ≤ z ^ (k + 1) := by
  set x : ℝ := z / 4 with hx
  have hx0 : 0 < x := by positivity
  set a : ℕ → ℝ := fun j => (catalan j : ℝ) * x ^ j with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by simp only [ha]; positivity
  have hab : ∀ j, a j ≤ z ^ j := fun j => by
    simp only [ha]
    rw [show z = 4 * x by rw [hx]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_right (OMA.A_catalan_le j) (by positivity)
  have hgeo : Summable (fun j : ℕ => z ^ j) := summable_geometric_of_lt_one hz.le (by linarith)
  have hs : Summable a := Summable.of_nonneg_of_le ha0 hab hgeo
  have hsn : Summable (fun j => ‖a j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_of_nonneg (ha0 j)]; exact hab j) hgeo
  set S : ℝ := ∑' j, a j with hS
  -- Cauchy product with the Catalan convolution
  have hconv : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a kl.1 * a kl.2
      = (catalan (n + 1) : ℝ) * x ^ n := by
    intro n
    rw [catalan_succ', Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    simp only [ha, Nat.cast_mul, ← hkl, pow_add]
    ring
  have hSS : S * S = ∑' n, (catalan (n + 1) : ℝ) * x ^ n := by
    rw [hS, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn]
    exact tsum_congr hconv
  have hS1 : S = 1 + x * (S * S) := by
    rw [hSS, hS, hs.tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp [ha]
    · refine tsum_congr fun n => ?_
      simp only [ha, pow_succ]
      ring
  -- the geometric bound
  have hSle : S ≤ (1 - z)⁻¹ := by
    rw [hS, ← tsum_geometric_of_lt_one hz.le (by linarith)]
    exact hs.tsum_le_tsum hab hgeo
  have hS0 : 0 ≤ S := tsum_nonneg ha0
  set w : ℝ := x * S with hw
  have hw1 : w = x + w ^ 2 := by rw [hw]; linear_combination x * hS1
  have hwlt : 2 * w < 1 := by
    have h1 : (1 - z)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have : w ≤ x * 2 := by rw [hw]; exact mul_le_mul_of_nonneg_left (hSle.trans h1) hx0.le
    rw [hx] at this; linarith
  have hsqrt : Real.sqrt (1 - z) = 1 - 2 * w := by
    rw [show 1 - z = (1 - 2 * w) ^ 2 by rw [show z = 4 * x by rw [hx]; ring]; nlinarith [hw1]]
    exact Real.sqrt_sq (by linarith)
  -- the Taylor polynomial
  have hT : OMA.T k z = 1 - 2 * x * ∑ j ∈ Finset.range k, a j := by
    unfold OMA.T
    rw [Finset.sum_range_succ', Finset.mul_sum, ← hx]
    simp only [OMA.cc, ha, Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel,
      pow_zero, mul_one, Int.cast_one, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  -- the tail
  have hsk : Summable (fun i => a (i + k)) := (summable_nat_add_iff k).2 hs
  have hsplit := hs.sum_add_tsum_nat_add k
  have hdiff : OMA.T k z - Real.sqrt (1 - z) = 2 * x * ∑' i, a (i + k) := by
    rw [hT, hsqrt, hw]; linear_combination 2 * x * hS - 2 * x * hsplit
  have hR0 : 0 < ∑' i, a (i + k) := by
    refine hsk.tsum_pos (fun i => ha0 _) 0 ?_
    simp only [ha, zero_add]
    have := OMA.A_catalan_pos k
    positivity
  have hRle : ∑' i, a (i + k) ≤ z ^ k * (1 - z)⁻¹ := by
    have hgk : Summable (fun i : ℕ => z ^ (i + k)) := (summable_nat_add_iff k).2 hgeo
    calc ∑' i, a (i + k) ≤ ∑' i : ℕ, z ^ (i + k) := hsk.tsum_le_tsum (fun i => hab _) hgk
      _ = z ^ k * (1 - z)⁻¹ := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hz.le (by linarith), mul_comm]
  rw [hdiff]
  refine ⟨by positivity, ?_⟩
  have h1 : (1 - z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hzk : 0 ≤ z ^ k := by positivity
  calc 2 * x * ∑' i, a (i + k) ≤ 2 * x * (z ^ k * 2) := by
        gcongr; exact hRle.trans (mul_le_mul_of_nonneg_left h1 hzk)
    _ = z ^ (k + 1) := by rw [hx, pow_succ]; ring

lemma OMA.B_centralBinom_succ (k : ℕ) :
    (Nat.centralBinom (k + 1) : ℤ) = 4 * Nat.centralBinom k - 2 * catalan k := by
  have h1 := Nat.succ_mul_centralBinom_succ k
  have h2 := succ_mul_catalan_eq_centralBinom k
  have h1' : ((k : ℤ) + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    exact_mod_cast h1
  have h2' : ((k : ℤ) + 1) * catalan k = Nat.centralBinom k := by exact_mod_cast h2
  have hk : ((k : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination h1' + 2 * h2'

lemma OMA.cc_sum (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), OMA.cc j * 4 ^ (k - j) = (Nat.centralBinom k : ℤ) := by
  induction k with
  | zero => simp [OMA.cc]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, OMA.B_centralBinom_succ, ← ih,
      Finset.mul_sum]
    have hcc : OMA.cc (k + 1) = -(2 * (catalan k : ℤ)) := by simp [OMA.cc]
    rw [hcc, sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring

lemma OMA.B_digitalRoot_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a % 9 = b % 9) :
    digitalRoot a = digitalRoot b := by
  unfold digitalRoot
  rw [if_neg ha.ne', if_neg hb.ne']
  omega

lemma OMA.B_four_pow (k : ℕ) : (4 : ZMod 9) ^ k = 3 * k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h9 : (9 : ZMod 9) = 0 := rfl
    rw [pow_succ, ih]
    push_cast
    linear_combination (k : ZMod 9) * h9

lemma OMA.B_expand_step (a : ℕ) : ∃ S : Polynomial (ZMod 9),
    (1 + Polynomial.X) ^ (3 * a) = Polynomial.expand (ZMod 9) 3 ((1 + Polynomial.X) ^ a) +
      3 * (Polynomial.X + Polynomial.X ^ 2) * Polynomial.expand (ZMod 9) 3 S := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨(1 + Polynomial.X) ^ a + S * (1 + Polynomial.X), ?_⟩
    have h9 : (9 : Polynomial (ZMod 9)) = 0 := by
      have := CharP.cast_eq_zero (Polynomial (ZMod 9)) 9
      exact_mod_cast this
    rw [show 3 * (a + 1) = 3 * a + 3 by ring, pow_add, hS]
    simp only [map_add, map_mul, map_pow, map_one, Polynomial.expand_X]
    linear_combination ((Polynomial.X + Polynomial.X ^ 2) ^ 2 *
      Polynomial.expand (ZMod 9) 3 S) * h9

lemma OMA.B_choose_three_mul (a b : ℕ) :
    ((3 * a).choose (3 * b) : ZMod 9) = (a.choose b : ZMod 9) := by
  obtain ⟨S, hS⟩ := OMA.B_expand_step a
  have h := congrArg (fun p => Polynomial.coeff p (3 * b)) hS
  simp only [Polynomial.coeff_one_add_X_pow] at h
  rw [h, Polynomial.coeff_add, Polynomial.coeff_expand (by norm_num),
    if_pos (dvd_mul_right 3 b), Nat.mul_div_cancel_left b (by norm_num),
    Polynomial.coeff_one_add_X_pow]
  have h0 : ((3 * (Polynomial.X + Polynomial.X ^ 2) * Polynomial.expand (ZMod 9) 3 S :
      Polynomial (ZMod 9))).coeff (3 * b) = 0 := by
    rw [show (3 * (Polynomial.X + Polynomial.X ^ 2) * Polynomial.expand (ZMod 9) 3 S :
        Polynomial (ZMod 9)) = Polynomial.C 3 * (Polynomial.X ^ 1 * Polynomial.expand (ZMod 9) 3 S +
          Polynomial.X ^ 2 * Polynomial.expand (ZMod 9) 3 S) by
        rw [show (Polynomial.C 3 : Polynomial (ZMod 9)) = 3 from rfl]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_expand (by norm_num),
      Polynomial.coeff_expand (by norm_num)]
    split_ifs <;> first | omega | simp
  rw [h0, add_zero]

lemma OMA.part_two (k : ℕ) : blockDigit k = digitalRoot (catalan (3 * k)) := by
  unfold blockDigit
  have hcat : 0 < catalan (3 * k) := by
    have h := succ_mul_catalan_eq_centralBinom (3 * k)
    have hc := Nat.centralBinom_pos (3 * k)
    rw [← h] at hc
    exact Nat.pos_of_mul_pos_left hc
  have hpos : 0 < (2 * k).choose k * 7 ^ k :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  apply OMA.B_digitalRoot_eq hpos hcat
  rw [← ZMod.natCast_eq_natCast_iff']
  have h1 := succ_mul_catalan_eq_centralBinom (3 * k)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (3 * k) = 3 * (2 * k) by ring] at h1
  have h2 : ((3 * k + 1 : ℕ) : ZMod 9) * (catalan (3 * k) : ZMod 9) =
      ((2 * k).choose k : ZMod 9) := by
    rw [← Nat.cast_mul, h1, OMA.B_choose_three_mul]
  have h4 := OMA.B_four_pow k
  have h28 : (28 : ZMod 9) = 1 := rfl
  have h3 : (4 : ZMod 9) ^ k * 7 ^ k = 1 := by
    rw [← mul_pow, show (4 : ZMod 9) * 7 = 28 by norm_num, h28, one_pow]
  push_cast at h2 ⊢
  rw [← h2, ← h4]
  linear_combination (catalan (3 * k) : ZMod 9) * h3
lemma OMA.C_exp (k n p j : ℕ) (h : k * n + 2 * k + 1 ≤ p) (hj : j ≤ k) :
    ∃ f, p - j * n = f + 2 * j ∧ p - j * n - 2 * j = f ∧ 1 ≤ f ∧ p = f + 2 * j + j * n := by
  have hjn : j * n ≤ k * n := Nat.mul_le_mul_right n hj
  exact ⟨p - j * n - 2 * j, by omega, rfl, by omega, by omega⟩

lemma OMA.Sint_real (k n p : ℕ) (h : k * n + 2 * k + 1 ≤ p) :
    (OMA.Sint k n p : ℝ) = (10 : ℝ) ^ p * OMA.T k (1 / (10 : ℝ) ^ n) := by
  unfold OMA.Sint OMA.T
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨f, h1, h2, -, h4⟩ := OMA.C_exp k n p j h (by simpa [Nat.lt_succ_iff] using hj)
  rw [h2, h1, h4]
  have A : (5 : ℝ) ^ (f + 2 * j) = 5 ^ f * 25 ^ j := by rw [pow_add, pow_mul]; norm_num
  have key : ∀ a b : ℝ, (a * b) ^ (f + 2 * j + j * n) =
      a ^ f * b ^ f * (a ^ 2) ^ j * (b ^ 2) ^ j * ((a * b) ^ n) ^ j := fun a b => by ring
  have D := key 5 2
  rw [show (5 : ℝ) * 2 = 10 by norm_num, show (5 : ℝ) ^ 2 = 25 by norm_num,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at D
  have hX : ((10 : ℝ) ^ n) ^ j ≠ 0 := by positivity
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  rw [D, A, div_pow, div_pow, one_pow]
  field_simp

lemma OMA.Sint_dvd (k n p : ℕ) (h : k * n + 2 * k + 1 ≤ p) : (10 : ℤ) ∣ OMA.Sint k n p := by
  unfold OMA.Sint
  refine Finset.dvd_sum fun j hj => ?_
  obtain ⟨f, h1, h2, hf, -⟩ := OMA.C_exp k n p j h (by simpa [Nat.lt_succ_iff] using hj)
  rw [h2, h1, mul_assoc]
  refine Dvd.dvd.mul_left ?_ _
  rw [show (10 : ℤ) = 5 * 2 by norm_num]
  exact mul_dvd_mul (dvd_pow_self 5 (by omega)) (dvd_pow_self 2 (by omega))

lemma OMA.Sint_mod (k n p : ℕ) (h : k * n + 2 * k + 1 ≤ p) :
    (OMA.Sint k n p : ZMod 9) = (Nat.centralBinom k : ZMod 9) * 7 ^ k := by
  have hc := congrArg (Int.cast : ℤ → ZMod 9) (OMA.cc_sum k)
  push_cast at hc
  rw [← hc, Finset.sum_mul]
  unfold OMA.Sint
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  obtain ⟨f, h1, h2, -, -⟩ := OMA.C_exp k n p j h hjk
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [h2, h1, Nat.add_sub_cancel_left, pow_add, pow_add, pow_mul]
  have e1 : (5 : ZMod 9) ^ f * 2 ^ f = 1 := by
    rw [← mul_pow, show (5 : ZMod 9) * 2 = 1 by decide, one_pow]
  have e3 : (4 : ZMod 9) ^ d * 7 ^ d = 1 := by
    rw [← mul_pow, show (4 : ZMod 9) * 7 = 1 by decide, one_pow]
  rw [show (5 : ZMod 9) ^ 2 = 7 by decide]
  linear_combination (OMA.cc j : ZMod 9) * 7 ^ j * (e1 - e3)

lemma OMA.digit_lemma (y δ : ℝ) (S : ℤ) (hS : (10 : ℤ) ∣ S) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10)
    (hy : y = (S : ℝ) / 9 - δ) (hpos : 0 < y) :
    ⌊y⌋₊ % 10 = digitalRoot S.toNat := by
  have hSpos : 0 < S := by
    have : (0 : ℝ) < S := by linarith
    exact_mod_cast this
  have hr0 := Int.emod_nonneg (S - 1) (by norm_num : (9 : ℤ) ≠ 0)
  have hr9 := Int.emod_lt_of_pos (S - 1) (by norm_num : (0 : ℤ) < 9)
  have hfl : ⌊y⌋ = (S - 1) / 9 := by
    have hR : (S : ℝ) = 9 * (((S - 1) / 9 : ℤ) : ℝ) + (((S - 1) % 9 : ℤ) : ℝ) + 1 := by
      have : S = 9 * ((S - 1) / 9) + (S - 1) % 9 + 1 := by omega
      exact_mod_cast this
    have hr0' : (0 : ℝ) ≤ (((S - 1) % 9 : ℤ) : ℝ) := by exact_mod_cast hr0
    have hr9' : (((S - 1) % 9 : ℤ) : ℝ) ≤ 8 := by
      have : (S - 1) % 9 ≤ 8 := by omega
      exact_mod_cast this
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [← Int.floor_toNat, hfl]
  unfold digitalRoot
  obtain ⟨t, rfl⟩ := hS
  have hm10 : (10 * t - 1) / 9 % 10 = (10 * t - 1) % 9 + 1 := by
    have e : (10 * t - 1) / 9 = ((10 * t - 1) % 9 + 1) + 10 * ((10 * t - 1) / 9 - t) := by omega
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hN : (((10 * t).toNat - 1 : ℕ) : ℤ) = 10 * t - 1 := by omega
  have hM : (((10 * t - 1) / 9).toNat : ℤ) = (10 * t - 1) / 9 := Int.toNat_of_nonneg (by omega)
  rw [if_neg (by omega)]
  refine Int.natCast_inj.mp ?_
  rw [Nat.cast_add, Int.natCast_emod, Int.natCast_emod, hN, hM]
  exact hm10

lemma OMA.dr_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : (a : ZMod 9) = (b : ZMod 9)) :
    digitalRoot a = digitalRoot b := by
  have hm : a % 9 = b % 9 := (ZMod.natCast_eq_natCast_iff' a b 9).mp h
  unfold digitalRoot
  rw [if_neg (by omega), if_neg (by omega)]
  omega

lemma OMA.part_one (k : ℕ) : repeatsInBlock k (blockDigit k) := by
  intro q hq
  refine ⟨(2 * k + 2) * q + 1, ?_⟩
  intro n hn r h1 h2
  have hn1 : 1 ≤ n := by nlinarith
  have hr : 2 * k + 1 ≤ r := by
    by_contra hc
    have : q * r ≤ q * (2 * k) := Nat.mul_le_mul_left q (by omega)
    nlinarith
  have hrn : r < n := by
    by_contra hc
    have : q * n ≤ q * r := Nat.mul_le_mul_left q (by omega)
    omega
  set p := k * n + r with hp
  have hkp : k * n + 2 * k + 1 ≤ p := by omega
  set z : ℝ := 1 / (10 : ℝ) ^ n with hz
  have h10n : (10 : ℝ) ≤ (10 : ℝ) ^ n := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have hzpos : 0 < z := by positivity
  have hzle : z ≤ 1 / 10 := by
    rw [hz]
    exact one_div_le_one_div_of_le (by norm_num) h10n
  obtain ⟨hgap, hgap'⟩ := OMA.sqrt_bound k z hzpos hzle
  set δ : ℝ := (10 : ℝ) ^ p * (OMA.T k z - Real.sqrt (1 - z)) / 9 with hδ
  have hδpos : 0 < δ := by positivity
  have hpow : (10 : ℝ) ^ p * z ^ (k + 1) ≤ 1 / 10 := by
    have he : n * (k + 1) = p + (n * (k + 1) - p) := by
      have : p ≤ n * (k + 1) := by nlinarith
      omega
    have he1 : 1 ≤ n * (k + 1) - p := by
      have : p < n * (k + 1) := by nlinarith
      omega
    have hzk : z ^ (k + 1) = 1 / ((10 : ℝ) ^ p * (10 : ℝ) ^ (n * (k + 1) - p)) := by
      rw [hz, div_pow, one_pow, ← pow_mul, ← pow_add, ← he]
    rw [hzk]
    have h10e : (10 : ℝ) ≤ (10 : ℝ) ^ (n * (k + 1) - p) := by
      calc (10 : ℝ) = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (n * (k + 1) - p) := pow_le_pow_right₀ (by norm_num) he1
    have hp0 : (0 : ℝ) < (10 : ℝ) ^ p := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδle : δ ≤ 1 / 10 := by
    have : (10 : ℝ) ^ p * (OMA.T k z - Real.sqrt (1 - z)) ≤ (10 : ℝ) ^ p * z ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hgap' (by positivity)
    rw [hδ]
    linarith
  have hS := OMA.Sint_real k n p hkp
  have hy : (10 : ℝ) ^ p * bala n = (OMA.Sint k n p : ℝ) / 9 - δ := by
    rw [hS, hδ, bala, ← hz]
    ring
  have hsq : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith)
  have hypos : 0 < (10 : ℝ) ^ p * bala n := by
    unfold bala
    rw [← hz]
    positivity
  have hdig := OMA.digit_lemma ((10 : ℝ) ^ p * bala n) δ (OMA.Sint k n p) (OMA.Sint_dvd k n p hkp)
    hδpos hδle hy hypos
  unfold decimalDigit
  rw [hdig]
  have hSpos : 0 < OMA.Sint k n p := by
    have : (0 : ℝ) < (OMA.Sint k n p : ℝ) := by
      have : (0 : ℝ) < (OMA.Sint k n p : ℝ) / 9 := by linarith
      linarith
    exact_mod_cast this
  unfold blockDigit
  apply OMA.dr_eq
  · omega
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  · have hcast : ((OMA.Sint k n p).toNat : ZMod 9) = ((OMA.Sint k n p : ℤ) : ZMod 9) := by
      have : ((OMA.Sint k n p).toNat : ℤ) = OMA.Sint k n p := Int.toNat_of_nonneg hSpos.le
      rw [← this]
      push_cast
      rfl
    rw [hcast, OMA.Sint_mod k n p hkp, Nat.centralBinom_eq_two_mul_choose]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a060011.main := by
  intro k
  exact ⟨OMA.part_one k, OMA.part_two k⟩
