import OMAStatements.S_oeis_a309815
import Mathlib

namespace Israel

noncomputable def root : ℝ := Real.sqrt 2

theorem root_sq : root ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem root_bounds : 1 < root ∧ root < 3 / 2 := by
  unfold root
  constructor
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  · exact (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr (by norm_num)

def pair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => let (p, q) := pair n; (p + 2 * q, p + q)

def num (n : ℕ) : ℤ := (pair n).1
def den (n : ℕ) : ℤ := (pair n).2

theorem num_zero : num 0 = 1 := rfl
theorem den_zero : den 0 = 1 := rfl
theorem num_one : num 1 = 3 := rfl
theorem den_one : den 1 = 2 := rfl
theorem den_two : den 2 = 5 := rfl

theorem num_step (n : ℕ) : num (n + 1) = num n + 2 * den n := by
  unfold num den
  rw [pair]

theorem den_step (n : ℕ) : den (n + 1) = num n + den n := by
  unfold num den
  rw [pair]

theorem num_recur (n : ℕ) : num (n + 2) = 2 * num (n + 1) + num n := by
  rw [show n + 2 = n + 1 + 1 by omega, num_step (n + 1), den_step n, num_step n]
  ring

theorem den_recur (n : ℕ) : den (n + 2) = 2 * den (n + 1) + den n := by
  rw [show n + 2 = n + 1 + 1 by omega, den_step (n + 1), den_step n, num_step n]
  ring

theorem pell_bounds (n : ℕ) : 0 < den n ∧ den n ≤ num n ∧ num n ≤ 2 * den n := by
  induction n with
  | zero => norm_num [num_zero, den_zero]
  | succ n ih => rw [num_step, den_step]; omega

theorem den_mono : Monotone den := by
  apply monotone_nat_of_le_succ
  intro n
  have := pell_bounds n
  rw [den_step]
  omega

theorem num_odd (n : ℕ) : Odd (num n) := by
  induction n with
  | zero => exact ⟨0, by rw [num_zero]; norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + den n, by rw [num_step, hk]; ring⟩

theorem pell_norm (n : ℕ) : num n ^ 2 - 2 * den n ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [num_zero, den_zero]
  | succ n ih =>
    rw [num_step, den_step, pow_succ]
    linear_combination -ih

theorem det_sq (n : ℕ) :
    (num (n + 1) * den n - den (n + 1) * num n) ^ 2 = 1 := by
  have h : num (n + 1) * den n - den (n + 1) * num n = -(num n ^ 2 - 2 * den n ^ 2) := by
    rw [num_step, den_step]
    ring
  rw [h, pell_norm, neg_sq, ← pow_mul]
  exact (by rw [Nat.mul_comm, pow_mul]; norm_num)

theorem signed_error (n : ℕ) : (num n : ℝ) - root * (den n : ℝ) =
    -(1 + root) * ((num (n + 1) : ℝ) - root * (den (n + 1) : ℝ)) := by
  rw [num_step, den_step]
  push_cast
  linear_combination -((num n : ℝ) + (den n : ℝ)) * root_sq

theorem error_norm (n : ℕ) :
    |(num n : ℝ) - root * (den n : ℝ)| * ((num n : ℝ) + root * (den n : ℝ)) = 1 := by
  have hn := pell_bounds n
  have hp : 0 < (num n : ℝ) := by exact_mod_cast (show 0 < num n by omega)
  have hq : 0 < (den n : ℝ) := by exact_mod_cast hn.1
  have hroot : 0 ≤ root := root_bounds.1.le.trans' (by norm_num)
  have h : ((num n : ℝ) - root * (den n : ℝ)) * ((num n : ℝ) + root * (den n : ℝ)) =
      ((num n : ℝ) ^ 2 - 2 * (den n : ℝ) ^ 2) := by
    linear_combination -(den n : ℝ) ^ 2 * root_sq
  have hn' : (num n : ℝ) ^ 2 - 2 * (den n : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by
    exact_mod_cast pell_norm n
  rw [← abs_of_nonneg (by positivity : 0 ≤ (num n : ℝ) + root * (den n : ℝ)), ← abs_mul, h, hn']
  simp [abs_pow]

private theorem root_floor : ⌊root⌋ = 1 := by
  apply Int.floor_eq_iff.mpr
  have h := root_bounds
  push_cast
  constructor <;> linarith

private theorem tail_floor : ⌊root + 1⌋ = 2 := by
  apply Int.floor_eq_iff.mpr
  have h := root_bounds
  push_cast
  constructor <;> linarith

private theorem root_inv_fract : (root - 1)⁻¹ = root + 1 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination root_sq

private theorem stream_const (n : ℕ) :
    GenContFract.IntFractPair.stream root (n + 1) = some ⟨2, root - 1⟩ := by
  have hn : root - 1 ≠ 0 := ne_of_gt (sub_pos.mpr root_bounds.1)
  have htail : GenContFract.IntFractPair.of (root + 1) = ⟨2, root - 1⟩ := by
    unfold GenContFract.IntFractPair.of Int.fract
    rw [tail_floor]
    congr 1
    push_cast
    ring
  induction n with
  | zero =>
    simp only [GenContFract.IntFractPair.stream]
    change (if Int.fract root = 0 then none else
      some (GenContFract.IntFractPair.of (Int.fract root)⁻¹)) = _
    rw [Int.fract, root_floor, Int.cast_one, if_neg hn, root_inv_fract, htail]
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by rfl,
      GenContFract.IntFractPair.stream_succ_of_some ih hn]
    simp only [root_inv_fract, htail]

private theorem partial_den (n : ℕ) : (GenContFract.of root).s.get? n = some ⟨1, 2⟩ := by
  simpa only [Int.cast_ofNat] using GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_const n)

private theorem conts_eq (n : ℕ) : (GenContFract.of root).conts n = ⟨num n, den n⟩ := by
  have hh : (GenContFract.of root).h = 1 := by rw [GenContFract.of_h_eq_floor, root_floor, Int.cast_one]
  induction n using Nat.twoStepInduction with
  | zero => simp only [GenContFract.zeroth_cont_eq_h_one, hh, num_zero, den_zero, Int.cast_one]
  | one => rw [GenContFract.first_cont_eq (partial_den 0), hh, num_one, den_one]; norm_num
  | more n h₀ h₁ =>
    rw [GenContFract.conts_recurrence (partial_den (n + 1)) h₀ h₁, num_recur, den_recur]
    push_cast
    simp

/-- The recurrence enumerates the actual continued-fraction convergents. -/
theorem convs_eq (n : ℕ) : (GenContFract.of root).convs n = (num n : ℝ) / (den n : ℝ) := by
  rw [GenContFract.conv_eq_conts_a_div_conts_b, conts_eq]


end Israel

namespace Israel

/-- Among fractions with even denominator at most twice its own, a Pell convergent
minimizes absolute error. The parity restriction excludes the intervening mediant. -/
theorem even_denominator_best (n : ℕ) (k b : ℤ) (hb : 0 < b) (hbound : b ≤ den (n + 1)) :
    |(num (n + 1) : ℝ) / (den (n + 1) : ℝ) - root| ≤
      |(k : ℝ) / (2 * (b : ℝ)) - root| := by
  let p := num (n + 1)
  let q := den (n + 1)
  let p₀ := num n
  let q₀ := den n
  let t := 2 * b
  let D := p * q₀ - q * p₀
  let u := (k * q₀ - t * p₀) * D
  let v := (p * t - q * k) * D
  have hDs : D ^ 2 = 1 := det_sq n
  have hk : u * p + v * p₀ = k := by
    calc
      _ = k * D ^ 2 := by dsimp [u, v, D]; ring
      _ = _ := by rw [hDs, mul_one]
  have ht : u * q + v * q₀ = t := by
    calc
      _ = t * D ^ 2 := by dsimp [u, v, D]; ring
      _ = _ := by rw [hDs, mul_one]
  have hq : 0 < q := (pell_bounds (n + 1)).1
  have hq₀ : 0 < q₀ := (pell_bounds n).1
  have hqle : q₀ ≤ q := den_mono (by omega : n ≤ n + 1)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₀R : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hqleR : (q₀ : ℝ) ≤ q := by exact_mod_cast hqle
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by dsimp [t]; omega)
  have ht' : (u : ℝ) * q + (v : ℝ) * q₀ = t := by exact_mod_cast ht
  have hk' : (u : ℝ) * p + (v : ℝ) * p₀ = k := by exact_mod_cast hk
  have hs := root_bounds.1
  have hc : (q : ℝ) ≤ (q : ℝ) * (1 + root) - (q₀ : ℝ) := by
    linarith only [hqleR, le_mul_of_one_le_right hqR.le hs.le]
  have hComparison : (t : ℝ) ≤ (q : ℝ) * |(u : ℝ) - (1 + root) * (v : ℝ)| := by
    by_cases hv : v ≤ 0
    · have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv
      have ha : (t : ℝ) ≤ (q : ℝ) * ((u : ℝ) - (1 + root) * (v : ℝ)) := by
        have hpos : 0 ≤ (q : ℝ) * (1 + root) + q₀ := by positivity
        nlinarith only [ht', mul_nonneg (neg_nonneg.mpr hv') hpos]
      exact ha.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hqR.le)
    · have hvpos : 0 < v := lt_of_not_ge hv
      have hvR : (0 : ℝ) ≤ v := by exact_mod_cast hvpos.le
      have hNeg : (t : ℝ) ≤ (q : ℝ) * ((1 + root) * (v : ℝ) - (u : ℝ)) := by
        by_cases hu : u ≤ 0
        · have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu
          have hd : (0 : ℝ) ≤ (q : ℝ) * (1 + root) - q₀ := hqR.le.trans hc
          nlinarith only [ht', mul_nonneg hvR hd, mul_nonpos_of_nonneg_of_nonpos hqR.le hu']
        · have hu1 : u = 1 := by
            by_contra h
            have hu2 : 2 ≤ u := by omega
            have htmax : t ≤ 2 * q := by dsimp [t, q]; omega
            linarith only [ht, htmax, mul_le_mul_of_nonneg_right hu2 hq.le, mul_pos hvpos hq₀]
          have hv2 : 2 ≤ v := by
            by_contra! h
            have hv1 : v = 1 := by omega
            obtain ⟨w, hw⟩ := num_odd n
            have hstep : q = p₀ + q₀ := den_step n
            rw [hu1, hv1, one_mul, one_mul] at ht
            change p₀ = 2 * w + 1 at hw
            dsimp [t] at ht
            omega
          have hv2' : (2 : ℝ) ≤ v := by exact_mod_cast hv2
          have huR : (u : ℝ) = 1 := by exact_mod_cast hu1
          rw [huR, one_mul] at ht'
          rw [huR]
          have hD := mul_le_mul hc hv2' (by norm_num : (0 : ℝ) ≤ 2)
            (hqR.le.trans hc)
          nlinarith only [ht', hD]
      have hA : (1 + root) * (v : ℝ) - (u : ℝ) ≤ |(u : ℝ) - (1 + root) * (v : ℝ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact hNeg.trans (mul_le_mul_of_nonneg_left hA hqR.le)
  have hPrev : (p₀ : ℝ) - root * (q₀ : ℝ) =
      -(1 + root) * ((p : ℝ) - root * (q : ℝ)) := signed_error n
  have hError : (k : ℝ) - root * (t : ℝ) = ((u : ℝ) - (1 + root) * (v : ℝ)) *
      ((p : ℝ) - root * (q : ℝ)) := by
    linear_combination -hk' + root * ht' + v * hPrev
  have hqDiv : (p : ℝ) / (q : ℝ) - root = ((p : ℝ) - root * (q : ℝ)) / (q : ℝ) := by
    field_simp
  have htDiv : (k : ℝ) / (t : ℝ) - root = ((k : ℝ) - root * (t : ℝ)) / (t : ℝ) := by
    field_simp
  have hResult : |(p : ℝ) / (q : ℝ) - root| ≤ |(k : ℝ) / (t : ℝ) - root| := by
    simp only [hqDiv, htDiv, abs_div, abs_of_pos hqR, abs_of_pos htR, hError, abs_mul]
    apply (div_le_div_iff₀ hqR htR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hComparison (abs_nonneg ((p : ℝ) - root * (q : ℝ)))]
  simpa only [t, Int.cast_mul, Int.cast_ofNat] using hResult


end Israel

namespace Israel

noncomputable def nearest (a : ℕ) : ℤ := round (root + Real.sqrt a)

noncomputable def distance (a : ℕ) : ℝ := |root + Real.sqrt a - nearest a|

def IsRecord (a : ℕ) : Prop := 0 < a ∧ ∀ x < a, 0 < x → distance a < distance x

noncomputable def approximation (a : ℕ) : ℝ :=
  ((nearest a : ℝ) ^ 2 + 2 - (a : ℝ)) / (2 * (nearest a : ℝ))

private theorem nearest_mono : Monotone nearest := by
  intro x y h
  unfold nearest
  rw [round_eq, round_eq]
  exact Int.floor_mono (by gcongr)

private theorem nearest_lower {a : ℕ} (ha : 0 < a) : 2 ≤ nearest a := by
  have hs : (1 : ℝ) ≤ Real.sqrt a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ a by exact_mod_cast ha)
  unfold nearest
  rw [round_eq, Int.le_floor]
  push_cast
  linarith [root_bounds.1]

private theorem resid (a : ℕ) (b : ℤ) :
    (root + Real.sqrt a - (b : ℝ)) * ((b : ℝ) - root + Real.sqrt a) =
      -((b : ℝ) ^ 2 + 2 - (a : ℝ) - 2 * (b : ℝ) * root) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ a by positivity)
  linear_combination hs - root_sq

private theorem approx_error {a : ℕ} (ha : 0 < a) : |approximation a - root| =
    distance a * (((nearest a : ℝ) - root + Real.sqrt a) / (2 * (nearest a : ℝ))) := by
  have hlo := nearest_lower ha
  have hlo' : (2 : ℝ) ≤ nearest a := by exact_mod_cast hlo
  have hb : (0 : ℝ) < nearest a := by linarith
  have hf : 0 ≤ (nearest a : ℝ) - root + Real.sqrt a := by
    linarith [root_bounds.2, Real.sqrt_nonneg (a : ℝ)]
  unfold approximation distance
  have hb' : 0 < 2 * (nearest a : ℝ) := by positivity
  have hEq : ((nearest a : ℝ) ^ 2 + 2 - (a : ℝ)) / (2 * (nearest a : ℝ)) - root =
      (((nearest a : ℝ) ^ 2 + 2 - (a : ℝ)) - 2 * (nearest a : ℝ) * root) /
        (2 * (nearest a : ℝ)) := by field_simp
  rw [hEq, abs_div, abs_of_pos hb', ← abs_neg
    ((nearest a : ℝ) ^ 2 + 2 - (a : ℝ) - 2 * (nearest a : ℝ) * root),
    ← resid, abs_mul, abs_of_nonneg hf, mul_div_assoc]

private theorem nearer_factor {a x : ℕ} {q : ℤ}
    (hx : x < a) (hx0 : 0 < x) (hq : nearest a = q)
    (hsmall : (q : ℝ) * distance a < 1) (hClose : distance x ≤ distance a) :
    ((nearest x : ℝ) - root + Real.sqrt x) / (2 * (nearest x : ℝ)) <
      ((q : ℝ) - root + Real.sqrt a) / (2 * (q : ℝ)) := by
  let b := nearest x
  have hb : (2 : ℝ) ≤ b := by exact_mod_cast nearest_lower hx0
  have hbx : b ≤ q := hq ▸ nearest_mono hx.le
  have hbr : (0 : ℝ) < b := by linarith
  have hqr : (0 : ℝ) < q := hbr.trans_le (by exact_mod_cast hbx)
  change ((b : ℝ) - root + Real.sqrt x) / (2 * (b : ℝ)) <
    ((q : ℝ) - root + Real.sqrt a) / (2 * (q : ℝ))
  by_cases heq : b = q
  · rw [heq]
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * (q : ℝ))).mpr
    have hxR : (x : ℝ) < (a : ℝ) := by exact_mod_cast hx
    linarith only [Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ x by positivity) hxR]
  · have hgap : (1 : ℝ) ≤ (q : ℝ) - (b : ℝ) := by exact_mod_cast (show 1 ≤ q - b by omega)
    let e := root + Real.sqrt x - (b : ℝ)
    let E := root + Real.sqrt a - (q : ℝ)
    have habsE : |E| = distance a := by unfold distance; rw [hq]
    have habse : |e| = distance x := rfl
    have hAbs : |e| ≤ |E| := by rwa [habsE, habse]
    have hQ : (q : ℝ) * |E| < 1 := by rwa [habsE]
    have hE1 := mul_le_mul_of_nonneg_left ((le_abs_self e).trans hAbs) hqr.le
    have hE2 := mul_le_mul_of_nonneg_left (neg_le_abs E) hbr.le
    have hE3 : (b : ℝ) * |E| ≤ (q : ℝ) * |E| := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbx) (abs_nonneg _)
    have hGap := le_mul_of_one_le_right (show 0 ≤ 2 * root by linarith [root_bounds.1]) hgap
    have hTwice : 2 < 2 * root := by linarith [root_bounds.1]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [e, E] at hE1 hE2
    nlinarith only [hE1, hE2, hE3, hQ, hGap, hTwice]

/-- Each Pell convergent of index at least two occurs at a strict record. -/
theorem large_record (j : ℕ) (hj : 1 ≤ j) :
    ∃ a : ℕ, IsRecord a ∧ approximation a = (num (j + 1) : ℝ) / (den (j + 1) : ℝ) := by
  let p := num (j + 1)
  let q := den (j + 1)
  let a := (q ^ 2 + 2 - 2 * p).toNat
  have hq5 : 5 ≤ q := by
    simpa only [den_two] using den_mono (show 2 ≤ j + 1 by omega)
  have hqb := pell_bounds (j + 1)
  have hpb : q ≤ p ∧ p ≤ 2 * q := hqb.2
  have haZ : 0 < q ^ 2 + 2 - 2 * p := by
    nlinarith only [hpb.2, hq5, mul_le_mul_of_nonneg_right hq5 (show 0 ≤ q by omega)]
  have haInt : (a : ℤ) = q ^ 2 + 2 - 2 * p := Int.toNat_of_nonneg haZ.le
  have ha : 0 < a := by exact_mod_cast (show (0 : ℤ) < a by rw [haInt]; exact haZ)
  have haCast : (a : ℝ) = (q : ℝ) ^ 2 + 2 - 2 * (p : ℝ) := by
    exact_mod_cast haInt
  have hq5' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hqr : (0 : ℝ) < q := by linarith
  have hpr : (q : ℝ) ≤ p := by exact_mod_cast hpb.1
  let E := root + Real.sqrt a - (q : ℝ)
  let F := (q : ℝ) - root + Real.sqrt a
  have hF : 1 < F := by dsimp [F]; linarith [root_bounds.2, Real.sqrt_nonneg (a : ℝ)]
  have hFr : 0 < F := by linarith
  have hid : E * F = -2 * ((p : ℝ) - root * (q : ℝ)) := by
    have h := resid a q
    change E * F = _ at h
    linarith only [h, haCast]
  have hErr : |E| * F = 2 * |(p : ℝ) - root * (q : ℝ)| := by
    rw [← abs_of_pos hFr, ← abs_mul, hid, abs_mul]
    norm_num
  have hn : |(p : ℝ) - root * (q : ℝ)| * ((p : ℝ) + root * (q : ℝ)) = 1 := error_norm (j + 1)
  have hbs : 2 * (q : ℝ) ≤ (p : ℝ) + root * (q : ℝ) := by
    linarith only [hpr, le_mul_of_one_le_left hqr.le root_bounds.1.le]
  have hP := mul_le_mul_of_nonneg_left hbs (abs_nonneg ((p : ℝ) - root * (q : ℝ)))
  have hQL : (q : ℝ) * (|E| * F) ≤ 1 := by rw [hErr]; nlinarith only [hP, hn]
  have hsmall : (q : ℝ) * |E| < 1 := by
    by_contra! hbad
    nlinarith only [hQL, mul_le_mul_of_nonneg_right hbad hFr.le, hF]
  have hEpos : 0 < |E| := by
    by_contra! h
    have h0 : |E| = 0 := le_antisymm h (abs_nonneg _)
    rw [h0, zero_mul] at hErr
    have hAbs : |(p : ℝ) - root * (q : ℝ)| = 0 := by linarith only [hErr]
    rw [hAbs, zero_mul] at hn
    norm_num at hn
  have hhalf : |E| < 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hq5' (abs_nonneg E)
    linarith only [hsmall, h]
  have hAq : nearest a = q := by
    unfold nearest
    apply round_eq_iff.mpr
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hhalf
    constructor <;> dsimp [E] at hlo hhi ⊢ <;> linarith
  have hApprox : approximation a = (p : ℝ) / (q : ℝ) := by
    unfold approximation
    rw [hAq, haCast]
    field_simp
    ring
  have hRec : IsRecord a := by
    refine ⟨ha, ?_⟩
    intro x hx hx0
    by_contra! hCheat
    let b := nearest x
    have hb : 0 < b := by have h := nearest_lower hx0; omega
    have hxb : b ≤ q := by rw [← hAq]; exact nearest_mono hx.le
    have hBest := even_denominator_best j (b ^ 2 + 2 - (x : ℤ)) b hb hxb
    have hBest' : |approximation a - root| ≤ |approximation x - root| := by
      rw [hApprox]
      unfold approximation
      push_cast at hBest
      exact hBest
    rw [approx_error ha, approx_error hx0, hAq] at hBest'
    have hAErr : distance a = |E| := by unfold distance; rw [hAq]
    have hf := nearer_factor hx hx0 hAq (by rwa [hAErr]) hCheat
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast nearest_lower hx0
    have hNonneg : 0 ≤ ((nearest x : ℝ) - root + Real.sqrt x) / (2 * (nearest x : ℝ)) := by
      change 0 ≤ ((b : ℝ) - root + Real.sqrt x) / (2 * (b : ℝ))
      exact div_nonneg (by linarith [root_bounds.2, Real.sqrt_nonneg (x : ℝ)]) (by positivity)
    exact hBest'.not_gt ((mul_le_mul_of_nonneg_right hCheat hNonneg).trans_lt
      (mul_lt_mul_of_pos_left hf (by rwa [hAErr])))
  exact ⟨a, hRec, hApprox⟩


end Israel

namespace Israel

/-- The first nontrivial convergent is already realized at the second record. -/
theorem first_record : IsRecord 2 ∧ approximation 2 = (num 1 : ℝ) / (den 1 : ℝ) := by
  have hlo : (7 / 5 : ℝ) < root := by
    unfold root
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi := root_bounds.2
  have h₁ : nearest 1 = 2 := by
    unfold nearest
    apply round_eq_iff.mpr
    simp only [Set.mem_Ico, Int.cast_ofNat, Nat.cast_one, Real.sqrt_one]
    constructor <;> linarith
  have h₂ : nearest 2 = 3 := by
    unfold nearest
    apply round_eq_iff.mpr
    change (3 : ℝ) - 1 / 2 ≤ root + root ∧ root + root < (3 : ℝ) + 1 / 2
    constructor <;> linarith
  refine ⟨⟨by decide, ?_⟩, by norm_num [approximation, h₂, num_one, den_one]⟩
  intro x hx hx0
  have hx1 : x = 1 := by omega
  subst x
  unfold distance
  rw [h₁, h₂]
  simp only [Int.cast_ofNat, Nat.cast_one]
  change |root + root - 3| < |root + Real.sqrt 1 - 2|
  rw [Real.sqrt_one, abs_of_neg (by linarith), abs_of_pos (by linarith)]
  linarith


end Israel

namespace Israel

open OMA.S_oeis_a309815

private theorem source_distance (x : ℕ) : d x = distance x := by
  exact (abs_sub_round_eq_min (root + Real.sqrt x)).symm

private theorem length_L (n : ℕ) : (L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [L, List.length_append, ih, List.length_singleton]

private theorem record_absent {x : ℕ} (hx : IsRecord x) (n : ℕ) (h : x ∉ L n) :
    (L n).Nodup ∧ ∀ y ∈ L n, 0 < y ∧ y < x := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [L, List.mem_append, List.mem_singleton] at h
    obtain ⟨hn, H⟩ := ih (fun a => h (Or.inl a))
    have hc : x ∈ {z : ℕ | 0 < z ∧ ∀ y ∈ L n, d z < d y} := by
      refine ⟨hx.1, ?_⟩
      intro y hy
      rw [source_distance, source_distance]
      exact hx.2 y (H y hy).2 (H y hy).1
    have hm := Nat.sInf_mem ⟨x, hc⟩
    have hnext : 0 < next (L n) ∧ ∀ y ∈ L n, d (next (L n)) < d y := hm
    have hlt : next (L n) < x :=
      (Nat.sInf_le hc).lt_of_ne (fun e => h (Or.inr e.symm))
    rw [L]
    constructor
    · exact List.nodup_append'.mpr ⟨hn, by simp, fun y hy hy' => by
        have heq : y = next (L n) := List.mem_singleton.mp hy'
        subst y
        exact (lt_irrefl _ (hnext.2 _ hy))⟩
    · intro y hy
      obtain hy | hy := List.mem_append.mp hy
      · exact H y hy
      · rw [List.mem_singleton.mp hy]
        exact ⟨hnext.1, hlt⟩

private theorem record_in_L {x : ℕ} (hx : IsRecord x) : x ∈ L x := by
  by_contra h
  obtain ⟨hn, H⟩ := record_absent hx x h
  have hSub : (L x).toFinset ⊆ Finset.Ioo 0 x := by
    intro y hy
    exact Finset.mem_Ioo.mpr (H y (List.mem_toFinset.mp hy))
  have hCard := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup hn, length_L, Nat.card_Ioo, Nat.sub_zero] at hCard
  have := hx.1
  omega

private theorem term_of_mem {x n : ℕ} (h : x ∈ L n) : ∃ k : ℕ, 1 ≤ k ∧ a k = x := by
  induction n with
  | zero => simp [L] at h
  | succ n ih =>
    rw [L, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨n + 1, by omega, by simpa only [a, Nat.add_sub_cancel] using h.symm⟩

theorem all_convergents : type_of% @OMA.S_oeis_a309815.main := by
  intro m hm
  have hw : ∃ x : ℕ, IsRecord x ∧ approximation x = (num m : ℝ) / (den m : ℝ) := by
    cases m with
    | zero => omega
    | succ j =>
      by_cases hj : j = 0
      · subst j
        exact ⟨2, first_record⟩
      · exact large_record j (by omega)
  obtain ⟨x, hRec, hApprox⟩ := hw
  obtain ⟨n, hn, ha⟩ := term_of_mem (record_in_L hRec)
  refine ⟨n, hn, ?_⟩
  have hB : b n = nearest x := by unfold b nearest root; rw [ha]
  rw [hB, ha]
  change approximation x = (GenContFract.of root).convs m
  rw [convs_eq, hApprox]

end Israel

theorem OMA.solution : type_of% @OMA.S_oeis_a309815.main := Israel.all_convergents
