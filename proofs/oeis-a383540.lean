import OMAStatements.S_oeis_a383540

namespace OMA.A383540

structure Approx where
  num : ℤ
  denom : ℤ

theorem Approx.ext {u v : Approx} (hn : u.num = v.num) (hd : u.denom = v.denom) : u = v := by
  cases u
  cases v
  simp_all

def Good (v : Approx) : Prop :=
  0 < v.num ∧ 0 < v.denom ∧ v.denom % 2 = 1 ∧ (v.num % 2 = 0 ∨ v.denom % 4 = 1)

noncomputable def err (α : ℝ) (v : Approx) : ℝ :=
  (v.num : ℝ) - (v.denom : ℝ) * α

def NoBetter (α : ℝ) (v : Approx) : Prop :=
  ∀ w : Approx, Good w → w.denom ≤ v.denom → |err α w| < |err α v| → False

def lin (A B : Approx) (t s : ℤ) : Approx :=
  ⟨t * A.num + s * B.num, t * A.denom + s * B.denom⟩

def det (A B : Approx) : ℤ := A.num * B.denom - B.num * A.denom

end OMA.A383540

namespace OMA.A383540

private theorem lin_left (A B : Approx) : lin A B 1 0 = A := by
  cases A
  simp [lin]

private theorem lin_right (A B : Approx) : lin A B 0 1 = B := by
  cases B
  simp [lin]

private theorem det_swap (A B : Approx) : det B A = -det A B := by
  unfold det
  ring

private theorem unimodular_coordinates {A B v : Approx} (hd : |det A B| = 1) :
    ∃ t s : ℤ, v = lin A B t s := by
  let d := det A B
  have hsq : d ^ 2 = 1 := by
    change (det A B) ^ 2 = 1
    rw [← sq_abs (det A B), hd, one_pow]
  change (det A B) ^ 2 = 1 at hsq
  simp only [det] at hsq
  refine ⟨det v B * d, det A v * d, ?_⟩
  apply Approx.ext
  · simp only [lin, det, d]
    linear_combination -v.num * hsq
  · simp only [lin, det, d]
    linear_combination -v.denom * hsq

private theorem det_odd {A w : Approx} (hd : |det A w| = 1) : det A w % 2 = 1 := by
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hd with h | h <;> omega

private theorem good_of_even_num {A w : Approx} (hd : |det A w| = 1)
    (hp : 0 < w.num) (hq : 0 < w.denom) (he : w.num % 2 = 0) : Good w := by
  refine ⟨hp, hq, ?_, Or.inl he⟩
  have hd' := det_odd hd
  by_contra! hn
  have hz : w.denom % 2 = 0 := by omega
  have hn' : w.num = 2 * (w.num / 2) := by omega
  have hq' : w.denom = 2 * (w.denom / 2) := by omega
  have hd'' : det A w = 2 * (A.num * (w.denom / 2) - (w.num / 2) * A.denom) := by
    unfold det
    calc
      A.num * w.denom - w.num * A.denom =
          A.num * (2 * (w.denom / 2)) - (2 * (w.num / 2)) * A.denom :=
        congrArg₂ (· - ·) (congrArg (A.num * ·) hq') (congrArg (· * A.denom) hn')
      _ = _ := by ring
  omega

private theorem odd_num_of_not_good {A w : Approx} (hd : |det A w| = 1)
    (hp : 0 < w.num) (hq : 0 < w.denom) (hn : ¬ Good w) : w.num % 2 = 1 := by
  by_contra! h
  exact hn (good_of_even_num hd hp hq (by omega))

private theorem det_lin_one (A B : Approx) (t : ℤ) :
    det A (lin A B t 1) = det A B := by
  simp only [det, lin]
  ring

private theorem det_lin_minus_one (A B : Approx) :
    det A (lin A B 1 (-1)) = -det A B := by
  simp only [det, lin]
  ring

private theorem adjacent_good {A B : Approx} (td : ℤ) (ht : 1 ≤ td)
    (hAn : 0 < A.num) (hAq : 0 < A.denom) (hBn : 0 < B.num) (hBq : 0 < B.denom)
    (hd : |det A B| = 1) (hAo : A.num % 2 = 1) :
    ∃ r : ℤ, td - 1 ≤ r ∧ r ≤ td ∧ Good (lin A B r 1) := by
  have good_of_even (r : ℤ) (hr : 0 ≤ r) (he : (lin A B r 1).num % 2 = 0) :
      Good (lin A B r 1) := by
    apply good_of_even_num (A := A) (det_lin_one A B r ▸ hd)
    · simpa only [lin, one_mul] using add_pos_of_nonneg_of_pos (mul_nonneg hr hAn.le) hBn
    · simpa only [lin, one_mul] using add_pos_of_nonneg_of_pos (mul_nonneg hr hAq.le) hBq
    · exact he
  by_cases hc : (lin A B td 1).num % 2 = 0
  · exact ⟨td, by omega, le_rfl, good_of_even td (by omega) hc⟩
  · have hdiff : (lin A B td 1).num - (lin A B (td - 1) 1).num = A.num := by
      simp only [lin]
      ring
    exact ⟨td - 1, le_rfl, by omega, good_of_even (td - 1) (by omega) (by omega)⟩

private theorem early_good {A B : Approx} {α e b : ℝ} (he : 0 < e) (heb : e < b)
    (hBn : 0 < B.num) (hBq : 0 < B.denom) (hn : B.num < A.num) (hq : B.denom < A.denom)
    (hdet : |det A B| = 1) (hAo : A.num % 2 = 1)
    (herr : ∀ t s : ℤ, |err α (lin A B t s)| = |(t : ℝ) * e - (s : ℝ) * b|) :
    ∃ w : Approx, Good w ∧ w.denom < A.denom ∧ |err α w| ≤ b + e := by
  have hb : 0 < b := he.trans heb
  by_cases hBg : Good B
  · refine ⟨B, hBg, hq, ?_⟩
    have h := herr 0 1
    rw [lin_right] at h
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_sub, abs_neg,
      abs_of_pos hb] at h
    linarith
  · let w := lin A B 1 (-1)
    have hwdet : |det A w| = 1 := by
      simp only [w, det_lin_minus_one, abs_neg, hdet]
    have hBo := odd_num_of_not_good hdet hBn hBq hBg
    have hwp : w.num = A.num - B.num := by simp [w, lin, sub_eq_add_neg]
    have hwq : w.denom = A.denom - B.denom := by simp [w, lin, sub_eq_add_neg]
    refine ⟨w, good_of_even_num hwdet (by omega) (by omega) (by omega), by omega, ?_⟩
    have h := herr 1 (-1)
    change |err α w| = _ at h
    rw [h]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, sub_neg_eq_add]
    rw [abs_of_pos (add_pos he hb), add_comm]

/-- In an adjacent convergent band, a positive-phase best approximation is a convergent,
an intermediate convergent, or the first positive-phase triple of a convergent. -/
theorem classify {α e b : ℝ} {A B v : Approx} {a : ℤ}
    (hBn : 0 < B.num) (hBq : 0 < B.denom) (hn : B.num < A.num) (hq : B.denom < A.denom)
    (hdet : |det A B| = 1) (he : 0 < e) (heb : e < b) (hab : (a : ℝ) * e < b)
    (herr : ∀ t s : ℤ, |err α (lin A B t s)| = |(t : ℝ) * e - (s : ℝ) * b|)
    (hv : Good v) (hbest : NoBetter α v)
    (hlo : A.denom ≤ v.denom) (hhi : v.denom < a * A.denom + B.denom) :
    v = A ∨ (∃ t : ℤ, 1 ≤ t ∧ t ≤ a ∧ v = lin A B t 1) ∨
      (v = lin A B 3 0 ∧ A.num % 2 = 1 ∧ A.denom % 4 = 3) := by
  have hAn := hBn.trans hn
  have hAq := hBq.trans hq
  have hb := he.trans heb
  obtain ⟨t, s, rfl⟩ := unimodular_coordinates (v := v) hdet
  have hp : 0 < (lin A B t s).denom := hv.2.1
  have hlo' : A.denom ≤ t * A.denom + s * B.denom := hlo
  have hhi' : t * A.denom + s * B.denom < a * A.denom + B.denom := hhi
  have ht_lt_a (hsp : 1 ≤ s) : t < a := by
    by_contra! hta
    have hT := mul_le_mul_of_nonneg_right hta hAq.le
    have hS : B.denom ≤ s * B.denom := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsp hBq.le
    linarith only [hT, hS, hhi']
  have ht_pos (hsn : s ≤ 0) : 0 < t := by
    by_contra! htn
    have h₁ := mul_nonpos_of_nonpos_of_nonneg htn hAq.le
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hsn hBq.le
    exact (not_le_of_gt hp) (add_nonpos h₁ h₂)
  have hAerr : |err α A| = e := by
    simpa only [lin_left, Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero, abs_of_pos he]
      using herr 1 0
  by_cases hs1 : s = 1
  · subst s
    right
    left
    refine ⟨t, ?_, (ht_lt_a le_rfl).le, rfl⟩
    by_contra! ht
    have := mul_nonpos_of_nonpos_of_nonneg (show t ≤ 0 by omega) hAq.le
    simp only [one_mul] at hlo'
    linarith only [this, hlo', hq]
  by_cases hs0 : s = 0
  · subst s
    have ht : 1 ≤ t := by have := ht_pos le_rfl; omega
    have hterr : |err α (lin A B t 0)| = (t : ℝ) * e := by
      have htR : 0 ≤ (t : ℝ) := by exact_mod_cast (show 0 ≤ t by omega)
      simpa only [Int.cast_zero, zero_mul, sub_zero, abs_of_nonneg (mul_nonneg htR he.le)]
        using herr t 0
    by_cases hAg : Good A
    · by_cases ht1 : t = 1
      · exact Or.inl (ht1 ▸ lin_left A B)
      · have htr : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show (1 : ℤ) < t by omega)
        exact False.elim (hbest A hAg hlo (by
          rw [hAerr, hterr]; simpa only [one_mul] using mul_lt_mul_of_pos_right htr he))
    · have hswap : |det B A| = 1 := by rw [det_swap, abs_neg]; exact hdet
      have hAo := odd_num_of_not_good hswap hAn hAq hAg
      have hvmod : (t * A.denom) % 2 = 1 := by
        simpa only [lin, zero_mul, add_zero] using hv.2.2.1
      have hto : t % 2 = 1 := by
        by_contra! hf
        rw [Int.mul_emod, show t % 2 = 0 by omega] at hvmod
        simp at hvmod
      have hAqo : A.denom % 2 = 1 := by
        by_contra! hf
        rw [Int.mul_emod, show A.denom % 2 = 0 by omega] at hvmod
        simp at hvmod
      have hAq3 : A.denom % 4 = 3 := by
        by_contra! hf
        exact hAg ⟨hAn, hAq, hAqo, Or.inr (by omega)⟩
      have hvodd : (lin A B t 0).num % 2 = 1 := by
        change (t * A.num + 0 * B.num) % 2 = 1
        rw [zero_mul, add_zero, Int.mul_emod, hto, hAo]
        decide
      have hvq1 : (t * A.denom) % 4 = 1 := by
        rcases hv.2.2.2 with h | h
        · omega
        · simpa only [lin, zero_mul, add_zero] using h
      have ht3mod : t % 4 = 3 := by
        rwa [Int.mul_emod, hAq3, show ((t % 4) * 3) % 4 = 1 ↔ t % 4 = 3 by omega] at hvq1
      have ht3 : 3 ≤ t := by omega
      by_cases ht_eq : t = 3
      · exact Or.inr (Or.inr ⟨by rw [ht_eq], hAo, hAq3⟩)
      · let w := lin A B 3 0
        have hwg : Good w := by
          unfold w Good
          simp only [lin, zero_mul, add_zero]
          exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
        have hwq : w.denom ≤ (lin A B t 0).denom := by
          simpa only [w, lin, zero_mul, add_zero] using mul_le_mul_of_nonneg_right ht3 hAq.le
        have h3e : |err α w| = 3 * e := by
          have h := herr 3 0
          simpa only [w, Int.cast_ofNat, Int.cast_zero, zero_mul, sub_zero,
            abs_of_nonneg (show 0 ≤ 3 * e by positivity)] using h
        have htr : (3 : ℝ) < (t : ℝ) := by exact_mod_cast (show (3 : ℤ) < t by omega)
        exact False.elim (hbest w hwg hwq (by
          rw [h3e, hterr]; exact mul_lt_mul_of_pos_right htr he))
  have hdiff : b + e < |err α (lin A B t s)| ∨ (2 ≤ s ∧ 1 ≤ t) := by
    rw [herr]
    by_cases hsn : s < 0
    · left
      have ht : 2 ≤ t := by
        have ht' := ht_pos hsn.le
        by_contra! hh
        have h1 : t = 1 := by omega
        rw [h1, one_mul] at hlo'
        have h2 := mul_neg_of_neg_of_pos hsn hBq
        linarith only [hlo', h2]
      have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hsR : (s : ℝ) ≤ -1 := by exact_mod_cast (show s ≤ -1 by omega)
      have h1 := mul_le_mul_of_nonneg_right htR he.le
      have h2 := mul_le_mul_of_nonneg_right hsR hb.le
      exact (show b + e < (t : ℝ) * e - (s : ℝ) * b by linarith only [he, h1, h2]).trans_le
        (le_abs_self _)
    · have hs : 2 ≤ s := by omega
      by_cases ht : 1 ≤ t
      · exact Or.inr ⟨hs, ht⟩
      · left
        have htR : (t : ℝ) ≤ 0 := by exact_mod_cast (show t ≤ 0 by omega)
        have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have h1 := mul_nonpos_of_nonpos_of_nonneg htR he.le
        have h2 := mul_le_mul_of_nonneg_right hsR hb.le
        have hh : b + e < -((t : ℝ) * e - (s : ℝ) * b) := by linarith only [heb, h1, h2]
        exact hh.trans_le (neg_le_abs _)
  by_cases hAg : Good A
  · refine False.elim (hbest A hAg hlo ?_)
    rw [hAerr]
    rcases hdiff with hd' | ⟨hs, _⟩
    · linarith only [hd', hb]
    · rw [herr]
      have ht : (t : ℝ) + 1 ≤ (a : ℝ) := by
        exact_mod_cast (show t + 1 ≤ a from ht_lt_a (by omega))
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      have h1 := mul_le_mul_of_nonneg_right ht he.le
      have h2 := mul_le_mul_of_nonneg_right hsR hb.le
      have hh : e < -((t : ℝ) * e - (s : ℝ) * b) := by linarith only [hab, h1, h2]
      exact hh.trans_le (neg_le_abs _)
  · have hswap : |det B A| = 1 := by rw [det_swap, abs_neg]; exact hdet
    have hAo := odd_num_of_not_good hswap hAn hAq hAg
    rcases hdiff with hd' | ⟨hs, ht⟩
    · obtain ⟨w, hw, hwq, hwe⟩ := early_good he heb hBn hBq hn hq hdet hAo herr
      exact False.elim (hbest w hw (hwq.le.trans hlo) (hwe.trans_lt hd'))
    · obtain ⟨r, hrl, hru, hw⟩ := adjacent_good t ht hAn hAq hBn hBq hdet hAo
      have hwq : (lin A B r 1).denom ≤ (lin A B t s).denom := by
        have h1 := mul_le_mul_of_nonneg_right hru hAq.le
        have h2 : B.denom ≤ s * B.denom := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) hBq.le
        simpa only [lin, one_mul] using add_le_add h1 h2
      refine False.elim (hbest (lin A B r 1) hw hwq ?_)
      rw [herr, herr, Int.cast_one, one_mul]
      have htRa : (t : ℝ) < (a : ℝ) := by exact_mod_cast ht_lt_a (show 1 ≤ s by omega)
      have hruR : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hru
      have hrlR : (t : ℝ) - 1 ≤ (r : ℝ) := by exact_mod_cast hrl
      have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h₁ := mul_lt_mul_of_pos_right htRa he
      have h₂ := mul_le_mul_of_nonneg_right hruR he.le
      have h₃ := mul_le_mul_of_nonneg_right hrlR he.le
      have h₄ := mul_le_mul_of_nonneg_right hsR hb.le
      rw [abs_of_neg (show (r : ℝ) * e - b < 0 by linarith only [hab, h₁, h₂])]
      have hh : -((r : ℝ) * e - b) < -((t : ℝ) * e - (s : ℝ) * b) := by
        linarith only [heb, h₃, h₄]
      exact hh.trans_le (neg_le_abs _)

end OMA.A383540

namespace OMA.A383540

open OMA.S_oeis_a383540

private theorem irrational_x (m : ℕ) : Irrational (x m) := by
  induction m with
  | zero => simpa [x] using irrational_pi.div_natCast (m := 2) (by decide)
  | succ m hm =>
      rw [x, one_div, Int.fract]
      exact (hm.sub_intCast _).inv

private theorem fract_pos_x (m : ℕ) : 0 < Int.fract (x m) := by
  have hI : Irrational (Int.fract (x m)) := (irrational_x m).sub_intCast _
  exact lt_of_le_of_ne (Int.fract_nonneg _) hI.ne_zero.symm

private theorem x_gt_one (m : ℕ) : 1 < x m := by
  cases m with
  | zero => change 1 < Real.pi / 2; linarith [Real.pi_gt_three]
  | succ m =>
      rw [x, lt_div_iff₀ (fract_pos_x m), one_mul]
      exact Int.fract_lt_one _

private theorem cf_cast_int (m : ℕ) : (cf m : ℤ) = ⌊x m⌋ := by
  unfold cf
  exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith only [x_gt_one m]))

private theorem cf_cast_real (m : ℕ) : (cf m : ℝ) = (⌊x m⌋ : ℤ) := by
  exact_mod_cast cf_cast_int m

private theorem cf_pos (m : ℕ) : 1 ≤ cf m := by
  have h : (1 : ℤ) ≤ ⌊x m⌋ := Int.le_floor.mpr (by simpa using (x_gt_one m).le)
  rw [← cf_cast_int] at h
  exact_mod_cast h

private theorem cf0 : cf 0 = 1 := by
  have hf : ⌊x 0⌋ = 1 := Int.floor_eq_iff.mpr (by
    simp only [Int.cast_one, x]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four])
  simp [cf, hf]

private theorem x1_value : x 1 = 1 / (Real.pi / 2 - 1) := by
  have hf : (⌊x 0⌋ : ℤ) = 1 := by rw [← cf_cast_int, cf0]; rfl
  rw [x, Int.fract, hf, Int.cast_one, x]

private theorem cf1 : cf 1 = 1 := by
  have hhi : x 1 < 2 := by
    rw [x1_value, div_lt_iff₀ (by linarith [Real.pi_gt_three])]
    linarith [Real.pi_gt_three]
  have hf : ⌊x 1⌋ = 1 := Int.floor_eq_iff.mpr
    (by simpa only [Int.cast_one, one_add_one_eq_two] using ⟨(x_gt_one 1).le, hhi⟩)
  simp [cf, hf]

private theorem x2_value : x 2 = 1 / (x 1 - 1) := by
  have hf : (⌊x 1⌋ : ℤ) = 1 := by rw [← cf_cast_int, cf1]; rfl
  rw [x, Int.fract, hf, Int.cast_one]

private theorem cf2 : cf 2 = 1 := by
  have hx : 3 / 2 < x 1 := by
    rw [x1_value, lt_div_iff₀ (by linarith [Real.pi_gt_three])]
    linarith [Real.pi_lt_d2]
  have hhi : x 2 < 2 := by
    rw [x2_value, div_lt_iff₀ (by linarith only [hx])]
    linarith only [hx]
  have hf : ⌊x 2⌋ = 1 := Int.floor_eq_iff.mpr
    (by simpa only [Int.cast_one, one_add_one_eq_two] using ⟨(x_gt_one 2).le, hhi⟩)
  simp [cf, hf]

private theorem P_rec (m : ℕ) : P (m + 2) = cf m * P (m + 1) + P m := rfl
private theorem Q_rec (m : ℕ) : Q (m + 2) = cf m * Q (m + 1) + Q m := rfl

private theorem P2 : P 2 = 1 := by rw [P_rec 0, cf0]; rfl
private theorem Q2 : Q 2 = 1 := by rw [Q_rec 0]; simp [Q]

private theorem P3 : P 3 = 2 := by rw [P_rec 1, cf1, P2]; rfl
private theorem Q3 : Q 3 = 1 := by rw [Q_rec 1, cf1, Q2]; rfl
private theorem Q4 : Q 4 = 2 := by rw [Q_rec 2, cf2, Q3, Q2]

private theorem P_mono : Monotone P := by
  apply monotone_nat_of_le_succ
  intro m
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
      change P (m + 1) ≤ P (m + 2)
      rw [P_rec]
      have h := Nat.mul_le_mul_right (P (m + 1)) (cf_pos m)
      exact (by simpa only [one_mul] using h : P (m + 1) ≤ cf m * P (m + 1)).trans
        (Nat.le_add_right _ _)

private theorem Q_tail_mono : Monotone (fun m => Q (m + 1)) := by
  apply monotone_nat_of_le_succ
  intro m
  change Q (m + 1) ≤ Q (m + 2)
  rw [Q_rec]
  have h := Nat.mul_le_mul_right (Q (m + 1)) (cf_pos m)
  exact (by simpa only [one_mul] using h : Q (m + 1) ≤ cf m * Q (m + 1)).trans
    (Nat.le_add_right _ _)

private theorem P_positive {m : ℕ} (hm : 1 ≤ m) : 0 < P m := by
  exact lt_of_lt_of_le (by decide : 0 < P 1) (P_mono hm)

private theorem Q_positive {m : ℕ} (hm : 2 ≤ m) : 0 < Q m := by
  have h := Q_tail_mono (show 1 ≤ m - 1 by omega)
  change Q 2 ≤ Q (m - 1 + 1) at h
  rw [show m - 1 + 1 = m by omega, Q2] at h
  omega

private theorem P_step_lt {m : ℕ} (hm : 1 ≤ m) : P (m + 1) < P (m + 2) := by
  rw [P_rec]
  have h := Nat.mul_le_mul_right (P (m + 1)) (cf_pos m)
  have hpos := P_positive hm
  simp only [one_mul] at h
  omega

private theorem Q_step_lt {m : ℕ} (hm : 2 ≤ m) : Q (m + 1) < Q (m + 2) := by
  rw [Q_rec]
  have h := Nat.mul_le_mul_right (Q (m + 1)) (cf_pos m)
  have hpos := Q_positive hm
  simp only [one_mul] at h
  omega

private noncomputable def C (m : ℕ) : Approx := ⟨P m, Q m⟩

private theorem C_step (m : ℕ) : C (m + 2) = lin (C (m + 1)) (C m) (cf m) 1 := by
  apply Approx.ext
  · simp [C, lin, P_rec]
  · simp [C, lin, Q_rec]

private theorem CF_det (m : ℕ) : |det (C (m + 2)) (C (m + 1))| = 1 := by
  induction m with
  | zero => simp [C, det, P, Q]
  | succ m hm =>
      change |det (C ((m + 1) + 2)) (C (m + 2))| = 1
      rw [C_step (m + 1)]
      have hi : det (lin (C (m + 2)) (C (m + 1)) (cf (m + 1)) 1) (C (m + 2)) =
          -det (C (m + 2)) (C (m + 1)) := by
        simp only [det, lin]
        ring
      rw [hi, abs_neg, hm]

private theorem err_lin (α : ℝ) (A B : Approx) (t s : ℤ) :
    err α (lin A B t s) = (t : ℝ) * err α A + (s : ℝ) * err α B := by
  simp only [err, lin, Int.cast_add, Int.cast_mul]
  ring

private noncomputable def E (m : ℕ) : ℝ := err (Real.pi / 2) (C m)

private theorem E_relation (m : ℕ) : E m = -x m * E (m + 1) := by
  induction m with
  | zero => simp [E, err, C, x, P, Q]
  | succ m hm =>
      change E (m + 1) = -x (m + 1) * E (m + 2)
      have h := fract_pos_x m
      have hstep : E (m + 2) = (cf m : ℝ) * E (m + 1) + E m := by
        change err _ (C (m + 2)) = _
        rw [C_step, err_lin, Int.cast_natCast, Int.cast_one, one_mul]
        rfl
      have hstep' : E (m + 2) = -(Int.fract (x m)) * E (m + 1) := by
        rw [hstep, hm, cf_cast_real, Int.fract]
        ring
      rw [x, hstep']
      field_simp [ne_of_gt h]

private theorem E_nonzero (m : ℕ) : E (m + 1) ≠ 0 := by
  induction m with
  | zero => simp [E, err, C, P, Q]
  | succ m hm =>
      exact fun he => hm (by rw [E_relation (m + 1), show (m + 1) + 1 = m + 2 by omega,
        show E (m + 2) = 0 from he, mul_zero])

private theorem err_band (m : ℕ) :
    ∃ e b : ℝ, 0 < e ∧ e < b ∧ (cf (m + 1) : ℝ) * e < b ∧
      ∀ t s : ℤ, |err (Real.pi / 2) (lin (C (m + 2)) (C (m + 1)) t s)| =
        |(t : ℝ) * e - (s : ℝ) * b| := by
  let e := |E (m + 2)|
  let b := x (m + 1) * e
  have he : 0 < e := abs_pos.mpr (E_nonzero (m + 1))
  have he₁ : e < b := by
    simpa only [b, one_mul] using mul_lt_mul_of_pos_right (x_gt_one (m + 1)) he
  have he₂ : (cf (m + 1) : ℝ) * e < b := by
    refine mul_lt_mul_of_pos_right ?_ he
    rw [cf_cast_real]
    have hp := fract_pos_x (m + 1)
    unfold Int.fract at hp
    linarith only [hp]
  refine ⟨e, b, he, he₁, he₂, fun t s => ?_⟩
  rw [err_lin]
  change |(t : ℝ) * E (m + 2) + (s : ℝ) * E (m + 1)| = _
  rw [E_relation (m + 1)]
  rw [show (t : ℝ) * E (m + 2) + (s : ℝ) * (-x (m + 1) * E (m + 2)) =
    ((t : ℝ) - (s : ℝ) * x (m + 1)) * E (m + 2) by ring]
  rw [abs_mul]
  change |(t : ℝ) - (s : ℝ) * x (m + 1)| * e =
    |(t : ℝ) * e - (s : ℝ) * (x (m + 1) * e)|
  rw [show (t : ℝ) * e - (s : ℝ) * (x (m + 1) * e) =
    ((t : ℝ) - (s : ℝ) * x (m + 1)) * e by ring, abs_mul, abs_of_pos he]

private theorem Q_unbounded (m : ℕ) : m + 1 ≤ Q (m + 3) := by
  induction m with
  | zero => change 1 ≤ Q 3; rw [Q3]
  | succ m hm =>
      have h : Q (m + 3) < Q (m + 1 + 3) :=
        Q_step_lt (show 2 ≤ m + 2 by omega)
      change m + 1 + 1 ≤ Q (m + 1 + 3)
      omega

private theorem find_band {q : ℕ} (hq : 2 ≤ q) :
    ∃ m : ℕ, 2 ≤ m ∧ Q (m + 2) ≤ q ∧ q < Q (m + 3) := by
  classical
  have hex : ∃ k : ℕ, q < Q (k + 5) :=
    ⟨q, by
      have h := Q_unbounded (q + 2)
      change q + 2 + 1 ≤ Q (q + 5) at h
      omega⟩
  let k := Nat.find hex
  have hk : q < Q (k + 5) := Nat.find_spec hex
  refine ⟨k + 2, by omega, ?_, hk⟩
  by_cases hz : k = 0
  · rw [hz, show (0 : ℕ) + 2 + 2 = 4 by decide, Q4]
    exact hq
  · have hm : k - 1 < Nat.find hex := by change k - 1 < k; omega
    have hn := Nat.find_min hex hm
    have hp : Q (k - 1 + 5) ≤ q := Nat.le_of_not_gt hn
    rwa [show k - 1 + 5 = k + 2 + 2 by omega] at hp

private theorem good_nat_odd {p q : ℕ} (h : Good ⟨p, q⟩) : Odd q := by
  have hd : (q : ℤ) % 2 = 1 := h.2.2.1
  exact Nat.odd_iff.mpr (by exact_mod_cast hd)

private theorem good_nat_phase {p q : ℕ} (h : Good ⟨p, q⟩) :
    Even p ∨ q % 4 = 1 := by
  have hp : (p : ℤ) % 2 = 0 ∨ (q : ℤ) % 4 = 1 := h.2.2.2
  rcases hp with hp | hq
  · exact Or.inl (Nat.even_iff.mpr (by exact_mod_cast hp))
  · exact Or.inr (by exact_mod_cast hq)

def Allowed (k : ℕ) : Prop :=
  ∃ n j : ℕ, 1 ≤ j ∧ j ≤ cf n ∧ Odd (Q n + j * Q (n + 1)) ∧
    ((k = P n + j * P (n + 1) ∧
        (Even (P n + j * P (n + 1)) ∨ (Q n + j * Q (n + 1)) % 4 = 1)) ∨
      (k = 3 * (P n + j * P (n + 1)) ∧ Odd (P n + j * P (n + 1)) ∧
        (Q n + j * Q (n + 1)) % 4 = 3))

private theorem allowed_base : Allowed 1 ∧ Allowed 2 := by
  constructor
  · refine ⟨0, 1, le_rfl, by rw [cf0], ?_, Or.inl ⟨?_, Or.inr ?_⟩⟩ <;> decide +kernel
  · refine ⟨1, 1, le_rfl, by rw [cf1], ?_, Or.inl ⟨?_, Or.inr ?_⟩⟩
    · change Odd (0 + 1 * Q 2)
      rw [Q2]
      decide +kernel
    · change 2 = 1 + 1 * P 2
      rw [P2]
    · change (0 + 1 * Q 2) % 4 = 1
      rw [Q2]

private theorem allowed_convergent {k m : ℕ} (heq : k = P (m + 2))
    (hg : Good (C (m + 2))) : Allowed k := by
  rw [P_rec] at heq
  have hg' : Good ⟨((P m + cf m * P (m + 1) : ℕ) : ℤ),
      ((Q m + cf m * Q (m + 1) : ℕ) : ℤ)⟩ := by
    simpa only [C, P_rec, Q_rec, add_comm] using hg
  exact ⟨m, cf m, cf_pos m, le_rfl, good_nat_odd hg',
    Or.inl ⟨by simpa only [add_comm] using heq, good_nat_phase hg'⟩⟩

theorem allowed_of_phase {k q : ℕ} (hg : Good ⟨k, q⟩)
    (hsmall : |err (Real.pi / 2) ⟨k, q⟩| < 1 / 2)
    (hbest : NoBetter (Real.pi / 2) ⟨k, q⟩) : Allowed k := by
  have hqpos : (0 : ℤ) < (q : ℤ) := hg.2.1
  have hkpos : (0 : ℤ) < (k : ℤ) := hg.1
  by_cases hq1 : q = 1
  · subst q
    have hk2 : (k : ℝ) < 3 := by
      have h := (abs_lt.mp hsmall).2
      simp only [err, Int.cast_natCast, Nat.cast_one] at h
      linarith [Real.pi_lt_four]
    have hkN : k < 3 := by exact_mod_cast hk2
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact allowed_base.1
    · exact allowed_base.2
  obtain ⟨m, hm, hlo, hhi⟩ := find_band (q := q) (by omega)
  let v : Approx := ⟨k, q⟩
  let A := C (m + 2)
  let B := C (m + 1)
  let a : ℤ := cf (m + 1)
  have hnB : 0 < B.num := by
    change (0 : ℤ) < (P (m + 1) : ℤ)
    exact_mod_cast P_positive (show 1 ≤ m + 1 by omega)
  have hqB : 0 < B.denom := by
    change (0 : ℤ) < (Q (m + 1) : ℤ)
    exact_mod_cast Q_positive (show 2 ≤ m + 1 by omega)
  have hnAB : B.num < A.num := by
    change (P (m + 1) : ℤ) < (P (m + 2) : ℤ)
    exact_mod_cast P_step_lt (show 1 ≤ m by omega)
  have hqAB : B.denom < A.denom := by
    change (Q (m + 1) : ℤ) < (Q (m + 2) : ℤ)
    exact_mod_cast Q_step_lt hm
  have hlo' : A.denom ≤ v.denom := by
    change (Q (m + 2) : ℤ) ≤ (q : ℤ)
    exact_mod_cast hlo
  have hhi' : v.denom < a * A.denom + B.denom := by
    rw [show a * A.denom + B.denom = ((Q (m + 3) : ℕ) : ℤ) by
      change (cf (m + 1) : ℤ) * (Q (m + 2) : ℤ) + (Q (m + 1) : ℤ) = _
      rw [Q_rec (m + 1), Nat.cast_add, Nat.cast_mul]]
    change (q : ℤ) < (Q (m + 3) : ℤ)
    exact_mod_cast hhi
  obtain ⟨e, b, he, heb, hab, herr⟩ := err_band m
  have hab' : (a : ℝ) * e < b := by simpa only [a, Int.cast_natCast] using hab
  rcases classify (v := v) hnB hqB hnAB hqAB (CF_det m) he heb hab' herr hg hbest hlo' hhi' with
    heq | ⟨t, ht, hta, heq⟩ | ⟨heq, hp, hq⟩
  · have hnI : (k : ℤ) = (P (m + 2) : ℤ) := congrArg Approx.num heq
    have hn : k = P (m + 2) := by exact_mod_cast hnI
    have hAg : Good A := by rw [← heq]; exact hg
    exact allowed_convergent hn hAg
  · let j := t.toNat
    have hj : (j : ℤ) = t := Int.toNat_of_nonneg (by omega)
    have hn : k = P (m + 1) + j * P (m + 2) := by
      have h := congrArg Approx.num heq
      change (k : ℤ) = t * (P (m + 2) : ℤ) + 1 * (P (m + 1) : ℤ) at h
      rw [one_mul, ← hj, add_comm] at h
      exact_mod_cast h
    have hq' : q = Q (m + 1) + j * Q (m + 2) := by
      have h := congrArg Approx.denom heq
      change (q : ℤ) = t * (Q (m + 2) : ℤ) + 1 * (Q (m + 1) : ℤ) at h
      rw [one_mul, ← hj, add_comm] at h
      exact_mod_cast h
    have hg' : Good ⟨((P (m + 1) + j * P (m + 2) : ℕ) : ℤ),
        ((Q (m + 1) + j * Q (m + 2) : ℕ) : ℤ)⟩ := by
      rwa [← hn, ← hq']
    exact ⟨m + 1, j, by omega, by omega, good_nat_odd hg',
      Or.inl ⟨hn, good_nat_phase hg'⟩⟩
  · have hkp : k = 3 * P (m + 2) := by
      have h := congrArg Approx.num heq
      change (k : ℤ) = 3 * (P (m + 2) : ℤ) + 0 * (P (m + 1) : ℤ) at h
      simp only [zero_mul, add_zero] at h
      exact_mod_cast h
    change (P (m + 2) : ℤ) % 2 = 1 at hp
    change (Q (m + 2) : ℤ) % 4 = 3 at hq
    have hp' : Odd (P (m + 2)) := Nat.odd_iff.mpr (by exact_mod_cast hp)
    have hq' : Q (m + 2) % 4 = 3 := by exact_mod_cast hq
    have hqo : Odd (Q (m + 2)) := Nat.odd_iff.mpr (by omega)
    rw [P_rec] at hkp hp'
    rw [Q_rec] at hqo hq'
    exact ⟨m, cf m, cf_pos m, le_rfl, by simpa only [add_comm] using hqo,
      Or.inr ⟨by simpa only [add_comm] using hkp, by simpa only [add_comm] using hp',
        by simpa only [add_comm] using hq'⟩⟩

theorem allowed_one : Allowed 1 := allowed_base.1

end OMA.A383540

namespace OMA.A383540
open OMA.S_oeis_a383540

private theorem phase_sine (x : ℝ) {q : ℕ} (hq : q % 2 = 1) :
    Real.sin x = if q % 4 = 1 then Real.cos (x - (q : ℝ) * (Real.pi / 2))
      else -Real.cos (x - (q : ℝ) * (Real.pi / 2)) := by
  let t := q / 4
  rw [← Real.sin_sub_nat_mul_two_pi x t]
  split
  · rename_i h
    have hq' : q = 4 * t + 1 := by dsimp [t]; omega
    have hqℝ : (q : ℝ) = 4 * (t : ℝ) + 1 := by exact_mod_cast hq'
    rw [← Real.sin_add_pi_div_two]
    congr 1
    rw [hqℝ]
    ring
  · rename_i h
    have hq' : q = 4 * t + 3 := by dsimp [t]; omega
    have hqℝ : (q : ℝ) = 4 * (t : ℝ) + 3 := by exact_mod_cast hq'
    calc
      Real.sin (x - (t : ℝ) * (2 * Real.pi)) =
          Real.sin ((x - (q : ℝ) * (Real.pi / 2) - Real.pi / 2) + 2 * Real.pi) := by
        congr 1
        rw [hqℝ]
        ring
      _ = _ := by rw [Real.sin_add_two_pi, Real.sin_sub_pi_div_two]

private theorem phase_power (k q : ℕ) (h : q % 2 = 1)
    (ha : k % 2 = 0 ∨ q % 4 = 1) :
    Real.sin (k : ℝ) ^ k = Real.cos ((k : ℝ) - (q : ℝ) * (Real.pi / 2)) ^ k := by
  rw [phase_sine _ h]
  split
  · rfl
  · rename_i hn
    have he : Even k := Nat.even_iff.mpr (ha.resolve_right hn)
    exact he.neg_pow _

private theorem nearest_phase (k : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q % 2 = 1 ∧ (k : ℝ) - (q : ℝ) * (Real.pi / 2) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  let t := ⌊(k : ℝ) / Real.pi⌋₊
  let q := 2 * t + 1
  have hlo : (t : ℝ) * Real.pi ≤ k :=
    (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity))
  have hhi : (k : ℝ) < ((t : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one ((k : ℝ) / Real.pi))
  have hq : (q : ℝ) = 2 * (t : ℝ) + 1 := by simp [q]
  refine ⟨q, by dsimp [q]; omega, by dsimp [q]; omega, ?_⟩
  rw [hq]
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

private theorem cos_square_mul_bound {r : ℝ}
    (h : r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos r ^ 2 * (r ^ 2 + 1) ≤ 1 := by
  have hp := Real.pi_pos
  have hc₀ := Real.cos_nonneg_of_mem_Icc h
  have hc := Real.cos_le_one_div_sqrt_sq_add_one
    (show -(3 * Real.pi / 2) ≤ r by linarith [h.1])
    (show r ≤ 3 * Real.pi / 2 by linarith [h.2])
  have hs : 0 < Real.sqrt (r ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hm := (le_div_iff₀ hs).mp hc
  have hsq := pow_le_pow_left₀ (mul_nonneg hc₀ hs.le) hm 2
  rwa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + 1), one_pow] at hsq

private theorem phase_of_record {k : ℕ} (hk : 1 < k) (hr : IsRecord k) :
    ∃ q : ℕ, 0 < q ∧ q % 2 = 1 ∧ (k % 2 = 0 ∨ q % 4 = 1) ∧
      |(k : ℝ) - (q : ℝ) * (Real.pi / 2)| < 1/2 := by
  obtain ⟨q, hq, ho, hband⟩ := nearest_phase k
  let r := (k : ℝ) - (q : ℝ) * (Real.pi / 2)
  have hc₀ : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc hband
  have hs1 : (5 : ℝ) / 6 ≤ Real.sin 1 := by
    have hs := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at hs ⊢
    exact hs
  have hscore : (5 : ℝ) / 6 < Real.sin (k : ℝ) ^ k := by
    have hs : Real.sin 1 < Real.sin (k : ℝ) ^ k := by
      simpa only [Nat.cast_one, pow_one] using hr.2 1 (by decide) hk
    exact hs1.trans_lt hs
  have ha : k % 2 = 0 ∨ q % 4 = 1 := by
    by_contra h
    have hkodd : Odd k := Nat.odd_iff.mpr (by
      have hn : k % 2 ≠ 0 := fun he => h (Or.inl he)
      omega)
    have hnot : q % 4 ≠ 1 := fun he => h (Or.inr he)
    rw [phase_sine _ ho, if_neg hnot, hkodd.neg_pow] at hscore
    exact (not_lt_of_ge (neg_nonpos.mpr (pow_nonneg hc₀ k)))
      ((by norm_num : (0 : ℝ) < 5/6).trans hscore)
  have hcscore : (5 : ℝ) / 6 < Real.cos r ^ 2 := by
    rw [phase_power k q ho ha] at hscore
    exact hscore.trans_le (pow_le_pow_of_le_one hc₀ (Real.cos_le_one _) (by omega))
  refine ⟨q, hq, ho, ha, ?_⟩
  change |r| < 1/2
  by_contra h
  have ha₂ : ((1 : ℝ) / 2) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) 2
  have hfactor : (5 : ℝ) / 4 ≤ r ^ 2 + 1 := by linarith
  have hbound := (mul_le_mul_of_nonneg_left hfactor (sq_nonneg (Real.cos r))).trans
    (cos_square_mul_bound hband)
  linarith only [hbound, hcscore]

private theorem phase_numerator_lt {m s k q : ℕ} (hdenom : s ≤ q)
    (hm : |(m : ℝ) - (s : ℝ) * (Real.pi / 2)| <
      |(k : ℝ) - (q : ℝ) * (Real.pi / 2)|)
    (hk : |(k : ℝ) - (q : ℝ) * (Real.pi / 2)| < 1/2) : m < k := by
  have hmlim := abs_lt.mp (hm.trans hk)
  have hklim := abs_lt.mp hk
  rcases lt_or_eq_of_le hdenom with hd | hd
  · have hc : (s : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hd
    have hp := mul_le_mul_of_nonneg_right hc (show 0 ≤ Real.pi / 2 by positivity)
    have hh : (m : ℝ) < k := by
      rw [add_mul, one_mul] at hp
      linarith only [hmlim.2, hklim.1, hp, Real.pi_gt_three]
    exact_mod_cast hh
  · subst s
    have hne : m ≠ k := by
      intro h
      subst m
      exact (lt_irrefl _) hm
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have hc : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
      exfalso
      linarith only [hc, hklim.1, hmlim.2]

private theorem phase_error_anti {u v : ℝ} (h : |u| < |v|) (hv : |v| < 1/2) :
    Real.cos v < Real.cos u := by
  have hu' : |u| ≤ Real.pi := by linarith [h.trans hv, Real.pi_gt_three]
  have hv' : |v| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hh := Real.strictAntiOn_cos ⟨abs_nonneg u, hu'⟩ ⟨abs_nonneg v, hv'⟩ h
  simpa only [Real.cos_abs] using hh

theorem record_phase {k : ℕ} (hk : 1 < k) (hr : IsRecord k) :
    ∃ q : ℕ, Good ⟨k,q⟩ ∧ |err (Real.pi / 2) ⟨k,q⟩| < 1/2 ∧
      NoBetter (Real.pi / 2) ⟨k,q⟩ := by
  obtain ⟨q, hq, ho, ha, hsmall⟩ := phase_of_record hk hr
  have hkgood : Good ⟨k,q⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (0 : ℤ) < (k : ℤ)
      exact_mod_cast hr.1
    · change (0 : ℤ) < (q : ℤ)
      exact_mod_cast hq
    · change (q : ℤ) % 2 = 1
      exact_mod_cast ho
    · change (k : ℤ) % 2 = 0 ∨ (q : ℤ) % 4 = 1
      rcases ha with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
  refine ⟨q, hkgood, by simpa [err] using hsmall, ?_⟩
  intro w hw hdenom hl
  rcases w with ⟨p,d⟩
  obtain ⟨hp, hd, hdodd, hdphase⟩ := hw
  change 0 < p at hp
  change 0 < d at hd
  lift p to ℕ using hp.le with m
  lift d to ℕ using hd.le with s
  change (s : ℤ) ≤ (q : ℤ) at hdenom
  change (s : ℤ) % 2 = 1 at hdodd
  change (m : ℤ) % 2 = 0 ∨ (s : ℤ) % 4 = 1 at hdphase
  have hm : 0 < m := by exact_mod_cast hp
  have hs : s ≤ q := by exact_mod_cast hdenom
  have hso : s % 2 = 1 := by exact_mod_cast hdodd
  have hsa : m % 2 = 0 ∨ s % 4 = 1 := by
    rcases hdphase with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hdist : |(m : ℝ) - (s : ℝ) * (Real.pi / 2)| <
      |(k : ℝ) - (q : ℝ) * (Real.pi / 2)| := by simpa [err] using hl
  have hmk := phase_numerator_lt hs hdist hsmall
  have hanti := phase_error_anti hdist hsmall
  let v := (k : ℝ) - (q : ℝ) * (Real.pi / 2)
  let u := (m : ℝ) - (s : ℝ) * (Real.pi / 2)
  have hcv : 0 ≤ Real.cos v := by
    apply Real.cos_nonneg_of_mem_Icc
    have he := abs_lt.mp hsmall
    change -(1/2 : ℝ) < v ∧ v < 1/2 at he
    exact ⟨by linarith [he.1, Real.pi_gt_three], by linarith [he.2, Real.pi_gt_three]⟩
  have hgreater : Real.sin (k : ℝ) ^ k < Real.sin (m : ℝ) ^ m := by
    rw [phase_power k q ho ha, phase_power m s hso hsa]
    change Real.cos v ^ k < Real.cos u ^ m
    exact (pow_le_pow_of_le_one hcv (Real.cos_le_one _) hmk.le).trans_lt
      (pow_lt_pow_left₀ hanti hcv (ne_of_gt hm))
  exact (not_lt_of_ge (hr.2 m hm hmk).le) hgreater

end OMA.A383540

theorem OMA.solution : type_of% @OMA.S_oeis_a383540.main := by
  intro k hk
  change OMA.A383540.Allowed k
  by_cases h : k = 1
  · subst k
    exact OMA.A383540.allowed_one
  · obtain ⟨q, hg, hs, hb⟩ := OMA.A383540.record_phase (show 1 < k by
      have := hk.1
      omega) hk
    exact OMA.A383540.allowed_of_phase (q := q) hg hs hb
