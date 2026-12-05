import OMAStatements.S_arxiv_2410_16249
import Mathlib

-- Lemma 4 of arXiv:2410.16249 and the rate computation in the proof of its Lemma 6.
-- Monotonicity: after clearing the positive denominators everything reduces to an inequality
-- x * sqrt p <= y * sqrt q, which follows from x^2 * p <= y^2 * q.

namespace OMA.Proof_arxiv_2410_16249

open OMA.S_arxiv_2410_16249

theorem key {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 * p ≤ y ^ 2 * q) :
    x * Real.sqrt p ≤ y * Real.sqrt q := by
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx, Real.sqrt_mul (sq_nonneg y),
    Real.sqrt_sq hy] at h1
  exact h1

theorem sJoin_comm (a b : ℝ) : sJoin a b = sJoin b a := by
  unfold sJoin
  rw [show b ^ 2 + 6 * b * a + a ^ 2 = a ^ 2 + 6 * a * b + b ^ 2 by ring]
  ring

theorem sJoin_mono {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < a') :
    sJoin a b < sJoin a' b := by
  have ha' : 0 < a' := ha.trans h
  have hk : a * Real.sqrt (a' ^ 2 + 6 * a' * b + b ^ 2) ≤
      a' * Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) := by
    apply key ha.le ha'.le
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha.le ha'.le) hb.le) (sub_nonneg.2 h.le),
      mul_nonneg (sq_nonneg b) (mul_nonneg (sub_nonneg.2 h.le) (add_nonneg ha.le ha'.le))]
  have hD : 0 < a + b + Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) := by positivity
  have hD' : 0 < a' + b + Real.sqrt (a' ^ 2 + 6 * a' * b + b ^ 2) := by positivity
  unfold sJoin
  rw [div_lt_div_iff₀ hD hD']
  nlinarith [mul_nonneg hb.le (sub_nonneg.2 hk), mul_pos (mul_pos hb hb) (sub_pos.2 h)]

theorem fJoin_mono_left {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < a') :
    fJoin a b < fJoin a' b := by
  have ha' : 0 < a' := ha.trans h
  have hk : a * Real.sqrt (a' ^ 2 + 8 * a' * b) ≤ a' * Real.sqrt (a ^ 2 + 8 * a * b) := by
    apply key ha.le ha'.le
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha.le ha'.le) hb.le) (sub_nonneg.2 h.le)]
  have hD : 0 < a + 4 * b + Real.sqrt (a ^ 2 + 8 * a * b) := by positivity
  have hD' : 0 < a' + 4 * b + Real.sqrt (a' ^ 2 + 8 * a' * b) := by positivity
  unfold fJoin
  rw [div_lt_div_iff₀ hD hD']
  nlinarith [mul_nonneg hb.le (sub_nonneg.2 hk), mul_pos (mul_pos hb hb) (sub_pos.2 h)]

theorem fJoin_mono_right {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b < b') :
    fJoin a b < fJoin a b' := by
  have hb' : 0 < b' := hb.trans h
  have hk : b * Real.sqrt (a ^ 2 + 8 * a * b') ≤ b' * Real.sqrt (a ^ 2 + 8 * a * b) := by
    apply key hb.le hb'.le
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hb'.le) (sub_nonneg.2 h.le),
      mul_nonneg (sq_nonneg a) (mul_nonneg (sub_nonneg.2 h.le) (add_nonneg hb.le hb'.le))]
  have hD : 0 < a + 4 * b + Real.sqrt (a ^ 2 + 8 * a * b) := by positivity
  have hD' : 0 < a + 4 * b' + Real.sqrt (a ^ 2 + 8 * a * b') := by positivity
  unfold fJoin
  rw [div_lt_div_iff₀ hD hD']
  nlinarith [mul_nonneg ha.le (sub_nonneg.2 hk), mul_pos (mul_pos ha ha) (sub_pos.2 h)]

theorem sJoin_self {a : ℝ} (ha : 0 < a) : sJoin a a = a / (1 + Real.sqrt 2) := by
  unfold sJoin
  rw [show a ^ 2 + 6 * a * a + a ^ 2 = (2 * a) ^ 2 * 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h2 : 0 < Real.sqrt 2 := by positivity
  field_simp
  ring

theorem sJoin_homog {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    sJoin (r * a) (r * b) = r * sJoin a b := by
  unfold sJoin
  rw [show (r * a) ^ 2 + 6 * (r * a) * (r * b) + (r * b) ^ 2 =
      r ^ 2 * (a ^ 2 + 6 * a * b + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  have hD : 0 < a + b + Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) := by positivity
  rw [show r * a + r * b + r * Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) =
      r * (a + b + Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2)) by ring]
  field_simp

theorem fJoin_homog {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    fJoin (r * a) (r * b) = r * fJoin a b := by
  unfold fJoin
  rw [show (r * a) ^ 2 + 8 * (r * a) * (r * b) = r ^ 2 * (a ^ 2 + 8 * a * b) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  have hD : 0 < a + 4 * b + Real.sqrt (a ^ 2 + 8 * a * b) := by positivity
  rw [show r * a + 4 * (r * b) + r * Real.sqrt (a ^ 2 + 8 * a * b) =
      r * (a + 4 * b + Real.sqrt (a ^ 2 + 8 * a * b)) by ring]
  field_simp

theorem sMid_self {a : ℝ} (ha : 0 < a) : sMid a a = 1 + (Real.sqrt 2 - 1) / a := by
  unfold sMid
  rw [show a ^ 2 + 6 * a * a + a ^ 2 = (2 * a) ^ 2 * 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp
  ring

end OMA.Proof_arxiv_2410_16249

open OMA.S_arxiv_2410_16249 OMA.Proof_arxiv_2410_16249 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16249.main := by
  refine ⟨fun a b ha hb => ⟨fun r hr => ⟨sJoin_homog ha hb hr, fJoin_homog ha hb hr⟩,
    fun a' h => ⟨sJoin_mono ha hb h, fJoin_mono_left ha hb h⟩,
    fun b' h => ⟨?_, fJoin_mono_right ha hb h⟩, sJoin_comm a b, sJoin_self ha, ?_, ?_⟩,
    fun k => ?_⟩
  · rw [sJoin_comm a b, sJoin_comm a b']
    exact sJoin_mono hb ha h
  · have hs : 1 < Real.sqrt (a ^ 2 + 6 * a * 1 + 1 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have hD : 0 < a + 1 + Real.sqrt (a ^ 2 + 6 * a * 1 + 1 ^ 2) := by positivity
    unfold sJoin
    rw [div_lt_iff₀ hD]
    nlinarith [mul_pos ha (sub_pos.2 hs)]
  · have hs : 1 < Real.sqrt (1 ^ 2 + 8 * 1 * a) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have hD : 0 < 1 + 4 * a + Real.sqrt (1 ^ 2 + 8 * 1 * a) := by positivity
    unfold fJoin
    rw [div_lt_iff₀ hD]
    nlinarith [mul_pos ha (sub_pos.2 hs), mul_pos ha ha]
  · have h0 : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
    have hp : (0 : ℝ) < (1 + Real.sqrt 2) ^ (k : ℤ) := zpow_pos h0 _
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have he : (0 : ℝ) < (1 + Real.sqrt 2) ^ (-(k : ℤ)) := zpow_pos h0 _
    constructor
    · rw [sMid_self he, zpow_neg, zpow_sub_one₀ h0.ne']
      field_simp
      nlinarith
    · rw [sJoin_self he, neg_add, zpow_add₀ h0.ne', zpow_neg_one, div_eq_mul_inv]
