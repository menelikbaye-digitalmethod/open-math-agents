import OMAStatements.S_mo_317047
import Mathlib

namespace OMA.P_mo_317047
open OMA.S_mo_317047

lemma inner_grad {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient φ x) v = fderiv ℝ φ x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma norm_grad {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient φ y - gradient φ x‖ = ‖fderiv ℝ φ y - fderiv ℝ φ x‖ := by
  simp only [gradient]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma tri (a b c : ℝ) : |a - b + c| ≤ |a| + |b| + |c| := by
  rw [abs_le]; constructor <;>
    linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self c, neg_abs_le c]

theorem sol : type_of% @OMA.S_mo_317047.main := by
  intro d _hd β hβ1 _hβ2
  ext φ
  constructor
  · rintro ⟨hφ, L, hL, hH⟩
    refine ⟨hφ, L, hL, fun x y => ?_⟩
    have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
    set r := ‖y - x‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ z - fderiv ℝ φ x z
    have hgd : ∀ z, DifferentiableAt ℝ g z := fun z =>
      (hdiff z).sub (fderiv ℝ φ x).differentiableAt
    have hgf : ∀ z, fderiv ℝ g z = fderiv ℝ φ z - fderiv ℝ φ x := by
      intro z
      have := fderiv_sub (hdiff z) (fderiv ℝ φ x).differentiableAt
      rw [ContinuousLinearMap.fderiv] at this
      exact this
    have hbound : ∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ g z‖ ≤ L * r ^ (β - 1) := by
      intro z hz
      rw [hgf, ← norm_grad]
      refine le_trans (hH x z) ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)) hL.le
    have key := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hgd z) hbound (Metric.mem_closedBall_self hr0)
      (by rw [Metric.mem_closedBall, dist_eq_norm])
    have hgxy : g y - g x = φ y - φ x - inner ℝ (gradient φ x) (y - x) := by
      simp only [g, inner_grad, map_sub]; ring
    rw [hgxy, Real.norm_eq_abs] at key
    refine le_trans key (le_of_eq ?_)
    rw [← hr, mul_assoc]
    congr 1
    rw [← Real.rpow_add_one' hr0 (by linarith)]
    congr 1; ring
  · rintro ⟨hφ, L, hL, hT⟩
    refine ⟨hφ, (2 ^ β + 2) * L, by positivity, fun x y => ?_⟩
    rw [norm_grad]
    set D := fderiv ℝ φ with hD
    have hT' : ∀ a b, |φ b - φ a - D a (b - a)| ≤ L * ‖b - a‖ ^ β := by
      intro a b; have := hT a b; rwa [inner_grad] at this
    set r := ‖y - x‖ with hr
    rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
    · have hxy : y = x := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hxy; simp only [sub_self, norm_zero]; positivity
    have hshell : ∀ v, ‖v‖ = r → |(D y - D x) v| ≤ (2 ^ β + 2) * L * r ^ β := by
      intro v hv
      have e : (D y - D x) v = (φ (x + v) - φ x - D x (x + v - x))
          - (φ (x + v) - φ y - D y (x + v - y)) + (φ x - φ y - D y (x - y)) := by
        have h1 : x + v - y = (x - y) + v := by abel
        have h2 : x + v - x = v := by abel
        rw [h1, h2, map_add, sub_apply]; ring
      have b1 := hT' x (x + v)
      have b2 := hT' y (x + v)
      have b3 := hT' y x
      have n1 : ‖x + v - x‖ = r := by rw [show x + v - x = v by abel, hv]
      have n2 : ‖x + v - y‖ ≤ 2 * r := by
        calc ‖x + v - y‖ = ‖(x - y) + v‖ := by congr 1; abel
          _ ≤ ‖x - y‖ + ‖v‖ := norm_add_le _ _
          _ = 2 * r := by rw [norm_sub_rev, hv, ← hr]; ring
      have n3 : ‖x - y‖ = r := by rw [norm_sub_rev]
      have p2 : ‖x + v - y‖ ^ β ≤ 2 ^ β * r ^ β := by
        rw [← Real.mul_rpow (by norm_num) hpos.le]
        exact Real.rpow_le_rpow (norm_nonneg _) n2 (by linarith)
      rw [n1] at b1
      rw [n3] at b3
      rw [e]
      have q2 : L * ‖x + v - y‖ ^ β ≤ L * (2 ^ β * r ^ β) := mul_le_mul_of_nonneg_left p2 hL.le
      calc _ ≤ |φ (x + v) - φ x - D x (x + v - x)| + |φ (x + v) - φ y - D y (x + v - y)|
            + |φ x - φ y - D y (x - y)| := tri _ _ _
        _ ≤ (2 ^ β + 2) * L * r ^ β := by nlinarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    rcases eq_or_ne w 0 with hw | hw
    · subst hw; simp
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set c := r / ‖w‖ with hc
    have hcpos : 0 < c := div_pos hpos hwpos
    have hv : ‖c • w‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, hc, div_mul_cancel₀ _ hwpos.ne']
    have hs := hshell (c • w) hv
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hcpos] at hs
    rw [Real.norm_eq_abs]
    have hrb : r ^ β = r ^ (β - 1) * r := by
      rw [← Real.rpow_add_one' hpos.le (by linarith)]; congr 1; ring
    rw [hrb, hc, div_mul_eq_mul_div, div_le_iff₀ hwpos] at hs
    have h3 : r * |(D y - D x) w| ≤ r * ((2 ^ β + 2) * L * r ^ (β - 1) * ‖w‖) := by
      have e : (2 ^ β + 2) * L * (r ^ (β - 1) * r) * ‖w‖
          = r * ((2 ^ β + 2) * L * r ^ (β - 1) * ‖w‖) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hpos

end OMA.P_mo_317047

theorem OMA.solution : type_of% @OMA.S_mo_317047.main := OMA.P_mo_317047.sol
