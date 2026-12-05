import OMAStatements.S_mse_3241568

namespace OMA.P_mse_3241568

open Filter BigOperators Topology
open OMA.S_mse_3241568

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (h0 : 0 ≤ f 0) (hd : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [(hderiv t).deriv]
      exact hd t (le_of_lt (by simpa using ht))
  intro x hx
  exact le_trans h0 (hmono (le_refl (0 : ℝ)) hx hx)

private lemma sin_le_self_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (by simp) (fun t _ => sub_nonneg.mpr (Real.cos_le_one t)) x hx
  linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
    (fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        have hp := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
        have heq : 0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 = -t := by norm_num
        rwa [heq] at hp
      have hsub := h1.sub h2
      have heq2 : -Real.sin t - -t = t - Real.sin t := by ring
      rwa [heq2] at hsub)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_le_self_nonneg t ht)) x hx
  linarith

private lemma taylor3_le_sin (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        have hp := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
        have heq : 1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 = 1 - t ^ 2 / 2 := by norm_num; ring
        rwa [heq] at hp
      exact h1.sub h2)
    (by simp) (fun t ht => sub_nonneg.mpr (one_sub_sq_div_two_le_cos t ht)) x hx
  linarith

private lemma cos_le_taylor4 (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        have hp := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)
        have heq : 0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24 = -t + t ^ 3 / 6 := by
          norm_num; ring
        rwa [heq] at hp
      have hsub := h1.sub (Real.hasDerivAt_cos t)
      have heq2 : -t + t ^ 3 / 6 - -Real.sin t = Real.sin t - (t - t ^ 3 / 6) := by ring
      rwa [heq2] at hsub)
    (by simp) (fun t ht => sub_nonneg.mpr (taylor3_le_sin t ht)) x hx
  linarith

private lemma sin_le_taylor5 (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        have hp := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)
        have heq : 1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120 =
            1 - t ^ 2 / 2 + t ^ 4 / 24 := by norm_num; ring
        rwa [heq] at hp
      exact h1.sub (Real.hasDerivAt_sin t))
    (by simp) (fun t ht => sub_nonneg.mpr (cos_le_taylor4 t ht)) x hx
  linarith

private lemma taylor6_le_cos (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        have hp := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
        have heq : 0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24 -
            ↑(6 : ℕ) * t ^ (6 - 1) / 720 = -t + t ^ 3 / 6 - t ^ 5 / 120 := by norm_num; ring
        rwa [heq] at hp
      have hsub := (Real.hasDerivAt_cos t).sub h1
      have heq2 : -Real.sin t - (-t + t ^ 3 / 6 - t ^ 5 / 120) =
          (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by ring
      rwa [heq2] at hsub)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_le_taylor5 t ht)) x hx
  linarith

private lemma taylor7_le_sin (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        have hp := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
        have heq : 1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120 -
            ↑(7 : ℕ) * t ^ (7 - 1) / 5040 = 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 := by
          norm_num; ring
        rwa [heq] at hp
      exact (Real.hasDerivAt_sin t).sub h1)
    (by simp) (fun t ht => sub_nonneg.mpr (taylor6_le_cos t ht)) x hx
  linarith

private lemma cos_le_taylor8 (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        have hp := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)
        have heq : 0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24 -
            ↑(6 : ℕ) * t ^ (6 - 1) / 720 + ↑(8 : ℕ) * t ^ (8 - 1) / 40320 =
            -t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 := by norm_num; ring
        rwa [heq] at hp
      have hsub := h1.sub (Real.hasDerivAt_cos t)
      have heq2 : -t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by ring
      rwa [heq2] at hsub)
    (by simp) (fun t ht => sub_nonneg.mpr (taylor7_le_sin t ht)) x hx
  linarith

private lemma sin_le_taylor9 (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        have hp := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)
        have heq : 1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120 -
            ↑(7 : ℕ) * t ^ (7 - 1) / 5040 + ↑(9 : ℕ) * t ^ (9 - 1) / 362880 =
            1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by norm_num; ring
        rwa [heq] at hp
      exact h1.sub (Real.hasDerivAt_sin t))
    (by simp) (fun t ht => sub_nonneg.mpr (cos_le_taylor8 t ht)) x hx
  linarith

private lemma taylor10_le_cos (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (fun t => by
      have h1 : HasDerivAt
          (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880) t := by
        have hp := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)
        have heq : 0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24 -
            ↑(6 : ℕ) * t ^ (6 - 1) / 720 + ↑(8 : ℕ) * t ^ (8 - 1) / 40320 -
            ↑(10 : ℕ) * t ^ (10 - 1) / 3628800 =
            -t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880 := by norm_num; ring
        rwa [heq] at hp
      have hsub := (Real.hasDerivAt_cos t).sub h1
      have heq2 : -Real.sin t - (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880) =
          (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := by ring
      rwa [heq2] at hsub)
    (by simp) (fun t ht => sub_nonneg.mpr (sin_le_taylor9 t ht)) x hx
  linarith

private lemma taylor11_le_sin (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (fun t => by
      have h1 : HasDerivAt
          (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) t := by
        have hp := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)
        have heq : 1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120 -
            ↑(7 : ℕ) * t ^ (7 - 1) / 5040 + ↑(9 : ℕ) * t ^ (9 - 1) / 362880 -
            ↑(11 : ℕ) * t ^ (11 - 1) / 39916800 =
            1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
          norm_num; ring
        rwa [heq] at hp
      exact (Real.hasDerivAt_sin t).sub h1)
    (by simp) (fun t ht => sub_nonneg.mpr (taylor10_le_cos t ht)) x hx
  linarith

private noncomputable def S4 (t : ℝ) : ℝ :=
  1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 + t ^ 8 / 362880

private noncomputable def P4 (t : ℝ) : ℝ :=
  1 - 2 / 9 * t ^ 2 + 38 / 2025 * t ^ 4 - 2332 / 2679075 * t ^ 6 + 265618 / 10247461875 * t ^ 8

private lemma sinc_bounds (t : ℝ) (ht0 : 0 < t) :
    1 - t ^ 2 / 6 ≤ sinc t ∧ sinc t ≤ 1 := by
  have hne : t ≠ 0 := ne_of_gt ht0
  simp only [sinc, hne, ↓reduceIte]
  constructor
  · rw [le_div_iff₀ ht0]
    have h := taylor3_le_sin t (le_of_lt ht0)
    linarith
  · rw [div_le_one ht0]
    exact sin_le_self_nonneg t (le_of_lt ht0)

private lemma sinc_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 < sinc t := by
  have hb := (sinc_bounds t ht0).1
  have hsq : t ^ 2 ≤ 1 := by nlinarith
  linarith

private lemma abs_sinc_sub_S4 (t : ℝ) (ht0 : 0 < t) :
    |sinc t - S4 t| ≤ t ^ 10 / 39916800 := by
  have hne : t ≠ 0 := ne_of_gt ht0
  simp only [sinc, hne, ↓reduceIte]
  have hup := sin_le_taylor9 t (le_of_lt ht0)
  have hlo := taylor11_le_sin t (le_of_lt ht0)
  have hdiv_up : Real.sin t / t ≤ S4 t := by
    rw [div_le_iff₀ ht0]
    unfold S4
    linarith
  have hdiv_lo : S4 t - t ^ 10 / 39916800 ≤ Real.sin t / t := by
    rw [le_div_iff₀ ht0]
    unfold S4
    linarith
  rw [abs_le]
  have hpos : 0 ≤ t ^ 10 / 39916800 := by positivity
  constructor <;> linarith

private lemma abs_P4_sub_S4_mul_P4_half (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |P4 t - S4 t * P4 (t / 2)| ≤ t ^ 10 := by
  have hid : P4 t - S4 t * P4 (t / 2) =
      t ^ 10 * (1015271 / 1967512680000 - 3732019 / 550903550400000 * t ^ 2 +
        47573 / 826355325600000 * t ^ 4 - 132809 / 475980667545600000 * t ^ 6) := by
    unfold P4 S4; ring
  rw [hid, abs_mul, abs_of_nonneg (pow_nonneg ht0 10)]
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  have h4 : t ^ 4 ≤ 1 := by nlinarith
  have h6 : t ^ 6 ≤ 1 := by nlinarith
  have h20 : 0 ≤ t ^ 2 := by positivity
  have h40 : 0 ≤ t ^ 4 := by positivity
  have h60 : 0 ≤ t ^ 6 := by positivity
  have hcoef : |1015271 / 1967512680000 - 3732019 / 550903550400000 * t ^ 2 +
      47573 / 826355325600000 * t ^ 4 - 132809 / 475980667545600000 * t ^ 6| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  calc t ^ 10 * |1015271 / 1967512680000 - 3732019 / 550903550400000 * t ^ 2 +
        47573 / 826355325600000 * t ^ 4 - 132809 / 475980667545600000 * t ^ 6|
      ≤ t ^ 10 * 1 := mul_le_mul_of_nonneg_left hcoef (pow_nonneg ht0 10)
    _ = t ^ 10 := mul_one _

private lemma abs_P4_le_two (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |P4 t| ≤ 2 := by
  unfold P4
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  have h4 : t ^ 4 ≤ 1 := by nlinarith
  have h6 : t ^ 6 ≤ 1 := by nlinarith
  have h8 : t ^ 8 ≤ 1 := by nlinarith
  have h20 : 0 ≤ t ^ 2 := by positivity
  have h40 : 0 ≤ t ^ 4 := by positivity
  have h60 : 0 ≤ t ^ 6 := by positivity
  have h80 : 0 ≤ t ^ 8 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

private lemma abs_P4_sub_sinc_mul_P4_half (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |P4 t - sinc t * P4 (t / 2)| ≤ 2 * t ^ 10 := by
  have hsplit : P4 t - sinc t * P4 (t / 2) =
      (P4 t - S4 t * P4 (t / 2)) - (sinc t - S4 t) * P4 (t / 2) := by ring
  rw [hsplit]
  have h1 := abs_P4_sub_S4_mul_P4_half t (le_of_lt ht0) ht1
  have h2 := abs_sinc_sub_S4 t ht0
  have h3 := abs_P4_le_two (t / 2) (by linarith) (by linarith)
  have htri : |(P4 t - S4 t * P4 (t / 2)) - (sinc t - S4 t) * P4 (t / 2)| ≤
      |P4 t - S4 t * P4 (t / 2)| + |sinc t - S4 t| * |P4 (t / 2)| := by
    calc |(P4 t - S4 t * P4 (t / 2)) - (sinc t - S4 t) * P4 (t / 2)|
        ≤ |P4 t - S4 t * P4 (t / 2)| + |(sinc t - S4 t) * P4 (t / 2)| := abs_sub _ _
      _ = |P4 t - S4 t * P4 (t / 2)| + |sinc t - S4 t| * |P4 (t / 2)| := by rw [abs_mul]
  have hmul : |sinc t - S4 t| * |P4 (t / 2)| ≤ (t ^ 10 / 39916800) * 2 :=
    mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have ht10 : 0 ≤ t ^ 10 := by positivity
  linarith

private noncomputable def F (t : ℝ) : ℝ :=
  ∏' k : ℕ, sinc (t / (2 : ℝ) ^ k)

private lemma log_sinc_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -(x ^ 2 / 3) ≤ Real.log (sinc x) ∧ Real.log (sinc x) ≤ 0 := by
  have hb := sinc_bounds x hx0
  have hpos := sinc_pos x hx0 hx1
  constructor
  · have hy : 1 / 2 ≤ sinc x := by
      have : x ^ 2 ≤ 1 := by nlinarith
      linarith
    have hlog_inv : Real.log ((sinc x)⁻¹) ≤ (sinc x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog_inv
    have hstep : (sinc x)⁻¹ - 1 ≤ x ^ 2 / 3 := by
      have hdiv : (1 - sinc x) / sinc x ≤ x ^ 2 / 3 := by
        rw [div_le_iff₀ hpos]
        have h1 : 1 - sinc x ≤ x ^ 2 / 6 := by linarith
        nlinarith
      have hne : sinc x ≠ 0 := ne_of_gt hpos
      have heq : (sinc x)⁻¹ - 1 = (1 - sinc x) / sinc x := by field_simp
      linarith
    linarith
  · exact Real.log_nonpos (le_of_lt hpos) hb.2

private lemma summable_log_sinc (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun k : ℕ => Real.log (sinc (t / (2 : ℝ) ^ k))) := by
  have hgeom : Summable (fun k : ℕ => (t ^ 2 / 3) * ((1 / 4 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  apply Summable.of_norm_bounded hgeom
  intro k
  have hk0 : 0 < t / (2 : ℝ) ^ k := by positivity
  have hk1 : t / (2 : ℝ) ^ k ≤ 1 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [div_le_one (by positivity)]
    linarith
  have hb := log_sinc_bounds (t / (2 : ℝ) ^ k) hk0 hk1
  rw [Real.norm_eq_abs, abs_of_nonpos hb.2]
  have heq : (t / (2 : ℝ) ^ k) ^ 2 / 3 = (t ^ 2 / 3) * (1 / 4 : ℝ) ^ k := by
    rw [div_pow, one_div_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
    ring
  linarith

private lemma hasProd_sinc (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasProd (fun k : ℕ => sinc (t / (2 : ℝ) ^ k))
      (Real.exp (∑' k : ℕ, Real.log (sinc (t / (2 : ℝ) ^ k)))) := by
  have hsum := (summable_log_sinc t ht0 ht1).hasSum
  have hexp := hsum.rexp
  refine hexp.congr_fun ?_
  intro k
  have hk0 : 0 < t / (2 : ℝ) ^ k := by positivity
  have hk1 : t / (2 : ℝ) ^ k ≤ 1 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [div_le_one (by positivity)]
    linarith
  exact (Real.exp_log (sinc_pos _ hk0 hk1)).symm

private lemma F_eq_exp_tsum (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    F t = Real.exp (∑' k : ℕ, Real.log (sinc (t / (2 : ℝ) ^ k))) :=
  (hasProd_sinc t ht0 ht1).tprod_eq

private lemma F_func_eq (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    F t = sinc t * F (t / 2) := by
  have ht2_0 : 0 < t / 2 := by linarith
  have ht2_1 : t / 2 ≤ 1 := by linarith
  rw [F_eq_exp_tsum t ht0 ht1, F_eq_exp_tsum (t / 2) ht2_0 ht2_1]
  have hsum := summable_log_sinc t ht0 ht1
  rw [hsum.tsum_eq_zero_add, Real.exp_add]
  have h0 : Real.exp (Real.log (sinc (t / (2 : ℝ) ^ 0))) = sinc t := by
    simp only [pow_zero, div_one]
    exact Real.exp_log (sinc_pos t ht0 ht1)
  rw [h0]
  congr 2
  apply tsum_congr
  intro k
  congr 2
  rw [pow_succ']
  ring

private lemma F_bounds (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-(4 / 9 * t ^ 2)) ≤ F t ∧ F t ≤ 1 := by
  rw [F_eq_exp_tsum t ht0 ht1]
  have hsum := summable_log_sinc t ht0 ht1
  have hgeom : Summable (fun k : ℕ => -(t ^ 2 / 3) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_ge : -(4 / 9 * t ^ 2) ≤ ∑' k : ℕ, Real.log (sinc (t / (2 : ℝ) ^ k)) := by
    have hval : ∑' k : ℕ, -(t ^ 2 / 3) * (1 / 4 : ℝ) ^ k = -(4 / 9 * t ^ 2) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [← hval]
    apply hgeom.tsum_le_tsum _ hsum
    intro k
    have hk0 : 0 < t / (2 : ℝ) ^ k := by positivity
    have hk1 : t / (2 : ℝ) ^ k ≤ 1 := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [div_le_one (by positivity)]; linarith
    have hb := (log_sinc_bounds _ hk0 hk1).1
    have heq : (t / (2 : ℝ) ^ k) ^ 2 / 3 = (t ^ 2 / 3) * (1 / 4 : ℝ) ^ k := by
      rw [div_pow, one_div_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
    linarith
  have htsum_le : ∑' k : ℕ, Real.log (sinc (t / (2 : ℝ) ^ k)) ≤ 0 := by
    have h0 : ∑' k : ℕ, Real.log (sinc (t / (2 : ℝ) ^ k)) ≤ ∑' _k : ℕ, (0 : ℝ) := by
      apply hsum.tsum_le_tsum _ summable_zero
      intro k
      have hk0 : 0 < t / (2 : ℝ) ^ k := by positivity
      have hk1 : t / (2 : ℝ) ^ k ≤ 1 := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [div_le_one (by positivity)]; linarith
      exact (log_sinc_bounds _ hk0 hk1).2
    simpa using h0
  exact ⟨Real.exp_le_exp.mpr htsum_ge, Real.exp_le_one_iff.mpr htsum_le⟩

private lemma abs_F_sub_P4_step (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |F t - P4 t| ≤ |F (t / 2) - P4 (t / 2)| + 2 * t ^ 10 := by
  rw [F_func_eq t ht0 ht1]
  have hsplit : sinc t * F (t / 2) - P4 t =
      sinc t * (F (t / 2) - P4 (t / 2)) - (P4 t - sinc t * P4 (t / 2)) := by ring
  rw [hsplit]
  have hs_pos := sinc_pos t ht0 ht1
  have hs_le := (sinc_bounds t ht0).2
  have htri : |sinc t * (F (t / 2) - P4 (t / 2)) - (P4 t - sinc t * P4 (t / 2))| ≤
      |sinc t| * |F (t / 2) - P4 (t / 2)| + |P4 t - sinc t * P4 (t / 2)| := by
    calc |sinc t * (F (t / 2) - P4 (t / 2)) - (P4 t - sinc t * P4 (t / 2))|
        ≤ |sinc t * (F (t / 2) - P4 (t / 2))| + |P4 t - sinc t * P4 (t / 2)| := abs_sub _ _
      _ = |sinc t| * |F (t / 2) - P4 (t / 2)| + |P4 t - sinc t * P4 (t / 2)| := by rw [abs_mul]
  have h1 : |sinc t| * |F (t / 2) - P4 (t / 2)| ≤ |F (t / 2) - P4 (t / 2)| := by
    rw [abs_of_pos hs_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) hs_le
  have h2 := abs_P4_sub_sinc_mul_P4_half t ht0 ht1
  linarith

private lemma abs_F_sub_P4_iter (N : ℕ) :
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      |F t - P4 t| ≤ |F (t / (2 : ℝ) ^ N) - P4 (t / (2 : ℝ) ^ N)| +
        ∑ j ∈ Finset.range N, 2 * (t / (2 : ℝ) ^ j) ^ 10 := by
  induction N with
  | zero =>
    intro t _ _; simp
  | succ N ih =>
    intro t ht0 ht1
    have hstep := abs_F_sub_P4_step t ht0 ht1
    have hrec := ih (t / 2) (by linarith) (by linarith)
    have hdiv : (t / 2) / (2 : ℝ) ^ N = t / (2 : ℝ) ^ (N + 1) := by
      rw [pow_succ']; ring
    rw [hdiv] at hrec
    rw [Finset.sum_range_succ']
    have hsum_eq : ∑ j ∈ Finset.range N, 2 * ((t / 2) / (2 : ℝ) ^ j) ^ 10 =
        ∑ j ∈ Finset.range N, 2 * (t / (2 : ℝ) ^ (j + 1)) ^ 10 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']; ring
    rw [hsum_eq] at hrec
    simp only [pow_zero, div_one]
    linarith

private lemma abs_F_sub_P4_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |F t - P4 t| ≤ 4 * t ^ 10 := by
  have hbound : ∀ N : ℕ,
      |F t - P4 t| ≤ |F (t / (2 : ℝ) ^ N) - P4 (t / (2 : ℝ) ^ N)| + 4 * t ^ 10 := by
    intro N
    have hiter := abs_F_sub_P4_iter N t ht0 ht1
    have hsum_le : ∑ j ∈ Finset.range N, 2 * (t / (2 : ℝ) ^ j) ^ 10 ≤ 4 * t ^ 10 := by
      have heq : ∑ j ∈ Finset.range N, 2 * (t / (2 : ℝ) ^ j) ^ 10 =
          (2 * t ^ 10) * ∑ j ∈ Finset.range N, ((1 / 1024 : ℝ) ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_pow, one_div_pow, ← pow_mul, mul_comm j 10, pow_mul]
        norm_num; ring
      rw [heq]
      have hgeom_le : ∑ j ∈ Finset.range N, (1 / 1024 : ℝ) ^ j ≤ 2 := by
        have h1 : ∑ j ∈ Finset.range N, (1 / 1024 : ℝ) ^ j ≤
            ∑' j : ℕ, (1 / 1024 : ℝ) ^ j :=
          Summable.sum_le_tsum (Finset.range N) (fun j _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
        linarith
      have h2t : 0 ≤ 2 * t ^ 10 := by positivity
      nlinarith
    linarith
  have ht_zero : Tendsto (fun N : ℕ => t / (2 : ℝ) ^ N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div_pow] using h2.const_mul t
  have hF_one : Tendsto (fun N : ℕ => F (t / (2 : ℝ) ^ N)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ => Real.exp (-(4 / 9 * (t / (2 : ℝ) ^ N) ^ 2)))
      (h := fun _ => (1 : ℝ))
    · have hexp_arg : Tendsto (fun N : ℕ => -(4 / 9 * (t / (2 : ℝ) ^ N) ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun N : ℕ => (t / (2 : ℝ) ^ N) ^ 2) atTop (𝓝 (0 ^ 2)) :=
          ht_zero.pow 2
        simpa using (hsq.const_mul (4 / 9 : ℝ)).neg
      have hexp0 : Tendsto (fun N : ℕ => Real.exp (-(4 / 9 * (t / (2 : ℝ) ^ N) ^ 2)))
          atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp hexp_arg
      simpa using hexp0
    · exact tendsto_const_nhds
    · intro N
      have hN0 : 0 < t / (2 : ℝ) ^ N := by positivity
      have hN1 : t / (2 : ℝ) ^ N ≤ 1 := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
        rw [div_le_one (by positivity)]; linarith
      exact (F_bounds _ hN0 hN1).1
    · intro N
      have hN0 : 0 < t / (2 : ℝ) ^ N := by positivity
      have hN1 : t / (2 : ℝ) ^ N ≤ 1 := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
        rw [div_le_one (by positivity)]; linarith
      exact (F_bounds _ hN0 hN1).2
  have hP_one : Tendsto (fun N : ℕ => P4 (t / (2 : ℝ) ^ N)) atTop (𝓝 1) := by
    have hcont : Continuous P4 := by unfold P4; fun_prop
    have h0 : P4 0 = 1 := by unfold P4; norm_num
    rw [← h0]
    exact (hcont.tendsto 0).comp ht_zero
  have hdiff : Tendsto (fun N : ℕ => |F (t / (2 : ℝ) ^ N) - P4 (t / (2 : ℝ) ^ N)| + 4 * t ^ 10)
      atTop (𝓝 (4 * t ^ 10)) := by
    have hsub : Tendsto (fun N : ℕ => |F (t / (2 : ℝ) ^ N) - P4 (t / (2 : ℝ) ^ N)|) atTop (𝓝 0) := by
      simpa using (hF_one.sub hP_one).abs
    simpa using hsub.add_const (4 * t ^ 10)
  exact ge_of_tendsto hdiff (Eventually.of_forall hbound)

end OMA.P_mse_3241568

theorem OMA.solution : type_of% @OMA.S_mse_3241568.main := by
  open Filter OMA.S_mse_3241568 OMA.P_mse_3241568 in
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * Real.pi ^ 10, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  let t : ℝ := Real.pi / (2 : ℝ) ^ n
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this
      exact this
    rw [div_le_one (by positivity)]
    linarith
  have hprod : (∏' k : ℕ, OMA.S_mse_3241568.sinc ((2 : ℝ) ^ (-(n + k : ℤ)) * Real.pi)) =
      OMA.P_mse_3241568.F t := by
    unfold OMA.P_mse_3241568.F
    congr 1
    ext k
    congr 1
    have h1 : (2 : ℝ) ^ (-(n + k : ℤ)) = ((2 : ℝ) ^ (n + k))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_add, zpow_natCast]
    rw [h1, pow_add]
    simp only [t]
    ring
  have hpow : ∀ m : ℕ, (4 : ℝ) ^ (-((m * n : ℕ) : ℤ)) = (1 / (2 : ℝ) ^ n) ^ (2 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, one_div_pow, one_div, ← pow_mul]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul]
    congr 2
    ring
  have htpow : ∀ m : ℕ, t ^ (2 * m) = Real.pi ^ (2 * m) * (4 : ℝ) ^ (-((m * n : ℕ) : ℤ)) := by
    intro m
    rw [hpow m]
    simp only [t]
    rw [div_pow, one_div_pow, div_eq_mul_inv, one_div]
  have hP4 : OMA.P_mse_3241568.P4 t =
      1 - (2 * Real.pi ^ 2 / 9) * (4 : ℝ) ^ (-(n : ℤ)) +
        (38 * Real.pi ^ 4 / 2025) * (4 : ℝ) ^ (-(2 * n : ℤ)) -
        (2332 * Real.pi ^ 6 / 2679075) * (4 : ℝ) ^ (-(3 * n : ℤ)) +
        (265618 * Real.pi ^ 8 / 10247461875) * (4 : ℝ) ^ (-(4 * n : ℤ)) := by
    unfold OMA.P_mse_3241568.P4
    have h2 := htpow 1
    have h4 := htpow 2
    have h6 := htpow 3
    have h8 := htpow 4
    simp only [one_mul, Nat.cast_mul, Nat.cast_ofNat] at h2 h4 h6 h8
    rw [h2, h4, h6, h8]
    ring
  rw [hprod, ← hP4, Real.norm_eq_abs, Real.norm_eq_abs]
  have h5 := htpow 5
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h5
  have h4pos : 0 < (4 : ℝ) ^ (-(5 * n : ℤ)) := zpow_pos (by norm_num) _
  rw [abs_of_pos h4pos]
  have hbound := OMA.P_mse_3241568.abs_F_sub_P4_le t ht0 ht1
  have hrhs : 4 * t ^ 10 = 4 * Real.pi ^ 10 * (4 : ℝ) ^ (-(5 * n : ℤ)) := by
    rw [h5]; ring
  linarith
