import OMAStatements.S_mo_183107
import Mathlib

open OMA.S_mo_183107

namespace OMA.P183107

theorem pw (m : ℕ) (w : ℝ) (hw : 0 < w) :
    w ^ ((m : ℝ) + 1 / 2) * Real.sqrt (Real.pi / (2 * w)) = Real.sqrt (Real.pi / 2) * w ^ m := by
  rw [Real.rpow_add hw, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have : Real.sqrt w * Real.sqrt (Real.pi / (2 * w)) = Real.sqrt (Real.pi / 2) := by
    rw [← Real.sqrt_mul hw.le]
    congr 1
    field_simp
  calc w ^ m * Real.sqrt w * Real.sqrt (Real.pi / (2 * w))
      = w ^ m * (Real.sqrt w * Real.sqrt (Real.pi / (2 * w))) := by ring
    _ = _ := by rw [this]; ring

theorem hs (a w : ℝ) (hw : 0 < w) :
    HasDerivAt (fun w : ℝ => Real.sqrt (w ^ 2 + a ^ 2)) (w / Real.sqrt (w ^ 2 + a ^ 2)) w := by
  have hpos : 0 < w ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun w : ℝ => w ^ 2 + a ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).add_const (a ^ 2)
  have := h1.sqrt hpos.ne'
  convert this using 1
  have : Real.sqrt (w ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

theorem step (a c : ℝ) (Q Q' f : ℝ → ℝ) (hQ : ∀ w, 0 < w → HasDerivAt Q (Q' w) w)
    (hf : ∀ w, 0 < w → f w = c * Real.exp (-w) * Q w) (w : ℝ) (hw : 0 < w) :
    T a f w = c * Real.exp (-w) *
      (Q w + Real.sqrt (w ^ 2 + a ^ 2) / w * (Q w - Q' w)) := by
  have hg : HasDerivAt (fun w => c * Real.exp (-w) * Q w)
      (c * (Real.exp (-w) * -1) * Q w + c * Real.exp (-w) * Q' w) w := by
    have h1 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (Real.exp (-w) * -1) w :=
      (hasDerivAt_neg w).exp
    exact ((h1.const_mul c).mul (hQ w hw))
  have hev : f =ᶠ[nhds w] fun w => c * Real.exp (-w) * Q w := by
    filter_upwards [Ioi_mem_nhds hw] with x hx using hf x hx
  have hd : deriv f w = c * (Real.exp (-w) * -1) * Q w + c * Real.exp (-w) * Q' w := by
    rw [hev.deriv_eq]; exact hg.deriv
  unfold T
  rw [hd, hf w hw]
  ring

theorem pw2 (z : ℝ) (hz : 0 < z) :
    z ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi / (2 * z)) = Real.sqrt (Real.pi / 2) / z := by
  have h := pw 0 z hz
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at h
  have hp : 0 < z ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz _
  have hsq : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
    rw [← Real.rpow_add hz]; norm_num
  rw [Real.rpow_neg hz.le]
  have : Real.sqrt (Real.pi / (2 * z)) = Real.sqrt (Real.pi / 2) / z ^ (1 / 2 : ℝ) := by
    field_simp; linarith
  rw [this]
  field_simp
  linarith

theorem Fform (m : ℕ) (w : ℝ) (hw : 0 < w) :
    w ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * Kh m w =
      Real.sqrt (Real.pi / 2) * Real.exp (-w) *
        (w ^ m * ∑ k ∈ Finset.range (m + 1),
          ((m + k).factorial : ℝ) / ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (2 * w) ^ k) := by
  have h := pw m w hw
  have e : (((m + 1 : ℕ) : ℝ) - 1 / 2) = (m : ℝ) + 1 / 2 := by push_cast; ring
  rw [e]
  unfold Kh
  rw [show ∀ A B C D : ℝ, A * (B * C * D) = (A * B) * C * D from fun _ _ _ _ => by ring, h]
  ring

theorem rhs (z : ℝ) (hz : 0 < z) :
    z ^ (-(1 / 2 : ℝ)) * Kh 0 z = Real.sqrt (Real.pi / 2) * Real.exp (-z) / z := by
  have hK : Kh 0 z = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by simp [Kh]
  have := pw2 z hz
  rw [hK, show ∀ A B C : ℝ, A * (B * C) = (A * B) * C from fun _ _ _ => by ring, this]
  ring

theorem main3 (a z : ℝ) (hz : 0 < z) :
    ((T a)^[3] (fun w => w ^ (((3 : ℕ) : ℝ) - 1 / 2) * Kh (3 - 1) w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 3 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  set c := Real.sqrt (Real.pi / 2) with hc
  set s : ℝ → ℝ := fun w => Real.sqrt (w ^ 2 + a ^ 2) with hsdef
  have hspos : ∀ w, 0 < w → 0 < s w := fun w hw => Real.sqrt_pos.2 (by positivity)
  have hsd : ∀ w, 0 < w → HasDerivAt s (w / s w) w := fun w hw => hs a w hw
  set F : ℝ → ℝ := fun w => w ^ (((3 : ℕ) : ℝ) - 1 / 2) * Kh (3 - 1) w with hF
  have hF' : ∀ w, 0 < w → F w = c * Real.exp (-w) * (w ^ 2 + 3 * w + 3) := by
    intro w hw
    have h0 := Fform 2 w hw
    have h0' : F w = _ := h0
    rw [h0', ← hc]
    simp [Finset.sum_range_succ, Nat.factorial]
    field_simp
    ring_nf
    simp
  -- step 1
  have hQ0 : ∀ w, 0 < w → HasDerivAt (fun w : ℝ => w ^ 2 + 3 * w + 3) (2 * w + 3) w := by
    intro w hw
    have := (((hasDerivAt_pow 2 w).add ((hasDerivAt_id w).const_mul 3)).add_const 3)
    refine this.congr_deriv ?_
    first | (norm_num; done) | (simp [id]; done) | (simp [id]; ring) | (norm_num; ring)
  have h1 := step a c _ _ F hQ0 hF'
  set Q1 : ℝ → ℝ := fun w => w ^ 2 + 3 * w + s w * (w + 1) + 3 with hQ1
  have hF1 : ∀ w, 0 < w → T a F w = c * Real.exp (-w) * Q1 w := by
    intro w hw
    rw [h1 w hw]
    have : s w ≠ 0 := (hspos w hw).ne'
    simp only [hQ1, hsdef]
    congr 1
    field_simp
    ring
  have hdQ1 : ∀ w, 0 < w → HasDerivAt Q1 (2 * w + 3 + (w / s w) * (w + 1) + s w * 1) w := by
    intro w hw
    have := ((((hasDerivAt_pow 2 w).add ((hasDerivAt_id w).const_mul 3)).add
      ((hsd w hw).mul ((hasDerivAt_id w).add_const 1))).add_const 3)
    refine this.congr_deriv ?_
    first | (norm_num; done) | (simp [id]; done) | (simp [id]; ring) | (norm_num; ring)
  have h2 := step a c _ _ _ hdQ1 hF1
  set Q2 : ℝ → ℝ := fun w => (w + s w) ^ 2 + 2 * (w + s w) + 2 with hQ2
  have hF2 : ∀ w, 0 < w → T a (T a F) w = c * Real.exp (-w) * Q2 w := by
    intro w hw
    rw [h2 w hw]
    have : s w ≠ 0 := (hspos w hw).ne'
    simp only [hQ1, hQ2, hsdef]
    congr 1
    field_simp
    ring
  have hdQ2 : ∀ w, 0 < w → HasDerivAt Q2
      (2 * (w + s w) * (1 + w / s w) + 2 * (1 + w / s w)) w := by
    intro w hw
    have hh : HasDerivAt (fun w => w + s w) (1 + w / s w) w := (hasDerivAt_id w).add (hsd w hw)
    have := ((hh.pow 2).add (hh.const_mul 2)).add_const 2
    refine this.congr_deriv ?_
    first | (norm_num; done) | (simp [id]; done) | (simp [id]; ring) | (norm_num; ring)
  have h3 := step a c _ _ _ hdQ2 hF2
  have hfin : T a (T a (T a F)) z = c * Real.exp (-z) * ((z + s z) ^ 3 / z) := by
    rw [h3 z hz]
    have : s z ≠ 0 := (hspos z hz).ne'
    simp only [hQ2, hsdef] at *
    congr 1
    field_simp
    ring
  have e3 : (T a)^[3] F = T a (T a (T a F)) := by
    simp [Function.iterate_succ_apply']
  rw [e3, hfin]
  rw [show (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 3 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z =
    (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 3 * (z ^ (-(1 / 2 : ℝ)) * Kh 0 z) by ring, rhs z hz]
  simp only [hsdef]
  ring

theorem main1 (a z : ℝ) (hz : 0 < z) :
    ((T a)^[1] (fun w => w ^ (((1 : ℕ) : ℝ) - 1 / 2) * Kh (1 - 1) w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 1 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  set c := Real.sqrt (Real.pi / 2) with hc
  set s : ℝ → ℝ := fun w => Real.sqrt (w ^ 2 + a ^ 2) with hsdef
  have hspos : ∀ w, 0 < w → 0 < s w := fun w hw => Real.sqrt_pos.2 (by positivity)
  set F : ℝ → ℝ := fun w => w ^ (((1 : ℕ) : ℝ) - 1 / 2) * Kh (1 - 1) w with hF
  have hF' : ∀ w, 0 < w → F w = c * Real.exp (-w) * 1 := by
    intro w hw
    have h0 := Fform 0 w hw
    have h0' : F w = _ := h0
    rw [h0', ← hc]
    simp [Finset.sum_range_succ, Nat.factorial]
  have hQ0 : ∀ w, 0 < w → HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 w := fun w _ => hasDerivAt_const w 1
  have h1 := step a c _ _ F hQ0 hF'
  have hfin : T a F z = c * Real.exp (-z) * ((z + s z) / z) := by
    rw [h1 z hz]
    have : s z ≠ 0 := (hspos z hz).ne'
    simp only [hsdef]
    congr 1
    field_simp
    ring
  have e3 : (T a)^[1] F = T a F := by simp
  rw [e3, hfin]
  rw [show (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 1 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z =
    (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 1 * (z ^ (-(1 / 2 : ℝ)) * Kh 0 z) by ring, rhs z hz]
  simp only [hsdef]
  ring

theorem main2 (a z : ℝ) (hz : 0 < z) :
    ((T a)^[2] (fun w => w ^ (((2 : ℕ) : ℝ) - 1 / 2) * Kh (2 - 1) w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 2 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  set c := Real.sqrt (Real.pi / 2) with hc
  set s : ℝ → ℝ := fun w => Real.sqrt (w ^ 2 + a ^ 2) with hsdef
  have hspos : ∀ w, 0 < w → 0 < s w := fun w hw => Real.sqrt_pos.2 (by positivity)
  have hsd : ∀ w, 0 < w → HasDerivAt s (w / s w) w := fun w hw => hs a w hw
  set F : ℝ → ℝ := fun w => w ^ (((2 : ℕ) : ℝ) - 1 / 2) * Kh (2 - 1) w with hF
  have hF' : ∀ w, 0 < w → F w = c * Real.exp (-w) * (w + 1) := by
    intro w hw
    have h0 := Fform 1 w hw
    have h0' : F w = _ := h0
    rw [h0', ← hc]
    simp [Finset.sum_range_succ, Nat.factorial]
    field_simp
    ring_nf
    simp
  have hQ0 : ∀ w, 0 < w → HasDerivAt (fun w : ℝ => w + 1) 1 w := by
    intro w hw
    exact (hasDerivAt_id w).add_const 1
  have h1 := step a c _ _ F hQ0 hF'
  set Q1 : ℝ → ℝ := fun w => w + s w + 1 with hQ1
  have hF1 : ∀ w, 0 < w → T a F w = c * Real.exp (-w) * Q1 w := by
    intro w hw
    rw [h1 w hw]
    have : s w ≠ 0 := (hspos w hw).ne'
    simp only [hQ1, hsdef]
    congr 1
    field_simp
    ring
  have hdQ1 : ∀ w, 0 < w → HasDerivAt Q1 (1 + w / s w) w := by
    intro w hw
    exact ((hasDerivAt_id w).add (hsd w hw)).add_const 1
  have h2 := step a c _ _ _ hdQ1 hF1
  have hfin : T a (T a F) z = c * Real.exp (-z) * ((z + s z) ^ 2 / z) := by
    rw [h2 z hz]
    have : s z ≠ 0 := (hspos z hz).ne'
    simp only [hQ1, hsdef] at *
    congr 1
    field_simp
    ring
  have e3 : (T a)^[2] F = T a (T a F) := by
    simp [Function.iterate_succ_apply']
  rw [e3, hfin]
  rw [show (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 2 * z ^ (-(1 / 2 : ℝ)) * Kh 0 z =
    (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ 2 * (z ^ (-(1 / 2 : ℝ)) * Kh 0 z) by ring, rhs z hz]
  simp only [hsdef]
  ring

end OMA.P183107

open OMA.P183107 in
theorem OMA.solution : type_of% @OMA.S_mo_183107.main := by
  intro n hn a z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact main1 a z hz
  · exact main2 a z hz
  · exact main3 a z hz
