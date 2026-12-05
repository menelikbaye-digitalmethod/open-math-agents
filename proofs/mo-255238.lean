import OMAStatements.S_mo_255238
import Mathlib

open Set Complex Metric OMA.S_mo_255238

noncomputable section

private def circle : Set ℂ := sphere 0 (1/2)

private def chart (w : ℂ) : ℂ := (2*I)/(1-w)-I

private def coord (z : ℂ) : ℂ := 1-(2*I)/(z+I)

private def frequency (r : ℝ) : ℂ := 2*I*(r : ℂ)

lemma Q4 {w : ℂ} (hw : w ∈ circle) : ‖w‖ = 1/2 := by
  simpa [circle, mem_sphere, dist_zero_right] using hw

lemma Q5 {w : ℂ} (hw : w ∈ circle) : w ≠ 0 := by
  intro h
  have hn := Q4 hw
  norm_num [h] at hn

lemma Q0 {w : ℂ} (hw : w ∈ circle) : 1-w ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have hn := Q4 hw
  norm_num [← h] at hn

lemma Q8 (w : ℂ) : chart w + I = 2*I/(1-w) :=
  sub_add_cancel _ _

lemma Q9 {w : ℂ} (hw : w ∈ circle) : chart w + I ≠ 0 := by
  rw [Q8]
  exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Q0 hw)

lemma Q10 (w : ℂ) : coord (chart w) = w := by
  rw [coord, Q8, div_div_cancel₀ (mul_ne_zero (by norm_num) I_ne_zero), sub_sub_cancel]

lemma Q6 {w : ℂ} (hw : w ∈ circle) :
    (chart w)^2+1 = -(4*w)/(1-w)^2 := by
  unfold chart
  field_simp [Q0 hw]
  ring_nf
  simp only [Complex.I_sq] <;> ring

lemma Q11 {w : ℂ} (hw : w ∈ circle) :
    HasDerivAt chart (2*I/(1-w)^2) w := by
  have hd : HasDerivAt (fun v : ℂ => 1-v) (-1) w :=
    (hasDerivAt_id w).const_sub (1 : ℂ)
  unfold chart
  simpa using (((hasDerivAt_const w (2*I : ℂ)).fun_div hd (Q0 hw)).sub_const I)

lemma Q12 {z : ℂ} (hz : z+I ≠ 0) :
    HasDerivAt coord (2*I/(z+I)^2) z := by
  have hd : HasDerivAt (fun v : ℂ => v+I) 1 z := (hasDerivAt_id z).add_const I
  unfold coord
  simpa [neg_div] using (((hasDerivAt_const z (2*I : ℂ)).fun_div hd hz).const_sub (1 : ℂ))

lemma Q3 (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (a * (s : ℂ))) (a * exp (a * (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℂ => a*s) a (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul a
  simpa only [mul_comm] using h.comp_ofReal.cexp

lemma Q13 (r : ℝ) {w : ℂ} (hw : w ∈ circle) (t : ℝ) :
    w * exp (frequency r * (t : ℂ)) ∈ circle := by
  rw [circle, mem_sphere, dist_zero_right, norm_mul, Q4 hw, Complex.norm_exp]
  simp [frequency, Complex.mul_re, Complex.mul_im]

lemma Q7 (r : ℝ) {w : ℂ} (hw : w ∈ circle) (t : ℝ) :
    let z := fun s : ℝ => chart (w * exp (frequency r * (s : ℂ)))
    HasDerivAt z ((r : ℂ)*((z t)^2+1)) t := by
  dsimp only
  let v := w * exp (frequency r * (t : ℂ))
  have hv : v ∈ circle := Q13 r hw t
  have hrot := (Q3 (frequency r) t).const_mul w
  have h := (Q11 hv).comp t hrot
  have he : (2*I/(1-v)^2) * (w*(frequency r*exp (frequency r*(t:ℂ)))) =
      (r : ℂ) * (chart v ^ 2 + 1) := by
    have hv' : w*(frequency r*exp (frequency r*(t:ℂ))) = frequency r*v := mul_left_comm ..
    rw [hv', Q6 hv, frequency]
    ring_nf
    simp only [Complex.I_sq] <;> ring
  rw [he] at h
  exact h

lemma Q14 {z : ℂ} (hz : z + I ≠ 0) (r : ℝ) :
    (2*I/(z+I)^2) * ((r : ℂ)*(z^2+1)) = frequency r * coord z := by
  unfold frequency coord
  field_simp [hz]
  ring_nf
  simp only [Complex.I_sq] <;> ring

lemma Q1 (r τ : ℝ) (u : ℝ → ℂ)
    (hu : ∀ t, HasDerivAt u ((r : ℂ)*((u t)^2+1)) t)
    (hm : ∀ t, u t ∈ chart '' circle)
    (hper : u τ = u 0) :
    exp (frequency r * (τ : ℂ)) = 1 := by
  let rate := frequency r
  let f := fun t : ℝ => coord (u t) * exp ((-rate) * (t : ℂ))
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have hn : u t + I ≠ 0 := by
      obtain ⟨w, hw, he⟩ := hm t
      rw [← he]
      exact Q9 hw
    have hd := (Q12 hn).comp t (hu t)
    rw [Q14 hn] at hd
    convert! hd.fun_mul (Q3 (-rate) t) using 1 <;> dsimp [rate] <;> ring
  have he := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) τ 0
  have hn : coord (u 0) ≠ 0 := by
    obtain ⟨w, hw, hew⟩ := hm 0
    rw [← hew, Q10]
    exact Q5 hw
  have himp : exp ((-rate)*(τ : ℂ)) = 1 := by
    apply mul_left_cancel₀ hn
    simpa [f, hper] using he
  simpa [rate, neg_mul, Complex.exp_neg] using congrArg Inv.inv himp

lemma Q2 {r τ : ℝ} (h : exp (frequency r * (τ : ℂ)) = 1) :
    ∃ m : ℤ, r*τ = Real.pi * m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hm
  refine ⟨m, ?_⟩
  simp [frequency, Complex.mul_im, Complex.mul_re] at hi
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_255238.main := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + 1
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (Real.sqrt 2) * (MvPolynomial.X 1 ^ 2 + 1)
  let C := chart '' circle
  have evalP (z : ℂ × ℂ) : complexEval P z = z.1^2+1 := by
    simp [P, complexEval]
  have evalQ (z : ℂ × ℂ) : complexEval Q z = ((Real.sqrt 2 : ℝ) : ℂ) * (z.2^2+1) := by
    simp [Q, complexEval, show (1 : Fin 2) ≠ 0 by decide]
  have hC : IsCompact C := by
    have hc : ContinuousOn chart circle :=
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun _ hw => Q0 hw)).sub continuousOn_const
    exact (isCompact_sphere (0 : ℂ) (1/2)).image_of_continuousOn hc
  have nonempty : C.Nonempty := by
    refine ⟨chart (1/2), 1/2, ?_, rfl⟩
    have h : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h]
    simp [circle]
  refine ⟨P, Q, C ×ˢ C, nonempty.prod nonempty, hC.prod hC, ?_, ?_, ?_⟩
  · rintro z ⟨⟨w, hw, hwz⟩, ⟨v, hv, hvz⟩⟩
    let u : ℝ → ℂ × ℂ := fun t =>
      (chart (w*exp (frequency 1*(t:ℂ))), chart (v*exp (frequency (Real.sqrt 2)*(t:ℂ))))
    refine ⟨u, Prod.ext (by simpa [u] using hwz) (by simpa [u] using hvz), ?_, ?_⟩
    · intro t
      rw [evalP, evalQ]
      exact ⟨by simpa using Q7 1 hw t, Q7 (Real.sqrt 2) hv t⟩
    · intro t
      exact ⟨⟨_, Q13 1 hw t, rfl⟩, ⟨_, Q13 (Real.sqrt 2) hv t, rfl⟩⟩
  · rintro z ⟨⟨w, hw, h⟩, _⟩
    left
    rw [evalP, ← h, Q6 hw]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Q5 hw))) (pow_ne_zero _ (Q0 hw))
  · rintro u hu hmem ⟨τ, hτ, hper⟩
    have hper' : u τ = u 0 := by simpa using hper 0
    obtain ⟨m, hm⟩ := Q2 (Q1 1 τ (fun t => (u t).1)
      (fun t => by simpa [evalP] using (hu t).1) (fun t => (hmem t).1) (congrArg Prod.fst hper'))
    obtain ⟨n, hn⟩ := Q2 (Q1 (Real.sqrt 2) τ (fun t => (u t).2)
      (fun t => by simpa [evalQ] using (hu t).2) (fun t => (hmem t).2) (congrArg Prod.snd hper'))
    simp only [one_mul] at hm
    have hm0 : m ≠ 0 := by
      intro e
      simp [e] at hm
      linarith
    refine (irrational_iff_ne_rational _).mp irrational_sqrt_two n m hm0 ?_
    apply (eq_div_iff (by exact_mod_cast hm0)).2
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [hm] at hn
    linear_combination hn
