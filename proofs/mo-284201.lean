import OMAStatements.S_mo_284201
import Mathlib
open OMA.S_mo_284201 Real Filter Set Topology
private def pole : Sphere := ⟨(1,0,0), by norm_num [dot]⟩
private noncomputable def mer (a : ℝ) : Sphere := ⟨(cos a,sin a,0), by simp [dot]; nlinarith [sin_sq_add_cos_sq a]⟩
private noncomputable def alt (a : ℝ) : Sphere := ⟨(cos a,0,sin a), by simp [dot]; nlinarith [sin_sq_add_cos_sq a]⟩
private noncomputable def ctr (a : ℝ) : Sphere := ⟨(cos a,3/5*sin a,4/5*sin a), by dsimp [dot]; nlinarith [sin_sq_add_cos_sq a]⟩
private lemma bound (p q : Sphere) : dot p.val q.val ≤ 1 := by
  have hp := p.property
  have hq := q.property
  unfold dot at *
  nlinarith [sq_nonneg (p.val.1-q.val.1),sq_nonneg (p.val.2.1-q.val.2.1),sq_nonneg (p.val.2.2-q.val.2.2)]
private lemma calcIneq (c : ℝ) (H : ∀ (o p q r u v : Sphere) (b : ℝ), 0 < b → b < π/2 → d o p < b → d o q < b → d o r < b → d o u < b → d o v < b → d p u = (1/2:ℝ)*d p q → d u q = (1-1/2:ℝ)*d p q → d p v = (1/2:ℝ)*d p r → d v r = (1-1/2:ℝ)*d p r → d u v ≤ c*d r q) (a : ℝ) (ha : 0 < a) (hb : a < π/2) : arccos (cos a * cos a) ≤ c * arccos (cos (2*a)*cos (2*a)) := by
  have hx := cos_pos_of_mem_Ioo (x := a) (by constructor <;> linarith [pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hi := sin_sq_add_cos_sq a
  have h1 := cos_le_one a
  have hb0 : 0 < arccos (cos a/10) := arccos_pos.mpr (by linarith)
  have hb1 : arccos (cos a/10) < π/2 := arccos_lt_pi_div_two.mpr (by positivity)
  have mem (x : Sphere) (h : cos a/10 < dot (ctr a).val x.val) : d (ctr a) x < arccos (cos a/10) := arccos_lt_arccos (by linarith) h (bound _ _)
  have aux : cos a * sin a ^ 2 ≤ cos a := by nlinarith [mul_nonneg hx.le (sq_nonneg (cos a)), congrArg (fun z : ℝ => cos a*z) hi]
  have inner1 : cos a/10 < cos a * cos (2*a) + 3/5*sin a*sin (2*a) := by
    rw [cos_two_mul, sin_two_mul]; nlinarith [congrArg (fun z : ℝ => cos a*z) hi]
  have inner2 : cos a/10 < cos a * cos (2*a) + 4/5*sin a*sin (2*a) := by
    rw [cos_two_mul, sin_two_mul]; nlinarith [congrArg (fun z : ℝ => cos a*z) hi]
  have mid1 : cos a/10 < cos a*cos a + 3/5*sin a*sin a := by nlinarith [sq_nonneg (cos a - 1/2)]
  have mid2 : cos a/10 < cos a*cos a + 4/5*sin a*sin a := by nlinarith [sq_nonneg (cos a - 1/2)]
  have ac := arccos_cos ha.le (by linarith [pi_pos])
  have ac2 := arccos_cos (x := 2*a) (by linarith) (by linarith)
  have diff : cos a*cos (2*a) + sin a*sin (2*a) = cos a := by rw [← cos_sub, show a-2*a = -a by ring, cos_neg]
  have he := H (ctr a) pole (mer (2*a)) (alt (2*a)) (mer a) (alt a) _ hb0 hb1
    (mem _ (by simp [ctr,pole,dot]; linarith)) (mem _ (by simpa [ctr,mer,dot] using inner1)) (mem _ (by simpa [ctr,alt,dot] using inner2))
    (mem _ (by simpa [ctr,mer,dot] using mid1)) (mem _ (by simpa [ctr,alt,dot] using mid2))
  simpa [d,mer,alt,dot] using (he (by simp [d,pole,mer,dot,ac,ac2] <;> ring) (by simp [d,mer,pole,dot,diff,ac,ac2] <;> ring) (by simp [d,pole,alt,dot,ac,ac2] <;> ring) (by simp [d,alt,pole,dot,diff,ac,ac2] <;> ring))
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284201.main) := by
  intro h
  obtain ⟨c, _, H⟩ := h (1/2) (by constructor <;> norm_num)
  have ev : ∀ᶠ a : ℝ in 𝓝[<] (π/2), arccos (cos a * cos a) ≤ c*arccos (cos (2*a)*cos (2*a)) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_gt_nhds (show (0:ℝ) < π/2 by linarith [pi_pos])] with a ha using fun hb => calcIneq c H a ha hb
  have l : Continuous (fun a : ℝ => arccos (cos a*cos a)) := by fun_prop
  have r : Continuous (fun a : ℝ => c*arccos (cos (2*a)*cos (2*a))) := by fun_prop
  have hh := le_of_tendsto_of_tendsto_of_frequently (l.continuousWithinAt (s := Iio (π/2))) (r.continuousWithinAt (s := Iio (π/2))) ev.frequently
  simp [show 2*(π/2) = π by ring] at hh
  linarith [pi_pos]
