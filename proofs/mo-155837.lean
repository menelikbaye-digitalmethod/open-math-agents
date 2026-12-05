import OMAStatements.S_mo_155837

open OMA.S_mo_155837 Set Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_155837.main := by
  intro a b ha hab p₂ p₁ law
  obtain ⟨hz₂, hz₁, hder⟩ := law
  have solve (r : ℝ) (f : ℝ → ℝ)
      (df : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-r * f t) (Ici 0) t)
      (t : ℝ) (ht : 0 ≤ t) : f t = f 0 * exp (-(r*t)) := by
    let g := fun x => f x * exp (r*x)
    have dg (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt g 0 (Ici 0) x := by
      have de : HasDerivAt (fun z : ℝ => exp (r*z)) (exp (r*x)*r) x := by
        convert ((hasDerivAt_id x).const_mul r).exp using 1 <;> simp
      have dh := (df x hx).mul (de.hasDerivWithinAt (s := Ici 0))
      convert dh using 1 <;> first | rfl | ring
    have hc := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : ℝ)) dg (C := 0) (by simp) (x := 0) (y := t) (by simp) (mem_Ici.mpr ht)
    have he : g t = g 0 := by simpa [sub_eq_zero] using hc
    simp [g] at he
    rw [Real.exp_neg, ← he]
    field_simp
  have d := sub_pos.mpr hab
  have second (t : ℝ) (ht : 0 ≤ t) : p₂ t = exp (-(a*t)) := by
    simpa [hz₂] using solve a p₂ (fun x hx => (hder x hx).1) t ht
  have diff (t : ℝ) (ht : 0 ≤ t) :
      (b-a)*p₁ t - a*p₂ t = -a * exp (-(b*t)) := by
    let f := fun z => (b-a)*p₁ z - a*p₂ z
    have df (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt f (-b*f x) (Ici 0) x := by
      obtain ⟨d₂, d₁⟩ := hder x hx
      have dh := (d₁.const_mul (b-a)).sub (d₂.const_mul a)
      convert dh using 1 <;> first | rfl | (dsimp [f]; ring)
    simpa [f, hz₁, hz₂] using solve b f df t ht
  let r := fun t : ℝ => a / (b-a) * (1 - exp (-((b-a)*t)))
  have rel (t : ℝ) (ht : 0 ≤ t) : p₁ t = r t * p₂ t := by
    have h := diff t ht
    rw [second t ht] at h ⊢
    have ee : exp (-((b-a)*t))*exp (-(a*t)) = exp (-(b*t)) := by
      rw [← Real.exp_add]; congr 1 <;> ring
    dsimp [r]
    field_simp [d.ne']
    nlinarith [ee]
  have hdec : Tendsto (fun t : ℝ => exp (-((b-a)*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop d)
  have hr : Tendsto r atTop (𝓝 (a/(b-a))) := by
    simpa [r] using (tendsto_const_nhds (x := a/(b-a))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hdec)
  have hpos : 0 < a/(b-a) + 1 := by positivity
  have hd := hr.add (tendsto_const_nhds (x := (1:ℝ)))
  have h₁ := hr.div hd hpos.ne'
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).div hd hpos.ne'
  have hb : 0 < b := ha.trans hab
  have e₁ : (a/(b-a))/(a/(b-a)+1) = a/b := by field_simp; ring
  have e₂ : 1/(a/(b-a)+1) = 1-a/b := by field_simp; ring
  constructor
  · rw [← e₁]
    apply h₁.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    change r t / (r t + 1) = _
    rw [rel t ht, ← add_one_mul, mul_div_mul_right _ _ (by rw [second t ht]; positivity)]
  · rw [← e₂]
    apply h₂.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    change 1 / (r t + 1) = _
    rw [rel t ht, ← add_one_mul]
    conv_rhs => lhs; rw [← one_mul (p₂ t)]
    rw [mul_div_mul_right _ _ (by rw [second t ht]; positivity)]
