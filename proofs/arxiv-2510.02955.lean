import OMAStatements.S_arxiv_2510_02955

open OMA.S_arxiv_2510_02955

private noncomputable def width (z : ℝ) := 2 + Real.sin z

private theorem width_pos (z : ℝ) : 0 < width z := by
  unfold width
  linarith [Real.neg_one_le_sin z]

private noncomputable def vel (x : E) : E := (-(width x.2.2 * x.2.1), x.1 / width x.2.2, 0)

private noncomputable def press (x : E) : ℝ := (x.1^2 + x.2.1^2)/2

private theorem line_slope (v b : ℝ) : HasDerivAt (fun t : ℝ => b + t*v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add b

private theorem dvel (x v : E) : direction vel x v =
    (-(Real.cos x.2.2 * v.2.2 * x.2.1 + width x.2.2 * v.2.1),
    (v.1 * width x.2.2 - x.1 * (Real.cos x.2.2 * v.2.2)) / (width x.2.2)^2, 0) := by
  have ha := (((Real.hasDerivAt_sin (x.2.2 + 0*v.2.2)).comp 0 (line_slope v.2.2 x.2.2)).const_add 2)
  simp only [zero_mul, add_zero] at ha
  have hy := (ha.mul (line_slope v.2.1 x.2.1)).neg
  have hx := (line_slope v.1 x.1).div ha (by simpa [width, Function.comp_def] using (width_pos x.2.2).ne')
  have h := (hy.prodMk (hx.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).deriv
  simpa [direction, vel, width, Function.comp_def, Function.prod, Prod.smul_mk, smul_eq_mul] using h

private theorem dpress (x v : E) : direction press x v = x.1*v.1 + x.2.1*v.2.1 := by
  have h := (((line_slope v.1 x.1).pow 2).add ((line_slope v.2.1 x.2.1).pow 2)).div_const 2
  calc
    direction press x v = _ := h.deriv
    _ = _ := by simp; ring

private theorem regular_axis (z : ℝ) : grad (bernoulliPressure press vel) (0,0,z) = 0 := by
  let H := bernoulliPressure press vel
  have nonneg (q : E) : 0 ≤ H q := by dsimp [H, bernoulliPressure, press, vel]; positivity
  have hs (v : E) : IsMinOn (fun t : ℝ => H ((0,0,z) + t • v)) Set.univ 0 := by
    intro t _
    change H ((0,0,z) + (0 : ℝ) • v) ≤ H ((0,0,z) + t • v)
    rw [zero_smul, add_zero, show H (0,0,z) = 0 by simp [H, bernoulliPressure, press, vel]]
    exact nonneg _
  have hd (v : E) : direction H (0,0,z) v = 0 := (hs v).isLocalMin (by simp) |>.deriv_eq_zero
  exact Prod.ext (hd ex) (Prod.ext (hd ey) (hd ez))

private noncomputable def ax (z : ℝ) : ℝ := Real.sqrt ((1 + (width z)⁻¹ ^ 2) / 2)
private noncomputable def ay (z : ℝ) : ℝ := Real.sqrt ((1 + (width z)^2) / 2)

private theorem axpos (z : ℝ) : 0 < ax z := by unfold ax; positivity
private theorem aypos (z : ℝ) : 0 < ay z := by unfold ay; positivity

private noncomputable def straighten (q : E) : E := (ax q.2.2 * q.1, ay q.2.2 * q.2.1, q.2.2)
private noncomputable def unstraighten (q : E) : E := (q.1 / ax q.2.2, q.2.1 / ay q.2.2, q.2.2)

private theorem pressure_radius (q : E) :
    bernoulliPressure press vel q = radiusParameter false (straighten q) := by
  have hx : (ax q.2.2)^2 = _ := Real.sq_sqrt (show 0 ≤ (1 + (width q.2.2)⁻¹ ^ 2)/2 by positivity)
  have hy : (ay q.2.2)^2 = _ := Real.sq_sqrt (show 0 ≤ (1 + (width q.2.2)^2)/2 by positivity)
  simp only [bernoulliPressure, press, vel, straighten, radiusParameter, Bool.false_eq_true, if_false]
  rw [mul_pow (ax _) _ 2, mul_pow (ay _) _ 2, hx, hy, div_eq_mul_inv q.1]
  ring

private theorem gradX (x y z : ℝ) : (grad (bernoulliPressure press vel) (x,y,z)).1 = 2 * (ax z)^2 * x := by
  change direction (bernoulliPressure press vel) (x,y,z) ex = _
  have e : (fun t : ℝ => bernoulliPressure press vel ((x,y,z) + t • ex)) =
      (fun t => (ax z*(x+t))^2 + (ay z*y)^2) := by
    funext t
    rw [pressure_radius]
    simp [ex, radiusParameter, straighten]
  unfold direction
  rw [e]
  have hd := (((((hasDerivAt_id (0 : ℝ)).const_add x).const_mul (ax z)).pow 2).add_const ((ay z*y)^2))
  exact (hd.congr_deriv (by simp; ring)).deriv

private theorem denseRegular : Set.univ ⊆ closure {q : E | q ∈ Set.univ ∧ grad (bernoulliPressure press vel) q ≠ 0} := by
  rintro ⟨x,y,z⟩ _
  have member (s : ℝ) (hs : s ≠ 0) : (s,y,z) ∈
      {q : E | q ∈ Set.univ ∧ grad (bernoulliPressure press vel) q ≠ 0} := by
    refine ⟨Set.mem_univ _, fun e => ?_⟩
    have he := congrArg (fun q : E => q.1) e
    rw [gradX] at he
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (axpos z).ne')) hs) he
  by_cases hx : x = 0
  · subst x
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(ε/2,y,z), member _ (by positivity), ?_⟩
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos (show 0 < ε/2 by positivity),
      abs_of_nonneg (show 0 ≤ ε/2 by positivity), max_eq_left (show 0 ≤ ε/2 by positivity)]
      using (show ε/2 < ε by linarith)
  · exact subset_closure (member x hx)

private theorem family : pressureFibred Set.univ (bernoulliPressure press vel) := by
  let H := bernoulliPressure press vel
  let W := H ⁻¹' Set.Ioi 0
  have inv₁ (q : E) : unstraighten (straighten q) = q := by
    rcases q with ⟨x,y,z⟩
    simp [unstraighten, straighten, (axpos z).ne', (aypos z).ne']
  have inv₂ (q : E) : straighten (unstraighten q) = q := by
    rcases q with ⟨x,y,z⟩
    simp [unstraighten, straighten, (axpos z).ne', (aypos z).ne', mul_comm (ax z), mul_comm (ay z)]
  have hax : ContDiff ℝ (⊤ : ℕ∞) ax := by
    have hw : ContDiff ℝ (⊤ : ℕ∞) width := by unfold width; fun_prop
    unfold ax
    apply ContDiff.sqrt
    · fun_prop (disch := first | exact (width_pos _).ne' | intro z; exact (width_pos z).ne')
    · exact fun z => ne_of_gt (by positivity)
  have hay : ContDiff ℝ (⊤ : ℕ∞) ay := by
    unfold ay
    apply ContDiff.sqrt
    · unfold width; fun_prop
    · exact fun z => ne_of_gt (by positivity)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) straighten := by unfold straighten; fun_prop
  have hψ : ContDiff ℝ (⊤ : ℕ∞) unstraighten := by
    unfold unstraighten
    fun_prop (disch := first | intro q; exact (axpos _).ne' | intro q; exact (aypos _).ne')
  have hH : Continuous H := by
    have he : H = (radiusParameter false) ∘ straighten := funext pressure_radius
    rw [he]
    apply Continuous.comp _ hφ.continuous
    change Continuous (fun q : E => q.1^2 + q.2.1^2)
    fun_prop
  refine ⟨denseRegular, ?_⟩
  constructor
  · refine ⟨ex, Set.mem_univ _, ?_⟩
    intro h
    have zero := congrArg Prod.fst h
    change direction H ex ex = 0 at zero
    have hline : (fun t : ℝ => H (ex + t • ex)) = fun t => (5/8 : ℝ) * (1+t)^2 := by
      funext t
      simp [H, bernoulliPressure, vel, press, ex, width]
      ring
    have der : HasDerivAt (fun t : ℝ => 5/8 * (1+t)^2) (5/4) 0 := by
      exact (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_mul (5/8 : ℝ))).congr_deriv (by norm_num)
    unfold direction at zero
    rw [hline] at zero
    rw [der.deriv] at zero
    norm_num at zero
  · intro q _ hreg
    have pos : 0 < H q := by
      by_contra! hn
      have hxy : q.1 = 0 ∧ q.2.1 = 0 := by
        change bernoulliPressure press vel q ≤ 0 at hn
        rw [pressure_radius] at hn
        change (ax _ * q.1)^2 + (ay _ * q.2.1)^2 ≤ 0 at hn
        have hx : ax q.2.2 * q.1 = 0 := by nlinarith [sq_nonneg (ay q.2.2 * q.2.1)]
        have hy : ay q.2.2 * q.2.1 = 0 := by nlinarith [sq_nonneg (ax q.2.2 * q.1)]
        exact ⟨(mul_eq_zero.mp hx).resolve_left (axpos _).ne', (mul_eq_zero.mp hy).resolve_left (aypos _).ne'⟩
      exact hreg (by rcases q with ⟨x,y,z⟩; rcases hxy with ⟨rfl,rfl⟩; exact regular_axis z)
    refine ⟨W, Set.Ioi 0, false, 1, 0, straighten, unstraighten, ?_⟩
    simp only [one_mul, add_zero, sub_zero, div_one, Bool.false_eq_true, false_implies,
      and_true, Set.univ_inter, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    exact ⟨isOpen_Ioi.preimage hH, pos, Set.Subset.rfl, isOpen_Ioi, isPreconnected_Ioi,
      fun _ h => h, fun _ _ => connectedComponentIn_subset _ _,
      fun q h => by simpa [W, H, pressure_radius] using h,
      fun q h => by simpa [W, H, pressure_radius, inv₂] using h,
      fun q _ => inv₁ q, fun q _ => inv₂ q, hφ.contDiffOn, hψ.contDiffOn, fun q _ => pressure_radius q⟩

private theorem noSymmetry : ¬ continuousSymmetry Set.univ vel := by
  rintro ⟨⟨cx,cy,cz⟩, ⟨wx,wy,wz⟩, nonzero, commutes, _⟩
  have compX (q : E) := congrArg (fun v : E => v.1) (commutes q (Set.mem_univ _))
  have compY (q : E) := congrArg (fun v : E => v.2.1) (commutes q (Set.mem_univ _))
  have at0x := compX (0,0,0)
  have at0y := compY (0,0,0)
  norm_num [dvel, angularVelocityAt, vel, width] at at0x at0y
  have hcx : cx = 0 := by linarith
  have hcy : cy = 0 := by linarith
  have at1x := compX (0,0,1)
  have at1y := compY (0,0,1)
  simp [dvel, angularVelocityAt, vel, hcx, hcy, (width_pos 1).ne'] at at1x at1y
  have atEx := compX (1,0,0)
  have atEy := compY (1,0,0)
  norm_num [dvel, angularVelocityAt, vel, width, hcx, hcy] at atEx atEy
  have hwz : wz = 0 := by linarith
  have hcz : cz = 0 := by linarith
  simp_all [Prod.ext_iff]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_02955.main) := by
  intro h
  have hv : ContDiff ℝ (⊤ : ℕ∞) vel := by
    unfold vel
    have hw : ContDiff ℝ (⊤ : ℕ∞) width := by unfold width; fun_prop
    fun_prop (disch := intro q; exact (width_pos _).ne')
  have hp : ContDiff ℝ (⊤ : ℕ∞) press := by unfold press; fun_prop
  have stead (q : E) : divergence vel q = 0 ∧ direction vel q (vel q) + grad press q = 0 := by
    have hn := (width_pos q.2.2).ne'
    rcases q with ⟨x,y,z⟩
    simp [divergence, grad, dvel, dpress, ex, ey, ez, vel, hn, Prod.ext_iff]
    all_goals field_simp [hn] <;> first | trivial | constructor <;> first | trivial | ring
  exact noSymmetry (h Set.univ vel press isOpen_univ isPreconnected_univ
    (by rw [closure_univ]; exact hv.contDiffOn) (by rw [closure_univ]; exact hp.contDiffOn)
    (by simp) (fun q _ => stead q) family)
