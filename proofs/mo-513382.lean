import OMAStatements.S_mo_513382

-- Problem: Proper ways to measure "circularness"
-- Upstream: formal-conjectures statements/mo-513382.lean:0 (declaration OMA.S_mo_513382.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P513382

open OMA.S_mo_513382 Set Metric MeasureTheory Real

abbrev strip (w : ℝ) : Set E := {p | -w ≤ p 1 ∧ p 1 ≤ w}

abbrev slab (i : Fin 2) (w : ℝ) : Set E := {p | -w ≤ p i ∧ p i ≤ w}

theorem region_subset_slab {S : Set E} {i j : Fin 2} (hij : i ≠ j) {w : ℝ}
    (h : S ⊆ slab i w) : region S ⊆ slab i w := by
  rintro p (hp | ⟨_, hb⟩)
  · exact h hp
  by_contra hn
  let f : ℝ → E := fun a => p + a • EuclideanSpace.single j (1:ℝ)
  have coord (a : ℝ) : f a i = p i := by simp [f, EuclideanSpace.single, PiLp.smul_apply, hij]
  have same (a : ℝ) : f a j = p j + a := by simp [f, EuclideanSpace.single, PiLp.smul_apply]
  have hc : Continuous f := by fun_prop
  have hp : p ∈ range f := ⟨0, by simp [f]⟩
  have hsub : range f ⊆ Sᶜ := by
    rintro _ ⟨a, rfl⟩ ha
    have H := h ha
    exact hn (by simpa only [slab, mem_ofPred_eq, coord] using H)
  have bounded := hb.subset ((isPreconnected_range hc).subset_connectedComponentIn hp hsub)
  obtain ⟨M, hM⟩ := bounded.exists_norm_le
  have h₁ := hM (f (M+1-p j)) (mem_range_self _)
  have h₂ := PiLp.norm_apply_le (f (M+1-p j)) j
  rw [same, Real.norm_eq_abs] at h₂
  linarith [le_abs_self (p j + (M+1-p j))]

def box : Set E := slab 0 (117/50) ∩ slab 1 1

theorem vol_box : volume box = ENNReal.ofReal (234/25) := by
  let sides : Fin 2 → Set ℝ := ![Icc (-(117/50)) (117/50), Icc (-1) 1]
  have hbox : box = WithLp.ofLp ⁻¹' (univ.pi sides) := by
    ext x
    constructor
    · intro ⟨hx,hy⟩ i _
      fin_cases i
      · exact hx
      · exact hy
    · intro h
      exact ⟨h 0 (mem_univ _), h 1 (mem_univ _)⟩
  rw [hbox, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage, volume_pi_pi,
    Fin.prod_univ_two]
  · change volume (Icc (-(117/50:ℝ)) (117/50)) * volume (Icc (-1:ℝ) 1) = _
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · apply MeasurableSet.nullMeasurableSet
    apply MeasurableSet.pi (Set.to_countable _)
    intro i _
    fin_cases i <;> exact measurableSet_Icc

theorem disk_mem_box {r : ℝ} (hr : r ≤ 1) : closedBall (0:E) r ⊆ box := by
  intro p hp
  have hn : ‖p‖ ≤ r := by simpa [mem_closedBall] using hp
  have h (i : Fin 2) : |p i| ≤ 1 := (PiLp.norm_apply_le p i).trans (hn.trans hr)
  have ⟨hl,hu⟩ := abs_le.mp (h 0)
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mp (h 1)⟩

theorem inside_of_area {S : Set E} {r : ℝ} (hr : 499/500 ≤ r) (hr' : r ≤ 1)
    (miss : closedBall 0 r ⊆ Sᶜ) (hbox : region S ⊆ box)
    (ha : (199/100)*π ≤ (volume (region S)).toReal) :
    Bornology.IsBounded (connectedComponentIn Sᶜ 0) := by
  by_contra hn
  have hc := (convex_closedBall (0:E) r).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self (by linarith : 0 ≤ r)) miss
  have hdis : Disjoint (region S) (closedBall 0 r) := by
    rw [Set.disjoint_left]
    rintro p (hp | ⟨_,hb⟩) hm
    · exact miss hm hp
    · exact hn ((connectedComponentIn_eq (hc hm)) ▸ hb)
  have hvol := measure_mono (μ := (volume : Measure E)) (union_subset hbox (disk_mem_box hr'))
  rw [measure_union hdis measurableSet_closedBall, vol_box,
    EuclideanSpace.volume_closedBall_fin_two] at hvol
  have hfin : volume (region S) ≠ ⊤ := ne_top_of_le_ne_top (by rw [vol_box]; finiteness)
    (measure_mono hbox)
  have hh := ENNReal.toReal_mono (by finiteness) hvol
  rw [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ r), ENNReal.toReal_ofReal pi_pos.le,
    ENNReal.toReal_ofReal (by norm_num)] at hh
  have hsq := ((sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 499/500) (by linarith : 0 ≤ r)).2 hr)
  nlinarith [mul_le_mul_of_nonneg_right hsq pi_pos.le, Real.pi_gt_d2]

noncomputable def stretch (x : ℝ) : ℝ := x + (4/3)*x^3
noncomputable def ovalAngle (a : ℝ) : E := !₂[stretch (cos a), sin a]
noncomputable def ovalParam (u : ℝ) := ovalAngle (2 * π * u)

theorem stretch_strictMono : StrictMono stretch := by
  intro x y h
  have hc : x^3 ≤ y^3 := (Odd.strictMono_pow (by decide : Odd 3)) h |>.le
  dsimp [stretch]
  linarith

theorem oval_periodic : Function.Periodic ovalParam 1 := by
  intro u
  simp [ovalParam, ovalAngle, mul_add]

theorem oval_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ovalParam := by
  unfold ovalParam ovalAngle stretch
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem oval_inj : InjOn ovalParam (Ico 0 1) := by
  intro u hu v hv he
  have hx := stretch_strictMono.injective (congrArg (fun p : E => p 0) he)
  have hy : sin (2*π*u) = sin (2*π*v) := congrArg (fun p : E => p 1) he
  change cos (2*π*u) = cos (2*π*v) at hx
  have hh : cos (2*π*u - 2*π*v) = 1 := by
    rw [cos_sub, hx, hy]
    nlinarith [cos_sq_add_sin_sq (2*π*v)]
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hh
  have hπ := Real.pi_pos
  have heq : (n : ℝ) = u-v := by
    apply (mul_left_injective₀ (show 2*π ≠ 0 by positivity))
    linarith
  have hlow : (-1:ℝ) < n := by linarith [hu.1, hv.2]
  have hhigh : (n:ℝ) < 1 := by linarith [hu.2, hv.1]
  have hl : (-1:ℤ) < n := by exact_mod_cast hlow
  have hh' : n < (1:ℤ) := by exact_mod_cast hhigh
  have : n = 0 := by omega
  rw [this, Int.cast_zero] at heq
  linarith

noncomputable def velocity (a : ℝ) : E := !₂[-sin a * (1 + 4*(cos a)^2), cos a]

theorem ovalAngle_deriv (a : ℝ) : HasDerivAt ovalAngle (velocity a) a := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun x => cos x + 4/3 * cos x ^ 3) (-sin a * (1 + 4*(cos a)^2)) a
    convert (Real.hasDerivAt_cos a).add (((Real.hasDerivAt_cos a).pow 3).const_mul (4/3)) using 1
    all_goals first | rfl | (norm_num; ring)
  · exact Real.hasDerivAt_sin a

theorem velocity_ne_zero (a : ℝ) : velocity a ≠ 0 := by
  intro he
  have hx : -sin a * (1 + 4*cos a ^ 2) = 0 := congrArg (fun p : E => p 0) he
  have hy : cos a = 0 := congrArg (fun p : E => p 1) he
  simp [hy] at hx
  nlinarith [cos_sq_add_sin_sq a]

theorem oval_regular (u : ℝ) : deriv ovalParam u ≠ 0 := by
  have hd := (ovalAngle_deriv (2*π*u)).scomp u ((hasDerivAt_id u).const_mul (2*π))
  change deriv (ovalAngle ∘ (fun u : ℝ => (2*π)*u)) u ≠ 0
  rw [hd.deriv]
  exact smul_ne_zero (by simp [Real.pi_ne_zero]) (velocity_ne_zero _)

theorem oval_green_integral :
    (∫ a in (0:ℝ)..(2*π), stretch (cos a) * cos a) = 2*π := by
  have h (a : ℝ) : stretch (cos a) * cos a = cos a ^ 2 + (4/3) * cos a ^ 4 := by
    unfold stretch
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    show (4 : ℕ) = 2+2 by decide, integral_cos_pow 2, integral_cos_sq]
  · simp [Real.sin_two_pi]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem ovalParam_deriv (u : ℝ) : deriv ovalParam u = (2*π) • velocity (2*π*u) := by
  change deriv (ovalAngle ∘ (fun u : ℝ => (2*π)*u)) u = _
  simpa only [mul_one] using
    ((ovalAngle_deriv (2*π*u)).scomp u ((hasDerivAt_id u).const_mul (2*π))).deriv

noncomputable def turnDensity (a : ℝ) :=
  (1 + 4*(cos a)^2 - 8*(sin a)^2*(cos a)^2) /
    ((sin a)^2*(1+4*(cos a)^2)^2 + (cos a)^2)

theorem turn_integral : (∫ a in (0:ℝ)..(2*π), turnDensity a) = 2*π := by
  let D := fun x : ℝ => 1 + 4*(sin x)^2*(cos x)^2
  let N := fun x : ℝ => 4*(sin x)*(cos x)^3
  let F := fun x : ℝ => x + arctan (N x / D x)
  have hD (x : ℝ) : 0 < D x := by dsimp [D]; positivity
  have hQ (x : ℝ) : 0 < (sin x)^2*(1+4*(cos x)^2)^2 + (cos x)^2 := by
    have := sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (sin x * cos x), sq_nonneg (sin x * cos x^2)]
  have h (x : ℝ) : HasDerivAt F (turnDensity x) x := by
    have dn := (((Real.hasDerivAt_sin x).const_mul 4).mul ((Real.hasDerivAt_cos x).pow 3))
    have dd := (hasDerivAt_const x (1:ℝ)).add
      ((((Real.hasDerivAt_sin x).pow 2).const_mul 4).mul ((Real.hasDerivAt_cos x).pow 2))
    have hh := (hasDerivAt_id x).add ((dn.div dd (hD x).ne').arctan)
    apply hh.congr_deriv
    dsimp [turnDensity]
    have hrel := sin_sq_add_cos_sq x
    have hpos : 0 < 1+(4*sin x*cos x^3 / (1 + 4*sin x^2*cos x^2))^2 := by positivity
    have dpos := hD x
    change 0 < 1+4*sin x^2*cos x^2 at dpos
    have qpos := hQ x
    field_simp
    ring_nf
    grind
  have hc : Continuous turnDensity := by
    unfold turnDensity
    apply Continuous.div <;> first | fun_prop | exact fun x => (hQ x).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)]
  simp [F, D, N]

/-- The determinant of velocity and acceleration divided by speed squared
is the signed turning per unit angle parameter. -/
theorem density_eq_turn (a : ℝ) :
    (velocity a 0 * deriv (fun z => velocity z 1) a -
     velocity a 1 * deriv (fun z => velocity z 0) a) / ‖velocity a‖^2 = turnDensity a := by
  have hx := (Real.hasDerivAt_sin a).neg.mul
    ((hasDerivAt_const a (1:ℝ)).add (((Real.hasDerivAt_cos a).pow 2).const_mul 4))
  have hy : deriv (fun z => velocity z 1) a = -sin a := (Real.hasDerivAt_cos a).deriv
  have hxd := hx.deriv
  change deriv (fun z => velocity z 0) a = _ at hxd
  rw [hxd, hy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp [velocity, turnDensity]
  congr 1 <;> ring_nf
  grind [sin_sq_add_cos_sq a]

noncomputable abbrev curvatureVector (f : ℝ → E) (u : ℝ) : E :=
  ‖deriv f u‖⁻¹ • deriv (fun v => ‖deriv f v‖⁻¹ • deriv f v) u

noncomputable abbrev det2 (p q : E) := p 0 * q 1 - p 1 * q 0

theorem det_curvature {f : ℝ → E} {u : ℝ} (hd : DifferentiableAt ℝ (deriv f) u)
    (hn : deriv f u ≠ 0) : det2 (deriv f u) (curvatureVector f u) =
    det2 (deriv f u) (deriv (deriv f) u) / ‖deriv f u‖^2 := by
  have hw := ((hd.norm ℝ hn).hasDerivAt.inv (norm_ne_zero_iff.mpr hn)).fun_smul hd.hasDerivAt
  have heq := hw.deriv
  simp only [Pi.inv_apply] at heq
  unfold curvatureVector
  rw [heq]
  simp [det2, PiLp.smul_apply, PiLp.add_apply, div_eq_mul_inv, pow_two]
  ring

theorem velocity_diff (a : ℝ) : DifferentiableAt ℝ velocity a := by
  change DifferentiableAt ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun x : ℝ =>
    ![-sin x * (1 + 4*(cos x)^2), cos x]) a
  apply DifferentiableAt.comp _ (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem oval_det_curvature (u : ℝ) : det2 (deriv ovalParam u) (curvatureVector ovalParam u) =
    (2*π)*turnDensity (2*π*u) := by
  let k := 2*π
  have h₁ := (velocity_diff (k*u)).hasDerivAt.scomp u ((hasDerivAt_id u).const_mul k)
  have h₂ := h₁.fun_const_smul k
  have h₃ : HasDerivAt (deriv ovalParam) (k • (k • deriv velocity (k*u))) u := by
    rw [show deriv ovalParam = _ from funext ovalParam_deriv]
    simpa only [mul_one, Function.comp_apply] using h₂
  have coord (i : Fin 2) : deriv (fun z => velocity z i) (k*u) = deriv velocity (k*u) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (k*u)
      (velocity_diff _).hasDerivAt).deriv
  rw [det_curvature h₃.differentiableAt (oval_regular _), h₃.deriv, ovalParam_deriv]
  change det2 (k • velocity (k*u)) (k • (k • deriv velocity (k*u))) / ‖k • velocity (k*u)‖^2 =
    k * turnDensity (k*u)
  rw [← density_eq_turn, coord 0, coord 1, norm_smul]
  have hk : 0 < k := by dsimp [k]; positivity
  have hv := norm_ne_zero_iff.mpr (velocity_ne_zero (k*u))
  simp [det2, PiLp.smul_apply, Real.norm_eq_abs, abs_of_pos hk]
  field_simp

theorem oval_first_variation_integral :
    (∫ u in (0:ℝ)..1, det2 (deriv ovalParam u) (curvatureVector ovalParam u)) = 2*π := by
  simp_rw [oval_det_curvature]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (show (2*π) ≠ 0 by positivity)]
  simp [turn_integral, Real.pi_ne_zero]
  field_simp

theorem oval_initial_green :
    (∫ u in (0:ℝ)..1, ovalParam u 0 * deriv ovalParam u 1) = 2*π := by
  have h (u : ℝ) : ovalParam u 0 * deriv ovalParam u 1 =
      2*π * (stretch (cos (2*π*u)) * cos (2*π*u)) := by
    rw [ovalParam_deriv]
    change stretch _ * (2*π * cos _) = _
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun a => stretch (cos a) * cos a)
      (show (2*π) ≠ 0 by positivity)]
  simp [oval_green_integral, Real.pi_ne_zero]
  field_simp

theorem horizontal_curvature {f : ℝ → E} {u : ℝ} (hd : DifferentiableAt ℝ (deriv f) u)
    (hn : deriv f u ≠ 0) (hy : deriv f u 1 = 0) :
    curvatureVector f u 1 = (deriv (deriv f) u) 1 / ‖deriv f u‖^2 := by
  have hw := ((hd.norm ℝ hn).hasDerivAt.inv (norm_ne_zero_iff.mpr hn)).fun_smul hd.hasDerivAt
  unfold curvatureVector
  have eqd := hw.deriv
  simp only [Pi.inv_apply] at eqd
  rw [eqd]
  simp [PiLp.smul_apply, PiLp.add_apply, hy, div_eq_mul_inv, pow_two]
  ring

theorem oval_tip_curvature {u : ℝ} (hc : cos (2*π*u) = 0) :
    curvatureVector ovalParam u 1 = -sin (2*π*u) := by
  have hd : DifferentiableAt ℝ (deriv ovalParam) u :=
    by
      rw [show deriv ovalParam = _ from funext ovalParam_deriv]
      change DifferentiableAt ℝ ((2*π) • (velocity ∘ fun x : ℝ => 2*π*x)) u
      apply DifferentiableAt.const_smul
      apply DifferentiableAt.comp u _ (by fun_prop)
      change DifferentiableAt ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun a : ℝ => ![-sin a * (1 + 4*(cos a)^2), cos a]) _
      apply DifferentiableAt.comp _ (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> dsimp [velocity] <;> fun_prop
  have hy (v : ℝ) : (deriv ovalParam v) 1 = (2*π) * cos (2*π*v) := by
    rw [ovalParam_deriv]
    rfl
  have hacc : deriv (deriv ovalParam) u 1 = (2*π) * (-sin (2*π*u) * (2*π)) := by
    have H := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u
      hd.hasDerivAt).deriv.symm
    change deriv (deriv ovalParam) u 1 = deriv (fun v => (deriv ovalParam v) 1) u at H
    simp_rw [hy] at H
    rw [H]
    simpa only [mul_one, Function.comp_apply] using (((Real.hasDerivAt_cos (2*π*u)).comp u
      ((hasDerivAt_id u).const_mul (2*π))).const_mul (2*π)).deriv
  have hs : |sin (2*π*u)| = 1 := by
    have hk := cos_sq_add_sin_sq (2*π*u)
    rw [hc] at hk
    nlinarith [sq_abs (sin (2*π*u)), abs_nonneg (sin (2*π*u))]
  have hv : ‖velocity (2*π*u)‖ = 1 := by
    rcases abs_cases (sin (2*π*u)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hs
    · simp [velocity, EuclideanSpace.norm_eq, Fin.sum_univ_two, hc, hs]
    · have hsin : sin (2*π*u) = -1 := by linarith
      simp [velocity, EuclideanSpace.norm_eq, Fin.sum_univ_two, hc, hsin]
  rw [horizontal_curvature hd (oval_regular u) (by simp [hy, hc]), hacc, ovalParam_deriv,
    norm_smul, hv]
  simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  field_simp


theorem contact_estimate {f v : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hv : Continuous v)
    (hd : ∀ t u, HasDerivAt (fun s => f (s,u)) (v (t,u)) t)
    (h₀ : ∀ u ∈ Icc (0:ℝ) 1, f (0,u) ≤ a)
    (hc : ∀ u ∈ Icc (0:ℝ) 1, f (0,u) = a → v (0,u) < b) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, ∀ u ∈ Icc (0:ℝ) 1, f (t,u) ≤ a+b*t := by
  let G : Set ((ℝ × ℝ) × ℝ) := {p | f (p.1.1,p.2) < a + b*p.1.1 ∨ v (p.1.2,p.2) < b}
  have hopen : IsOpen G := by
    apply IsOpen.union
    · exact isOpen_lt (f := fun p : (ℝ × ℝ) × ℝ => f (p.1.1,p.2))
        (g := fun p => a+b*p.1.1) (by fun_prop) (by fun_prop)
    · exact isOpen_lt (f := fun p : (ℝ × ℝ) × ℝ => v (p.1.2,p.2))
        (g := fun _ => b) (by fun_prop) continuous_const
  have hsub : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ Icc (0:ℝ) 1 ⊆ G := by
    rintro ⟨p,u⟩ ⟨hp,hu⟩
    obtain rfl : p = (0,0) := hp
    change f (0,u) < a+b*0 ∨ v (0,u) < b
    simpa using (h₀ u hu).lt_or_eq.imp_right (hc u hu)
  obtain ⟨U, V, hu, _, h₁, h₂, hg⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds (h₁ (mem_singleton _)))
  refine ⟨δ, hδ, ?_⟩
  intro t ht u hu'
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun t => f (t,u)) (fun t => v (t,u))
    ht.1 (hf.comp (continuous_id.prodMk continuous_const)).continuousOn (fun x _ => hd x u)
  have hts : (t,s) ∈ U := by
    apply hU
    simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1, abs_of_pos hs.1,
      max_lt_iff]
    exact ⟨ht.2, hs.2.trans ht.2⟩
  rcases hg (show ((t,s),u) ∈ U ×ˢ V from ⟨hts, h₂ hu'⟩) with h | h
  · exact h.le
  · rw [sub_zero, eq_div_iff ht.1.ne'] at he
    have := mul_lt_mul_of_pos_right h ht.1
    linarith [h₀ u hu']

theorem closedBall_subset_region_of_miss {S : Set E} {r : ℝ} (hr : 0 ≤ r)
    (hc : Bornology.IsBounded (connectedComponentIn Sᶜ 0)) (hm : closedBall 0 r ⊆ Sᶜ) :
    closedBall 0 r ⊆ region S := by
  have hh := (convex_closedBall (0:E) r).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self hr) hm
  intro p hp
  exact Or.inr ⟨hm hp, (connectedComponentIn_eq (hh hp)) ▸ hc⟩


theorem radius_le_of_subset_strip {c : E} {r w : ℝ} (hr : 0 ≤ r)
    (h : closedBall c r ⊆ strip w) : r ≤ w := by
  let d : E := EuclideanSpace.single 1 r
  have hd : ‖d‖ = r := by simp [d, abs_of_nonneg hr]
  have h₁ := (h (a := c + d) (by simp only [mem_closedBall, dist_self_add_left, hd, le_refl])).2
  have h₂ := (h (a := c - d) (by simp only [mem_closedBall, dist_self_sub_left, hd, le_refl])).1
  change c 1 + d 1 ≤ w at h₁
  change -w ≤ c 1 - d 1 at h₂
  have : d 1 = r := by simp [d, EuclideanSpace.single]
  linarith

theorem R3_bounds {S : Set E} {c : E} {r w : ℝ} (hr : 0 ≤ r)
    (hball : closedBall c r ⊆ region S) (hstrip : region S ⊆ strip w) :
    Real.pi * r ^ 2 / (volume (region S)).toReal ≤ R3 S ∧
    R3 S ≤ Real.pi * w ^ 2 / (volume (region S)).toReal := by
  let ratios := {x : ℝ | ∃ (b : E) (q : ℝ), 0 ≤ q ∧ closedBall b q ⊆ region S ∧
    x = Real.pi * q ^ 2 / (volume (region S)).toReal}
  have mem : Real.pi * r ^ 2 / (volume (region S)).toReal ∈ ratios :=
    ⟨c, r, hr, hball, rfl⟩
  have bound : Real.pi * w ^ 2 / (volume (region S)).toReal ∈ upperBounds ratios := by
    rintro _ ⟨b, q, hq, hb, rfl⟩
    have hqw := radius_le_of_subset_strip hq (hb.trans hstrip)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hq (hq.trans hqw)).2 hqw) Real.pi_pos.le) ENNReal.toReal_nonneg
  exact ⟨le_csSup ⟨_, bound⟩ mem, csSup_le ⟨_, mem⟩ bound⟩

abbrev IsFlow (T : ℝ) (γ : ℝ → ℝ → E) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry γ) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ u, γ t (u + 1) = γ t u) ∧
  (∀ t ∈ Ioo 0 T, InjOn (γ t) (Ico 0 1)) ∧
  (∀ t ∈ Ioo 0 T, ∀ u, deriv (γ t) u ≠ 0) ∧
  (∀ t ∈ Ioo 0 T, ∀ u, deriv (fun s => γ s u) t =
    (‖deriv (γ t) u‖)⁻¹ • deriv (fun v => (‖deriv (γ t) v‖)⁻¹ • deriv (γ t) v) u)

noncomputable abbrev areaAt (γ : ℝ → ℝ → E) (t : ℝ) := (volume (region (range (γ t)))).toReal

abbrev AreaBounds (A : ℝ → ℝ) (t : ℝ) := 2*π*(1-9*t/8) ≤ A t ∧ A t ≤ 2*π

abbrev OvalBounds (T : ℝ) (γ : ℝ → ℝ → E) : Prop :=
  ∀ t ∈ Ioo 0 T, closedBall (0 : E) (1 - 2*t) ⊆ region (range (γ t)) ∧
    region (range (γ t)) ⊆ strip (1 - 3*t/4) ∧
    AreaBounds (areaAt γ) t

theorem ratio_strict {t : ℝ} (h : 0 < t) (h' : t ≤ 1/4) :
    Real.pi * (1 - 3*t/4)^2 / (2 * Real.pi * (1-9*t/8)) <
    Real.pi * (1 - 2*(t/16))^2 / (2 * Real.pi) := by
  have h₁ : 0 < 1-9*t/8 := by linarith
  have h₂ : 0 < 1-t/16 := by linarith
  have hp := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have factor : 0 < Real.pi * (2 * Real.pi) := by positivity
  suffices hh : (1 - 3*t/4)^2 < (1 - 2*(t/16))^2 * (1-9*t/8) by
    convert mul_lt_mul_of_pos_left hh factor using 1 <;> ring
  nlinarith [mul_nonneg h.le (sub_nonneg.mpr h'), mul_nonneg (sq_nonneg t) h₁.le]

theorem disproof_of_oval {T : ℝ} {γ : ℝ → ℝ → E}
    (hT : 0 < T) (flow : IsFlow T γ) (oval : OvalBounds T γ) :
    ¬ (type_of% @OMA.S_mo_513382.main) := by
  intro main
  obtain ⟨hc, hp, hi, hd, he⟩ := flow
  let t := min (T/2) (1/4)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have hsmall : t ≤ 1/4 := min_le_right _ _
  have htT : t < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht' : t ∈ Ioo 0 T := ⟨ht, htT⟩
  have hs : t/16 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨bs, ws, vs⟩ := oval _ hs
  obtain ⟨bt, wt, vt⟩ := oval _ ht'
  have lo := (R3_bounds (by linarith : 0 ≤ 1-2*(t/16)) bs ws).1
  have hi' := (R3_bounds (by linarith : 0 ≤ 1-2*t) bt wt).2
  have denom (u : ℝ) (hu : u ≤ 1/4) : 0 < 2 * π * (1-9*u/8) := by
    have := Real.pi_pos
    have : 0 < 1-9*u/8 := by linarith
    positivity
  have lower := (div_le_div_of_nonneg_left (show 0 ≤ π*(1-2*(t/16))^2 by positivity)
    ((denom _ (by linarith)).trans_le vs.1) vs.2).trans lo
  have upper := hi'.trans (div_le_div_of_nonneg_left (by positivity) (denom _ hsmall) vt.1)
  exact (ratio_strict ht hsmall).not_ge
    (lower.trans ((main T γ hc hp hi hd he _ hs _ ht' (by linarith)).trans upper))

structure SmoothStart (γ V : ℝ → ℝ → E) : Prop where
  joint_c2 : ContDiff ℝ 2 (Function.uncurry γ)
  continuous : Continuous (Function.uncurry γ)
  continuous_velocity : Continuous (Function.uncurry V)
  time_deriv : ∀ t u, HasDerivAt (fun s => γ s u) (V t u) t
  initial : γ 0 = ovalParam
  initial_velocity : ∀ u, V 0 u = curvatureVector ovalParam u

theorem oval_norm_sq (u : ℝ) : ‖ovalParam u‖^2 =
    1 + (8/3)*(cos (2*π*u))^4 + (16/9)*(cos (2*π*u))^6 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change stretch (cos _) ^ 2 + sin _ ^ 2 = _
  unfold stretch
  nlinarith [cos_sq_add_sin_sq (2*π*u)]

theorem height_estimate {γ V : ℝ → ℝ → E} (start : SmoothStart γ V)
    {k : ℝ} (hk : k = 1 ∨ k = -1) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, ∀ u ∈ Icc (0:ℝ) 1, k * γ t u 1 ≤ 1 - 3*t/4 := by
  let f (p : ℝ × ℝ) := k * γ p.1 p.2 1
  let v (p : ℝ × ℝ) := k * V p.1 p.2 1
  have H (u : ℝ) : γ 0 u 1 = sin (2*π*u) := by rw [start.initial]; rfl
  have P (u : ℝ) : k * sin (2*π*u) ≤ 1 := by
    rcases hk with rfl | rfl <;> linarith [sin_le_one (2*π*u), neg_one_le_sin (2*π*u)]
  have he := @contact_estimate f v 1 (-(3/4))
  obtain ⟨δ, hδ, h⟩ := he (continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp start.continuous))
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      start.continuous_velocity))
    (fun t u => (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (start.time_deriv t u)).const_mul k))
    (fun u _ => by simpa [f, H] using P u) (by
      intro u _ hu
      change k * γ 0 u 1 = 1 at hu
      rw [H] at hu
      have hc : cos (2*π*u) = 0 := by
        rcases hk with rfl | rfl <;> nlinarith [cos_sq_add_sin_sq (2*π*u), sq_nonneg (cos (2*π*u))]
      dsimp [v]
      rw [start.initial_velocity, oval_tip_curvature hc]
      linarith)
  refine ⟨δ, hδ, fun t ht u hu => ?_⟩
  have := h t ht u hu
  dsimp [f] at this
  linarith

theorem radial_estimate {γ V : ℝ → ℝ → E} (start : SmoothStart γ V) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, ∀ u ∈ Icc (0:ℝ) 1, 1 - 3*t ≤ ‖γ t u‖^2 := by
  let f (p : ℝ × ℝ) := -‖γ p.1 p.2‖^2
  let v (p : ℝ × ℝ) := -(2 * inner ℝ (γ p.1 p.2) (V p.1 p.2))
  have hz (u : ℝ) : 1 ≤ ‖γ 0 u‖^2 := by
    rw [start.initial, oval_norm_sq]
    nlinarith [show 0 ≤ cos (2*π*u)^6 by positivity, show 0 ≤ cos (2*π*u)^4 by positivity]
  obtain ⟨δ, hδ, h⟩ := @contact_estimate f v (-1) 3
    ((start.continuous.norm.pow 2).neg)
    ((continuous_const.mul (start.continuous.inner start.continuous_velocity)).neg)
    (fun t u => (start.time_deriv t u).norm_sq.neg) (fun u _ => neg_le_neg (hz u)) (by
      intro u _ hu
      change -‖γ 0 u‖^2 = -1 at hu
      rw [start.initial, oval_norm_sq] at hu
      have hh : cos (2*π*u)^4 = 0 := by
        nlinarith [show 0 ≤ cos (2*π*u)^6 by positivity, show 0 ≤ cos (2*π*u)^4 by positivity]
      have hc : cos (2*π*u) = 0 := by simpa using hh
      change -(2 * inner ℝ (γ 0 u) (V 0 u)) < 3
      rw [start.initial, start.initial_velocity, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Real.inner_apply]
      change -(2 * (stretch (cos (2*π*u)) * _ + sin (2*π*u) * _)) < 3
      rw [hc, oval_tip_curvature hc]
      simp [stretch]
      nlinarith [cos_sq_add_sin_sq (2*π*u), hc])
  exact ⟨δ, hδ, fun t ht u hu => by have := h t ht u hu; dsimp [f] at this; linarith⟩

theorem flow_restrict {T T' : ℝ} {γ : ℝ → ℝ → E} (h : IsFlow T γ) (hT : T' ≤ T) :
    IsFlow T' γ := by
  have sub : Ioo (0:ℝ) T' ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hT
  exact ⟨h.1.mono (prod_mono sub Subset.rfl), fun t ht => h.2.1 t (sub ht),
    fun t ht => h.2.2.1 t (sub ht), fun t ht => h.2.2.2.1 t (sub ht),
    fun t ht => h.2.2.2.2 t (sub ht)⟩

theorem horizontal_estimate {γ V : ℝ → ℝ → E} (start : SmoothStart γ V) :
    ∃ d > 0, ∀ t ∈ Ioo (0:ℝ) d, ∀ u ∈ Icc (0:ℝ) 1, |γ t u 0| < 117/50 := by
  let G := {p : ℝ × ℝ | |γ p.1 p.2 0| < 117/50}
  have hg : IsOpen G := isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    start.continuous).abs) continuous_const
  have hs : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ G := by
    rintro ⟨t,u⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    change |γ 0 u 0| < 117/50
    rw [start.initial]
    change |stretch (cos (2*π*u))| < 117/50
    have H := stretch_strictMono.monotone (cos_le_one (2*π*u))
    have L := stretch_strictMono.monotone (neg_one_le_cos (2*π*u))
    dsimp [stretch] at H L ⊢
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨U, V', hu, _, h₁, h₂, h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hg hs
  obtain ⟨d,hd,hU⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds (h₁ (mem_singleton _)))
  exact ⟨d,hd,fun t ht u hu => h (show (t,u) ∈ U ×ˢ V' from
    ⟨hU (by simpa [mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2), h₂ hu⟩)⟩

theorem bounds_of_start {T : ℝ} {γ V : ℝ → ℝ → E} (hT : 0 < T)
    (flow : IsFlow T γ) (start : SmoothStart γ V)
    (area : ∀ t ∈ Ioo 0 T, AreaBounds (areaAt γ) t) :
    ∃ T' > 0, IsFlow T' γ ∧ OvalBounds T' γ := by
  obtain ⟨d₁, hd₁, h₁⟩ := height_estimate start (Or.inl rfl : (1:ℝ) = 1 ∨ _)
  obtain ⟨d₂, hd₂, h₂⟩ := height_estimate start (Or.inr rfl : (-1:ℝ) = 1 ∨ _)
  obtain ⟨d₃, hd₃, h₃⟩ := radial_estimate start
  obtain ⟨d₄, hd₄, h₄⟩ := horizontal_estimate start
  let T' := min T (min (1/1000) (min d₄ (min d₁ (min d₂ d₃))))
  have hsmall : T' ≤ T := min_le_left _ _
  refine ⟨T', lt_min hT (lt_min (by norm_num) (lt_min hd₄ (lt_min hd₁ (lt_min hd₂ hd₃)))),
    flow_restrict flow hsmall, ?_⟩
  intro t ht
  have horig : t ∈ Ioo (0:ℝ) T := ⟨ht.1, lt_of_lt_of_le ht.2 hsmall⟩
  obtain ⟨_, hq, hwidth, hx, hy, hz⟩ : t < T ∧ t < 1/1000 ∧ t < d₄ ∧ t < d₁ ∧ t < d₂ ∧ t < d₃ := by
    simpa [T', lt_min_iff] using ht.2
  have per : Function.Periodic (γ t) 1 := flow.2.1 _ horig
  have reduce (u : ℝ) : ∃ v ∈ Icc (0:ℝ) 1, γ t u = γ t v := by
    refine ⟨Int.fract u, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    simpa only [Int.fract, mul_one] using (per.sub_int_mul_eq (x := u) ⌊u⌋).symm
  have hpos := ht.1
  have miss : closedBall (0:E) (1-2*t) ⊆ (range (γ t))ᶜ := by
    intro p hp hmem
    obtain ⟨u, rfl⟩ := hmem
    obtain ⟨v, hv, heq⟩ := reduce u
    rw [heq] at hp
    have H := h₃ t ⟨ht.1,hz⟩ v hv
    have hb : ‖γ t v‖ ≤ 1 - 2*t := by simpa [mem_closedBall] using hp
    have hsq := ((sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 1-2*t)).2 hb)
    nlinarith [mul_pos hpos (show 0 < 1/4-t by linarith)]
  have height : region (range (γ t)) ⊆ strip (1-3*t/4) := by
    apply region_subset_slab (i := 1) (j := 0) (by decide)
    rintro _ ⟨u,rfl⟩
    obtain ⟨v, hv, heq⟩ := reduce u
    rw [heq]
    have H := h₁ t ⟨ht.1,hx⟩ v hv
    have H' := h₂ t ⟨ht.1,hy⟩ v hv
    constructor <;> linarith

  have width : region (range (γ t)) ⊆ slab 0 (117/50) := by
    apply region_subset_slab (i := 0) (j := 1) (by decide)
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv,heq⟩ := reduce u
    rw [heq]
    exact abs_le.mp ((h₄ t ⟨ht.1,hwidth⟩ v hv).le)
  have incl : region (range (γ t)) ⊆ box := by
    intro p hp
    obtain ⟨hl,hu⟩ := height hp
    exact ⟨width hp, ⟨by linarith, by linarith⟩⟩
  have ha := (area t horig).1
  have hl : 199/100*π ≤ areaAt γ t := by
    have := mul_le_mul_of_nonneg_right hq.le Real.pi_pos.le
    nlinarith [Real.pi_pos]
  have inside := inside_of_area (by linarith : 499/500 ≤ 1-2*t) (by linarith)
    miss incl hl
  exact ⟨closedBall_subset_region_of_miss (by linarith) inside miss, height, area t horig⟩

noncomputable def green (γ : ℝ → ℝ → E) (t : ℝ) :=
  ∫ u in (0:ℝ)..1, γ t u 0 * deriv (γ t) u 1

open Filter Topology in
theorem initial_area_of_green {T d : ℝ} {γ V : ℝ → ℝ → E} (hT : 0 < T) (hd : 0 < d)
    (flow : IsFlow T γ) (start : SmoothStart γ V)
    (area : ∀ t ∈ Ico 0 d, areaAt γ t = green γ t) :
    areaAt γ 0 = 2*π ∧ HasDerivWithinAt (areaAt γ) (-(2*π)) (Ici 0) 0 := by
  have ha := area 0 ⟨le_rfl,hd⟩
  refine ⟨by rw [ha, green, start.initial]; exact oval_initial_green, ?_⟩
  let X (i : Fin 2) (t u : ℝ) := γ t u i
  let Y (i : Fin 2) (t u : ℝ) := deriv (γ t) u i
  let B (i : Fin 2) (t u : ℝ) := ∫ z in (0:ℝ)..1, V (z*t) u i
  have cX (i) : Continuous (Function.uncurry (X i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp start.continuous
  have spatial (t u : ℝ) : HasDerivAt (γ t)
      (fderiv ℝ (Function.uncurry γ) (t,u) (0,1)) u :=
    ((start.joint_c2.differentiable (by norm_num)) (t,u)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
  have cY (i) : Continuous (Function.uncurry (Y i)) := by
    change Continuous (fun p : ℝ × ℝ => deriv (γ p.1) p.2 i)
    simp_rw [fun t u => (spatial t u).deriv]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((start.joint_c2.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const))
  have dX (i t u) : HasDerivAt (X i t) (Y i t u) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
      (spatial t u).differentiableAt.hasDerivAt
  have cB (i) : Continuous (Function.uncurry (B i)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (start.continuous_velocity.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (p.2*p.1.1,p.1.2)) by fun_prop))
  have bdiff (i t u) : t*B i t u = X i t u - X i 0 u := by
    dsimp only [B]
    rw [← intervalIntegral.integral_const_mul]
    have F (z : ℝ) : HasDerivAt (fun z => γ (z*t) u i) (t*V (z*t) u i) z := by
      have hh := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (z*t)
        (start.time_deriv (z*t) u)).comp z ((hasDerivAt_id z).mul_const t)
      convert hh using 1 <;> first | rfl | (dsimp; ring)
    have cV : Continuous (fun z : ℝ => V (z*t) u i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (start.continuous_velocity.comp (show Continuous (fun z : ℝ => (z*t,u)) by fun_prop))
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun z _ => F z) ((continuous_const.mul cV).intervalIntegrable _ _)
    simpa only [one_mul,zero_mul] using hh
  let H (t : ℝ) := ∫ u in (0:ℝ)..1, B 0 t u * Y 1 t u - B 1 t u * Y 0 0 u
  have hH : Continuous H := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((cB 0).mul (cY 1)).sub ((cB 1).mul ((cY 0).comp (continuous_const.prodMk continuous_snd)))
  have zero : H 0 = -(2*π) := by
    dsimp [H, B, Y]
    simp only [mul_zero, intervalIntegral.integral_const, sub_zero, one_smul,
      start.initial, start.initial_velocity]
    rw [← oval_first_variation_integral, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [det2]
    ring
  have secant (t : ℝ) (ht : t ∈ Ioo 0 T) : green γ t - green γ 0 = t*H t := by
    have Xc (i t) : Continuous (X i t) := (cX i).comp (continuous_const.prodMk continuous_id)
    have Yc (i t) : Continuous (Y i t) := (cY i).comp (continuous_const.prodMk continuous_id)
    have per (i) : X i t 1 = X i t 0 := by
      simpa [X] using congrArg (fun p : E => p i) (flow.2.1 t ht 0)
    have per₀ (i) : X i 0 1 = X i 0 0 := by
      simpa [X,start.initial] using congrArg (fun p : E => p i) (oval_periodic 0)
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (fun u _ => dX 0 0 u) (fun u _ => (dX 1 t u).sub (dX 1 0 u))
      ((Yc 0 0).intervalIntegrable _ _) (((Yc 1 t).sub (Yc 1 0)).intervalIntegrable _ _)
    change (∫ u in (0:ℝ)..1, X 0 0 u * (Y 1 t u - Y 1 0 u)) =
      X 0 0 1 * (X 1 t 1 - X 1 0 1) - X 0 0 0 * (X 1 t 0 - X 1 0 0) -
        ∫ u in (0:ℝ)..1, Y 0 0 u * (X 1 t u - X 1 0 u) at ibp
    rw [per 1, per₀ 1, per₀ 0, sub_self, zero_sub] at ibp
    change (∫ u in (0:ℝ)..1, X 0 t u * Y 1 t u) -
      (∫ u in (0:ℝ)..1, X 0 0 u * Y 1 0 u) = _
    rw [← intervalIntegral.integral_sub (f := fun u => X 0 t u * Y 1 t u)
      (g := fun u => X 0 0 u * Y 1 0 u) ((Xc 0 t).mul (Yc 1 t) |>.intervalIntegrable _ _)
      ((Xc 0 0).mul (Yc 1 0) |>.intervalIntegrable _ _)]
    let P (u : ℝ) := (X 0 t u-X 0 0 u)*Y 1 t u
    have pc : Continuous P := ((Xc 0 t).sub (Xc 0 0)).mul (Yc 1 t)
    calc
      _ = ∫ u in (0:ℝ)..1, P u + X 0 0 u * (Y 1 t u-Y 1 0 u) := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp [P]; ring
      _ = (∫ u in (0:ℝ)..1, P u) - ∫ u in (0:ℝ)..1, Y 0 0 u * (X 1 t u-X 1 0 u) := by
        rw [intervalIntegral.integral_add (f := P) (g := fun u => X 0 0 u * (Y 1 t u - Y 1 0 u)) (pc.intervalIntegrable _ _)
          (((Xc 0 0).mul ((Yc 1 t).sub (Yc 1 0))).intervalIntegrable _ _), ibp]
        ring
      _ = _ := by
        rw [← intervalIntegral.integral_sub (f := P) (g := fun u => Y 0 0 u * (X 1 t u - X 1 0 u)) (pc.intervalIntegrable _ _)
          (((Yc 0 0).mul ((Xc 1 t).sub (Xc 1 0))).intervalIntegrable _ _)]
        dsimp [H]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _
        dsimp [P]
        rw [← bdiff 0 t u, ← bdiff 1 t u]
        ring
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0:ℝ) \ {0} = Ioi 0 by
    ext x; simp [lt_iff_le_and_ne, ne_comm]]
  apply Filter.Tendsto.congr' _ (zero ▸ hH.continuousAt.continuousWithinAt.tendsto)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hT hd)] with t ht
  change H t = slope (areaAt γ) 0 t
  rw [slope_def_field, sub_zero, ha, area t ⟨ht.1.le, ht.2.trans_le (min_le_right _ _)⟩,
    secant t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩]
  field_simp [ht.1.ne']

def lens (a b : ℝ) (L R : ℝ → ℝ) : Set E :=
  {p | p 1 ∈ Icc a b ∧ L (p 1) ≤ p 0 ∧ p 0 ≤ R (p 1)}

def sides (a b : ℝ) (L R : ℝ → ℝ) : Set E :=
  {p | p 1 ∈ Icc a b ∧ (p 0 = L (p 1) ∨ p 0 = R (p 1))}

lemma ray_unbounded (p : E) (k : ℝ) (hk : k = 1 ∨ k = -1) :
    ¬ Bornology.IsBounded (range (fun t : ℝ => p + (k*|t|) • EuclideanSpace.single 0 (1:ℝ))) := by
  rintro hb
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  let t := |M| + |p 0| + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let q := p + (k*|t|) • EuclideanSpace.single 0 (1:ℝ)
  have he : |q 0| ≤ M := (PiLp.norm_apply_le q 0).trans (hM q (mem_range_self t))
  have hq : q 0 = p 0 + k*t := by simp [q, EuclideanSpace.single, PiLp.smul_apply, abs_of_nonneg ht]
  rw [hq] at he
  rcases hk with rfl | rfl <;> rcases abs_le.mp he with ⟨hl,hu⟩ <;> dsimp [t] at * <;>
    linarith [le_abs_self M, le_abs_self (p 0), neg_abs_le (p 0)]

lemma outside_lens {a b : ℝ} {L R : ℝ → ℝ} (hLR : ∀ y ∈ Icc a b, L y ≤ R y)
    {p : E} (hp : p ∉ lens a b L R) :
    ¬ Bornology.IsBounded (connectedComponentIn (sides a b L R)ᶜ p) := by
  let k : ℝ := if p 0 < L (p 1) then -1 else 1
  let f (t : ℝ) := p + (k*|t|) • EuclideanSpace.single 0 (1:ℝ)
  have hc : Continuous f := by fun_prop
  have h₀ : p ∈ range f := ⟨0, by simp [f]⟩
  have hm : range f ⊆ (sides a b L R)ᶜ := by
    rintro _ ⟨t,rfl⟩ ⟨hy,hx⟩
    have h₁ : f t 1 = p 1 := by simp [f, EuclideanSpace.single, PiLp.smul_apply]
    have h₀ : f t 0 = p 0 + k*|t| := by simp [f, EuclideanSpace.single, PiLp.smul_apply]
    rw [h₁] at hy
    rw [h₁,h₀] at hx
    by_cases h : p 0 < L (p 1)
    · simp [k,h] at hx
      rcases hx with h' | h' <;> linarith [abs_nonneg t, hLR _ hy]
    · have h' : R (p 1) < p 0 := lt_of_not_ge (fun hh => hp ⟨hy,le_of_not_gt h,hh⟩)
      simp [k,h] at hx
      rcases hx with e | e <;> linarith [abs_nonneg t, hLR _ hy]
  intro hb
  exact ray_unbounded p k (by dsimp [k]; split <;> simp)
    (hb.subset ((isPreconnected_range hc).subset_connectedComponentIn h₀ hm))

lemma region_sides {a b : ℝ} {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R)
    (hLR : ∀ y ∈ Icc a b, L y ≤ R y) (ha : L a = R a) (hb : L b = R b) :
    region (sides a b L R) = lens a b L R := by
  let K := lens a b L R
  let U : Set E := {p | p 1 ∈ Ioo a b ∧ L (p 1) < p 0 ∧ p 0 < R (p 1)}
  have c (i : Fin 2) : Continuous (fun p : E => p i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hK : IsClosed K := (isClosed_Icc.preimage (c 1)).inter
    ((isClosed_le (hL.comp (c 1)) (c 0)).inter (isClosed_le (c 0) (hR.comp (c 1))))
  have hU : IsOpen U := (isOpen_Ioo.preimage (c 1)).inter
    ((isOpen_lt (hL.comp (c 1)) (c 0)).inter (isOpen_lt (c 0) (hR.comp (c 1))))
  have UK : U ⊆ K := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩
  have kb : Bornology.IsBounded K := by
    obtain ⟨lo,hlo⟩ := (isCompact_Icc (α := ℝ) (a := a) (b := b)).bddBelow_image hL.continuousOn
    obtain ⟨hi,hhi⟩ := (isCompact_Icc (α := ℝ) (a := a) (b := b)).bddAbove_image hR.continuousOn
    let f (z : ℝ × ℝ) : E := !₂[z.1,z.2]
    have cf : Continuous f := by
      apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i <;> first | exact continuous_fst | exact continuous_snd
    have hcpt : IsCompact (f '' (Icc lo hi ×ˢ Icc a b)) := (isCompact_Icc.prod isCompact_Icc).image cf
    apply hcpt.isBounded.subset
    intro p hp
    refine ⟨(p 0,p 1),⟨⟨(hlo ⟨_,hp.1,rfl⟩).trans hp.2.1,hp.2.2.trans (hhi ⟨_,hp.1,rfl⟩)⟩,hp.1⟩,?_⟩
    ext i
    fin_cases i <;> rfl
  have inside {p : E} (hp : p ∈ K) (hn : p ∉ sides a b L R) : p ∈ U := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hp
    have nl : p 0 ≠ L (p 1) := fun h => hn ⟨⟨h₁,h₂⟩,Or.inl h⟩
    have nr : p 0 ≠ R (p 1) := fun h => hn ⟨⟨h₁,h₂⟩,Or.inr h⟩
    have hl := lt_of_le_of_ne h₃ nl.symm
    have hr := lt_of_le_of_ne h₄ nr
    exact ⟨⟨lt_of_le_of_ne h₁ (fun e => (hl.trans hr).ne (e ▸ ha)),
      lt_of_le_of_ne h₂ (fun e => (hl.trans hr).ne (e.symm ▸ hb))⟩,hl,hr⟩
  apply Subset.antisymm
  · rintro p (⟨hy,hx⟩ | ⟨_,hb'⟩)
    · rcases hx with e | e <;> exact ⟨hy,by rw [e]; exact ⟨by first | rfl | apply hLR _ hy, by first | rfl | apply hLR _ hy⟩⟩
    · by_contra hn
      exact outside_lens hLR hn hb'
  · intro p hp
    by_cases hn : p ∈ sides a b L R
    · exact Or.inl hn
    refine Or.inr ⟨hn,kb.subset ?_⟩
    let C := connectedComponentIn (sides a b L R)ᶜ p
    have hsub : C ⊆ U ∪ Kᶜ := by
      intro q hq
      by_cases h : q ∈ K
      · exact Or.inl (inside h (connectedComponentIn_subset _ p hq))
      · exact Or.inr h
    rcases isPreconnected_connectedComponentIn.subset_or_subset hU hK.isOpen_compl
      (Set.disjoint_left.mpr fun _ h n => n (UK h)) hsub with h | h
    · exact h.trans UK
    · exact (h (mem_connectedComponentIn hn) hp).elim

lemma volume_lens {a b : ℝ} {L R : ℝ → ℝ} (hab : a ≤ b) (hL : Continuous L)
    (hR : Continuous R) (hLR : ∀ y ∈ Icc a b, L y ≤ R y) :
    (volume (lens a b L R)).toReal = ∫ y in a..b, R y - L y := by
  let A : Set (ℝ × ℝ) := {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (L q.1) (R q.1)}
  have hA : MeasurableSet A := ((isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (hL.comp continuous_fst) continuous_snd).inter
     (isClosed_le continuous_snd (hR.comp continuous_fst)))).measurableSet
  have mp : MeasurePreserving (fun p : E => (p 1,p 0)) volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp ((volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2)))
  have he : volume (lens a b L R) = (volume.prod volume) A := mp.measure_preimage hA.nullMeasurableSet
  rw [he]
  have hvol : (volume.prod volume) A = (volume.prod volume) (regionBetween L R (Icc a b)) := by
    rw [Measure.prod_apply hA, Measure.prod_apply (measurableSet_regionBetween hL.measurable hR.measurable measurableSet_Icc)]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Icc a b
    · change volume {x : ℝ | y ∈ Icc a b ∧ x ∈ Icc (L y) (R y)} =
        volume {x : ℝ | y ∈ Icc a b ∧ x ∈ Ioo (L y) (R y)}
      simp only [hy,true_and,ofPred_mem_eq,Real.volume_Icc,Real.volume_Ioo]
    · change volume {x : ℝ | y ∈ Icc a b ∧ x ∈ Icc (L y) (R y)} =
        volume {x : ℝ | y ∈ Icc a b ∧ x ∈ Ioo (L y) (R y)}
      simp only [hy,false_and]
  rw [hvol, volume_regionBetween_eq_integral (hL.integrableOn_Icc) (hR.integrableOn_Icc)
    measurableSet_Icc hLR, ENNReal.toReal_ofReal, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]
  · rfl
  · exact setIntegral_nonneg measurableSet_Icc (fun y hy => sub_nonneg.mpr (hLR y hy))

/-- Horizontal slicing and substitution on the ascending and descending arcs. -/
lemma green_of_graphs {f : ℝ → E} {l m a b : ℝ} {L R : ℝ → ℝ}
    (hlm : l ≤ m) (hm : m ≤ l+1) (hab : a ≤ b)
    (hL : Continuous L) (hR : Continuous R) (hLR : ∀ y ∈ Icc a b, L y ≤ R y)
    (ha : L a = R a) (hb : L b = R b) (hs : range f = sides a b L R)
    (hl : f l 1 = a) (hm' : f m 1 = b) (hend : f (l+1) 1 = a)
    (hup : ∀ u ∈ Icc l m, f u 0 = R (f u 1))
    (hdown : ∀ u ∈ Icc m (l+1), f u 0 = L (f u 1))
    (cf : Continuous f) (cd : Continuous (deriv f))
    (hd : ∀ u, DifferentiableAt ℝ f u) (hp : Function.Periodic f 1) :
    (volume (region (range f))).toReal = ∫ u in (0:ℝ)..1, f u 0 * deriv f u 1 := by
  let g (u : ℝ) := f u 0 * deriv f u 1
  let y (u : ℝ) := f u 1
  let v (u : ℝ) := deriv f u 1
  have dy (u : ℝ) : HasDerivAt y (v u) u := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u (hd u).hasDerivAt
  have cv : Continuous v := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp cd
  have cg : Continuous g := ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp cf).mul cv
  have subst (i j : ℝ) (hij : i ≤ j) (G : ℝ → ℝ) (hG : Continuous G)
      (hx : ∀ u ∈ Icc i j, f u 0 = G (y u)) :
      (∫ u in i..j, g u) = ∫ z in y i..y j, G z := by
    rw [← intervalIntegral.integral_comp_mul_deriv (fun u _ => dy u) cv.continuousOn hG]
    apply intervalIntegral.integral_congr
    intro u hu
    change f u 0 * v u = G (y u) * v u
    rw [hx u (uIcc_of_le hij ▸ hu)]
  have gp : Function.Periodic g 1 := by
    intro u
    have d : deriv f (u+1) = deriv f u := by
      have hshift : HasDerivAt (fun z : ℝ => z+1) 1 u := (hasDerivAt_id u).add_const 1
      have h := (hd (u+1)).hasDerivAt.scomp u hshift
      simpa only [Function.comp_def, id_eq, hp _, one_smul] using h.deriv.symm
    simp [g,hp u,d]
  change _ = ∫ u in (0:ℝ)..1, g u
  rw [hs, region_sides hL hR hLR ha hb, volume_lens hab hL hR hLR,
    ← zero_add (1:ℝ), ← gp.intervalIntegral_add_eq l 0,
    ← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable l m) (cg.intervalIntegrable m _),
    subst _ _ hlm R hR hup, subst _ _ hm L hL hdown]
  change _ = (∫ z in f l 1..f m 1, R z) + ∫ z in f m 1..f (l+1) 1, L z
  rw [hl,hm',hend, intervalIntegral.integral_symm a b (f := L), intervalIntegral.integral_sub
    (hR.intervalIntegrable a b) (hL.intervalIntegrable a b)]
  ring

lemma graph_over_interval {l m a b : ℝ} {x y : ℝ → ℝ} (hab : a ≤ b)
    (cx : Continuous x) (cy : Continuous y) (hi : InjOn y (Icc l m))
    (him : y '' Icc l m = Icc a b) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ u ∈ Icc l m, x u = G (y u) := by
  let f (u : Icc l m) : Icc a b := ⟨y u, him ▸ mem_image_of_mem y u.property⟩
  have bf : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (hi u.property v.property (congrArg Subtype.val h))
    · intro z
      have hz : (z : ℝ) ∈ y '' Icc l m := by rw [him]; exact z.property
      obtain ⟨u,hu,he⟩ := hz
      exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective f bf
  have ce : Continuous e := (cy.comp continuous_subtype_val).subtype_mk _
  let h := ce.homeoOfEquivCompactToT2
  let G (z : Icc a b) := x (h.symm z)
  have cG : Continuous G := cx.comp (continuous_subtype_val.comp h.symm.continuous)
  refine ⟨IccExtend hab G, cG.Icc_extend', ?_⟩
  intro u hu
  rw [IccExtend_of_mem hab G (f ⟨u,hu⟩).property]
  change x u = x (h.symm (h ⟨u,hu⟩))
  rw [h.symm_apply_apply]

lemma green_of_arcs {f : ℝ → E} {l m : ℝ} (hlm : l < m) (hm : m < l+1)
    (cf : Continuous f) (cd : Continuous (deriv f)) (hd : ∀ u, DifferentiableAt ℝ f u)
    (hp : Function.Periodic f 1)
    (hup : StrictMonoOn (fun u => f u 1) (Icc l m))
    (hdown : StrictAntiOn (fun u => f u 1) (Icc m (l+1)))
    (hi : InjOn f (Ico l (l+1))) {w : ℝ} (hw : w ∈ Ioo l m)
    (sample : ∀ v ∈ Icc m (l+1), f v 0 < f w 0) :
    (volume (region (range f))).toReal = ∫ u in (0:ℝ)..1, f u 0 * deriv f u 1 := by
  let x (u : ℝ) := f u 0
  let y (u : ℝ) := f u 1
  have cx : Continuous x := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp cf
  have cy : Continuous y := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp cf
  have yend : y (l+1) = y l := congrArg (fun z : E => z 1) (hp l)
  have aR : y '' Icc l m = Icc (y l) (y m) :=
    cy.continuousOn.image_Icc_of_monotoneOn hlm.le hup.monotoneOn
  have aL : y '' Icc m (l+1) = Icc (y l) (y m) := by
    rw [cy.continuousOn.image_Icc_of_antitoneOn hm.le hdown.antitoneOn,yend]
  have hl : l ∈ Icc l m := left_mem_Icc.mpr hlm.le
  have hm₁ : m ∈ Icc l m := right_mem_Icc.mpr hlm.le
  have hm₂ : m ∈ Icc m (l+1) := left_mem_Icc.mpr hm.le
  have he : l+1 ∈ Icc m (l+1) := right_mem_Icc.mpr hm.le
  have hab := (hup hl hm₁ hlm).le
  obtain ⟨R,cR,hR⟩ := graph_over_interval hab cx cy hup.injOn aR
  obtain ⟨L,cL,hL⟩ := graph_over_interval hab cx cy hdown.injOn aL
  have ha : L (y l) = R (y l) := by
    calc L (y l) = L (y (l+1)) := congrArg L yend.symm
         _ = x (l+1) := (hL _ he).symm
         _ = x l := congrArg (fun z : E => z 0) (hp l)
         _ = _ := hR _ hl
  have hb : L (y m) = R (y m) := (hL _ hm₂).symm.trans (hR _ hm₁)
  have sep (z : ℝ) (hz : z ∈ Ioo (y l) (y m)) : L z ≠ R z := by
    intro eq
    have hz' : z ∈ Icc (y l) (y m) := ⟨hz.1.le,hz.2.le⟩
    obtain ⟨u,hu,eu⟩ := aR.symm ▸ hz'
    obtain ⟨v,hv,ev⟩ := aL.symm ▸ hz'
    have hne : v ≠ l+1 := by rintro rfl; rw [yend] at ev; exact hz.1.ne ev
    have hne' : u ≠ m := by rintro rfl; exact hz.2.ne eu.symm
    have huv : f u = f v := by
      ext i
      fin_cases i
      · exact (hR u hu).trans ((congrArg R eu).trans (eq.symm.trans
          (((congrArg L ev).symm).trans (hL v hv).symm)))
      · exact eu.trans ev.symm
    have uv := hi (show u ∈ Ico l (l+1) from ⟨hu.1,hu.2.trans_lt hm⟩)
      (show v ∈ Ico l (l+1) from ⟨hlm.le.trans hv.1,lt_of_le_of_ne hv.2 hne⟩) huv
    exact hne' (le_antisymm hu.2 (uv.symm ▸ hv.1))
  have hw' : w ∈ Icc l m := ⟨hw.1.le,hw.2.le⟩
  have hwz : y w ∈ Ioo (y l) (y m) := ⟨hup hl hw' hw.1,hup hw' hm₁ hw.2⟩
  have hwb : L (y w) < R (y w) := by
    have hz : y w ∈ y '' Icc m (l+1) := by rw [aL]; exact ⟨hwz.1.le,hwz.2.le⟩
    obtain ⟨v,hv,ev⟩ := hz
    rw [← hR w hw',← ev,← hL v hv]
    exact sample v hv
  have order (z : ℝ) (hz : z ∈ Icc (y l) (y m)) : L z ≤ R z := by
    rcases hz.1.eq_or_lt with e | e
    · exact e ▸ ha.le
    rcases hz.2.eq_or_lt with e' | e'
    · exact e'.symm ▸ hb.le
    by_contra! h
    obtain ⟨q,hq,eq⟩ := isPreconnected_Ioo.intermediate_value₂ hwz ⟨e,e'⟩
      cL.continuousOn cR.continuousOn hwb.le h.le
    exact sep q hq eq
  have hs : range f = sides (y l) (y m) L R := by
    apply Subset.antisymm
    · rw [← hp.image_Icc (by norm_num : (0:ℝ) < 1) l]
      rintro _ ⟨u,hu,rfl⟩
      rcases le_total u m with h | h
      · have hu' : u ∈ Icc l m := ⟨hu.1,h⟩
        exact ⟨aR ▸ mem_image_of_mem y hu',Or.inr (hR u hu')⟩
      · have hu' : u ∈ Icc m (l+1) := ⟨h,hu.2⟩
        exact ⟨aL ▸ mem_image_of_mem y hu',Or.inl (hL u hu')⟩
    · rintro p ⟨hy,hx | hx⟩
      · obtain ⟨u,hu,eu⟩ := aL.symm ▸ hy
        refine ⟨u,?_⟩
        ext i
        fin_cases i
        · exact (hL u hu).trans ((congrArg L eu).trans hx.symm)
        · exact eu
      · obtain ⟨u,hu,eu⟩ := aR.symm ▸ hy
        refine ⟨u,?_⟩
        ext i
        fin_cases i
        · exact (hR u hu).trans ((congrArg R eu).trans hx.symm)
        · exact eu
  exact green_of_graphs hlm.le hm.le hab cL cR order ha hb hs rfl rfl yend hR hL cf cd hd hp

lemma shifted_inj {f : ℝ → E} {l : ℝ} (hl : -1 ≤ l) (hl' : l ≤ 0)
    (per : Function.Periodic f 1) (hi : InjOn f (Ico 0 1)) : InjOn f (Ico l (l+1)) := by
  let rep (x : ℝ) := if x < 0 then x+1 else x
  have hm {x : ℝ} (hx : x ∈ Ico l (l+1)) : rep x ∈ Ico 0 1 := by
    rcases hx with ⟨hlx,hxu⟩
    dsimp [rep]
    split <;> constructor <;> linarith
  have he (x : ℝ) : f (rep x) = f x := by dsimp [rep]; split <;> simp [per x]
  intro u hu v hv e
  have eq := hi (hm hu) (hm hv) ((he u).trans (e.trans (he v).symm))
  obtain ⟨hu₁,hu₂⟩ := hu
  obtain ⟨hv₁,hv₂⟩ := hv
  dsimp [rep] at eq
  split at eq <;> split at eq <;> linarith

lemma two_turns {y : ℝ → ℝ} (cy : Continuous y) (cv : Continuous (deriv y))
    (per : Function.Periodic y 1)
    (rise : ∀ u ∈ Icc (-(1/8):ℝ) (1/8), 0 < deriv y u)
    (fall : ∀ u ∈ Icc (3/8:ℝ) (5/8), deriv y u < 0)
    (cup : ∀ u ∈ Icc (-(3/8):ℝ) (-(1/8)), 0 < deriv (deriv y) u)
    (cap : ∀ u ∈ Icc (1/8:ℝ) (3/8), deriv (deriv y) u < 0) :
    ∃ l ∈ Icc (-(3/8):ℝ) (-(1/8)), ∃ m ∈ Icc (1/8:ℝ) (3/8),
      StrictMonoOn y (Icc l m) ∧ StrictAntiOn y (Icc m (l+1)) := by
  have p (u : ℝ) : deriv y (u+1) = deriv y u := by
    rw [← deriv_comp_add_const, show (fun x => y (x+1)) = y from funext per]
  have atLeft : deriv y (-(3/8)) < 0 := by
    rw [← p (-(3/8)), show (-(3/8):ℝ)+1 = 5/8 by norm_num]
    apply fall
    constructor <;> norm_num
  have left := rise (-(1/8)) (by constructor <;> norm_num)
  have right := rise (1/8) (by constructor <;> norm_num)
  have far := fall (3/8) (by constructor <;> norm_num)
  obtain ⟨l,hl,zl⟩ := intermediate_value_Icc (by norm_num : (-(3/8):ℝ) ≤ -(1/8))
    cv.continuousOn ⟨atLeft.le,left.le⟩
  obtain ⟨m,hm,zm⟩ := intermediate_value_Icc' (by norm_num : (1/8:ℝ) ≤ 3/8)
    cv.continuousOn ⟨far.le,right.le⟩
  have inc : StrictMonoOn (deriv y) (Icc (-(3/8):ℝ) (-(1/8))) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) cv.continuousOn
      (fun u hu => cup u (interior_subset hu))
  have dec : StrictAntiOn (deriv y) (Icc (1/8:ℝ) (3/8)) :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) cv.continuousOn
      (fun u hu => cap u (interior_subset hu))
  refine ⟨l,hl,m,hm,strictMonoOn_of_deriv_pos (convex_Icc ..) cy.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Icc ..) cy.continuousOn ?_⟩
  · intro u hu
    rw [interior_Icc] at hu
    by_cases h : u ≤ -(1/8)
    · rw [← zl]
      exact inc hl ⟨hl.1.trans hu.1.le,h⟩ hu.1
    by_cases h' : u ≤ 1/8
    · exact rise u ⟨le_of_not_ge h,h'⟩
    · rw [← zm]
      exact dec ⟨le_of_not_ge h',hu.2.le.trans hm.2⟩ hm hu.2
  · intro u hu
    rw [interior_Icc] at hu
    by_cases h : u ≤ 3/8
    · rw [← zm]
      exact dec hm ⟨hm.1.trans hu.1.le,h⟩ hu.1
    by_cases h' : u ≤ 5/8
    · exact fall u ⟨le_of_not_ge h,h'⟩
    · have h₁ : -(3/8) ≤ u-1 := by linarith
      have h₂ : u-1 < l := by linarith [hu.2]
      have h₃ := inc ⟨h₁,h₂.le.trans hl.2⟩ hl h₂
      rw [zl,← p (u-1), sub_add_cancel] at h₃
      exact h₃

lemma spatial_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {m n : WithTop ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (hm : m+1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (fun t => deriv (f t))) := by
  have h (t u : ℝ) : HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t,u) (0,1)) u :=
    ((hf.differentiable hn) (t,u)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
  change ContDiff ℝ m (fun p : ℝ × ℝ => deriv (f p.1) p.2)
  simp_rw [fun t u => (h t u).deriv]
  exact (hf.contDiff_fderiv_apply hm).comp (contDiff_id.prodMk contDiff_const)


open Filter Topology in
/-- The velocity and the normal evolution law at time zero are determined by
the positive-time flow and the joint C² extension. -/
theorem smoothStart_of_flow {γ : ℝ → ℝ → E} {T : ℝ} (hT : 0 < T)
    (flow : IsFlow T γ) (c : ContDiff ℝ 2 (Function.uncurry γ)) (init : γ 0 = ovalParam) :
    ∃ V, SmoothStart γ V := by
  let V (t u : ℝ) := fderiv ℝ (Function.uncurry γ) (t,u) (1,0)
  have cV : Continuous (Function.uncurry V) :=
    (c.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  have dt (t u : ℝ) : HasDerivAt (fun s => γ s u) (V t u) t := by
    change HasDerivAt (Function.uncurry γ ∘ fun s : ℝ => (s,u)) (fderiv ℝ (Function.uncurry γ) (t,u) (1,0)) t
    exact ((c.differentiable (by norm_num)) (t,u)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))
  refine ⟨V,c,c.continuous,cV,dt,init,?_⟩
  intro u
  let D (p : ℝ × ℝ) := deriv (γ p.1) p.2
  let N (p : ℝ × ℝ) := ‖D p‖⁻¹ • D p
  let K (p : ℝ × ℝ) := ‖D p‖⁻¹ • fderiv ℝ N p (0,1)
  have cD : ContDiff ℝ 1 D := spatial_diff c (by norm_num) (by norm_num)
  have cN {p : ℝ × ℝ} (h : D p ≠ 0) : ContDiffAt ℝ 1 N p :=
    ((cD.contDiffAt.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul cD.contDiffAt
  have K_eq (t : ℝ) (h : D (t,u) ≠ 0) : K (t,u) = curvatureVector (γ t) u := by
    have d := ((cN h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
    exact congrArg (fun z : E => ‖D (t,u)‖⁻¹ • z) d.deriv.symm
  have nz : D (0,u) ≠ 0 := by change deriv (γ 0) u ≠ 0; rw [init]; exact oval_regular u
  have cK : ContinuousAt K (0,u) :=
    (cD.continuous.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr nz)).smul
      (((cN nz).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)
  rw [← init, ← K_eq 0 nz]
  have ck' : ContinuousAt (fun t : ℝ => K (t,u)) 0 :=
    cK.comp (f := fun t : ℝ => (t,u)) (continuous_id.prodMk continuous_const).continuousAt
  have cv' : ContinuousAt (fun t : ℝ => V t u) 0 :=
    (cV.comp (continuous_id.prodMk continuous_const)).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0:ℝ)) cv'.continuousWithinAt ck'.continuousWithinAt
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with t h₁ h₂
  have ht : t ∈ Ioo 0 T := ⟨h₁,h₂⟩
  exact (dt t u).deriv.symm.trans ((flow.2.2.2.2 t ht u).trans (K_eq t (flow.2.2.2.1 t ht u)).symm)

section
open Filter Topology
noncomputable section

/-- On a compact fundamental interval, averaged spatial derivatives detect both
vanishing tangents and coincident points with distinct periodic labels. -/
theorem embedding_persists {γ : ℝ → ℝ → E}
    (cd : Continuous (Function.uncurry (fun t => deriv (γ t))))
    (diff : ∀ t, Differentiable ℝ (γ t)) (per₀ : Function.Periodic (γ 0) 1)
    (inj₀ : InjOn (γ 0) (Ico 0 1)) (reg₀ : ∀ u, deriv (γ 0) u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Function.Periodic (γ t) 1 →
      InjOn (γ t) (Ico 0 1) ∧ ∀ u, deriv (γ t) u ≠ 0 := by
  let S (p : ℝ × (ℝ × ℝ)) := ∫ z in (0:ℝ)..1, deriv (γ p.1) (p.2.1 + z*p.2.2)
  have cont : Continuous S := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply cd.comp (f := fun p : (ℝ × (ℝ × ℝ)) × ℝ => (p.1.1,p.1.2.1+p.2*p.1.2.2))
    fun_prop
  have sec (t u h : ℝ) : h • S (t,u,h) = γ t (u+h) - γ t u := by
    dsimp only [S]
    rw [← intervalIntegral.integral_smul]
    have d (z : ℝ) : HasDerivAt (fun z => γ t (u+z*h)) (h • deriv (γ t) (u+z*h)) z := by
      convert ((diff t _).hasDerivAt.scomp z (((hasDerivAt_id z).mul_const h).const_add u)) using 1 <;> first | rfl | simp
    have hc : Continuous (fun z : ℝ => deriv (γ t) (u+z*h)) :=
      cd.comp (show Continuous (fun z : ℝ => (t,u+z*h)) by fun_prop)
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun z _ => d z) ((hc.const_smul h).intervalIntegrable _ _)
    simpa using H
  have diag (t u : ℝ) : S (t,u,0) = deriv (γ t) u := by simp [S]
  have atZero (u h : ℝ) (hh : h ∈ Icc (0:ℝ) (1/2)) : S (0,u,h) ≠ 0 := by
    rcases hh.1.eq_or_lt with e | hp
    · subst h; rw [diag]; exact reg₀ _
    intro zero
    have H := sec 0 u h
    rw [zero,smul_zero,eq_comm,sub_eq_zero] at H
    have frac (x : ℝ) : γ 0 (Int.fract x) = γ 0 x := by
      simpa only [Int.fract,mul_one] using per₀.sub_int_mul_eq (x := x) ⌊x⌋
    have mem (x : ℝ) : Int.fract x ∈ Ico 0 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    have ef := inj₀ (mem (u+h)) (mem u) ((frac _).trans (H.trans (frac _).symm))
    unfold Int.fract at ef
    have lo : (0:ℝ) < (⌊u+h⌋:ℝ) - ⌊u⌋ := by linarith
    have hi : (⌊u+h⌋:ℝ) - ⌊u⌋ < 1 := by linarith [hh.2]
    have lo' : 0 < ⌊u+h⌋ - ⌊u⌋ := by exact_mod_cast lo
    have hi' : ⌊u+h⌋ - ⌊u⌋ < 1 := by exact_mod_cast hi
    omega
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/2)
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ {p | S p ≠ 0} := by
    rintro ⟨t,u,h⟩ ⟨ht,hu,hh⟩
    obtain rfl : t = 0 := ht
    exact atZero _ _ hh
  obtain ⟨U,_,openU,_,mU,mK,m⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) (isOpen_ne_fun cont continuous_const) sub
  filter_upwards [openU.mem_nhds (mU (mem_singleton _))] with t ht per
  have good (u h : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) (1/2)) :
      S (t,u,h) ≠ 0 := m ⟨ht,mK ⟨hu,hh⟩⟩
  have sep (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hlt : u < v) (hle : v-u ≤ 1/2) :
      γ t v ≠ γ t u := by
    intro e
    have H := sec t u (v-u)
    rw [show u+(v-u) = v by ring,e,sub_self] at H
    exact (smul_ne_zero (sub_ne_zero.mpr hlt.ne') (good u _ hu ⟨by linarith,hle⟩)) H
  constructor
  · intro u hu v hv e
    wlog huv : u ≤ v generalizing u v
    · exact (this hv hu e.symm (le_of_not_ge huv)).symm
    by_contra hn
    have lt := lt_of_le_of_ne huv hn
    by_cases h : v-u ≤ 1/2
    · exact sep u v ⟨hu.1,hu.2.le⟩ lt h e.symm
    · exact sep v (u+1) ⟨hv.1,hv.2.le⟩ (by linarith [hu.1,hv.2]) (by linarith)
        ((per u).trans e)
  · intro u
    have dp : Function.Periodic (deriv (γ t)) 1 := by
      intro z
      rw [← deriv_comp_add_const,show (fun x => γ t (x+1)) = γ t from funext per]
    have h := good (Int.fract u) 0 ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ (by constructor <;> norm_num)
    rw [diag] at h
    have e : deriv (γ t) (Int.fract u) = deriv (γ t) u := by
      simpa only [Int.fract,mul_one] using dp.sub_int_mul_eq (x := u) ⌊u⌋
    rwa [e] at h


namespace Half
abbrev P := ℝ × ℝ
def R : Set P := Ici (0:ℝ) ×ˢ univ
def L : Set P := Iic (0:ℝ) ×ˢ univ
lemma closedR : IsClosed R := isClosed_Ici.prod isClosed_univ
lemma closedL : IsClosed L := isClosed_Iic.prod isClosed_univ
lemma cover : R ∪ L = univ := by ext x; simp [R,L,le_total 0 x.1]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def join (f g : P → F) (x : P) := if 0 ≤ x.1 then f x else g x
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma onR (f g : P → F) : EqOn (join f g) f R := fun _ h => if_pos h.1
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma onL {f g : P → F} (e : ∀ x : P, x.1 = 0 → f x = g x) : EqOn (join f g) g L := by
  intro x hx; unfold join
  split_ifs with h
  · exact e x (le_antisymm hx.1 h)
  · rfl
omit [NormedSpace ℝ F] in
lemma continuous_join {f g : P → F} (cf : ContinuousOn f R) (cg : ContinuousOn g L)
    (e : ∀ x : P, x.1 = 0 → f x = g x) : Continuous (join f g) := by
  rw [← continuousOn_univ, ← cover]
  exact (cf.congr (onR ..)).union_of_isClosed (cg.congr (onL e)) closedR closedL

lemma deriv_join {f g : P → F} {df dg : P → P →L[ℝ] F}
    (d₁ : ∀ x ∈ R, HasFDerivWithinAt f (df x) R x)
    (d₂ : ∀ x ∈ L, HasFDerivWithinAt g (dg x) L x)
    (e : ∀ x : P, x.1 = 0 → f x = g x)
    (e' : ∀ x : P, x.1 = 0 → df x = dg x) (x : P) :
    HasFDerivAt (join f g) (join df dg x) x := by
  have pos (h : x ∈ R) := (d₁ x h).congr (onR f g) (onR f g h)
  have neg (h : x ∈ L) := (d₂ x h).congr (onL e) (onL e h)
  rcases lt_trichotomy x.1 0 with h|h|h
  · have m : x ∈ L := ⟨h.le,trivial⟩
    rw [onL e' m]
    exact (neg m).hasFDerivAt ((continuous_fst.tendsto x).eventually (ge_mem_nhds h) |>.mono
      (fun a ha => ⟨ha,trivial⟩))
  · have r : x ∈ R := ⟨h.ge,trivial⟩
    have l : x ∈ L := ⟨h.le,trivial⟩
    rw [onR df dg r,← hasFDerivWithinAt_univ,← cover]
    exact (pos r).union (e' x h ▸ neg l)
  · have m : x ∈ R := ⟨h.le,trivial⟩
    rw [onR df dg m]
    exact (pos m).hasFDerivAt ((continuous_fst.tendsto x).eventually (le_mem_nhds h) |>.mono
      (fun a ha => ⟨ha,trivial⟩))

def flip (k : ℝ) : P →L[ℝ] P :=
  ((-k) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma flip_apply (k : ℝ) (x : P) : flip k x = (-k*x.1,x.2) := rfl
lemma flip_maps {k : ℝ} (hk : 0 ≤ k) : MapsTo (flip k) L R := by
  intro x hx; exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk) hx.1,trivial⟩
lemma flip_boundary {x : P} (hx : x.1 = 0) (k : ℝ) : flip k x = x := by
  ext <;> simp [flip_apply,hx]

def sum3 (a b c : F) := (6:ℝ) • a - (8:ℝ) • b + (3:ℝ) • c
lemma sum_same (v : F) : sum3 v v v = v := by unfold sum3; module
lemma sum_cont {f g h : P → F} {s : Set P}
    (cf : ContinuousOn f s) (cg : ContinuousOn g s) (ch : ContinuousOn h s) :
    ContinuousOn (fun x => sum3 (f x) (g x) (h x)) s :=
  ((cf.const_smul (6:ℝ)).sub (cg.const_smul (8:ℝ))).add (ch.const_smul (3:ℝ))
lemma sum_deriv {f g h : P → F} {a b c : P →L[ℝ] F} {x : P} {s : Set P}
    (hf : HasFDerivWithinAt f a s x) (hg : HasFDerivWithinAt g b s x) (hh : HasFDerivWithinAt h c s x) :
    HasFDerivWithinAt (fun y => sum3 (f y) (g y) (h y)) (sum3 a b c) s x :=
  ((hf.const_smul (6:ℝ)).sub (hg.const_smul (8:ℝ))).add (hh.const_smul (3:ℝ))

def compRight (A : P →L[ℝ] P) : (P →L[ℝ] F) →L[ℝ] (P →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ P P F).flip A

lemma sum_first (B : P →L[ℝ] F) :
    sum3 (B.comp (flip 1)) (B.comp (flip 2)) (B.comp (flip 3)) = B := by
  apply ContinuousLinearMap.ext
  intro v
  change (6:ℝ) • B (flip 1 v) - (8:ℝ) • B (flip 2 v) + (3:ℝ) • B (flip 3 v) = B v
  rw [← map_smul B,← map_smul B,← map_smul B,← map_sub B,← map_add B]
  congr 1
  ext <;> simp [flip_apply] <;> ring

lemma sum_second (B : P →L[ℝ] (P →L[ℝ] F)) :
    sum3 (((compRight (flip 1)).comp B).comp (flip 1))
         (((compRight (flip 2)).comp B).comp (flip 2))
         (((compRight (flip 3)).comp B).comp (flip 3)) = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change (6:ℝ) • B (flip 1 v) (flip 1 w) - (8:ℝ) • B (flip 2 v) (flip 2 w) +
    (3:ℝ) • B (flip 3 v) (flip 3 w) = B v w
  have split (p : P) (k : ℝ) : flip k p = (-k) • (p.1,0) + (0,p.2) := by
    ext <;> simp [flip_apply]
  have plain (p : P) : p = (p.1,0) + (0,p.2) := by ext <;> simp
  simp only [split,map_add,map_smul,add_apply,smul_apply]
  conv_rhs => rw [plain v,plain w]; simp only [map_add,add_apply]
  module

/-- Second-order reflection across the initial-time boundary. -/
theorem extend_two {f : P → F} (c : ContDiffOn ℝ 2 f R) :
    ∃ G : P → F, ContDiff ℝ 2 G ∧ EqOn G f R := by
  let df := fderivWithin ℝ f R
  let ddf := fderivWithin ℝ df R
  have uniq : UniqueDiffOn ℝ R := (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have cd : ContDiffOn ℝ 1 df R := c.fderivWithin uniq (by norm_num)
  have cdd : ContinuousOn ddf R := cd.continuousOn_fderivWithin uniq (by norm_num)
  have df₁ (x) (hx : x ∈ R) : HasFDerivWithinAt f (df x) R x :=
    (c.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have df₂ (x) (hx : x ∈ R) : HasFDerivWithinAt df (ddf x) R x :=
    (cd.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  let g (k : ℝ) (x : P) := f (flip k x)
  let a (k : ℝ) (x : P) := (df (flip k x)).comp (flip k)
  let b (k : ℝ) (x : P) := ((compRight (flip k)).comp (ddf (flip k x))).comp (flip k)
  have d₁ {k : ℝ} (hk : 0 ≤ k) (x) (hx : x ∈ L) :
      HasFDerivWithinAt (g k) (a k x) L x :=
    (df₁ _ (flip_maps hk hx)).comp x (flip k).hasFDerivAt.hasFDerivWithinAt (flip_maps hk)
  have d₂ {k : ℝ} (hk : 0 ≤ k) (x) (hx : x ∈ L) :
      HasFDerivWithinAt (a k) (b k x) L x :=
    (((compRight (F := F) (flip k)).hasFDerivAt.comp_hasFDerivWithinAt _
      (df₂ _ (flip_maps hk hx))).comp x (flip k).hasFDerivAt.hasFDerivWithinAt (flip_maps hk))
  have cb {k : ℝ} (hk : 0 ≤ k) : ContinuousOn (b k) L := by
    let A := compRight (F := F) (flip k)
    change ContinuousOn (fun x => (compRight (flip k)) (A.comp (ddf (flip k x)))) L
    exact (compRight _).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ P (P →L[ℝ] F) (P →L[ℝ] F)) A).continuous.comp_continuousOn
        (cdd.comp (flip k).continuous.continuousOn (flip_maps hk)))
  let sum (v : ℝ → P → F) (x : P) := sum3 (v 1 x) (v 2 x) (v 3 x)
  let g₁ (x : P) := sum3 (a 1 x) (a 2 x) (a 3 x)
  let g₂ (x : P) := sum3 (b 1 x) (b 2 x) (b 3 x)
  have e₀ (x : P) (hx : x.1 = 0) : f x = sum g x := by simp [sum,g,flip_boundary hx,sum_same]
  have e₁ (x : P) (hx : x.1 = 0) : df x = g₁ x := by simp [g₁,a,flip_boundary hx,sum_first]
  have e₂ (x : P) (hx : x.1 = 0) : ddf x = g₂ x := by simp [g₂,b,flip_boundary hx,sum_second]
  have D₁ := deriv_join df₁ (fun x hx => sum_deriv (d₁ (k := 1) (by norm_num) x hx)
    (d₁ (k := 2) (by norm_num) x hx) (d₁ (k := 3) (by norm_num) x hx)) e₀ e₁
  have D₂ := deriv_join df₂ (fun x hx => sum_deriv (d₂ (k := 1) (by norm_num) x hx)
    (d₂ (k := 2) (by norm_num) x hx) (d₂ (k := 3) (by norm_num) x hx)) e₁ e₂
  have C₂ : Continuous (join ddf g₂) := continuous_join cdd
    (sum_cont (cb (k := 1) (by norm_num)) (cb (k := 2) (by norm_num)) (cb (k := 3) (by norm_num))) e₂
  refine ⟨join f (sum g),?_,onR ..⟩
  apply (contDiff_succ_iff_fderiv (n := 1)).2
  refine ⟨fun x => (D₁ x).differentiableAt,by norm_num,?_⟩
  rw [show fderiv ℝ (join f (sum g)) = join df g₁ from funext (fun x => (D₁ x).fderiv)]
  apply (contDiff_succ_iff_fderiv (n := 0)).2
  refine ⟨fun x => (D₂ x).differentiableAt,by norm_num,?_⟩
  rw [show fderiv ℝ (join df g₁) = join ddf g₂ from funext (fun x => (D₂ x).fderiv)]
  exact contDiff_zero.mpr C₂

end Half

/-- A periodic solution C² up to the initial time suffices. The small-time embedding
conditions follow from the initial immersion and injectivity. -/
theorem flow_of_local_evolution {T : ℝ} {X : ℝ → ℝ → E} (hT : 0 < T)
    (smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry X) (Ioo 0 T ×ˢ univ))
    (localC : ContDiffOn ℝ 2 (Function.uncurry X) (Ico 0 T ×ˢ univ))
    (init : X 0 = ovalParam)
    (period : ∀ t ∈ Ioo 0 T, Function.Periodic (X t) 1)
    (law : ∀ t ∈ Ioo 0 T, ∀ u, deriv (fun s => X s u) t = curvatureVector (X t) u) :
    ∃ (d : ℝ) (γ : ℝ → ℝ → E), 0 < d ∧ IsFlow d γ ∧
      ContDiff ℝ 2 (Function.uncurry γ) ∧ γ 0 = ovalParam := by
  let b : ContDiffBump (0:ℝ) := ⟨T/4,T/2,by linarith,by linarith⟩
  let τ (t : ℝ) := b t * t
  have ct : ContDiff ℝ 2 τ := b.contDiff.mul contDiff_id
  have rangeτ (t : ℝ) : τ t ∈ Ioo (-T) T := by
    by_cases h : b t = 0
    · simp [τ,h,hT]
    have m : t ∈ Function.support (b : ℝ → ℝ) := h
    rw [b.support_eq,mem_ball,Real.dist_eq,sub_zero] at m
    change |t| < T/2 at m
    apply abs_lt.mp
    calc |τ t| = b t * |t| := by dsimp only [τ]; rw [abs_mul,abs_of_nonneg b.nonneg]
         _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right b.le_one (abs_nonneg _)
         _ < T := by linarith
  have same {t : ℝ} (ht : t ∈ Ioo (-(T/4)) (T/4)) : τ t = t := by
    have m : t ∈ closedBall (0:ℝ) b.rIn := by
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      exact (abs_lt.mpr ht).le
    simp [τ,b.one_of_mem_closedBall m]
  have cl : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => X (τ p.1) p.2) Half.R :=
    localC.comp ((ct.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp => ⟨⟨mul_nonneg b.nonneg hp.1,(rangeτ _).2⟩,trivial⟩)
  obtain ⟨G,cG,agrees⟩ := Half.extend_two cl
  let γ (t u : ℝ) := G (t,u)
  have cg : ContDiff ℝ 2 (Function.uncurry γ) := cG
  have init' : γ 0 = ovalParam := by
    funext u
    have h := agrees (x := ((0:ℝ),u)) (show ((0:ℝ),u) ∈ Half.R from ⟨by simp,trivial⟩)
    simpa [γ,τ,init] using h
  have evt := embedding_persists (γ := γ) (spatial_diff (m := 1) cg (by norm_num) (by norm_num)).continuous
    (fun t => (cg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num))
    (init' ▸ oval_periodic) (init' ▸ oval_inj) (init' ▸ oval_regular)
  obtain ⟨e,he,hm⟩ := Metric.mem_nhds_iff.mp evt
  let d := min e (T/4)
  have hd : 0 < d := lt_min he (by linarith)
  have incl {t : ℝ} (ht : t ∈ Ioo 0 d) : t ∈ Ioo 0 T := ⟨ht.1,by
    have := ht.2.trans_le (min_le_right e (T/4)); linarith⟩
  have small {t : ℝ} (ht : t ∈ Ioo 0 d) : t ∈ Ioo (-(T/4)) (T/4) :=
    ⟨by linarith [ht.1],ht.2.trans_le (min_le_right ..)⟩
  have eq {t : ℝ} (ht : t ∈ Ioo 0 d) : γ t = X t := by
    funext u
    have h := agrees (x := (t,u)) (show (t,u) ∈ Half.R from ⟨ht.1.le,trivial⟩)
    simpa [γ,same (small ht)] using h
  have per {t : ℝ} (ht : t ∈ Ioo 0 d) : Function.Periodic (γ t) 1 := eq ht ▸ period t (incl ht)
  have emb {t : ℝ} (ht : t ∈ Ioo 0 d) := hm (show t ∈ ball (0:ℝ) e by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left ..)) (per ht)
  refine ⟨d,γ,hd,⟨?_,fun _ ht => per ht,fun _ ht => (emb ht).1,fun _ ht => (emb ht).2,?_⟩,cg,init'⟩
  · exact (smooth.mono (fun x hx => ⟨incl hx.1,hx.2⟩)).congr (fun x hx => congrFun (eq hx.1) x.2)
  · intro t ht u
    have near : (fun s => γ s u) =ᶠ[𝓝 t] fun s => X s u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using congrFun (eq hs) u
    rw [near.deriv_eq,eq ht]
    exact law t (incl ht) u

end
end

noncomputable section
open scoped ContDiff
namespace OvalStart
def speed (u : ℝ) := ‖deriv ovalParam u‖
lemma speed_pos (u : ℝ) : 0 < speed u := norm_pos_iff.mpr (oval_regular u)
lemma speed_smooth : ContDiff ℝ ∞ speed := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  exact (contDiff_infty_iff_deriv.mp oval_smooth).2.contDiffAt.norm ℝ (oval_regular u)
lemma periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {p : ℝ}
    (h : Function.Periodic f p) : Function.Periodic (deriv f) p := by
  intro u
  rw [← deriv_comp_add_const, show (fun x => f (x+p)) = f from funext h]
lemma speed_periodic : Function.Periodic speed 1 := fun u => congrArg norm (periodic_deriv oval_periodic u)
def length := ∫ u in (0:ℝ)..1, speed u
def v₀ := length / (2 * π)
def label (u : ℝ) := (∫ s in (0:ℝ)..u, speed s) / v₀
lemma length_pos : 0 < length := by
  exact intervalIntegral.integral_pos (by norm_num) speed_smooth.continuous.continuousOn
    (fun x _ => (speed_pos x).le) ⟨0,by norm_num,speed_pos 0⟩
lemma v₀_pos : 0 < v₀ := div_pos length_pos (by positivity)
lemma label_deriv (u : ℝ) : HasDerivAt label (speed u / v₀) u := by
  exact (intervalIntegral.integral_hasDerivAt_right (speed_smooth.continuous.intervalIntegrable _ _)
    speed_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    speed_smooth.continuous.continuousAt).div_const _
lemma label_smooth : ContDiff ℝ ∞ label := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (label_deriv u).differentiableAt, ?_⟩
  rw [show deriv label = _ from funext (fun u => (label_deriv u).deriv)]
  exact speed_smooth.div_const _
lemma label_shift (u : ℝ) : label (u+1) = label u + 2*π := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (speed_smooth.continuous.intervalIntegrable 0 u)
    (speed_smooth.continuous.intervalIntegrable u (u+1))
  rw [speed_periodic.intervalIntegral_add_eq u 0, zero_add] at h
  unfold label
  rw [← h,add_div]
  congr 1
  change length / (length / (2*π)) = 2*π
  field_simp [length_pos.ne']
lemma label_mono : StrictMono label := strictMono_of_deriv_pos fun u => by
  rw [(label_deriv u).deriv]; exact div_pos (speed_pos u) v₀_pos
lemma label_integer (k : ℤ) : label k = k * (2*π) := by
  have p : Function.Periodic (fun u => label u - u * (2*π)) 1 := by
    intro u; dsimp only; rw [label_shift]; ring
  have h := p.zsmul k (0:ℝ)
  apply sub_eq_zero.mp
  simpa [label, zsmul_eq_mul] using h
lemma label_onto : Function.Surjective label := by
  intro x
  let k := ⌊x / (2*π)⌋
  have a : (k:ℝ) * (2*π) ≤ x := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
  have b : x < ((k:ℝ)+1) * (2*π) := (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (k:ℝ) ≤ ((k+1:ℤ):ℝ) by push_cast; linarith)
    label_smooth.continuous.continuousOn (show x ∈ Icc (label k) (label (k+1:ℤ)) by
      rw [label_integer,label_integer]; push_cast; exact ⟨a,b.le⟩)
  exact ⟨u,hu⟩
def arcHomeo := (label_mono.orderIsoOfSurjective label label_onto).toHomeomorph
def invLabel := arcHomeo.symm
lemma inv_smooth : ContDiff ℝ ∞ (invLabel : ℝ → ℝ) :=
  arcHomeo.contDiff_symm_deriv (fun u => (div_pos (speed_pos u) v₀_pos).ne') label_deriv label_smooth
lemma inv_shift (x : ℝ) : invLabel (x+2*π) = invLabel x + 1 := by
  apply arcHomeo.injective
  change arcHomeo (arcHomeo.symm _) = label (invLabel x + 1)
  rw [arcHomeo.apply_symm_apply,label_shift]
  exact congrArg (· + 2*π) (arcHomeo.apply_symm_apply x).symm
lemma inv_deriv (x : ℝ) : HasDerivAt (invLabel : ℝ → ℝ) (v₀ / speed (invLabel x)) x := by
  have h := HasDerivAt.of_local_left_inverse (g := (invLabel : ℝ → ℝ)) inv_smooth.continuous.continuousAt
    (label_deriv (invLabel x)) (div_ne_zero (speed_pos _).ne' v₀_pos.ne')
    (Filter.Eventually.of_forall arcHomeo.apply_symm_apply)
  simpa only [inv_div] using h
def Z (x : ℝ) := ovalParam (invLabel x)
lemma Z_smooth : ContDiff ℝ ∞ Z := oval_smooth.comp inv_smooth
lemma Z_periodic : Function.Periodic Z (2*π) := by
  intro x; unfold Z; rw [inv_shift,oval_periodic]
lemma Z_label (u : ℝ) : Z (label u) = ovalParam u :=
  congrArg ovalParam (arcHomeo.symm_apply_apply u)
lemma Z_speed (x : ℝ) : ‖deriv Z x‖ = v₀ := by
  have h := ((oval_smooth.differentiable (by simp) _).hasDerivAt.scomp x (inv_deriv x)).deriv
  change ‖deriv (ovalParam ∘ (invLabel : ℝ → ℝ)) x‖ = _
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos v₀_pos (speed_pos _))]
  change v₀ / speed _ * speed _ = v₀
  field_simp [(speed_pos _).ne']
def U (x : ℝ) := v₀⁻¹ • deriv Z x
lemma U_smooth : ContDiff ℝ ∞ U := (contDiff_const (c := v₀⁻¹)).smul (contDiff_infty_iff_deriv.mp Z_smooth).2
lemma U_periodic : Function.Periodic U (2*π) := fun x => congrArg (v₀⁻¹ • ·) (periodic_deriv Z_periodic x)
lemma U_unit (x : ℝ) : ‖U x‖ = 1 := by
  rw [U,norm_smul,Z_speed,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr v₀_pos),inv_mul_cancel₀ v₀_pos.ne']
def q₀ (x : ℝ) := U x 0 * deriv U x 1 - U x 1 * deriv U x 0
lemma q₀_smooth : ContDiff ℝ ∞ q₀ := by
  have h (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp U_smooth
  have g (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (contDiff_infty_iff_deriv.mp U_smooth).2
  exact ((h 0).mul (g 1)).sub ((h 1).mul (g 0))
lemma q₀_periodic : Function.Periodic q₀ (2*π) := by
  intro x; unfold q₀; rw [U_periodic x,periodic_deriv U_periodic x]
end OvalStart
end
end OMA.P513382
namespace OMA.P513382.OvalFourier
noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff
abbrev P : ℝ := 2*π
lemma p_pos : 0 < P := by unfold P; positivity
local instance : Fact (0 < P) := ⟨p_pos⟩
def coeff (f : ℝ → ℂ) := fourierCoeffOn p_pos f
lemma step {f : ℝ → ℂ} (s : ContDiff ℝ ∞ f) (p : Function.Periodic f P) {n : ℤ} (hn : n ≠ 0) :
    coeff (deriv f) n = (n:ℂ)*Complex.I*coeff f n := by
  have H := fourierCoeffOn_of_hasDerivAt p_pos hn
    (fun x _ => (s.differentiable (by simp) x).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp s).2.continuous.intervalIntegrable _ _)
  have he : f P = f 0 := by simpa using p 0
  change coeff f n = _ at H
  simp only [he,sub_self,mul_zero,Complex.ofReal_zero,sub_zero,zero_sub] at H
  change coeff f n = _ * -(↑P * coeff (deriv f) n) at H
  rw [H]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  unfold P
  push_cast
  field_simp <;> ring
lemma decay (f : ℝ → ℂ) (s : ContDiff ℝ ∞ f) (p : Function.Periodic f P) (k : ℕ) :
    ∃ B : ℝ, ∀ n : ℤ, n ≠ 0 → |(n:ℝ)|^k * ‖coeff f n‖ ≤ B := by
  induction k generalizing f with
  | zero =>
    refine ⟨‖1/P‖ * (∫ x in (0:ℝ)..P, ‖f x‖), fun n _ => ?_⟩
    rw [pow_zero,one_mul,coeff,fourierCoeffOn_eq_integral,sub_zero,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (intervalIntegral.norm_integral_le_integral_norm p_pos.le).trans_eq
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
  | succ k ih =>
    have pd : Function.Periodic (deriv f) P := by
      intro x; rw [← deriv_comp_add_const,show (fun z => f (z+P)) = f from funext p]
    obtain ⟨B,h⟩ := ih (deriv f) (contDiff_infty_iff_deriv.mp s).2 pd
    refine ⟨B,fun n hn => ?_⟩
    have H := h n hn
    rw [step s p hn,norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,
      Complex.norm_real,Real.norm_eq_abs] at H
    simpa only [pow_succ,mul_assoc] using H
theorem weights (f : ℝ → ℂ) (s : ContDiff ℝ ∞ f) (p : Function.Periodic f P) (m : ℕ) :
    Summable fun n : ℤ => (1+|(n:ℝ)|)^m * ‖coeff f n‖ := by
  obtain ⟨B,h⟩ := decay f s p (m+2)
  have S := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left (2^m * B)
  apply S.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
  have ha : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have pos : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one_div,le_div_iff₀ pos,← sq_abs]
  calc (1+|(n:ℝ)|)^m * ‖coeff f n‖ * |(n:ℝ)|^2 ≤
        (2*|(n:ℝ)|)^m * ‖coeff f n‖ * |(n:ℝ)|^2 := by gcongr; linarith
    _ = 2^m * (|(n:ℝ)|^(m+2) * ‖coeff f n‖) := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h n hn) (by positivity)
def lift (f : ℝ → ℂ) (p : Function.Periodic f P) (c : Continuous f) : C(AddCircle P,ℂ) :=
  ⟨p.lift,continuous_coinduced_dom.mpr c⟩
lemma coeff_eq (f : ℝ → ℂ) (p : Function.Periodic f P) (c : Continuous f) (n : ℤ) :
    coeff f n = fourierCoeff (lift f p c) n := by
  rw [coeff,fourierCoeffOn_eq_integral,fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [fourier_coe_apply,zero_add,sub_zero]
  rfl
lemma inversion (f : ℝ → ℂ) (s : ContDiff ℝ ∞ f) (p : Function.Periodic f P) (x : ℝ) :
    (∑' n : ℤ, Complex.exp (↑((n:ℝ)*x)*Complex.I) * coeff f n) = f x := by
  have S : Summable (fourierCoeff (lift f p s.continuous)) := by
    apply Summable.of_norm
    simpa only [← coeff_eq,pow_zero,one_mul] using weights f s p 0
  have H := (has_pointwise_sum_fourier_series_of_summable S (x : AddCircle P)).tsum_eq
  refine Eq.trans (tsum_congr fun n => ?_) H
  rw [← coeff_eq,smul_eq_mul,fourier_coe_apply,mul_comm (coeff f n)]
  congr 2
  unfold P
  push_cast
  field_simp <;> ring
lemma herm (f : ℝ → ℝ) (p : Function.Periodic f P) (c : Continuous f) (n : ℤ) :
    coeff (fun x => (f x:ℂ)) (-n) = star (coeff (fun x => (f x:ℂ)) n) := by
  let g (x : ℝ) : ℂ := f x
  have pg : Function.Periodic g P := fun x => congrArg Complex.ofReal (p x)
  have cg : Continuous g := Complex.continuous_ofReal.comp c
  rw [coeff_eq g pg cg,coeff_eq g pg cg,fourierCoeff,fourierCoeff]
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    change fourier (- -n) (x:AddCircle P) * (f x:ℂ) = (starRingEnd ℂ) (fourier (-n) (x:AddCircle P) * (f x:ℂ))
    rw [fourier_neg (n := -n)]
    simp
end
end OMA.P513382.OvalFourier
namespace OMA.P513382.HeatModes
open Real Set MeasureTheory intervalIntegral
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Zero-initial-data solution operator for a single periodic heat mode. -/
def response (k : ℝ) (f : ℝ → F) (t : ℝ) : F :=
  exp (-k^2*t) • ∫ s in (0:ℝ)..t, exp (k^2*s) • f s

lemma derivative (k : ℝ) {f : ℝ → F} (cf : Continuous f) (t : ℝ) :
    HasDerivAt (response k f) (f t - k^2 • response k f t) t := by
  let g (s : ℝ) := exp (k^2*s) • f s
  have cg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul cf
  have di := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
    cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have de := (((hasDerivAt_id t).const_mul (-k^2)).exp)
  convert de.fun_smul di using 1 <;> try rfl
  change f t - k^2 • (exp (-k^2*t) • _) =
    exp (-k^2*t) • (exp (k^2*t) • f t) + _ • _
  simp only [smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul,mul_one,id_eq]
  module

omit [CompleteSpace F] in
lemma response_eq (k : ℝ) (f : ℝ → F) (t : ℝ) :
    response k f t = ∫ s in (0:ℝ)..t, exp (-k^2*(t-s)) • f s := by
  unfold response
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  change exp (-k^2*t) • exp (k^2*s) • f s = _
  rw [smul_smul,← Real.exp_add]
  congr 2
  ring

lemma bound {k t M : ℝ} {f : ℝ → F} (ht : 0 ≤ t) (cf : Continuous f)
    (hM : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ M) :
    ‖response k f t‖ ≤ (∫ s in (0:ℝ)..t, exp (-k^2*(t-s))) * M := by
  rw [response_eq,← intervalIntegral.integral_mul_const]
  have ck : Continuous (fun s : ℝ => exp (-k^2*(t-s))) := by fun_prop
  calc
    _ ≤ ∫ s in (0:ℝ)..t, ‖exp (-k^2*(t-s)) • f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ _ := intervalIntegral.integral_mono_on ht ((ck.smul cf).norm.intervalIntegrable _ _)
      ((ck.mul continuous_const).intervalIntegrable _ _) (by
        intro s hs
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM s hs) (exp_pos _).le)

lemma kernel_small {t : ℝ} (ht : 0 ≤ t) (k : ℝ) :
    (∫ s in (0:ℝ)..t, exp (-k^2*(t-s))) ≤ t := by
  have ck : Continuous (fun s : ℝ => exp (-k^2*(t-s))) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun s : ℝ => exp (-k^2*(t-s)))
    (g := fun _ => (1:ℝ)) ht (ck.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (by
      intro s hs
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sub_nonneg.mpr hs.2)))
  simpa using h

lemma kernel_mass (t k : ℝ) :
    k^2 * (∫ s in (0:ℝ)..t, exp (-k^2*(t-s))) = 1-exp (-k^2*t) := by
  rw [← intervalIntegral.integral_const_mul]
  have d (s : ℝ) : HasDerivAt (fun s => exp (-k^2*(t-s))) (k^2*exp (-k^2*(t-s))) s := by
    convert ((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-k^2)).exp) using 1 <;>
      first | rfl | (dsimp; ring)
  have hc : Continuous (fun s : ℝ => k^2 * exp (-k^2*(t-s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (hc.intervalIntegrable _ _)]
  simp

/-- Uniform-in-mode estimates, including the zero mode. -/
theorem smoothing {k t M : ℝ} {f : ℝ → F} (ht : 0 ≤ t) (cf : Continuous f)
    (hM : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ M) :
    ‖response k f t‖ ≤ t*M ∧ |k| *‖response k f t‖ ≤ √t*M ∧ k^2*‖response k f t‖ ≤ M := by
  have hm := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl,ht⟩)
  have B := bound (k := k) ht cf hM
  have A := B.trans (mul_le_mul_of_nonneg_right (kernel_small ht k) hm)
  have C := mul_le_mul_of_nonneg_left B (sq_nonneg k)
  rw [← mul_assoc,kernel_mass] at C
  have H := C.trans (show (1-exp (-k^2*t))*M ≤ M by nlinarith [mul_nonneg (exp_pos (-k^2*t)).le hm])
  refine ⟨A,?_,H⟩
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (sqrt_nonneg _) hm)).mp
  rw [mul_pow,mul_pow,sq_abs,sq_sqrt ht]
  calc k^2 * ‖response k f t‖^2 = (k^2*‖response k f t‖)*‖response k f t‖ := by ring
       _ ≤ M*(t*M) := mul_le_mul H A (norm_nonneg _) hm
       _ = t*M^2 := by ring

end
end OMA.P513382.HeatModes
namespace OMA.P513382.Wiener
open Set
noncomputable section
abbrev W (A : Type*) [NormedAddCommGroup A] := lp (fun _ : ℤ => A) 1
variable {A : Type*} [NormedRing A] [CompleteSpace A]
omit [CompleteSpace A] in
lemma one_mem {f : ℤ → A} : Memℓp f 1 ↔ Summable (fun n => ‖f n‖) := by
  simp [Memℓp]
omit [CompleteSpace A] in
lemma sum_norm (f : W A) : ∑' n, ‖f n‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal)]
  simp

def shear : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.1+p.2,p.1)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

def majorant (f g : W A) (p : ℤ × ℤ) := ‖f p.2‖ * ‖g (p.1-p.2)‖
omit [CompleteSpace A] in
lemma major_summable (f g : W A) : Summable (majorant f g) :=
  shear.summable_iff.mpr ((one_mem.mp f.2).mul_of_nonneg (one_mem.mp g.2)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
omit [CompleteSpace A] in
lemma major_sum (f g : W A) : ∑' p, majorant f g p = ‖f‖*‖g‖ := by
  rw [show (∑' p, majorant f g p) = ∑' p : ℤ × ℤ, ‖f p.1‖ * ‖g p.2‖ from
    shear.tsum_eq (fun p => ‖f p.1‖ * ‖g p.2‖)]
  have m := (one_mem.mp f.2).mul_of_nonneg (one_mem.mp g.2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [m.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right, sum_norm]

lemma row_abs (f g : W A) (n : ℤ) : Summable (fun j => ‖f j * g (n-j)‖) :=
  ((major_summable f g).prod_factor n).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le ..)
lemma row (f g : W A) (n : ℤ) : Summable (fun j => f j * g (n-j)) :=
  (row_abs f g n).of_norm

def conv (f g : W A) : W A :=
  ⟨fun n => ∑' j, f j * g (n-j), one_mem.mpr <|
    (major_summable f g).prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      (norm_tsum_le_tsum_norm (row_abs f g n)).trans <|
        (row_abs f g n).tsum_le_tsum (fun _ => norm_mul_le ..) ((major_summable f g).prod_factor n))⟩

lemma conv_norm (f g : W A) : ‖conv f g‖ ≤ ‖f‖*‖g‖ := by
  rw [← sum_norm,← major_sum, (major_summable f g).tsum_prod]
  apply (one_mem.mp (conv f g).2).tsum_le_tsum _ (major_summable f g).prod
  intro n
  exact (norm_tsum_le_tsum_norm (row_abs f g n)).trans
    ((row_abs f g n).tsum_le_tsum (fun _ => norm_mul_le ..) ((major_summable f g).prod_factor n))

lemma conv_sub_left (f g h : W A) : conv (f-g) h = conv f h - conv g h := by
  apply lp.ext; funext n
  change (∑' j, (f j-g j)*h (n-j)) = _ - _
  simp_rw [sub_mul]
  exact (row f h n).tsum_sub (row g h n)
lemma conv_sub_right (f g h : W A) : conv f (g-h) = conv f g - conv f h := by
  apply lp.ext; funext n
  change (∑' j, f j*(g (n-j)-h (n-j))) = _ - _
  simp_rw [mul_sub]
  exact (row f g n).tsum_sub (row f h n)

omit [CompleteSpace A] in
lemma bounded_mem {B : Type*} [NormedRing B] [CompleteSpace B] (f : W A)
    {g : ℤ → B} {C : ℝ} (h : ∀ n, ‖g n‖ ≤ C*‖f n‖) : Memℓp g 1 :=
  one_mem.mpr <| ((one_mem.mp f.2).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) h

def modes {B : Type*} [NormedRing B] [CompleteSpace B] (g : ℤ → A → B)
    {C : ℝ} (h : ∀ n a, ‖g n a‖ ≤ C*‖a‖) (f : W A) : W B :=
  ⟨fun n => g n (f n), bounded_mem f (fun n => h n (f n))⟩

lemma modes_bound {B : Type*} [NormedRing B] [CompleteSpace B] (g : ℤ → A → B)
    {C : ℝ} (h : ∀ n a, ‖g n a‖ ≤ C*‖a‖) (f : W A) :
    ‖modes g h f‖ ≤ C*‖f‖ := by
  rw [← sum_norm,← sum_norm f,← tsum_mul_left]
  exact (one_mem.mp (modes g h f).2).tsum_le_tsum (fun n => h n (f n)) ((one_mem.mp f.2).mul_left C)

lemma modes_sub {B : Type*} [NormedRing B] [CompleteSpace B] (g : ℤ → A → B)
    {C : ℝ} (h : ∀ n a, ‖g n a‖ ≤ C*‖a‖) (hs : ∀ n a b, g n (a-b) = g n a - g n b)
    (f f' : W A) : modes g h (f-f') = modes g h f - modes g h f' := by
  apply lp.ext; funext n
  exact hs n (f n) (f' n)

abbrev Signal (T : ℝ) := C(Icc (0:ℝ) T,ℂ)

def primMode {T : ℝ} (n : ℤ) (f : Signal T) : Signal T :=
  ((n:ℂ)*Complex.I)⁻¹ • f
lemma prim_bound {T : ℝ} (n : ℤ) (f : Signal T) : ‖primMode n f‖ ≤ 1*‖f‖ := by
  rw [primMode,norm_smul,norm_inv,norm_mul,Complex.norm_I,mul_one,one_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases hn : n = 0
  · simp [hn]
  · have H : (1:ℝ) ≤ ‖(n:ℂ)‖ := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hn
    exact inv_le_one_of_one_le₀ H

def primitive {T : ℝ} := modes (@primMode T) prim_bound
lemma primitive_sub {T : ℝ} (f g : W (Signal T)) :
    primitive (f-g) = primitive f - primitive g :=
  modes_sub _ _ (fun _ _ _ => smul_sub ..) _ _
lemma primitive_bound {T : ℝ} (f : W (Signal T)) : ‖primitive f‖ ≤ ‖f‖ := by
  simpa only [primitive,one_mul] using modes_bound (@primMode T) prim_bound f
open OMA.P513382.HeatModes

def prolong {T : ℝ} (hT : 0 ≤ T) (f : Signal T) (s : ℝ) : ℂ :=
  f (projIcc 0 T hT s)
lemma prolong_cont {T : ℝ} (hT : 0 ≤ T) (f : Signal T) : Continuous (prolong hT f) :=
  f.continuous.comp continuous_projIcc

def heatDerivMode {T : ℝ} (hT : 0 ≤ T) (n : ℤ) (f : Signal T) : Signal T where
  toFun t := ((n:ℂ)*Complex.I)*response (n:ℝ) (prolong hT f) t
  continuous_toFun := continuous_const.mul ((continuous_iff_continuousAt.mpr
    (fun s => (derivative (n:ℝ) (prolong_cont hT f) s).continuousAt)).comp continuous_subtype_val)

lemma heatDeriv_bound {T : ℝ} (hT : 0 ≤ T) (n : ℤ) (f : Signal T) :
    ‖heatDerivMode hT n f‖ ≤ Real.sqrt T * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have B := (smoothing (k := (n:ℝ)) t.2.1 (prolong_cont hT f)
    (fun _ _ => f.norm_coe_le_norm _)).2.1
  change ‖((n:ℂ)*Complex.I)*response (n:ℝ) (prolong hT f) t‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact B.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t.2.2) (norm_nonneg _))

lemma response_sub (k : ℝ) {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) (t : ℝ) :
    response k (f-g) t = response k f t - response k g t := by
  unfold response
  simp only [Pi.sub_apply,smul_sub]
  have ck : Continuous (fun s : ℝ => Real.exp (k^2*s)) := by fun_prop
  rw [intervalIntegral.integral_sub (f := fun s => Real.exp (k^2*s) • f s)
    (g := fun s => Real.exp (k^2*s) • g s) ((ck.smul cf).intervalIntegrable _ _)
    ((ck.smul cg).intervalIntegrable _ _),smul_sub]

def heatDeriv {T : ℝ} (hT : 0 ≤ T) := modes (heatDerivMode hT) (heatDeriv_bound hT)
lemma heatDeriv_sub {T : ℝ} (hT : 0 ≤ T) (f g : W (Signal T)) :
    heatDeriv hT (f-g) = heatDeriv hT f - heatDeriv hT g := by
  apply modes_sub
  intro n a b
  ext1 t
  change _ * response (n:ℝ) (prolong hT a - prolong hT b) t = _ * _ - _ * _
  rw [response_sub _ (prolong_cont ..) (prolong_cont ..),mul_sub]

def initialMode (T : ℝ) (n : ℤ) (z : ℂ) : Signal T where
  toFun t := Real.exp (-(n:ℝ)^2*t) • z
  continuous_toFun := by fun_prop

lemma initial_bound (T : ℝ) (n : ℤ) (z : ℂ) : ‖initialMode T n z‖ ≤ 1*‖z‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖Real.exp (-(n:ℝ)^2*t) • z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) t.2.1)) (norm_nonneg _)
def initial (T : ℝ) := modes (initialMode T) (initial_bound T)

def flux {T : ℝ} (q : W (Signal T)) := conv (primitive (conv q q)) q

lemma flux_norm {T R : ℝ} {q : W (Signal T)} (h : ‖q‖ ≤ R) : ‖flux q‖ ≤ R^3 := by
  have r := (norm_nonneg q).trans h
  have s := (primitive_bound (conv q q)).trans ((conv_norm q q).trans <|
    mul_le_mul h h (norm_nonneg _) r)
  calc ‖flux q‖ ≤ _ := conv_norm _ _
       _ ≤ (R*R)*R := mul_le_mul s h (norm_nonneg _) (mul_nonneg r r)
       _ = _ := by ring

lemma flux_lip {T R : ℝ} {p q : W (Signal T)} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    ‖flux p - flux q‖ ≤ 3*R^2*‖p-q‖ := by
  have hr := (norm_nonneg p).trans hp
  have conv_diff (a a' b b' : W (Signal T)) :
      conv a b - conv a' b' = conv a (b-b') + conv (a-a') b' := by
    rw [conv_sub_right,conv_sub_left]; abel
  have hsq : ‖conv p p - conv q q‖ ≤ 2*R*‖p-q‖ := by
    rw [conv_diff]
    apply (norm_add_le ..).trans
    have H := (conv_norm p (p-q)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have K := (conv_norm (p-q) q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    linarith only [H,K, mul_comm ‖p-q‖ R]
  have hA := (primitive_bound (conv p p)).trans ((conv_norm p p).trans (mul_le_mul hp hp (norm_nonneg _) hr))
  unfold flux
  rw [conv_diff,← primitive_sub]
  apply (norm_add_le ..).trans
  have H := (conv_norm (primitive (conv p p)) (p-q)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have K := (conv_norm (primitive (conv p p - conv q q)) q).trans
    (mul_le_mul ((primitive_bound _).trans hsq) hq (norm_nonneg _) (by positivity))
  linarith only [H,K, show R*R*‖p-q‖ + 2*R*‖p-q‖*R = 3*R^2*‖p-q‖ by ring]

def Hermitian {T : ℝ} (f : W (Signal T)) := ∀ n t, (f (-n)) t = star ((f n) t)

lemma conv_apply {T : ℝ} (f g : W (Signal T)) (n : ℤ) (t : Icc (0:ℝ) T) :
    conv f g n t = ∑' j, f j t * g (n-j) t := by
  let e := ContinuousMap.evalCLM ℂ t (M := ℂ)
  exact e.map_tsum (row f g n)
lemma herm_conv {T : ℝ} {a b : W (Signal T)} (ha : Hermitian a) (hb : Hermitian b) :
    Hermitian (conv a b) := by
  intro n t
  rw [conv_apply,conv_apply]
  have reindex := (Equiv.neg ℤ).tsum_eq (fun j => a j t * b (-n-j) t)
  rw [← reindex]
  let e := ContinuousMap.evalCLM ℂ t (M := ℂ)
  have ss : Summable (fun j => a j t * b (n-j) t) := e.summable (row a b n)
  rw [show star (∑' j, a j t*b (n-j) t) = _ from Complex.conjCLE.toContinuousLinearMap.map_tsum ss]
  apply tsum_congr; intro j
  change a (-j) t * b (-n-(-j)) t = star (a j t * b (n-j) t)
  rw [show -n-(-j) = -(n-j) by omega,ha,hb,star_mul]; ring
lemma herm_prim {T : ℝ} {a : W (Signal T)} (ha : Hermitian a) : Hermitian (primitive a) := by
  intro n t
  change ((↑(-n):ℂ)*Complex.I)⁻¹ * a (-n) t = star (((n:ℂ)*Complex.I)⁻¹ * a n t)
  rw [ha]; simp [mul_comm]
lemma herm_initial {a : W ℂ} (ha : ∀ n, a (-n) = star (a n)) (T : ℝ) : Hermitian (initial T a) := by
  intro n t
  change Real.exp (-(↑(-n):ℝ)^2*t) • a (-n) = star (Real.exp (-(n:ℝ)^2*t) • a n)
  rw [ha,Int.cast_neg,neg_sq]
  exact (Complex.conjCLE.toContinuousLinearMap.map_smul _ _).symm
lemma herm_heat {T : ℝ} (hT : 0 ≤ T) {a : W (Signal T)} (ha : Hermitian a) :
    Hermitian (heatDeriv hT a) := by
  intro n t
  let f := prolong hT (a n)
  have he : prolong hT (a (-n)) = (Complex.conjCLE ∘ f) := funext (fun z => ha n _)
  have conjR : response (n:ℝ) (Complex.conjCLE ∘ f) t = star (response (n:ℝ) f t) := by
    unfold response
    have hc : Continuous (fun s : ℝ => Real.exp ((n:ℝ)^2*s) • f s) :=
      (show Continuous (fun s : ℝ => Real.exp ((n:ℝ)^2*s)) by fun_prop).smul (prolong_cont ..)
    have H := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    change _ = Complex.conjCLE.toContinuousLinearMap (_ • _)
    rw [map_smul]
    congr 1
    rw [← H]
    apply intervalIntegral.integral_congr; intro x _
    exact (Complex.conjCLE.toContinuousLinearMap.map_smul _ _).symm
  change (↑(-n):ℂ)*Complex.I*response (↑(-n):ℝ) (prolong hT (a (-n))) t =
    star ((n:ℂ)*Complex.I*response (n:ℝ) f t)
  rw [he,Int.cast_neg,Int.cast_neg,show response (-(n:ℝ)) = response (n:ℝ) by
    funext g s; simp [response], conjR]
  simp [mul_comm,mul_left_comm,mul_assoc]

/-- Short-time existence for the integral equation for turning per unit of
normalized arclength: q_t = q_xx + (q * primitive(q² - mean(q²)))_x.
The spatial period here is 2π. -/
theorem exists_mild_turning (q₀ : W ℂ) :
    ∃ (T : ℝ) (hT : 0 < T) (q : W (Signal T)),
      q = initial T q₀ + heatDeriv hT.le (flux q) ∧ ((∀ n, q₀ (-n) = star (q₀ n)) → Hermitian q) := by
  let R := 2*‖q₀‖ + 1
  have hr : 0 < R := by dsimp [R]; positivity
  let T := (1/(8*R^2))^2
  have ht : 0 < T := by dsimp [T]; positivity
  have hs : Real.sqrt T = 1/(8*R^2) := Real.sqrt_sq (by positivity)
  have size : Real.sqrt T * R^3 = R/8 := by rw [hs]; field_simp
  have lip : Real.sqrt T * (3*R^2) = 3/8 := by rw [hs]; field_simp
  let D := Metric.closedBall (0 : W (Signal T)) R
  let S (q : W (Signal T)) := initial T q₀ + heatDeriv ht.le (flux q)
  have bound (g : W (Signal T)) : ‖heatDeriv ht.le g‖ ≤ Real.sqrt T*‖g‖ :=
    modes_bound _ _ _
  have mem (q : D) : ‖(q : W (Signal T))‖ ≤ R := by
    have h := q.property
    change dist q.val 0 ≤ R at h
    rwa [dist_zero_right] at h
  have maps (q : D) : S q ∈ D := by
    change dist _ 0 ≤ R
    rw [dist_zero_right]
    apply (norm_add_le ..).trans
    have a : ‖initial T q₀‖ ≤ ‖q₀‖ := by simpa [initial] using modes_bound _ (initial_bound T) q₀
    have b := (bound (flux q.val)).trans (mul_le_mul_of_nonneg_left (flux_norm (mem q)) (Real.sqrt_nonneg _))
    rw [size] at b
    dsimp [R] at *
    linarith [norm_nonneg q₀]
  let S' (q : D) : D := ⟨S q,maps q⟩
  have contr : ContractingWith (1/2 : NNReal) S' := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    change dist (S p) (S q) ≤ _*dist (p : W (Signal T)) q
    simp only [S,dist_eq_norm,add_sub_add_left_eq_sub,← heatDeriv_sub,NNReal.coe_div,
      NNReal.coe_one,NNReal.coe_ofNat]
    have H := (bound (flux p.val-flux q.val)).trans
      (mul_le_mul_of_nonneg_left (flux_lip (mem p) (mem q)) (Real.sqrt_nonneg _))
    rw [← mul_assoc,lip] at H
    linarith [norm_nonneg (p.val-q.val)]
  let : Nonempty D := ⟨⟨0,Metric.mem_closedBall_self hr.le⟩⟩
  let : CompleteSpace D := Metric.isClosed_closedBall.completeSpace_coe
  let q := contr.fixedPoint S'
  refine ⟨T,ht,q.val,(congrArg Subtype.val (contr.fixedPoint_isFixedPt (f := S'))).symm,?_⟩
  intro hi
  let z : D := ⟨0,Metric.mem_closedBall_self hr.le⟩
  have inv : ∀ k : ℕ, Hermitian ((S'^[k] z).val) := by
    intro k; induction k with
    | zero => intro n t; simp [z]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro n t
      have hh := herm_heat ht.le (herm_conv (herm_prim (herm_conv ih ih)) ih) n t
      exact (congrArg₂ (·+·) (herm_initial hi T n t) hh).trans (star_add ..).symm
  intro n t
  let ev (j : ℤ) := (ContinuousMap.evalCLM ℂ (M := ℂ) t).comp
    (lp.evalCLM ℂ (fun _ : ℤ => Signal T) 1 j)
  have lim (j : ℤ) := (((ev j).continuous.comp continuous_subtype_val).tendsto q).comp
    (contr.tendsto_iterate_fixedPoint z)
  exact tendsto_nhds_unique_of_eventuallyEq (lim (-n))
    (Complex.continuous_conj.continuousAt.tendsto.comp (lim n)) (Filter.Eventually.of_forall (fun k => inv k n t))

def wt (m : ℕ) (n : ℤ) := (1+|(n:ℝ)|)^m
def weighted {B : Type*} [NormedRing B] (m : ℕ) (f : W B) := Summable (fun n => wt m n * ‖f n‖)
lemma wt_nonneg (m : ℕ) (n : ℤ) : 0 ≤ wt m n := by unfold wt; positivity
lemma wt_submul (m : ℕ) (n j : ℤ) : wt m n ≤ wt m j * wt m (n-j) := by
  unfold wt
  rw [← mul_pow,Int.cast_sub]
  apply pow_le_pow_left₀ (by positivity)
  have h := abs_add_le (j:ℝ) ((n:ℝ)-j)
  rw [add_sub_cancel] at h
  nlinarith [mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg ((n:ℝ)-j))]
lemma weighted_conv {m : ℕ} {f g : W A} (hf : weighted m f) (hg : weighted m g) :
    weighted m (conv f g) := by
  let B (p : ℤ × ℤ) := (wt m p.2 * ‖f p.2‖) * (wt m (p.1-p.2) * ‖g (p.1-p.2)‖)
  have H : Summable B := shear.summable_iff.mpr (hf.mul_of_nonneg hg
    (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
    (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _)))
  apply H.prod.of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
  intro n
  calc wt m n * ‖conv f g n‖ ≤ wt m n * ∑' j, ‖f j * g (n-j)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (row_abs f g n)) (wt_nonneg ..)
       _ = ∑' j, wt m n * ‖f j * g (n-j)‖ := (tsum_mul_left ..).symm
       _ ≤ _ := ((row_abs f g n).mul_left (wt m n)).tsum_le_tsum (fun j => by
          exact (mul_le_mul (wt_submul ..) (norm_mul_le ..) (norm_nonneg _)
            (mul_nonneg (wt_nonneg ..) (wt_nonneg ..))).trans_eq (by dsimp [B]; ring)) (H.prod_factor n)

lemma weighted_flux {m : ℕ} {T : ℝ} {q : W (Signal T)} (h : weighted m q) : weighted m (flux q) := by
  apply weighted_conv _ h
  apply (weighted_conv h h).of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
  intro n
  exact mul_le_mul_of_nonneg_left ((prim_bound n ((conv q q) n)).trans_eq (one_mul _)) (wt_nonneg ..)

lemma heat_mode_gain {T : ℝ} (hT : 0 ≤ T) (n : ℤ) (f : Signal T) :
    (1+|(n:ℝ)|) * ‖heatDerivMode hT n f‖ ≤ (1+Real.sqrt T) * ‖f‖ := by
  have B : |(n:ℝ)| * ‖heatDerivMode hT n f‖ ≤ ‖f‖ := by
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    apply (le_div_iff₀' hn').mp
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    apply (le_div_iff₀' hn').mpr
    have d := (smoothing (k := (n:ℝ)) t.2.1 (prolong_cont hT f)
      (fun _ _ => f.norm_coe_le_norm _)).2.2
    change |(n:ℝ)| * ‖((n:ℂ)*Complex.I)*response (n:ℝ) (prolong hT f) t‖ ≤ _
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
      ← mul_assoc,← sq,sq_abs]
    exact d
  linarith [heatDeriv_bound hT n f]

/-- Every polynomial spatial Fourier weight propagates on the same lifespan.
The forcing gains one derivative after the spatial multiplier in the equation. -/
theorem mild_weighted {T : ℝ} {hT : 0 ≤ T} {q₀ : W ℂ} {q : W (Signal T)}
    (eq : q = initial T q₀ + heatDeriv hT (flux q)) (init : ∀ m, weighted m q₀) :
    ∀ m, weighted m q := by
  intro m
  induction m with
  | zero => simpa [weighted,wt] using one_mem.mp q.2
  | succ m ih =>
    have h := (init (m+1)).add ((weighted_flux ih).mul_left (1+Real.sqrt T))
    apply h.of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
    intro n
    have hn := congrArg (fun z : W (Signal T) => z n) eq
    change q n = initialMode T n (q₀ n) + heatDerivMode hT n ((flux q) n) at hn
    rw [hn]
    have x := mul_le_mul_of_nonneg_left (norm_add_le (initialMode T n (q₀ n))
      (heatDerivMode hT n ((flux q) n))) (wt_nonneg (m+1) n)
    have y := mul_le_mul_of_nonneg_left (initial_bound T n (q₀ n)) (wt_nonneg (m+1) n)
    have z := mul_le_mul_of_nonneg_left (heat_mode_gain hT n ((flux q) n)) (wt_nonneg m n)
    change wt (m+1) n * _ ≤ wt (m+1) n * ‖q₀ n‖ + (1+Real.sqrt T) * (wt m n * ‖flux q n‖)
    rw [show wt (m+1) n = wt m n * (1+|(n:ℝ)|) by simp [wt,pow_succ]] at *
    linarith only [x,y,z]

lemma coeff_initial {T : ℝ} {hT : 0 ≤ T} {q₀ : W ℂ} {q : W (Signal T)}
    (eq : q = initial T q₀ + heatDeriv hT (flux q)) (n : ℤ) :
    q n ⟨0,le_rfl,hT⟩ = q₀ n := by
  have H := congrArg (fun r : W (Signal T) => r n ⟨0,le_rfl,hT⟩) eq
  change _ = Real.exp (-(n:ℝ)^2*0) • q₀ n + _ * response (n:ℝ) _ 0 at H
  simpa [response] using H

lemma coeff_time_deriv {T : ℝ} {hT : 0 ≤ T} {q₀ : W ℂ} {q : W (Signal T)}
    (eq : q = initial T q₀ + heatDeriv hT (flux q)) (n : ℤ) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (prolong hT (q n))
      ((-(n:ℝ)^2) • q n t + ((n:ℂ)*Complex.I)*flux q n t) (Icc 0 T) (t:ℝ) := by
  let f := prolong hT (flux q n)
  let k := (n:ℝ)
  let c := (n:ℂ)*Complex.I
  let v (s : ℝ) := Real.exp (-k^2*s) • q₀ n + c*response k f s
  have hs (s : Icc (0:ℝ) T) : q n s = v s :=
    congrArg (fun r : W (Signal T) => r n s) eq
  have H := ((((hasDerivAt_id (t:ℝ)).const_mul (-k^2)).exp.smul_const (q₀ n)).add
    ((derivative k (prolong_cont hT (flux q n)) (t:ℝ)).const_mul c))
  have p (s : Icc (0:ℝ) T) : projIcc 0 T hT s = s := projIcc_of_mem hT s.2
  have F : f (t:ℝ) = flux q n t := congrArg ((flux q) n) (p t)
  have dv : HasDerivAt v ((-k^2) • q n t + c * flux q n t) (t:ℝ) := by
    apply H.congr_deriv
    change (Real.exp (-k^2*t) * (-k^2*1)) • q₀ n + c*(f t - k^2 • response k f t) = _
    rw [hs,F]
    dsimp only [v]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_one]
    ring
  apply dv.hasDerivWithinAt.congr_of_mem _ t.property
  intro s hs'
  change (q n) (projIcc 0 T hT s) = v s
  exact (congrArg (q n) (p ⟨s,hs'⟩)).trans (hs ⟨s,hs'⟩)

def freq (n : ℤ) := (n:ℂ)*Complex.I
def wave (n : ℤ) (x : ℝ) := Complex.exp (↑((n:ℝ)*x) * Complex.I)
lemma freq_norm (n : ℤ) : ‖freq n‖ = |(n:ℝ)| := by
  rw [freq,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
lemma wave_norm (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma wave_deriv (n : ℤ) (x : ℝ) : HasDerivAt (wave n) (wave n x * freq n) x := by
  have H := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).const_mul (n:ℝ))).mul_const Complex.I).cexp
  convert H using 1 <;> first | rfl | simp [wave,freq]

def term (m : ℕ) {T : ℝ} (a : W (Signal T)) (n : ℤ) (t : Icc (0:ℝ) T) (x : ℝ) :=
  freq n^m * wave n x * a n t
def series (m : ℕ) {T : ℝ} (a : W (Signal T)) (t : Icc (0:ℝ) T) (x : ℝ) := ∑' n, term m a n t x
lemma term_bound (m : ℕ) {T : ℝ} (a : W (Signal T)) (n : ℤ) (t : Icc (0:ℝ) T) (x : ℝ) :
    ‖term m a n t x‖ ≤ wt m n * ‖a n‖ := by
  rw [term,norm_mul,norm_mul,norm_pow,wave_norm,mul_one,freq_norm]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |(n:ℝ)| ≤ 1+|(n:ℝ)|) _)
    ((a n).norm_coe_le_norm t) (norm_nonneg _) (wt_nonneg ..)
lemma series_spatial {T : ℝ} {a : W (Signal T)} (ha : ∀ m, weighted m a) (m : ℕ)
    (t : Icc (0:ℝ) T) (x : ℝ) : HasDerivAt (series m a t) (series (m+1) a t x) x := by
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n x => term m a n t x)
    (g' := fun n x => term (m+1) a n t x) (ha (m+1)) isOpen_univ isPreconnected_univ
  · intro n y _
    convert (((wave_deriv n y).const_mul (freq n^m)).mul_const (a n t)) using 1 <;>
      first | rfl | (dsimp [term]; ring)
  · intro n y _; exact term_bound .. 
  · exact mem_univ (0:ℝ)
  · exact (ha m).of_norm_bounded (fun n => term_bound ..)
  · trivial

lemma series_time {T : ℝ} {hT : 0 ≤ T} {q₀ : W ℂ} {q : W (Signal T)}
    (eq : q = initial T q₀ + heatDeriv hT (flux q)) (hq : ∀ m, weighted m q)
    (m : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun v => series m q (projIcc 0 T hT v) x)
      (series (m+2) q ⟨s,hs.1.le,hs.2.le⟩ x + series (m+1) (flux q) ⟨s,hs.1.le,hs.2.le⟩ x) s := by
  let G (n : ℤ) (v : ℝ) := term m q n (projIcc 0 T hT v) x
  let H (n : ℤ) (v : ℝ) := term (m+2) q n (projIcc 0 T hT v) x +
    term (m+1) (flux q) n (projIcc 0 T hT v) x
  have boundH (n v) : ‖H n v‖ ≤ wt (m+2) n * ‖q n‖ + wt (m+1) n * ‖flux q n‖ :=
    (norm_add_le ..).trans (add_le_add (term_bound ..) (term_bound ..))
  have D (n v) (hv : v ∈ Ioo 0 T) : HasDerivAt (G n) (H n v) v := by
    let t : Icc (0:ℝ) T := ⟨v,hv.1.le,hv.2.le⟩
    have d := (coeff_time_deriv eq n t).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
    apply (d.const_mul (freq n^m * wave n x)).congr_deriv
    dsimp only [H,term]
    rw [projIcc_of_mem hT t.property]
    dsimp only [freq,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast]
    simp only [pow_add,mul_pow,Complex.I_sq,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast,pow_one]
    ring
  have hd := hasDerivAt_tsum_of_isPreconnected (g := G) (g' := H)
    ((hq (m+2)).add (weighted_flux (hq (m+1)))) isOpen_Ioo isPreconnected_Ioo D (fun n v _ => boundH n v) hs
    ((hq m).of_norm_bounded (fun n => term_bound m q n (projIcc 0 T hT s) x)) hs
  apply hd.congr_deriv
  dsimp only [H]
  rw [projIcc_of_mem hT ⟨hs.1.le,hs.2.le⟩,Summable.tsum_add]
  · rfl
  · exact (hq _).of_norm_bounded (fun n => term_bound ..)
  · exact (weighted_flux (hq _)).of_norm_bounded (fun n => term_bound ..)

lemma wave_add (j k : ℤ) (x : ℝ) : wave (j+k) x = wave j x * wave k x := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma series_continuous {T : ℝ} {a : W (Signal T)} {m : ℕ} (h : weighted m a) :
    Continuous (fun p : Icc (0:ℝ) T × ℝ => series m a p.1 p.2) := by
  apply continuous_tsum (u := fun n => wt m n * ‖a n‖) _ h
  · intro n p; exact term_bound ..
  · intro n
    exact (continuous_const.mul
      ((continuous_iff_continuousAt.mpr fun x => (wave_deriv n x).continuousAt).comp continuous_snd)).mul
      ((a n).continuous.comp continuous_fst)

lemma series_conv {T : ℝ} (a b : W (Signal T)) (t : Icc (0:ℝ) T) (x : ℝ) :
    series 0 (conv a b) t x = series 0 a t x * series 0 b t x := by
  let B (p : ℤ × ℤ) := term 0 a p.1 t x * term 0 b p.2 t x
  have H (f : W (Signal T)) (n : ℤ) : ‖term 0 f n t x‖ ≤ ‖f n‖ := by
    simpa [wt] using term_bound 0 f n t x
  have hs : Summable B :=
    ((one_mem.mp a.2).mul_of_nonneg (one_mem.mp b.2) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).of_norm_bounded (fun p =>
      (norm_mul_le ..).trans (mul_le_mul (H a _) (H b _) (norm_nonneg _) (norm_nonneg _)))
  calc series 0 (conv a b) t x = ∑' n, ∑' j, B (shear (n,j)) := by
          apply tsum_congr; intro n
          simp only [term,pow_zero,one_mul,conv_apply]
          rw [← tsum_mul_left]
          apply tsum_congr; intro j
          change wave n x * (a j t * b (n-j) t) = term 0 a j t x * term 0 b (n-j) t x
          have e := wave_add j (n-j) x
          rw [show j+(n-j) = n by omega] at e
          rw [e]; dsimp [term]; ring
       _ = ∑' p, B p := ((shear.summable_iff.mpr hs).tsum_prod).symm.trans (shear.tsum_eq B)
       _ = _ := by
          rw [hs.tsum_prod]
          simp only [B,tsum_mul_left,tsum_mul_right,series]

lemma series_real {T : ℝ} {a : W (Signal T)} (ha : Hermitian a) (t : Icc (0:ℝ) T) (x : ℝ) :
    star (series 0 a t x) = series 0 a t x := by
  have ss : Summable (fun n => term 0 a n t x) := (one_mem.mp a.2).of_norm_bounded
    (fun n => by simpa [wt] using term_bound 0 a n t x)
  change Complex.conjCLE.toContinuousLinearMap (∑' n, term 0 a n t x) = _
  unfold series
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum ss,
    ← (Equiv.neg ℤ).tsum_eq (fun n => term 0 a n t x)]
  apply tsum_congr; intro n
  change star (term 0 a n t x) = term 0 a (-n) t x
  simp only [term,pow_zero,one_mul,star_mul,wave,Int.cast_neg,neg_mul,Complex.ofReal_neg]
  rw [show star (Complex.exp (↑((n:ℝ)*x)*Complex.I)) = _ from (Complex.exp_conj _).symm]
  simp [mul_comm]
  exact (ha n t).symm

lemma weighted_primitive {m : ℕ} {T : ℝ} {a : W (Signal T)} (ha : weighted m a) :
    weighted m (primitive a) := ha.of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left ((prim_bound n (a n)).trans_eq (one_mul _)) (wt_nonneg ..))

lemma primitive_deriv {T : ℝ} {a : W (Signal T)} (ha : ∀ m, weighted m a)
    (t : Icc (0:ℝ) T) (x : ℝ) :
    HasDerivAt (series 0 (primitive a) t) (series 0 a t x - a 0 t) x := by
  apply (series_spatial (fun m => weighted_primitive (ha m)) 0 t x).congr_deriv
  let δ (n : ℤ) := if n = 0 then a 0 t else 0
  have ds : Summable δ := summable_of_ne_finset_zero (s := {0}) (by intro j hj; simpa [δ] using (if_neg (show j ≠ 0 by simpa using hj) : (if j = 0 then a 0 t else 0) = 0))
  have tsumδ : ∑' n, δ n = a 0 t := by simp [δ]
  have term_diff (n : ℤ) : term (0+1) (primitive a) n t x = term 0 a n t x - δ n := by
    change freq n^(0+1)*wave n x*((freq n)⁻¹*a n t) = _ - δ n
    by_cases h : n = 0
    · subst n; simp [δ,term,freq,wave]
    · have h' : freq n ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero
      simp only [δ,if_neg h,sub_zero,term,pow_zero,one_mul]
      field_simp
      ring
  unfold series
  simp_rw [term_diff]
  rw [((ha 0).of_norm_bounded (fun n => term_bound 0 a n t x)).tsum_sub ds,tsumδ]

theorem classical_turning {T : ℝ} {hT : 0 ≤ T} {q₀ : W ℂ} {q : W (Signal T)}
    (eq : q = initial T q₀ + heatDeriv hT (flux q)) (hq : ∀ m, weighted m q)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (x : ℝ) :
    let t : Icc (0:ℝ) T := ⟨s,hs.1.le,hs.2.le⟩
    let Q := series 0 q t
    let β := series 0 (primitive (conv q q)) t
    HasDerivAt (fun v => series 0 q (projIcc 0 T hT v) x)
      (deriv (deriv Q) x + deriv (fun z => β z * Q z) x) s ∧
    HasDerivAt β (Q x ^ 2 - (conv q q) 0 t) x := by
  dsimp only
  let t : Icc (0:ℝ) T := ⟨s,hs.1.le,hs.2.le⟩
  have d₁ : deriv (series 0 q t) = series 1 q t := funext (fun z => (series_spatial hq 0 t z).deriv)
  have flux_id : series 0 (flux q) t = (fun z => series 0 (primitive (conv q q)) t z * series 0 q t z) :=
    funext (fun z => series_conv _ _ t z)
  constructor
  · rw [← flux_id, d₁,(series_spatial hq 1 t x).deriv,
      (series_spatial (fun m => weighted_flux (hq m)) 0 t x).deriv]
    exact series_time eq hq 0 hs x
  · have H := primitive_deriv (fun m => weighted_conv (hq m) (hq m)) t x
    rwa [series_conv,← sq] at H

end
end OMA.P513382.Wiener






namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory Wiener
open scoped ContDiff
def qComplex (x : ℝ) : ℂ := q₀ x
lemma qComplex_smooth : ContDiff ℝ ∞ qComplex := Complex.ofRealCLM.contDiff.comp q₀_smooth
lemma qComplex_periodic : Function.Periodic qComplex (2*π) := fun x => congrArg Complex.ofReal (q₀_periodic x)
def modes₀ : W ℂ := ⟨OvalFourier.coeff qComplex, one_mem.mpr (by
  simpa only [pow_zero,one_mul] using OvalFourier.weights qComplex qComplex_smooth qComplex_periodic 0)⟩
lemma modes₀_weight (m : ℕ) : weighted m modes₀ :=
  OvalFourier.weights qComplex qComplex_smooth qComplex_periodic m
theorem exists_oval_turning :
    ∃ (T : ℝ) (ht : 0 < T) (q : W (Signal T)),
      q = initial T modes₀ + heatDeriv ht.le (flux q) ∧ Hermitian q ∧
      (∀ m, weighted m q) ∧ (∀ x, series 0 q ⟨0,le_rfl,ht.le⟩ x = (q₀ x:ℂ)) := by
  obtain ⟨T,ht,q,e,h⟩ := exists_mild_turning modes₀
  refine ⟨T,ht,q,e,h (OvalFourier.herm q₀ q₀_periodic q₀_smooth.continuous),mild_weighted e modes₀_weight,?_⟩
  intro x
  rw [← show qComplex x = (q₀ x:ℂ) from rfl,← OvalFourier.inversion qComplex qComplex_smooth qComplex_periodic]
  exact tsum_congr fun n => by simp [term,coeff_initial e,wave,modes₀]
end
end OMA.P513382.OvalStart
namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory Wiener
structure Fields (T : ℝ) where
  Q : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ
  M : ℝ → ℝ
  cQ : Continuous (Function.uncurry Q)
  cB : Continuous (Function.uncurry B)
  cA : Continuous (Function.uncurry A)
  cD : Continuous (Function.uncurry D)
  cM : Continuous M
  pQ : ∀ t, Function.Periodic (Q t) (2*π)
  pB : ∀ t, Function.Periodic (B t) (2*π)
  pA : ∀ t, Function.Periodic (A t) (2*π)
  dxQ : ∀ t x, HasDerivAt (Q t) (A t x - B t x * Q t x) x
  dxB : ∀ t x, HasDerivAt (B t) (Q t x ^ 2 - M t) x
  dxA : ∀ t x, HasDerivAt (A t) (D t x) x
  dtQ : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => Q s x) (D t x) t
  start : Q 0 = q₀
lemma series_period {T : ℝ} (m : ℕ) (f : W (Signal T)) (t : Icc (0:ℝ) T) :
    Function.Periodic (series m f t) (2*π) := by
  intro x
  apply tsum_congr; intro n
  have per : wave n (x+2*π) = wave n x := by
    unfold wave
    push_cast
    rw [show (n:ℂ)*(↑x+2*↑π)*Complex.I = n*x*Complex.I + n*(2*π*Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [term,term,per]
end
end OMA.P513382.OvalStart
namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory OMA.S_mo_513382
open scoped ContDiff
def toC (u : E) : ℂ := ⟨u 0,u 1⟩
def toCCLM : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
  Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1))
lemma toCCLM_eq (u : E) : toCCLM u = toC u := by apply Complex.ext <;> simp [toCCLM,toC]
lemma toC_norm (u : E) : ‖toC u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  dsimp [toC]; ring
lemma toC_hasDeriv {f : ℝ → E} {u : E} {x : ℝ} (h : HasDerivAt f u x) :
    HasDerivAt (fun z => toC (f z)) (toC u) x := by
  simpa only [← toCCLM_eq] using! toCCLM.hasFDerivAt.comp_hasDerivAt x h
lemma initial_frame (x : ℝ) :
    HasDerivAt (fun z => toC (U z)) (Complex.I * (q₀ x:ℂ) * toC (U x)) x := by
  have du := (U_smooth.differentiable (by simp) x).hasDerivAt
  have d (i : Fin 2) : HasDerivAt (fun z => U z i) (deriv U x i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x du
  have idn (y : ℝ) : U y 0 ^ 2 + U y 1 ^ 2 = 1 := by
    have H := EuclideanSpace.real_norm_sq_eq (U y)
    simpa [U_unit,Fin.sum_univ_two] using H.symm
  have dot := ((d 0).pow 2).add ((d 1).pow 2)
  change HasDerivAt (fun y => U y 0^2+U y 1^2) _ x at dot
  rw [funext idn] at dot
  have dd := dot.unique (hasDerivAt_const x (1:ℝ))
  norm_num at dd
  apply (toC_hasDeriv du).congr_deriv
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,toC,q₀] <;>
    first | linear_combination (deriv U x 0) * (idn x) - (U x 0 / 2) * dd
          | linear_combination -(deriv U x 0) * (idn x) + (U x 0 / 2) * dd
          | linear_combination (deriv U x 1) * (idn x) - (U x 1 / 2) * dd
          | linear_combination -(deriv U x 1) * (idn x) + (U x 1 / 2) * dd
lemma initial_position (x : ℝ) : HasDerivAt (fun z => toC (Z z)) ((v₀:ℂ) * toC (U x)) x := by
  apply (toC_hasDeriv (Z_smooth.differentiable (by simp) x).hasDerivAt).congr_deriv
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,U,toC,PiLp.smul_apply,v₀_pos.ne']
end
end OMA.P513382.OvalStart
namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
variable {T : ℝ} (f : Fields T)
namespace Fields
def acc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → ℝ → F)
    (t x : ℝ) := ∫ s in (0:ℝ)..t, g s x
lemma acc_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → ℝ → F}
    (c : Continuous g.uncurry) : Continuous (acc g).uncurry :=
  (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0)
    (f := fun x s => g s x) (c.comp continuous_swap)).comp continuous_swap
lemma acc_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : ℝ → ℝ → F}
    (c : Continuous g.uncurry) (t x : ℝ) : HasDerivAt (fun s => acc g s x) (g t x) t :=
  ((c.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt 0 t).hasDerivAt
lemma acc_dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g d : ℝ → ℝ → F} (cg : Continuous g.uncurry) (cd : Continuous d.uncurry) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (g s) (d s x) x) (x : ℝ) :
    HasDerivAt (acc g t) (acc d t x) x := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (α := ℝ) x 1)).exists_bound_of_continuousOn
    (cd.continuousOn (s := Icc 0 t ×ˢ Metric.closedBall x 1))
  have a (y : ℝ) : Continuous (fun s => g s y) := cg.comp (continuous_id.prodMk continuous_const)
  have b (y : ℝ) : Continuous (fun s => d s y) := cd.comp (continuous_id.prodMk continuous_const)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => g s y) (F' := fun y s => d s y) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun y => (a y).aestronglyMeasurable) ((a x).intervalIntegrable _ _)
    (b x).aestronglyMeasurable _ intervalIntegrable_const _).2
  · apply ae_of_all; intro s hs y hy
    rw [uIoc_of_le ht] at hs
    exact hC (s,y) ⟨⟨hs.1.le,hs.2⟩,hy⟩
  · apply ae_of_all; intro s hs y _
    rw [uIoc_of_le ht] at hs
    exact h s ⟨hs.1.le,hs.2⟩ y
def v (t : ℝ) := v₀ * exp (-(∫ s in (0:ℝ)..t, f.M s))
lemma v_pos (t : ℝ) : 0 < f.v t := mul_pos v₀_pos (exp_pos _)
lemma v_dt (t : ℝ) : HasDerivAt f.v (-f.M t * f.v t) t := by
  apply (((f.cM.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp).const_mul v₀).congr_deriv
  simp only [v, Pi.neg_apply]; ring
lemma cv : Continuous f.v := continuous_iff_continuousAt.mpr fun t => (f.v_dt t).continuousAt
def phase := acc f.A
lemma phase_dx {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (f.phase t) (f.Q t x - q₀ x) x := by
  apply (acc_dx f.cA f.cD ht.1 (fun s _ => f.dxA s) x).congr_deriv
  rw [← f.start]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((f.cQ.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun s hs => f.dtQ s ⟨hs.1,hs.2.trans_le ht.2⟩ x)
    ((f.cD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
def rot (a : ℝ) := Complex.exp (↑a*Complex.I)
lemma rot_d (a : ℝ) : HasDerivAt rot (rot a * Complex.I) a := by
  simpa [rot] using! ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := a)).mul_const Complex.I).cexp
def tangent (t x : ℝ) := rot (f.phase t x) * toC (U x)
lemma tangent_dx {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (f.tangent t) (Complex.I * (f.Q t x:ℂ) * f.tangent t x) x := by
  apply (((rot_d _).scomp x (f.phase_dx ht x)).mul (initial_frame x)).congr_deriv
  simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_sub,tangent]
  ring
lemma tangent_dt (t x : ℝ) :
    HasDerivAt (fun s => f.tangent s x) (Complex.I * (f.A t x:ℂ) * f.tangent t x) t := by
  apply (((rot_d _).scomp t (acc_dt f.cA t x)).mul_const (toC (U x))).congr_deriv
  simp only [Complex.real_smul,Function.comp_apply,tangent,phase]
  ring
lemma tangent_norm (t x : ℝ) : ‖f.tangent t x‖ = 1 := by
  rw [tangent,norm_mul,rot,Complex.norm_exp_ofReal_mul_I,toC_norm,U_unit,one_mul]
lemma ctan : Continuous f.tangent.uncurry :=
  (((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).comp (acc_cont f.cA))).mul
    ((show Continuous toC from (funext toCCLM_eq) ▸ toCCLM.continuous).comp (U_smooth.continuous.comp continuous_snd))
def vel (t x : ℝ) := (f.v t:ℂ) * ((f.Q t x:ℂ)*Complex.I + (f.B t x:ℂ)) * f.tangent t x
lemma cvel : Continuous f.vel.uncurry :=
  (((Complex.continuous_ofReal.comp (f.cv.comp continuous_fst)).mul
    (((Complex.continuous_ofReal.comp f.cQ).mul continuous_const).add
      (Complex.continuous_ofReal.comp f.cB)))).mul f.ctan
def position (t x : ℝ) := toC (Z x) + acc f.vel t x
lemma position_start (x : ℝ) : f.position 0 x = toC (Z x) := by simp [position,acc]
lemma position_dt (t x : ℝ) : HasDerivAt (fun s => f.position s x) (f.vel t x) t :=
  (acc_dt f.cvel t x).const_add _
def dvel (t x : ℝ) := (f.v t:ℂ) * ((f.A t x:ℂ)*Complex.I - (f.M t:ℂ)) * f.tangent t x
lemma cdvel : Continuous f.dvel.uncurry :=
  (((Complex.continuous_ofReal.comp (f.cv.comp continuous_fst)).mul
    (((Complex.continuous_ofReal.comp f.cA).mul continuous_const).sub
      (Complex.continuous_ofReal.comp (f.cM.comp continuous_fst))))).mul f.ctan
lemma vel_dx {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : HasDerivAt (f.vel t) (f.dvel t x) x := by
  have q := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (f.dxQ t x)
  have b := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (f.dxB t x)
  apply (((((q.mul_const Complex.I).add b).const_mul (f.v t:ℂ))).mul (f.tangent_dx ht x)).congr_deriv
  simp only [Complex.ofRealCLM_apply,Function.comp_apply,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,dvel]
  ring_nf
  simp [mul_add,add_mul] <;> ring_nf <;> simp [Complex.I_sq]
lemma vt_dt (t x : ℝ) : HasDerivAt (fun s => (f.v s:ℂ)*f.tangent s x) (f.dvel t x) t := by
  apply ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (f.v_dt t)).mul (f.tangent_dt t x)).congr_deriv
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_neg,Complex.ofReal_mul,Function.comp_apply,dvel]; ring
lemma position_dx {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (f.position t) ((f.v t:ℂ)*f.tangent t x) x := by
  apply ((initial_position x).add (acc_dx f.cvel f.cdvel ht.1
    (fun s hs => f.vel_dx ⟨hs.1,hs.2.trans ht.2⟩) x)).congr_deriv
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => f.vt_dt s x)
    ((f.cdvel.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  change _ + (∫ s in (0:ℝ)..t, f.dvel s x) = _
  rw [H]
  simp [v,tangent,rot,phase,acc]
end Fields
end
end OMA.P513382.OvalStart
namespace OMA.P513382.OvalStart.Fields
noncomputable section
open Real Set MeasureTheory Metric Filter
open scoped Topology NNReal
variable {T : ℝ} (f : Fields T)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev Displacement := C(AddCircle (2*π),ℝ)
def drift (s : ℝ) (h : Displacement) : Displacement where
  toFun z := -(f.pB s).lift (z + ↑(h z))
  continuous_toFun := by
    have H : Continuous (f.pB s).lift := continuous_coinduced_dom.mpr
      (f.cB.comp (continuous_const.prodMk continuous_id))
    exact (H.comp (continuous_id.add ((AddCircle.continuous_mk' _).comp h.continuous))).neg
lemma drift_apply (s : ℝ) (h : Displacement) (x : ℝ) :
    f.drift s h (x:AddCircle (2*π)) = -f.B s (x + h (x:AddCircle (2*π))) := by
  change -(f.pB s).lift ((x:AddCircle (2*π)) + ↑(h _)) = _
  rw [← AddCircle.coe_add]; rfl
lemma drift_ct (h : Displacement) : Continuous (fun t => f.drift t h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (IsOpenQuotientMap.id.prodMap (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2*π)))).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × ℝ => f.drift p.1 h (p.2:AddCircle (2*π)))
  simp_rw [drift_apply]
  exact (f.cB.comp (continuous_fst.prodMk (continuous_snd.add
    (h.continuous.comp ((AddCircle.continuous_mk' _).comp continuous_snd))))).neg
lemma strip_bound {g : ℝ → ℝ → ℝ} (c : Continuous g.uncurry) (p : ∀ t, Function.Periodic (g t) (2*π)) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ x, ‖g t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (c.continuousOn (s := Icc 0 T ×ˢ Icc 0 (2*π)))
  refine ⟨Real.toNNReal C,fun t ht x => ?_⟩
  let k := toIcoDiv (show 0<(2*π) by positivity) 0 x
  have H := hC (t,toIcoMod (show 0<(2*π) by positivity) 0 x)
    ⟨ht,Ico_subset_Icc_self (toIcoMod_mem_Ico' (by positivity) x)⟩
  change ‖g t (x - k • (2*π))‖ ≤ C at H
  rw [(p t).sub_zsmul_eq k] at H
  exact H.trans (Real.le_coe_toNNReal _)
theorem exists_labels (ht : 0 < T) :
    ∃ X : ℝ → ℝ → ℝ, Continuous X.uncurry ∧
      (∀ x, X 0 x = x) ∧ (∀ t x, X t (x+(2*π)) = X t x + (2*π)) ∧
      ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => X s x) (-f.B t (X t x)) (Icc 0 T) t := by
  obtain ⟨L,hL⟩ := strip_bound (T := T) f.cB f.pB
  have cb : Continuous (fun p : ℝ × ℝ => f.Q p.1 p.2 ^ 2 - f.M p.1) :=
    (f.cQ.pow 2).sub (f.cM.comp continuous_fst)
  obtain ⟨K,hK⟩ := strip_bound (T := T) (g := fun t x => f.Q t x ^ 2 - f.M t) cb
    (fun t x => by dsimp only; rw [f.pQ t x])
  have lip (t) (ht' : t ∈ Icc 0 T) : LipschitzWith K (f.B t) :=
    lipschitzWith_of_nnnorm_deriv_le (fun x => (f.dxB t x).differentiableAt)
      (fun x => by change ‖deriv (f.B t) x‖ ≤ (K:ℝ); rw [(f.dxB t x).deriv]; exact hK t ht' x)
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl, ht.le⟩
  have h : IsPicardLindelof f.drift t₀ 0 (L * Real.toNNReal T) 0 L K := by
    constructor
    · intro t htm
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro a b
      apply ContinuousMap.dist_le_iff_of_nonempty.mpr
      intro z
      induction z using QuotientAddGroup.induction_on with
      | _ x =>
        rw [drift_apply,drift_apply,dist_neg_neg]
        exact ((lip t htm).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (by rw [dist_add_left]; exact ContinuousMap.dist_apply_le_dist _) K.coe_nonneg)
    · intro a _; exact (f.drift_ct a).continuousOn
    · intro t htm a _
      apply (ContinuousMap.norm_le _ L.coe_nonneg).mpr; intro z
      induction z using QuotientAddGroup.induction_on with
      | _ x => rw [drift_apply,norm_neg]; exact hL t htm _
    · simp [t₀,Real.toNNReal_of_nonneg ht.le, max_eq_left ht.le]
  obtain ⟨a,init,da⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let b (s : ℝ) := a (projIcc 0 T ht.le s)
  have ca : Continuous b := ((continuousOn_iff_continuous_restrict.mp
    (HasDerivWithinAt.continuousOn da)).comp continuous_projIcc)
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : b s = a s := congrArg (fun z : Icc 0 T => a z)
    (projIcc_of_mem ht.le hs)
  let X (s x : ℝ) := x + b s (x:AddCircle (2*π))
  refine ⟨X,continuous_snd.add (continuous_eval.comp
    ((ca.comp continuous_fst).prodMk ((AddCircle.continuous_mk' _).comp continuous_snd))),?_,?_,?_⟩
  · intro x; simp [X,hb 0 ⟨le_rfl,ht.le⟩,show a 0 = 0 from init]
  · intro t x; simp [X,AddCircle.coe_add_period]; ring
  · intro s hs x
    have d := (ContinuousMap.evalCLM ℝ (M := ℝ) (x:AddCircle (2*π))).hasFDerivAt.comp_hasDerivWithinAt s (da s hs)
    have D := d.const_add x
    have d' : HasDerivWithinAt (fun y => x + a y (x:AddCircle (2*π))) (-f.B s (X s x)) (Icc 0 T) s := by
      apply D.congr_deriv
      change f.drift s (a s) (x:AddCircle (2*π)) = _
      rw [drift_apply]; simp [X,hb s hs]
    exact d'.congr_of_mem (fun y hy => by simp [X,hb y hy]) hs
end
end OMA.P513382.OvalStart.Fields
namespace OMA.P513382.OvalStart.Fields
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
variable {T : ℝ} (f : Fields T)
def Bx (t x : ℝ) := f.Q t x ^ 2 - f.M t
lemma cBx : Continuous f.Bx.uncurry := (f.cQ.pow 2).sub (f.cM.comp continuous_fst)
def jac (X : ℝ → ℝ → ℝ) (t x : ℝ) := exp (-(∫ s in (0:ℝ)..t, f.Bx s (X s x)))
lemma jac_pos (X : ℝ → ℝ → ℝ) (t x : ℝ) : 0 < f.jac X t x := exp_pos _
lemma jac_cont {X : ℝ → ℝ → ℝ} (cX : Continuous X.uncurry) : Continuous (f.jac X).uncurry :=
  continuous_exp.comp (acc_cont (g := fun s x => f.Bx s (X s x)) (f.cBx.comp (continuous_fst.prodMk cX))).neg
theorem label_dx {X : ℝ → ℝ → ℝ} (cX : Continuous X.uncurry) (iX : ∀ x, X 0 x = x)
    (dX : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => X s x) (-f.B t (X t x)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : HasDerivAt (X t) (f.jac X t x) x := by
  let G (s y : ℝ) := ∫ z in (0:ℝ)..1, f.Bx s (X s x + z*(X s y-X s x))
  have cG : Continuous G.uncurry := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply f.cBx.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,X p.1.1 x + p.2*(X p.1.1 p.1.2-X p.1.1 x)))
    have c := cX.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,x)) (by fun_prop)
    exact continuous_fst.fst.prodMk (c.add (continuous_snd.mul ((cX.comp continuous_fst).sub c)))
  have sec (s y : ℝ) : G s y * (X s y-X s x) = f.B s (X s y)-f.B s (X s x) := by
    let a := X s x
    let h := X s y - a
    have d (z : ℝ) : HasDerivAt (fun z => f.B s (a+z*h)) (f.Bx s (a+z*h)*h) z := by
      simpa only [mul_one,one_mul] using! (f.dxB s _).comp z (((hasDerivAt_id z).mul_const h).const_add a)
    have c : Continuous (fun z : ℝ => f.Bx s (a+z*h)*h) :=
      (f.cBx.comp (show Continuous (fun z : ℝ => (s,a+z*h)) by fun_prop)).mul continuous_const
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun z _ => d z) (c.intervalIntegrable _ _)
    simpa [G,h,a,intervalIntegral.integral_mul_const] using H
  have ratio (y : ℝ) : (X t y-X t x) * exp (acc G t y) = y-x := by
    let W (s : ℝ) := (X s y-X s x)*exp (acc G s y)
    have dz (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt W 0 s := by
      have hh : Icc (0:ℝ) T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      have dd (z : ℝ) := (dX s ⟨hs.1.le,hs.2.le.trans ht.2⟩ z).hasDerivAt hh
      apply (((dd y).sub (dd x)).mul (acc_dt cG s y).exp).congr_deriv
      dsimp only [Pi.sub_apply]
      linear_combination -(exp (acc G s y)) * (sec s y).symm
    have c (z : ℝ) : Continuous (fun s => X s z) := cX.comp (continuous_id.prodMk continuous_const)
    have cw : Continuous W := ((c y).sub (c x)).mul (continuous_exp.comp
      ((acc_cont cG).comp (continuous_id.prodMk continuous_const)))
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 cw.continuousOn dz intervalIntegrable_const
    apply sub_eq_zero.mp
    simpa [W,acc,iX] using H.symm
  let R (y : ℝ) := exp (-(acc G t y))
  have cR : Continuous R := continuous_exp.comp (((acc_cont cG).comp (continuous_const.prodMk continuous_id)).neg)
  have diag : R x = f.jac X t x := by simp [R,jac,acc,G]
  rw [← diag,hasDerivAt_iff_tendsto_slope]
  apply cR.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y-x ≠ 0 := sub_ne_zero.mpr hy
  dsimp only [R]
  rw [slope_def_field,Real.exp_neg,eq_div_iff h,inv_mul_eq_div,div_eq_iff (exp_ne_zero _)]
  exact (ratio y).symm
end
end OMA.P513382.OvalStart.Fields
namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory Filter Asymptotics
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
def partials (a b : F) : (ℝ × ℝ) →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
theorem joint_partials {S : Set ℝ} {g d : ℝ → ℝ → F} {t x : ℝ} {a : F}
    (dt : HasDerivWithinAt (fun s => g s x) a S t)
    (dx : ∀ s ∈ S, ∀ y, HasDerivAt (g s) (d s y) y) (cd : Continuous d.uncurry) :
    HasFDerivWithinAt g.uncurry (partials a (d t x)) (S ×ˢ univ) (t,x) := by
  let G (p : ℝ × ℝ) := ∫ z in (0:ℝ)..1, d p.1 (x+z*(p.2-x))
  have cG : Continuous G := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply cd.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,x+p.2*(p.1.2-x)))
    fun_prop
  have diag : G (t,x) = d t x := by simp [G]
  have sec (p : ℝ × ℝ) (hp : p.1 ∈ S) : (p.2-x) • G p = g p.1 p.2-g p.1 x := by
    let h := p.2-x
    have H (z : ℝ) : HasDerivAt (fun z => g p.1 (x+z*h)) (h • d p.1 (x+z*h)) z := by
      simpa only [one_mul] using! (dx p.1 hp _).scomp z (((hasDerivAt_id z).mul_const h).const_add x)
    have c := cd.comp (show Continuous (fun z : ℝ => (p.1,x+z*h)) by fun_prop)
    have HH := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun z _ => H z)
      ((c.const_smul h).intervalIntegrable _ _)
    simpa [G,h,intervalIntegral.integral_smul] using HH
  have hd : HasFDerivWithinAt (fun p : ℝ × ℝ => g p.1 p.2 - g p.1 x)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d t x)) (S ×ˢ univ) (t,x) := by
    rw [hasFDerivWithinAt_iff_isLittleO,isLittleO_iff]
    intro ε hε
    have ev := (Metric.continuousAt_iff'.mp (cG.continuousAt (x := (t,x))) ε hε)
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p h hp
    change ‖g p.1 p.2 - g p.1 x - (g t x-g t x) - (p.2-x) • d t x‖ ≤ ε*‖p-(t,x)‖
    rw [sub_self,sub_zero,← sec p hp.1,← smul_sub,norm_smul,mul_comm]
    rw [diag,dist_eq_norm] at h
    exact mul_le_mul h.le (le_max_right _ _) (norm_nonneg _) hε.le
  have H := dt.hasFDerivWithinAt.comp (t,x) hasFDerivAt_fst.hasFDerivWithinAt
    (show MapsTo Prod.fst (S ×ˢ (univ : Set ℝ)) S from fun _ hp => hp.1)
  have eq : g.uncurry = (fun p : ℝ × ℝ => g p.1 x + (g p.1 p.2-g p.1 x)) := by
    funext p; change g p.1 p.2 = _; abel
  rw [eq]
  exact H.add hd
end
end OMA.P513382.OvalStart
namespace OMA.P513382.OvalStart.Fields
noncomputable section
open Real Set MeasureTheory Filter
variable {T : ℝ} (f : Fields T) (ht : 0 ≤ T)
def rate (s : ℝ) := f.v (projIcc 0 T ht s) ^ 2
lemma crate : Continuous (f.rate ht) :=
  (f.cv.comp (continuous_subtype_val.comp continuous_projIcc)).pow 2
lemma rate_pos (s : ℝ) : 0 < f.rate ht s := sq_pos_of_pos (f.v_pos _)
def clock (s : ℝ) := ∫ z in (0:ℝ)..s, f.rate ht z
lemma clock_d (s : ℝ) : HasDerivAt (f.clock ht) (f.rate ht s) s :=
  ((f.crate ht).integral_hasStrictDerivAt 0 s).hasDerivAt
lemma clock_mono : StrictMono (f.clock ht) := strictMono_of_deriv_pos fun s => by
  rw [(f.clock_d ht s).deriv]; exact f.rate_pos ht s
lemma clock_onto : Function.Surjective (f.clock ht) := by
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    ((f.cv.pow 2).continuousOn)
  let m := f.v z ^ 2
  have hm : 0 < m := sq_pos_of_pos (f.v_pos z)
  have hlo (s) : m ≤ f.rate ht s := hz' (projIcc 0 T ht s).2
  have mono : Monotone (fun s => f.clock ht s - m*s) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((f.clock_d ht s).sub ((hasDerivAt_id s).const_mul m)).differentiableAt
    · intro s; change 0 ≤ deriv (f.clock ht - fun y => m * id y) s
      rw [((f.clock_d ht s).sub ((hasDerivAt_id s).const_mul m)).deriv,mul_one]
      exact sub_nonneg.mpr (hlo s)
  have c := continuous_iff_continuousAt.mpr fun s => (f.clock_d ht s).continuousAt
  have zero : f.clock ht 0 = 0 := by simp [clock]
  intro y
  by_cases hy : 0 ≤ y
  · have h := div_nonneg hy hm.le
    have H := mono h
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc h c.continuousOn
      (show y ∈ Icc (f.clock ht 0) (f.clock ht (y/m)) by
        dsimp only at H; rw [zero,mul_zero,sub_zero,mul_div_cancel₀ _ hm.ne'] at H
        rw [zero]; exact ⟨hy,by linarith⟩)
    exact ⟨s,hs⟩
  · have h := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hm.le
    have H := mono h
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc h c.continuousOn
      (show y ∈ Icc (f.clock ht (y/m)) (f.clock ht 0) by
        dsimp only at H; rw [zero,mul_zero,sub_zero,mul_div_cancel₀ _ hm.ne'] at H
        rw [zero]; exact ⟨by linarith,le_of_not_ge hy⟩)
    exact ⟨s,hs⟩
def physical := (f.clock_mono ht).orderIsoOfSurjective (f.clock ht) (f.clock_onto ht)
lemma physical_zero : f.physical ht 0 = 0 := by change f.clock ht 0 = 0; simp [clock]
lemma physical_inv_d (r : ℝ) : HasDerivAt ((f.physical ht).symm : ℝ → ℝ)
    ((f.rate ht ((f.physical ht).symm r))⁻¹) r :=
  HasDerivAt.of_local_left_inverse (f.physical ht).symm.continuous.continuousAt (f.clock_d ht _)
    (f.rate_pos ht _).ne' (Eventually.of_forall (f.physical ht).apply_symm_apply)
end
end OMA.P513382.OvalStart.Fields
namespace OMA.P513382.OvalStart.Fields
noncomputable section
open Real Set MeasureTheory OMA.S_mo_513382
variable {T : ℝ} (f : Fields T)
abbrev plane := Complex.orthonormalBasisOneI.repr
lemma plane_toC (u : E) : plane (toC u) = u := by
  apply plane.symm.injective
  rw [plane.symm_apply_apply,Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [toC]
lemma position_per (t : ℝ) : Function.Periodic (f.position t) (2*π) := by
  have hp (s x : ℝ) : f.phase s (x+2*π) = f.phase s x := by simp only [phase,acc,f.pA _ _]
  intro x; simp only [position,Z_periodic x,acc,vel,tangent,hp,U_periodic x,f.pQ _ x,f.pB _ x]
structure Labels where
  X : ℝ → ℝ → ℝ
  cont : Continuous X.uncurry
  init : ∀ x, X 0 x = x
  shift : ∀ t x, X t (x+2*π) = X t x+2*π
  time : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => X s x) (-f.B t (X t x)) (Icc 0 T) t
def labels (ht : 0 < T) : f.Labels :=
  Classical.choice (show Nonempty f.Labels by
    obtain ⟨X,c,i,p,d⟩ := f.exists_labels ht
    exact ⟨⟨X,c,i,p,d⟩⟩)
variable (l : f.Labels)
def ξ (s u : ℝ) := l.X s (label u)
def ξu (s u : ℝ) := f.jac l.X s (label u) * (speed u / v₀)
lemma ξ_d {s : ℝ} (hs : s ∈ Icc 0 T) (u : ℝ) :
    HasDerivAt (ξ f l s) (ξu f l s u) u :=
  (f.label_dx l.cont l.init l.time hs _).comp u (label_deriv u)
lemma ξu_pos (s u : ℝ) : 0 < ξu f l s u := mul_pos (f.jac_pos ..) (div_pos (speed_pos u) v₀_pos)
def material (ht : 0 ≤ T) (r u : ℝ) : E :=
  let s := (f.physical ht).symm r
  plane (f.position s (ξ f l s u))
lemma material_init (ht : 0 ≤ T) : f.material l ht 0 = ovalParam := by
  have h : (f.physical ht).symm 0 = 0 := (f.physical ht).symm_apply_eq.mpr (f.physical_zero ht).symm
  funext u; simp [material,h,ξ,l.init,position_start,plane_toC,Z_label]
lemma material_per (ht : 0 ≤ T) (r : ℝ) : Function.Periodic (f.material l ht r) 1 := by
  intro u
  simp only [material,ξ,label_shift,l.shift,f.position_per _ _]
lemma gauge_along {s : ℝ} (hs : s ∈ Ioo 0 T) (u : ℝ) :
    HasDerivAt (fun t => f.position t (ξ f l t u))
      ((f.v s:ℂ)*(f.Q s (ξ f l s u):ℂ)*Complex.I*f.tangent s (ξ f l s u)) s := by
  let x := ξ f l s u
  have hm := Icc_mem_nhds hs.1 hs.2
  have dx := (l.time s ⟨hs.1.le,hs.2.le⟩ (label u)).hasDerivAt hm
  have d := joint_partials (S := Icc 0 T) (g := f.position) (t := s) (x := x)
    (f.position_dt s x).hasDerivWithinAt (fun z hz y => f.position_dx hz y)
    ((Complex.continuous_ofReal.comp (f.cv.comp continuous_fst)).mul f.ctan)
  have D := (d.hasFDerivAt (prod_mem_nhds hm Filter.univ_mem)).comp_hasDerivAt s ((hasDerivAt_id s).prodMk dx)
  apply D.congr_deriv
  simp [partials,vel,ContinuousLinearMap.smulRight_apply,ξ,x,Complex.real_smul] <;> ring
def normal (s u : ℝ) := plane (Complex.I * f.tangent s (ξ f l s u))
lemma material_law (ht : 0 ≤ T) {r : ℝ} (hr : r ∈ Ioo 0 (f.physical ht T)) (u : ℝ) :
    deriv (fun z => f.material l ht z u) r =
      ‖deriv (f.material l ht r) u‖⁻¹ •
        deriv (fun w => ‖deriv (f.material l ht r) w‖⁻¹ • deriv (f.material l ht r) w) u := by
  let s := (f.physical ht).symm r
  have hs : s ∈ Ioo 0 T := by
    constructor
    · exact ((f.physical ht).lt_symm_apply).mpr (by rw [f.physical_zero ht]; exact hr.1)
    · exact ((f.physical ht).symm_apply_lt).mpr hr.2
  have hc : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le⟩
  let W (y : ℝ) := plane (f.tangent s (ξ f l s y))
  have U1 (y : ℝ) : ‖W y‖ = 1 := (plane.norm_map _).trans (f.tangent_norm ..)
  have Du (y : ℝ) : deriv (f.material l ht r) y = (f.v s * ξu f l s y) • W y := by
    have H := plane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      ((f.position_dx hc _).scomp y (ξ_d f l hc y))
    change deriv (fun z => plane (f.position s (ξ f l s z))) y = _
    rw [show deriv (fun z => plane (f.position s (ξ f l s z))) y = _ from H.deriv]
    simp [W,← Complex.real_smul,smul_smul,mul_comm]
  have sp (y : ℝ) : 0 < f.v s * ξu f l s y := mul_pos (f.v_pos _) (ξu_pos f l ..)
  have speedId (y : ℝ) : ‖deriv (f.material l ht r) y‖ = f.v s * ξu f l s y := by
    rw [Du,norm_smul,U1,mul_one,Real.norm_eq_abs,abs_of_pos (sp y)]
  have unitId : (fun y => ‖deriv (f.material l ht r) y‖⁻¹ • deriv (f.material l ht r) y) = W := by
    funext y; rw [speedId,Du,smul_smul,inv_mul_cancel₀ (sp y).ne',one_smul]
  have H := plane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
    ((f.tangent_dx hc _).scomp u (ξ_d f l hc u))
  have dW : deriv W u = (ξu f l s u * f.Q s (ξ f l s u)) • normal f l s u := by
    rw [show deriv W u = _ from H.deriv]
    change plane (ξu f l s u • (_ * _ * _)) = _
    rw [show Complex.I * (f.Q s (ξ f l s u):ℂ) * f.tangent s (ξ f l s u) =
      (f.Q s (ξ f l s u)) • (Complex.I * f.tangent s (ξ f l s u)) by rw [Complex.real_smul]; ring,smul_smul,map_smul]
    rfl
  have time := plane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    ((gauge_along f l hs u).scomp r (f.physical_inv_d ht r))
  have dt : deriv (fun z => f.material l ht z u) r =
      ((f.rate ht s)⁻¹ * (f.v s * f.Q s (ξ f l s u))) • normal f l s u := by
    rw [show deriv (fun z => f.material l ht z u) r = _ from time.deriv]
    change plane ((f.rate ht s)⁻¹ • (_ * _ * _ * _)) = _
    rw [show (f.v s:ℂ)*(f.Q s (ξ f l s u):ℂ)*Complex.I*f.tangent s (ξ f l s u) =
      (f.v s * f.Q s (ξ f l s u)) • (Complex.I * f.tangent s (ξ f l s u)) by
        simp [Complex.real_smul]; ring,smul_smul, map_smul]
    rfl
  rw [dt,unitId,dW,speedId,smul_smul]
  congr 1
  rw [rate,projIcc_of_mem ht hc]
  change (f.v s ^ 2)⁻¹ * _ = _
  field_simp [(f.v_pos s).ne',(ξu_pos f l s u).ne']
end
end OMA.P513382.OvalStart.Fields

namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff
abbrev domain (T : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
lemma dom_unique {T : ℝ} (ht : 0 < T) : UniqueDiffOn ℝ (domain T) :=
  (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma within_of_interior {T : ℝ} {a b : ℝ → F} (ca : Continuous a) (cb : Continuous b)
    (h : ∀ t ∈ Ioo 0 T, HasDerivAt a (b t) t) {s} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt a (b s) (Icc 0 T) s := by
  let G (t : ℝ) := a 0 + ∫ z in (0:ℝ)..t, b z
  have eq (t) (ht : t ∈ Icc 0 T) : a t = G t := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ca.continuousOn
      (fun z hz => h z ⟨hz.1,hz.2.trans_le ht.2⟩) (cb.intervalIntegrable _ _)
    dsimp [G]; rw [H]; abel
  exact (((cb.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (a 0)).hasDerivWithinAt).congr_of_mem eq hs
lemma raise {T : ℝ} (ht : 0 < T) {k : ℕ} {g a b : ℝ → ℝ → F}
    (dt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => g s x) (a t x) (Icc 0 T) t)
    (dx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (g t) (b t x) x)
    (ca : ContDiffOn ℝ k a.uncurry (domain T)) (cb : ContDiffOn ℝ k b.uncurry (domain T)) :
    ContDiffOn ℝ (k+1 : ℕ) g.uncurry (domain T) := by
  let d (s x : ℝ) := b (projIcc 0 T ht.le s) x
  have d_eq {s} (hs : s ∈ Icc 0 T) (x) : d s x = b s x := by simp [d,projIcc_of_mem ht.le hs]
  have cd : Continuous d.uncurry := cb.continuousOn.comp_continuous
    (((continuous_subtype_val.comp (show Continuous (projIcc 0 T ht.le) from continuous_projIcc)).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨(projIcc 0 T ht.le p.1).2, trivial⟩)
  rw [Nat.cast_add_one,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (dom_unique ht)]
  refine ⟨by simp,fun p => partials (a p.1 p.2) (b p.1 p.2),?_,?_⟩
  · exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) F (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn ca).add
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) F (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn cb)))
  · intro p hp
    change HasFDerivWithinAt g.uncurry (partials (a p.1 p.2) (b p.1 p.2)) (domain T) (p.1,p.2)
    rw [← d_eq hp.1 p.2]
    exact joint_partials (dt p.1 hp.1 p.2) (fun s hs y => (dx s hs y).congr_deriv (d_eq hs y).symm) cd
end
end OMA.P513382.OvalStart
namespace OMA.P513382.OvalStart.Fields
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem acc_reg {T : ℝ} (ht : 0 < T) {g : ℝ → ℝ → F} (cg : Continuous g.uncurry) {k : ℕ}
    (h : ContDiffOn ℝ k g.uncurry (domain T)) : ContDiffOn ℝ k (acc g).uncurry (domain T) := by
  induction k generalizing g with
  | zero => exact contDiffOn_zero.mpr (acc_cont cg).continuousOn
  | succ k ih =>
    let D (p : ℝ × ℝ) := fderivWithin ℝ g.uncurry (domain T) p (0,1)
    have hD : ContDiffOn ℝ k D (domain T) := (h.fderivWithin (dom_unique ht) (by simp)).clm_apply contDiffOn_const
    let d (s x : ℝ) := D (projIcc 0 T ht.le s,x)
    have eq {s : ℝ} (hs : s ∈ Icc 0 T) (x : ℝ) : d s x = D (s,x) := by simp [d,projIcc_of_mem ht.le hs]
    have cd : Continuous d.uncurry := hD.continuousOn.comp_continuous
      (((continuous_subtype_val.comp (show Continuous (projIcc 0 T ht.le) from continuous_projIcc)).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨(projIcc 0 T ht.le p.1).2,trivial⟩)
    have rd : ContDiffOn ℝ k d.uncurry (domain T) := hD.congr (fun p hp => eq hp.1 p.2)
    have dx (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : HasDerivAt (g s) (d s x) x := by
      have hh := (h.differentiableOn (by simp) (s,x) ⟨hs,trivial⟩).hasFDerivWithinAt
      have dj := hh.comp_hasDerivWithinAt x (((hasDerivAt_const x s).prodMk (hasDerivAt_id x)).hasDerivWithinAt (s := univ))
        (fun _ _ => ⟨hs,trivial⟩)
      rw [eq hs]
      exact hasDerivWithinAt_univ.mp dj
    apply raise ht (a := g) (b := acc d)
    · exact fun t _ x => (acc_dt cg t x).hasDerivWithinAt
    · exact fun t htm x => acc_dx cg cd htm.1 (fun s hs => dx s ⟨hs.1,hs.2.trans htm.2⟩) x
    · exact h.of_le (by simp)
    · exact ih cd rd
end
end OMA.P513382.OvalStart.Fields
namespace OMA.P513382.OvalStart.Fields
noncomputable section
open Real Set MeasureTheory OMA.S_mo_513382
open scoped ContDiff
variable {T : ℝ} (f : Fields T)
structure Regularity : Prop where
  q : ContDiffOn ℝ ∞ f.Q.uncurry (domain T)
  b : ContDiffOn ℝ ∞ f.B.uncurry (domain T)
  a : ContDiffOn ℝ ∞ f.A.uncurry (domain T)
  m : ContDiffOn ℝ ∞ f.M (Icc 0 T)
lemma regular_v (ht : 0 < T) (reg : f.Regularity) : ContDiffOn ℝ ∞ f.v (Icc 0 T) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr f.cv.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc ht)]
    refine ⟨fun s _ => (f.v_dt s).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (((contDiffOn_infty.mp reg.m k).neg).mul ih).congr
      (fun s hs => (f.v_dt s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht s hs))
lemma regular_position (ht : 0 < T) (reg : f.Regularity) : ContDiffOn ℝ ∞ f.position.uncurry (domain T) := by
  have smPhase : ContDiffOn ℝ ∞ f.phase.uncurry (domain T) :=
    contDiffOn_infty.mpr fun k => acc_reg ht f.cA (contDiffOn_infty.mp reg.a k)
  have crot : ContDiff ℝ ∞ rot := Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have cu : ContDiff ℝ ∞ toC := (funext toCCLM_eq) ▸ toCCLM.contDiff
  have st : ContDiffOn ℝ ∞ f.tangent.uncurry (domain T) :=
    (crot.comp_contDiffOn smPhase).mul (((cu.comp U_smooth).comp contDiff_snd).contDiffOn)
  have cv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f.v p.1) (domain T) := (f.regular_v ht reg).comp contDiff_fst.contDiffOn (fun p hp => hp.1)
  have sv : ContDiffOn ℝ ∞ f.vel.uncurry (domain T) :=
    (((Complex.ofRealCLM.contDiff.comp_contDiffOn cv).mul
      (((Complex.ofRealCLM.contDiff.comp_contDiffOn reg.q).mul contDiffOn_const).add
      (Complex.ofRealCLM.contDiff.comp_contDiffOn reg.b)))).mul st
  exact (((cu.comp Z_smooth).comp contDiff_snd).contDiffOn).add
    (contDiffOn_infty.mpr fun k => acc_reg ht f.cvel (contDiffOn_infty.mp sv k))
lemma regular_labels (ht : 0 < T) (reg : f.Regularity) (l : f.Labels) :
    ContDiffOn ℝ ∞ l.X.uncurry (domain T) := by
  apply contDiffOn_infty.mpr; intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr l.cont.continuousOn
  | succ k ih =>
    let φ (p : ℝ × ℝ) := (p.1,l.X p.1 p.2)
    have hφ : MapsTo φ (domain T) (domain T) := fun _ h => ⟨h.1,trivial⟩
    have dφ : ContDiffOn ℝ k φ (domain T) := contDiffOn_fst.prodMk ih
    have rBx : ContDiffOn ℝ ∞ f.Bx.uncurry (domain T) :=
      (reg.q.pow 2).sub (reg.m.comp contDiffOn_fst (fun _ hp => hp.1))
    have ra := (contDiffOn_infty.mp rBx k).comp dφ hφ
    have ca := f.cBx.comp (continuous_fst.prodMk l.cont)
    have rjac : ContDiffOn ℝ k (f.jac l.X).uncurry (domain T) :=
      (acc_reg ht (g := fun s x => f.Bx s (l.X s x)) ca ra).neg.exp
    exact raise ht l.time (fun _ h => f.label_dx l.cont l.init l.time h)
      (((contDiffOn_infty.mp reg.b k).comp dφ hφ).neg) rjac
lemma regular_inverse (ht : 0 < T) (reg : f.Regularity) :
    ContDiffOn ℝ ∞ ((f.physical ht.le).symm : ℝ → ℝ) (Icc 0 (f.physical ht.le T)) := by
  let e := f.physical ht.le
  let V := Icc 0 (e T)
  have ee : e 0 = 0 := f.physical_zero _
  have hd : 0 < e T := by rw [← ee]; exact e.strictMono ht
  have range : MapsTo e.symm V (Icc 0 T) := fun s hs =>
    ⟨e.le_symm_apply.mpr (by rw [ee]; exact hs.1), e.symm_apply_le.mpr hs.2⟩
  apply contDiffOn_infty.mpr; intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr e.symm.continuous.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hd)]
    refine ⟨fun s _ => (f.physical_inv_d ht.le s).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have cv := (contDiffOn_infty.mp (f.regular_v ht reg) k).comp ih range
    apply ((cv.pow 2).inv (fun s _ => pow_ne_zero _ (f.v_pos _).ne')).congr
    intro s hs
    rw [(f.physical_inv_d ht.le s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hd s hs)]
    simp [rate,projIcc_of_mem ht.le (range hs),e]
lemma smooth_composition {H T : ℝ} {e : ℝ → ℝ} {a : ℝ → ℝ} {X : ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℂ}
    (de : ContDiffOn ℝ ∞ e (Icc 0 H)) (maps : MapsTo e (Icc 0 H) (Icc 0 T))
    (da : ContDiff ℝ ∞ a) (dX : ContDiffOn ℝ ∞ X.uncurry (domain T))
    (dp : ContDiffOn ℝ ∞ p.uncurry (domain T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => plane (p (e z.1) (X (e z.1) (a z.2)))) (domain H) := by
  let s (z : ℝ × ℝ) := e z.1
  have ds : ContDiffOn ℝ ∞ s (domain H) := de.comp contDiffOn_fst (fun _ hz => hz.1)
  have du : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => a z.2) (domain H) := (da.comp contDiff_snd).contDiffOn
  have dl : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => X (s z) (a z.2)) (domain H) :=
    dX.comp (ds.prodMk du) (fun _ hz => ⟨maps hz.1,trivial⟩)
  have out : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => p (s z) (X (s z) (a z.2))) (domain H) :=
    dp.comp (ds.prodMk dl) (fun _ hz => ⟨maps hz.1,trivial⟩)
  exact plane.toContinuousLinearMap.contDiff.comp_contDiffOn out
lemma inverse_maps (e : ℝ ≃o ℝ) (hz : e 0 = 0) : MapsTo e.symm (Icc 0 (e T)) (Icc 0 T) :=
  fun _ hr => ⟨e.le_symm_apply.mpr (by rw [hz]; exact hr.1), e.symm_apply_le.mpr hr.2⟩
theorem regular_material (ht : 0 < T) (reg : f.Regularity) (l : f.Labels) :
    ContDiffOn ℝ ∞ (f.material l ht.le).uncurry (domain (f.physical ht.le T)) := by
  exact smooth_composition (e := (f.physical ht.le).symm) (a := label) (X := l.X) (p := f.position)
    (f.regular_inverse ht reg) (inverse_maps _ (f.physical_zero ht.le))
    label_smooth (f.regular_labels ht reg l) (f.regular_position ht reg)
end
end OMA.P513382.OvalStart.Fields
namespace OMA.P513382.Wiener
noncomputable section
open Real Set MeasureTheory Filter
structure Rapid (T : ℝ) where
  a : W (Signal T)
  w : ∀ m, weighted m a
namespace Rapid
variable {T : ℝ}
def dmode (p : Rapid T) (n : ℤ) := freq n • p.a n
lemma dw (p : Rapid T) (m : ℕ) :
    Summable fun n => wt m n * ‖dmode p n‖ := by
  apply (p.w (m+1)).of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
  intro n
  rw [dmode,norm_smul,freq_norm,← mul_assoc,wt,wt,pow_succ]
  gcongr; linarith
def dx (p : Rapid T) : Rapid T where
  a := ⟨dmode p,one_mem.mpr (by simpa [wt] using dw p 0)⟩
  w := dw p
def add (p q : Rapid T) : Rapid T where
  a := p.a+q.a
  w m := ((p.w m).add (q.w m)).of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg ..) (norm_nonneg _))
    (fun n => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le ..) (wt_nonneg ..))
def prod (p q : Rapid T) : Rapid T := ⟨conv p.a q.a,fun m => weighted_conv (p.w m) (q.w m)⟩
def prim (p : Rapid T) : Rapid T := ⟨primitive p.a,fun m => weighted_primitive (p.w m)⟩
def rhs (q : Rapid T) := (dx (dx q)).add (dx (((q.prod q).prim).prod q))
def mode (ht : 0 ≤ T) (p : Rapid T) (n : ℤ) (s : ℝ) := p.a n (projIcc 0 T ht s)
def Dt (ht : 0 ≤ T) (p v : Rapid T) := ∀ n s, s ∈ Ioo 0 T → HasDerivAt (mode ht p n) (mode ht v n s) s
variable {ht : 0 ≤ T}
lemma dt_add {a b c d : Rapid T} (h : Dt ht a b) (k : Dt ht c d) : Dt ht (a.add c) (b.add d) :=
  fun n s hs => (h n s hs).add (k n s hs)
lemma dt_dx {a b : Rapid T} (h : Dt ht a b) : Dt ht a.dx b.dx :=
  fun n s hs => (h n s hs).const_mul (freq n)
lemma dt_prim {a b : Rapid T} (h : Dt ht a b) : Dt ht a.prim b.prim :=
  fun n s hs => (h n s hs).const_mul (freq n)⁻¹
lemma dt_prod {a b c d : Rapid T} (h : Dt ht a b) (k : Dt ht c d) :
    Dt ht (a.prod c) ((b.prod c).add (a.prod d)) := by
  intro n s hs
  let G (j : ℤ) (v : ℝ) := mode ht a j v * mode ht c (n-j) v
  let H (j : ℤ) (v : ℝ) := mode ht b j v * mode ht c (n-j) v + mode ht a j v * mode ht d (n-j) v
  have B (p q : Rapid T) (j : ℤ) (v : ℝ) : ‖mode ht p j v * mode ht q (n-j) v‖ ≤ majorant p.a q.a (n,j) :=
    (norm_mul_le ..).trans (mul_le_mul ((p.a j).norm_coe_le_norm _) ((q.a (n-j)).norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _))
  have hsumm (p q : Rapid T) (v : ℝ) : Summable (fun j => mode ht p j v * mode ht q (n-j) v) :=
    ((major_summable p.a q.a).prod_factor n).of_norm_bounded (fun j => B p q j v)
  have D := hasDerivAt_tsum_of_isPreconnected (g := G) (g' := H)
    (((major_summable b.a c.a).prod_factor n).add ((major_summable a.a d.a).prod_factor n))
    isOpen_Ioo isPreconnected_Ioo (fun j v hv => (h j v hv).mul (k (n-j) v hv))
    (fun j v _ => (norm_add_le ..).trans (add_le_add (B b c j v) (B a d j v))) hs (hsumm a c s) hs
  have eg : mode ht (a.prod c) n = (fun z => ∑' j, G j z) := funext (fun z => conv_apply _ _ _ _)
  rw [eg]
  change HasDerivAt _ (conv b.a c.a n _ + conv a.a d.a n _) s
  rw [conv_apply,conv_apply]
  apply D.congr_deriv
  exact (hsumm b c s).tsum_add (hsumm a d s)
def Reg (ht : 0 ≤ T) : ℕ → Rapid T → Prop
  | 0, _ => True
  | k+1, p => ∃ v, Dt ht p v ∧ Reg ht k v
lemma reg_dx {a : Rapid T} {k} (h : Reg ht k a) : Reg ht k a.dx := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih => obtain ⟨v,hv,r⟩ := h; exact ⟨_,dt_dx hv,ih r⟩
lemma reg_add {a b : Rapid T} {k} (h : Reg ht k a) (l : Reg ht k b) : Reg ht k (a.add b) := by
  induction k generalizing a b with
  | zero => trivial
  | succ k ih => obtain ⟨v,hv,r⟩ := h; obtain ⟨w,hw,u⟩ := l; exact ⟨_,dt_add hv hw,ih r u⟩
lemma reg_prim {a : Rapid T} {k} (h : Reg ht k a) : Reg ht k a.prim := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih => obtain ⟨v,hv,r⟩ := h; exact ⟨_,dt_prim hv,ih r⟩
lemma reg_down {k} {a : Rapid T} (h : Reg ht (k+1) a) : Reg ht k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih => obtain ⟨v,hv,r⟩ := h; exact ⟨v,hv,ih r⟩
lemma reg_prod {a b : Rapid T} {k} (h : Reg ht k a) (l : Reg ht k b) : Reg ht k (a.prod b) := by
  induction k generalizing a b with
  | zero => trivial
  | succ k ih =>
    obtain ⟨v,hv,r⟩ := h; obtain ⟨w,hw,u⟩ := l
    exact ⟨_,dt_prod hv hw,reg_add (ih r (reg_down ⟨w,hw,u⟩)) (ih (reg_down ⟨v,hv,r⟩) u)⟩
lemma reg_sol {q : Rapid T} {a : W ℂ} (e : q.a = initial T a + heatDeriv ht (flux q.a)) :
    ∀ k, Reg ht k q := by
  have eq : Dt ht q q.rhs := by
    intro n s hs
    let t : Icc (0:ℝ) T := ⟨s,hs.1.le,hs.2.le⟩
    have d := (coeff_time_deriv e n t).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    apply d.congr_deriv
    change _ = freq n*(freq n*(q.a n (projIcc 0 T ht s))) + freq n * flux q.a n (projIcc 0 T ht s)
    rw [projIcc_of_mem ht t.2]
    simp only [freq,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast]
    linear_combination -((n:ℂ)^2 * q.a n t) * Complex.I_sq
  intro k
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨_,eq,reg_add (reg_dx (reg_dx ih)) (reg_dx (reg_prod (reg_prim (reg_prod ih ih)) ih))⟩
end Rapid
end
end OMA.P513382.Wiener
namespace OMA.P513382.Wiener.Rapid
noncomputable section
open Set MeasureTheory OMA.P513382.OvalStart
variable {T : ℝ}
def field (ht : 0 ≤ T) (p : Rapid T) (m : ℕ) (s x : ℝ) := series m p.a (projIcc 0 T ht s) x
set_option maxHeartbeats 2400000 in
lemma cf (ht : 0 ≤ T) (p : Rapid T) (m : ℕ) : Continuous (field ht p m).uncurry := by
  unfold field Function.uncurry
  exact (series_continuous (p.w m)).comp (((show Continuous (projIcc 0 T ht) from continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
lemma field_t {ht : 0 ≤ T} {a b : Rapid T} (h : Dt ht a b) (m : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun t => field ht a m t x) (field ht b m s x) s := by
  let G (p : Rapid T) (n : ℤ) (t : ℝ) := term m p.a n (projIcc 0 T ht t) x
  apply hasDerivAt_tsum_of_isPreconnected (g := G a) (g' := G b)
    (b.w m) isOpen_Ioo isPreconnected_Ioo _ (fun n t _ => term_bound ..) hs
    ((a.w m).of_norm_bounded (fun n => term_bound ..)) hs
  intro n v hv
  exact (h n v hv).const_mul (freq n ^ m * wave n x)
theorem field_reg {ht : 0 < T} {k} {p : Rapid T} (r : Reg ht.le k p) (m : ℕ) :
    ContDiffOn ℝ k (field ht.le p m).uncurry (domain T) := by
  induction k generalizing m p with
  | zero => exact contDiffOn_zero.mpr (cf ..).continuousOn
  | succ k ih =>
    obtain ⟨v,hv,rv⟩ := r
    apply raise ht (a := field ht.le v m) (b := field ht.le p (m+1))
    · intro s hs x
      exact within_of_interior ((cf ..).comp (continuous_id.prodMk continuous_const))
        ((cf ..).comp (continuous_id.prodMk continuous_const)) (fun t h => field_t hv m t h x) hs
    · exact fun t _ x => series_spatial p.w m _ x
    · exact ih rv m
    · exact ih (reg_down ⟨v,hv,rv⟩) (m+1)
lemma mode_reg {ht : 0 < T} {k} {p : Rapid T} (r : Reg ht.le k p) (n : ℤ) :
    ContDiffOn ℝ k (mode ht.le p n) (Icc 0 T) := by
  have cm (q : Rapid T) : Continuous (mode ht.le q n) := (q.a n).continuous.comp continuous_projIcc
  induction k generalizing p with
  | zero => exact contDiffOn_zero.mpr (cm p).continuousOn
  | succ k ih =>
    obtain ⟨v,hv,rv⟩ := r
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc ht)]
    have d := fun s hs => within_of_interior (cm p) (cm v) (hv n) (s := s) hs
    exact ⟨fun s hs => (d s hs).differentiableWithinAt,by simp,
      (ih rv).congr (fun s hs => (d s hs).derivWithin (uniqueDiffOn_Icc ht s hs))⟩
end
end OMA.P513382.Wiener.Rapid
namespace OMA.P513382.OvalStart
noncomputable section
open Real Set MeasureTheory Wiener
open scoped ContDiff
set_option maxHeartbeats 2400000 in
theorem exists_regular_fields : ∃ (T : ℝ) (_ : 0 < T) (f : Fields T), f.Regularity := by
  obtain ⟨T,ht,q,e,hq,w,init⟩ := exists_oval_turning
  let t (s : ℝ) := projIcc 0 T ht.le s
  have ct : Continuous t := continuous_projIcc
  let b := primitive (conv q q)
  have wb (m) : weighted m b := weighted_primitive (weighted_conv (w m) (w m))
  let S (m : ℕ) (a : W (Signal T)) (s x : ℝ) := (series m a (t s) x).re
  have cs (m : ℕ) (a : W (Signal T)) (h : weighted m a) : Continuous (Function.uncurry (S m a)) :=
    Complex.continuous_re.comp ((series_continuous h).comp ((ct.comp continuous_fst).prodMk continuous_snd))
  have ds (m : ℕ) (a : W (Signal T)) (h : ∀ j, weighted j a) (s x : ℝ) :
      HasDerivAt (S m a s) (S (m+1) a s x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (series_spatial h m (t s) x)
  have ps (m : ℕ) (a : W (Signal T)) (s : ℝ) : Function.Periodic (S m a s) (2*π) :=
    fun x => congrArg Complex.re (series_period m a (t s) x)
  let A (s x : ℝ) := S 1 q s x + S 0 (flux q) s x
  let D (s x : ℝ) := S 2 q s x + S 1 (flux q) s x
  let M (s : ℝ) := ((conv q q) 0 (t s)).re
  have realQ (s x : ℝ) := Complex.conj_eq_iff_re.mp (series_real hq (t s) x)
  refine ⟨T,ht,⟨S 0 q,S 0 b,A,D,M,cs _ _ (w 0),cs _ _ (wb 0),
    (cs _ _ (w 1)).add (cs _ _ (weighted_flux (w 0))),
    (cs _ _ (w 2)).add (cs _ _ (weighted_flux (w 1))),
    Complex.continuous_re.comp (((conv q q) 0).continuous.comp ct),
    ps _ _,ps _ _,(fun s x => congrArg₂ (·+·) (ps 1 q s x) (ps 0 (flux q) s x)),?_,?_,?_,?_,?_⟩,?_⟩
  · intro s x
    apply (ds 0 q w s x).congr_deriv
    have H := series_conv b q (t s) x
    change series 0 (flux q) (t s) x = _ at H
    rw [← realQ s x] at H
    simp [A,S,H]
  · intro s x
    have h := primitive_deriv (fun j => weighted_conv (w j) (w j)) (t s) x
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).congr_deriv
    rw [series_conv,← realQ s x]
    simp [S,M,pow_two]
  · intro s x; exact (ds 1 q w s x).add (ds 0 (flux q) (fun j => weighted_flux (w j)) s x)
  · intro s hs x
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (series_time e w 0 hs x)
    simpa [D,S,t,projIcc_of_mem ht.le (show s ∈ Icc 0 T from ⟨hs.1.le,hs.2.le⟩)] using! h
  · funext x
    change (series 0 q (projIcc 0 T ht.le 0) x).re = _
    rw [projIcc_of_mem ht.le ⟨le_rfl,ht.le⟩,init]; rfl
  · let p : Rapid T := ⟨q,w⟩
    have rq (k) : Rapid.Reg ht.le k p := Rapid.reg_sol e k
    have rr (a : Rapid T) (ha : ∀ k, Rapid.Reg ht.le k a) (m) :
        ContDiffOn ℝ ∞ (S m a.a).uncurry (domain T) :=
      contDiffOn_infty.mpr fun k => Complex.reCLM.contDiff.comp_contDiffOn (Rapid.field_reg (ht := ht) (ha k) m)
    have rb (k) := Rapid.reg_prim (Rapid.reg_prod (rq k) (rq k))
    have rflux (k) := Rapid.reg_prod (rb k) (rq k)
    refine ⟨rr p rq 0,rr _ rb 0,(rr p rq 1).add (rr _ rflux 0),?_⟩
    exact contDiffOn_infty.mpr fun k => Complex.reCLM.contDiff.comp_contDiffOn
      (Rapid.mode_reg (ht := ht) (Rapid.reg_prod (rq k) (rq k)) 0)
end
end OMA.P513382.OvalStart

namespace OMA.P513382
open OMA.S_mo_513382 Set Metric MeasureTheory Real

/-- Short-time existence for the initial oval, in material coordinates. -/
theorem exists_oval_flow :
    ∃ (T : ℝ) (γ : ℝ → ℝ → E), 0 < T ∧ IsFlow T γ ∧
      ContDiff ℝ 2 (Function.uncurry γ) ∧ γ 0 = ovalParam := by
  suffices reg : ∃ (T : ℝ) (ht : 0 < T) (f : OvalStart.Fields T),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f.material (f.labels ht) ht.le).uncurry
        (Icc 0 (f.physical ht.le T) ×ˢ univ) by
    obtain ⟨T,ht,f,c⟩ := reg
    have d := (f.physical ht.le).strictMono ht
    rw [f.physical_zero ht.le] at d
    exact flow_of_local_evolution d (c.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      ((contDiffOn_infty.mp c 2).mono (prod_mono Ico_subset_Icc_self Subset.rfl))
      (f.material_init _ _) (fun t _ => f.material_per _ _ t) (fun _ hr => f.material_law _ _ hr)
  obtain ⟨T,ht,f,hf⟩ := OvalStart.exists_regular_fields
  exact ⟨T,ht,f,f.regular_material ht hf _⟩

theorem exists_started_flow :
    ∃ (T : ℝ) (γ V : ℝ → ℝ → E), 0 < T ∧ IsFlow T γ ∧ SmoothStart γ V := by
  obtain ⟨T,γ,hT,flow,c,init⟩ := exists_oval_flow
  obtain ⟨V,start⟩ := smoothStart_of_flow hT flow c init
  exact ⟨T,γ,V,hT,flow,start⟩

open Filter Topology in
lemma stable_interval_pos {F : ℝ × ℝ → ℝ} {a b : ℝ} (hc : Continuous F)
    (h : ∀ u ∈ Icc a b, 0 < F (0,u)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ Icc a b, 0 < F (t,u) := by
  have sub : ({0} : Set ℝ) ×ˢ Icc a b ⊆ {p | 0 < F p} := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    obtain rfl : t = 0 := ht
    exact h u hu
  obtain ⟨U,W,hU,_,mU,mW,hm⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_lt continuous_const hc) sub
  exact Filter.mem_of_superset (hU.mem_nhds (mU (mem_singleton _))) fun t ht u hu => hm ⟨ht,mW hu⟩

open Filter Topology in
theorem local_green_identity {T : ℝ} {γ V : ℝ → ℝ → E} (hT : 0 < T)
    (flow : IsFlow T γ) (start : SmoothStart γ V) :
    ∃ d > 0, ∀ t ∈ Ico 0 d, areaAt γ t = green γ t := by
  let y (t u : ℝ) := γ t u 1
  let x (t u : ℝ) := γ t u 0
  let v (t : ℝ) := deriv (y t)
  let a (t : ℝ) := deriv (v t)
  have cy : ContDiff ℝ 2 (Function.uncurry y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp start.joint_c2
  have cx : Continuous (Function.uncurry x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp start.continuous
  have cv : ContDiff ℝ 1 (Function.uncurry v) := spatial_diff cy (by norm_num) (by norm_num)
  have ca : Continuous (Function.uncurry a) := (spatial_diff (m := 0) cv (by norm_num) (by norm_num)).continuous
  let k := 2*π
  have hk : 0 < k := by dsimp [k]; positivity
  have yy : y 0 = fun u => sin (k*u) := by ext u; dsimp [y]; rw [start.initial]; rfl
  have dk (u : ℝ) : HasDerivAt (fun z : ℝ => k*z) k u := by
    simpa using (hasDerivAt_id u).const_mul k
  have vv (u : ℝ) : v 0 u = cos (k*u)*k := by
    change deriv (y 0) u = _
    rw [yy]
    exact ((Real.hasDerivAt_sin _).comp u (dk u)).deriv
  have aa (u : ℝ) : a 0 u = (-sin (k*u)*k)*k := by
    change deriv (v 0) u = _
    rw [show v 0 = _ from funext vv]
    exact (((Real.hasDerivAt_cos _).comp u (dk u)).mul_const k).deriv
  have rise := stable_interval_pos (F := Function.uncurry v) cv.continuous
    (a := -(1/8)) (b := 1/8) (by
      intro u hu
      change 0 < v 0 u
      rw [vv]
      apply mul_pos _ hk
      apply cos_pos_of_mem_Ioo
      dsimp [k]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu.1 pi_pos.le,
        mul_le_mul_of_nonneg_left hu.2 pi_pos.le,pi_pos])
  have fall := stable_interval_pos (F := fun p => -v p.1 p.2) cv.continuous.neg
    (a := 3/8) (b := 5/8) (by
      intro u hu
      rw [vv,neg_pos]
      apply mul_neg_of_neg_of_pos _ hk
      apply cos_neg_of_pi_div_two_lt_of_lt <;> dsimp [k] <;>
        nlinarith [mul_le_mul_of_nonneg_left hu.1 pi_pos.le,mul_le_mul_of_nonneg_left hu.2 pi_pos.le,pi_pos])
  have cup := stable_interval_pos (F := Function.uncurry a) ca
    (a := -(3/8)) (b := -(1/8)) (by
      intro u hu
      change 0 < a 0 u
      rw [aa]
      apply mul_pos _ hk
      apply mul_pos _ hk
      apply neg_pos.mpr
      apply sin_neg_of_neg_of_neg_pi_lt <;> dsimp [k] <;>
        nlinarith [mul_le_mul_of_nonneg_left hu.1 pi_pos.le,mul_le_mul_of_nonneg_left hu.2 pi_pos.le,pi_pos])
  have cap := stable_interval_pos (F := fun p => -a p.1 p.2) ca.neg
    (a := 1/8) (b := 3/8) (by
      intro u hu
      rw [aa,neg_pos]
      apply mul_neg_of_neg_of_pos _ hk
      apply mul_neg_of_neg_of_pos _ hk
      apply neg_neg_of_pos
      apply sin_pos_of_pos_of_lt_pi <;> dsimp [k] <;>
        nlinarith [mul_le_mul_of_nonneg_left hu.1 pi_pos.le,mul_le_mul_of_nonneg_left hu.2 pi_pos.le,pi_pos])
  have sample := stable_interval_pos (F := fun p => x p.1 0 - x p.1 p.2)
    ((cx.comp (continuous_fst.prodMk continuous_const)).sub cx)
    (a := 1/8) (b := 7/8) (by
      intro u hu
      apply sub_pos.mpr
      dsimp only [x]
      rw [start.initial]
      change stretch (cos (k*u)) < stretch (cos (k*0))
      rw [mul_zero,cos_zero]
      apply stretch_strictMono
      apply lt_of_le_of_ne (cos_le_one _)
      intro he
      obtain ⟨n,hn⟩ := (cos_eq_one_iff _).1 he
      have eq : (n : ℝ) = u := by apply mul_left_cancel₀ hk.ne'; dsimp [k] at *; linarith
      have lo : (0:ℝ) < n := by linarith [hu.1]
      have hi : (n:ℝ) < 1 := by linarith [hu.2]
      have lo' : (0:ℤ) < n := by exact_mod_cast lo
      have hi' : n < (1:ℤ) := by exact_mod_cast hi
      omega)
  have evt := rise.and (fall.and (cup.and (cap.and sample)))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp evt
  refine ⟨min d T,lt_min hd hT,?_⟩
  intro t ht
  have hball : t ∈ ball (0:ℝ) d := by
    simpa [mem_ball,Real.dist_eq,abs_of_nonneg ht.1] using ht.2.trans_le (min_le_left d T)
  obtain ⟨r,f,c,b,s⟩ := hd' hball
  have ⟨per,inj⟩ : Function.Periodic (γ t) 1 ∧ InjOn (γ t) (Ico 0 1) := by
    rcases ht.1.eq_or_lt with e | e
    · subst t
      rw [start.initial]
      exact ⟨oval_periodic,oval_inj⟩
    · have h : t ∈ Ioo 0 T := ⟨e,ht.2.trans_le (min_le_right d T)⟩
      exact ⟨flow.2.1 t h,flow.2.2.1 t h⟩
  have cs : ContDiff ℝ 2 (γ t) := start.joint_c2.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨l,hl,m,hm,up,down⟩ := two_turns (y := y t)
    (cy.continuous.comp (continuous_const.prodMk continuous_id))
    (cv.continuous.comp (continuous_const.prodMk continuous_id))
    (fun u => congrArg (fun z : E => z 1) (per u)) r (fun u hu => neg_pos.mp (f u hu)) c
    (fun u hu => neg_pos.mp (b u hu))
  apply green_of_arcs (l := l) (m := m) (w := 0)
    (by linarith [hl.2,hm.1]) (by linarith [hl.1,hm.2]) cs.continuous
    (cs.continuous_deriv (by norm_num)) (cs.differentiable (by norm_num)) per up down
    (shifted_inj (by linarith [hl.1]) (by linarith [hl.2]) per inj)
    (by constructor <;> linarith [hl.2,hm.1])
  intro u hu
  exact sub_pos.mp (s u ⟨hm.1.trans hu.1,by linarith [hu.2,hl.2]⟩)

open Filter Topology in
theorem eventual_area_bounds {A : ℝ → ℝ} (h₀ : A 0 = 2*π)
    (hd : HasDerivWithinAt A (-(2*π)) (Ici 0) 0) :
    ∃ d > 0, ∀ t ∈ Ioo (0:ℝ) d, AreaBounds A t := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd
  rw [show Ici (0:ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]] at ht
  have hp := Real.pi_pos
  have h₁ := ht.eventually_const_lt (show -(9*π/4) < -(2*π) by linarith)
  have h₂ := ht.eventually_lt_const (show -(2*π) < 0 by linarith)
  obtain ⟨d,hd',h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h₁.and h₂)
  refine ⟨d,hd',fun t htd => ?_⟩
  have ⟨ha,hb⟩ := h htd
  change -(9*π/4) < slope A 0 t at ha
  change slope A 0 t < 0 at hb
  rw [slope_def_field, sub_zero, h₀, lt_div_iff₀ htd.1] at ha
  rw [slope_def_field, sub_zero, h₀, div_lt_iff₀ htd.1] at hb
  constructor <;> linarith

theorem disproof_of_green_flow {T d : ℝ} {γ V : ℝ → ℝ → E} (hT : 0 < T) (hd : 0 < d)
    (flow : IsFlow T γ) (start : SmoothStart γ V)
    (green_id : ∀ t ∈ Ico 0 d, areaAt γ t = green γ t) :
    ¬ (type_of% @OMA.S_mo_513382.main) := by
  obtain ⟨ha, ha'⟩ := initial_area_of_green hT hd flow start green_id
  obtain ⟨e, he, area⟩ := eventual_area_bounds ha ha'
  have restricted := flow_restrict flow (min_le_left T e)
  obtain ⟨_, ht, hf, hb⟩ := bounds_of_start (lt_min hT he) restricted start
    (fun t h => area t ⟨h.1, lt_of_lt_of_le h.2 (min_le_right _ _)⟩)
  exact disproof_of_oval ht hf hb

theorem disproof_of_started_flow {T : ℝ} {γ V : ℝ → ℝ → E} (hT : 0 < T)
    (flow : IsFlow T γ) (start : SmoothStart γ V) :
    ¬ (type_of% @OMA.S_mo_513382.main) := by
  obtain ⟨_,hd,h⟩ := local_green_identity hT flow start
  exact disproof_of_green_flow hT hd flow start h

end OMA.P513382

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513382.main) := by
  obtain ⟨_, _, _, hT, flow, start⟩ := P513382.exists_started_flow
  exact P513382.disproof_of_started_flow hT flow start

