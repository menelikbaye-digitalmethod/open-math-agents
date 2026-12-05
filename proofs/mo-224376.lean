import OMAStatements.S_mo_224376

namespace OMA.S_mo_224376

private def rotate (v : State) : State :=
  (v.1, v.2.2.2, v.2.1, v.2.2.1)

private def frame (n : ℕ) (v : State) : State :=
  if n % 3 = 0 then v else if n % 3 = 1 then rotate v else rotate (rotate v)

private noncomputable def framedUpdate (printed : Bool) (v : State) : State :=
  let q := multiply v
  (q.1, q.2.2.1, q.2.2.2 + correction printed q.2.2.1, q.2.1)

private theorem multiply_rotate (v : State) : multiply (rotate v) = rotate (multiply v) := by
  obtain ⟨w, x, y, z⟩ := v
  simp only [multiply, rotate, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem frame_update (printed : Bool) (n : ℕ) (v : State) :
    update printed n (frame n v) = frame (n + 1) (framedUpdate printed v) := by
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with h | h | h
  · have h' : (n + 1) % 3 = 1 := by omega
    simp [update, frame, framedUpdate, h, h', rotate]
  · have h' : (n + 1) % 3 = 2 := by omega
    norm_num [frame, h, h']
    simp only [update, h, multiply_rotate]
    rfl
  · have h' : (n + 1) % 3 = 0 := by omega
    norm_num [frame, h, h']
    simp only [update, h, multiply_rotate]
    rfl

-- In the rotating frame these centers form a six-cycle. The remaining
-- displacement lies in a plane with recurrence xₙ₊₂ = rate * xₙ₊₁ - xₙ.
private noncomputable def centerState (printed : Bool) (i : Fin 6) : State :=
  if printed then
    ![(23 / 27, 4 / 27, 1 / 27, -4 / 27), (11 / 27, 16 / 27, 16 / 27, 11 / 27),
      (-16 / 27, 16 / 27, 19 / 27, 11 / 27), (-31 / 27, 4 / 27, 1 / 27, -4 / 27),
      (-16 / 27, -11 / 27, -11 / 27, -16 / 27), (11 / 27, -11 / 27, -8 / 27, -16 / 27)] i
  else
    ![(43 / 55, 12 / 55, -3 / 55, -12 / 55), (23 / 55, 32 / 55, -8 / 55, 23 / 55),
      (-12 / 55, 12 / 55, -3 / 55, 43 / 55), (-32 / 55, -23 / 55, -8 / 55, 23 / 55),
      (-12 / 55, -43 / 55, -3 / 55, -12 / 55), (23 / 55, -23 / 55, -8 / 55, -32 / 55)] i

private noncomputable def rate (printed : Bool) : ℝ :=
  if printed then 5 / 4 else 3 / 4

private def floorValue (printed : Bool) (i : Fin 6) : ℤ :=
  if printed then ![0, 0, 0, -1, -1, 0] i else ![0, 0, -1, -1, -1, 0] i

private noncomputable def wave (printed : Bool) (n : ℕ) : ℝ :=
  radius printed * Real.cos (↑n * angle printed)

private noncomputable def displaced (c : State) (x y : ℝ) : State :=
  (c.1 + x, c.2.1 - x, c.2.2.1 + x - 2 * y, c.2.2.2 + x)

private theorem cos_angle (printed : Bool) : Real.cos (angle printed) = rate printed / 2 := by
  cases printed <;> norm_num [angle, rate, Real.cos_arccos]

private theorem wave_recurrence (printed : Bool) (n : ℕ) :
    wave printed (n + 2) = rate printed * wave printed (n + 1) - wave printed n := by
  have h := Real.cos_add_cos (↑(n + 2) * angle printed) (↑n * angle printed)
  push_cast at h ⊢
  rw [show (((n : ℝ) + 2) * angle printed + n * angle printed) / 2 =
    ((n : ℝ) + 1) * angle printed by ring,
    show (((n : ℝ) + 2) * angle printed - n * angle printed) / 2 = angle printed by ring,
    cos_angle] at h
  unfold wave
  push_cast
  linear_combination radius printed * h

private theorem wave_bound (printed : Bool) (n : ℕ) :
    -radius printed ≤ wave printed n ∧ wave printed n ≤ radius printed := by
  have hr : 0 ≤ radius printed := by cases printed <;> norm_num [radius]
  unfold wave
  constructor
  · simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (↑n * angle printed)) hr
  · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (↑n * angle printed)) hr

private theorem phase_floor (printed : Bool) (i : Fin 6) (y : ℝ)
    (hl : -radius printed ≤ y) (hu : y ≤ radius printed) :
    ⌊(multiply (centerState printed i)).2.2.1 - y⌋ = floorValue printed i := by
  apply Int.floor_eq_iff.mpr
  cases printed <;> fin_cases i <;>
    norm_num [centerState, multiply, floorValue, radius, Matrix.cons_val] at hl hu ⊢ <;>
    constructor <;> linarith

private theorem phase_update (printed : Bool) (i : Fin 6) (x y : ℝ)
    (hl : -radius printed ≤ y) (hu : y ≤ radius printed) :
    framedUpdate printed (displaced (centerState printed i) x y) =
      displaced (centerState printed (i + 1)) y (rate printed * y - x) := by
  have hsource (c : State) : (multiply (displaced c x y)).2.2.1 = (multiply c).2.2.1 - y := by
    obtain ⟨w, a, b, d⟩ := c
    simp only [multiply, displaced]
    ring
  simp only [framedUpdate, correction]
  rw [show ⌊(multiply (displaced (centerState printed i) x y)).2.2.1⌋ =
      floorValue printed i by rw [hsource, phase_floor printed i y hl hu]]
  cases printed <;> fin_cases i <;>
    norm_num [multiply, displaced, centerState, floorValue, rate, Prod.mk.injEq,
      Matrix.cons_val, Fin.add_def] <;>
    (repeat' apply And.intro) <;> first | trivial | ring

private theorem phase_succ (n : ℕ) : phase (n + 1) = phase n + 1 := by
  apply Fin.ext
  simp only [phase, Fin.val_add, Fin.val_ofNat]
  omega

private theorem orbit_eq (printed : Bool) (n : ℕ) :
    orbit printed n =
      frame n (displaced (centerState printed (phase n)) (wave printed n) (wave printed (n + 1))) := by
  induction n with
  | zero =>
    cases printed <;>
      norm_num [orbit, frame, displaced, phase, centerState, wave, radius, cos_angle, rate,
        Matrix.cons_val, Prod.mk.injEq]
  | succ n ih =>
    rw [orbit, ih, frame_update,
      phase_update printed (phase n) _ _ (wave_bound printed (n + 1)).1
        (wave_bound printed (n + 1)).2,
      ← wave_recurrence]
    simp only [phase_succ]

private theorem orbit_real (printed : Bool) (n : ℕ) :
    (orbit printed n).1 = center printed (phase n) + wave printed n := by
  rw [orbit_eq]
  have hf (v : State) : (frame n v).1 = v.1 := by
    simp only [frame]
    repeat' split
    all_goals rfl
  rw [hf]
  generalize (phase n) = i
  cases printed <;> fin_cases i <;> rfl

private theorem plot_eq (printed : Bool) (n : ℕ) :
    plot printed n =
      ellipsePoint printed (phase n) ((↑n * angle printed : ℝ) : Real.Angle) := by
  simp only [plot, orbit_real, ellipsePoint, wave, Real.Angle.cos_coe, phase_succ,
    ← Real.Angle.coe_add]
  push_cast
  rw [add_mul, one_mul]

private theorem irrational_rotation (printed : Bool) :
    Irrational ((6 * angle printed) / (2 * Real.pi)) := by
  rintro ⟨q, hq⟩
  have hangle : angle printed = ((q / 3 : ℚ) : ℝ) * Real.pi := by
    have h := (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hq.symm
    push_cast
    linarith
  have hcos : ∃ q : ℚ, Real.cos (angle printed) = q := by
    cases printed
    · exact ⟨3 / 8, by norm_num [angle, Real.cos_arccos]⟩
    · exact ⟨5 / 8, by norm_num [angle, Real.cos_arccos]⟩
  have h := niven ⟨q / 3, hangle⟩ hcos
  cases printed <;> norm_num [cos_angle, rate] at h

private theorem ellipse_continuous (printed : Bool) (i : Fin 6) :
    Continuous (ellipsePoint printed i) := by
  unfold ellipsePoint
  exact (continuous_const.add (continuous_const.mul Real.Angle.continuous_cos)).prodMk
    (continuous_const.add (continuous_const.mul
      (Real.Angle.continuous_cos.comp (continuous_id.add continuous_const))))

private theorem ellipse_closure (printed : Bool) (i : Fin 6) :
    closure (Set.range fun n : ℕ => plot printed (6 * (n + 1) + i.val)) =
      Set.range (ellipsePoint printed i) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := (inferInstance : CompactSpace (AddCircle (2 * Real.pi)))
  let a : ℝ := 6 * angle printed
  let b : ℝ := (6 + (i.val : ℝ)) * angle printed
  let f : ℕ → Real.Angle := fun n => n • (a : Real.Angle)
  let g : Real.Angle → Real.Angle := fun t => t + (b : Real.Angle)
  have hf : DenseRange f := denseRange_zsmul_iff_nsmul.mp
    (AddCircle.denseRange_zsmul_coe_iff.mpr (irrational_rotation printed))
  have hg : Function.Surjective g := fun t => ⟨t - (b : Real.Angle), sub_add_cancel _ _⟩
  have hd : DenseRange (g ∘ f) :=
    hg.denseRange.comp hf (continuous_id.add continuous_const)
  have hplot (n : ℕ) :
      plot printed (6 * (n + 1) + i.val) = ellipsePoint printed i ((g ∘ f) n) := by
    rw [plot_eq, show phase (6 * (n + 1) + i.val) = i by
      apply Fin.ext
      simp only [phase, Fin.val_ofNat]
      have := i.isLt
      omega]
    simp only [Function.comp_apply, f, g, ← Real.Angle.coe_nsmul, ← Real.Angle.coe_add,
      nsmul_eq_mul, a, b]
    congr 2
    push_cast
    ring
  simp only [hplot]
  change closure (Set.range (ellipsePoint printed i ∘ (g ∘ f))) = _
  rw [Set.range_comp]
  have hc := ellipse_continuous printed i
  rw [← closure_image_closure hc, hd.closure_range, Set.image_univ,
    (isCompact_range hc).isClosed.closure_eq]

private theorem ellipse_distinct (printed : Bool) :
    Function.Injective (fun i : Fin 6 => Set.range (ellipsePoint printed i)) := by
  have hr : 0 ≤ radius printed := by cases printed <;> norm_num [radius]
  have hcos (a : Real.Angle) : a.cos ≤ 1 := by
    rw [← Real.Angle.coe_toReal a, Real.Angle.cos_coe]
    exact Real.cos_le_one _
  have hfirst (i : Fin 6) :
      IsGreatest (Prod.fst '' Set.range (ellipsePoint printed i)) (center printed i + radius printed) := by
    refine ⟨⟨ellipsePoint printed i 0, Set.mem_range_self _, ?_⟩, ?_⟩
    · simp [ellipsePoint]
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      change center printed i + radius printed * a.cos ≤ _
      linarith [mul_le_mul_of_nonneg_left (hcos a) hr]
  have hsecond (i : Fin 6) :
      IsGreatest (Prod.snd '' Set.range (ellipsePoint printed i))
        (center printed (i + 1) + radius printed) := by
    refine ⟨⟨ellipsePoint printed i (- (angle printed : Real.Angle)), Set.mem_range_self _, ?_⟩, ?_⟩
    · simp [ellipsePoint]
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      change center printed (i + 1) + radius printed * (a + (angle printed : Real.Angle)).cos ≤ _
      linarith [mul_le_mul_of_nonneg_left (hcos (a + (angle printed : Real.Angle))) hr]
  intro i j h
  change Set.range (ellipsePoint printed i) = Set.range (ellipsePoint printed j) at h
  have hi : center printed i + radius printed = center printed j + radius printed :=
    (hfirst i).unique (h.symm ▸ hfirst j)
  have hj : center printed (i + 1) + radius printed = center printed (j + 1) + radius printed :=
    (hsecond i).unique (h.symm ▸ hsecond j)
  cases printed <;> fin_cases i <;> fin_cases j <;>
    try rfl
  all_goals norm_num [center, Matrix.cons_val, Fin.add_def] at hi
  all_goals norm_num [center, Matrix.cons_val, Fin.add_def] at hj

end OMA.S_mo_224376

theorem OMA.solution : type_of% @OMA.S_mo_224376.main := by
  intro printed
  have hr : 0 < OMA.S_mo_224376.radius printed := by
    cases printed <;> norm_num [OMA.S_mo_224376.radius]
  have hs : Real.sin (OMA.S_mo_224376.angle printed) ≠ 0 := by
    intro h
    have hsq := Real.sin_sq_add_cos_sq (OMA.S_mo_224376.angle printed)
    rw [h, OMA.S_mo_224376.cos_angle] at hsq
    cases printed <;> norm_num [OMA.S_mo_224376.rate] at hsq
  exact ⟨hr, hs, OMA.S_mo_224376.plot_eq printed, OMA.S_mo_224376.ellipse_closure printed,
    OMA.S_mo_224376.ellipse_distinct printed⟩
