import OMAStatements.S_mo_358376

-- Problem: a path in an orbit space with no continuous lift (MathOverflow 358376).
-- G = ℤ (discrete) acts on X = ℝ² by n • (x, y) = (x, y + n x). Orbits are {p} when x = 0 and
-- {x} × (y + xℤ) otherwise, all closed. The path t ↦ [(t, sin(1/t))], [(0,0)] at t = 0, is
-- continuous in X/G (the orbit of (t, sin(1/t)) meets the ball of radius |t| around (0,0)), but a
-- lift would be (t, sin(1/t) + n t) with n constant on [a, b] (intermediate value theorem), and
-- at 1/a = 3π/2 + 2πk, 1/b = π/2 + 2πk the values -1 + n a, 1 + n b cannot both be near 0.

namespace OMA.P358376

abbrev G := Multiplicative ℤ
abbrev X := ℝ × ℝ

instance act : MulAction G X where
  smul g p := (p.1, p.2 + ((Multiplicative.toAdd g : ℤ) : ℝ) * p.1)
  one_smul p := by
    show (p.1, p.2 + ((Multiplicative.toAdd (1 : G) : ℤ) : ℝ) * p.1) = p
    simp
  mul_smul g h p := by
    show (p.1, p.2 + ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) * p.1) =
      (p.1, (p.2 + ((Multiplicative.toAdd h : ℤ) : ℝ) * p.1) + ((Multiplicative.toAdd g : ℤ) : ℝ) * p.1)
    simp only [toAdd_mul, Int.cast_add, Prod.mk.injEq, true_and]
    ring

theorem smul_def (g : G) (p : X) : g • p = (p.1, p.2 + ((Multiplicative.toAdd g : ℤ) : ℝ) * p.1) := rfl

instance : ContinuousSMul G X := by
  constructor
  have : (fun q : G × X => q.1 • q.2) =
      fun q => (q.2.1, q.2.2 + ((Multiplicative.toAdd q.1 : ℤ) : ℝ) * q.2.1) := rfl
  rw [this]
  have hc : Continuous (fun g : G => ((Multiplicative.toAdd g : ℤ) : ℝ)) := continuous_of_discreteTopology
  fun_prop

theorem mem_orbit (p q : X) : q ∈ MulAction.orbit G p ↔ q.1 = p.1 ∧ ∃ n : ℤ, q.2 = p.2 + n * p.1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨rfl, Multiplicative.toAdd g, rfl⟩
  · rintro ⟨h1, n, h2⟩
    refine ⟨Multiplicative.ofAdd n, ?_⟩
    show Multiplicative.ofAdd n • p = q
    rw [smul_def]
    ext
    · exact h1.symm
    · simp [h2]

theorem orbit_closed (p : X) : IsClosed (MulAction.orbit G p) := by
  by_cases hp : p.1 = 0
  · have : MulAction.orbit G p = {p} := by
      ext q
      rw [mem_orbit, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, n, h2⟩
        ext
        · exact h1
        · rw [h2, hp]; ring
      · rintro rfl; exact ⟨rfl, 0, by simp⟩
    rw [this]; exact isClosed_singleton
  · have : MulAction.orbit G p = {q | q.1 = p.1} ∩
        (fun q : X => (q.2 - p.2) / p.1) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
      ext q
      rw [mem_orbit]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨h1, n, h2⟩
        exact ⟨h1, n, by rw [h2]; field_simp; ring⟩
      · rintro ⟨h1, n, h2⟩
        refine ⟨h1, n, ?_⟩
        rw [h2]; field_simp; ring
    rw [this]
    exact (isClosed_eq continuous_fst continuous_const).inter
      (Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop))


abbrev Q := Quotient (MulAction.orbitRel G X)

noncomputable def f (t : ℝ) : X := if t = 0 then (0, 0) else (t, Real.sin (1 / t))

noncomputable def P (t : ℝ) : Q := Quotient.mk _ (f t)

theorem mk_eq_iff (a b : X) : (Quotient.mk (MulAction.orbitRel G X) a = Quotient.mk _ b) ↔
    a ∈ MulAction.orbit G b := Quotient.eq

theorem P_cont : Continuous P := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, tendsto_nhds]
    intro U hU hPU
    have hV : IsOpen ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹' U) :=
      hU.preimage continuous_quotient_mk'
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ (Quotient.mk (MulAction.orbitRel G X)) ⁻¹' U := by
      simpa [P, f] using hPU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV _ h0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    by_cases hs0 : s = 0
    · subst hs0; exact hPU
    · set x := -Real.sin (1 / s) / s
      set n := round x
      have hn := abs_sub_round x
      have key : Quotient.mk (MulAction.orbitRel G X) (s, Real.sin (1 / s) + n * s) = P s := by
        rw [P, f, if_neg hs0, mk_eq_iff, mem_orbit]
        exact ⟨rfl, n, rfl⟩
      show P s ∈ U
      rw [← key]
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have e : Real.sin (1 / s) + n * s = s * (n - x) := by
        simp only [x]; field_simp; ring
      rw [e, abs_mul, max_lt_iff]
      refine ⟨hs, ?_⟩
      have : |(n : ℝ) - x| ≤ 1 / 2 := by rw [abs_sub_comm]; exact hn
      have hs' : 0 ≤ |s| := abs_nonneg s
      nlinarith
  · have hev : P =ᶠ[nhds t] fun s => Quotient.mk (MulAction.orbitRel G X) (s, Real.sin (1 / s)) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp [P, f, hs]
    refine ContinuousAt.congr ?_ hev.symm
    apply continuous_quotient_mk'.continuousAt.comp
    apply ContinuousAt.prodMk continuousAt_id
    exact (Real.continuous_sin.continuousAt).comp (continuousAt_const.div continuousAt_id ht)


theorem no_lift (γ : C(unitInterval, X))
    (hγ : ∀ t : unitInterval, Quotient.mk (MulAction.orbitRel G X) (γ t) = P t) : False := by
  set g : ℝ → X := fun t => γ (Set.projIcc 0 1 zero_le_one t)
  have hg : Continuous g := γ.continuous.comp continuous_projIcc
  have hgP : ∀ t ∈ Set.Icc (0 : ℝ) 1, Quotient.mk (MulAction.orbitRel G X) (g t) = P t := by
    intro t ht
    have := hγ ⟨t, ht⟩
    simp only [g, Set.projIcc_of_mem _ ht]
    exact this
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ 0 → ∃ n : ℤ, (g t).2 = Real.sin (1 / t) + n * t := by
    intro t ht ht0
    have := hgP t ht
    rw [P, f, if_neg ht0, mk_eq_iff, mem_orbit] at this
    exact this.2
  have hzero : (g 0).2 = 0 := by
    have := hgP 0 ⟨le_rfl, zero_le_one⟩
    rw [P, f, if_pos rfl, mk_eq_iff, mem_orbit] at this
    obtain ⟨_, n, hn⟩ := this
    rw [hn]; simp
  have hc2 : Continuous fun t => (g t).2 := continuous_snd.comp hg
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hc2 0 (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hpi := Real.pi_gt_three
  set A : ℝ := 3 * Real.pi / 2 + 2 * Real.pi * k
  set B : ℝ := Real.pi / 2 + 2 * Real.pi * k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB : 1 < B := by simp only [B]; nlinarith
  have hAB : B < A := by simp only [A, B]; nlinarith
  have hBk : (k : ℝ) < B := by simp only [B]; nlinarith
  set a := 1 / A
  set b := 1 / B
  have ha0 : 0 < a := by simp only [a]; apply div_pos one_pos; linarith
  have hb0 : 0 < b := by simp only [b]; apply div_pos one_pos; linarith
  have hab : a < b := by simp only [a, b]; exact one_div_lt_one_div_of_lt (by linarith) hAB
  have hb1 : b ≤ 1 := by simp only [b]; rw [div_le_one (by linarith)]; linarith
  have hbδ : b < δ := by
    simp only [b]
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hδ] at hk
    nlinarith
  have sinb : Real.sin (1 / b) = 1 := by
    simp only [b, one_div_one_div, B]
    rw [show Real.pi / 2 + 2 * Real.pi * k = Real.pi / 2 + k * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have sina : Real.sin (1 / a) = -1 := by
    simp only [a, one_div_one_div, A]
    rw [show 3 * Real.pi / 2 + 2 * Real.pi * k = (Real.pi / 2 + Real.pi) + k * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  set h : ℝ → ℝ := fun t => ((g t).2 - Real.sin (1 / t)) / t
  have hint : ∀ t ∈ Set.Icc a b, ∃ m : ℤ, h t = m := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    obtain ⟨m, hm⟩ := hpos t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht0
    exact ⟨m, by simp only [h, hm]; field_simp; ring⟩
  have hcont : ContinuousOn h (Set.Icc a b) := by
    apply ContinuousOn.div
    · apply ContinuousOn.sub hc2.continuousOn
      apply Real.continuous_sin.comp_continuousOn
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro t ht; simp only [id]; linarith [ht.1]
    · exact continuousOn_id
    · intro t ht; linarith [ht.1]
  obtain ⟨na, hna⟩ := hint a ⟨le_rfl, hab.le⟩
  obtain ⟨nb, hnb⟩ := hint b ⟨hab.le, le_rfl⟩
  have heq : na = nb := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : (na : ℝ) + 1 / 2 ∈ Set.Icc (h a) (h b) := by
        rw [hna, hnb]
        have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hlt
        constructor <;> linarith
      obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hab.le hcont hmem
      obtain ⟨m, hm⟩ := hint c hc
      rw [hm] at hcv
      have : ((2 * (m - na) : ℤ) : ℝ) = 1 := by push_cast; linarith
      have : 2 * (m - na) = 1 := by exact_mod_cast this
      omega
    · have hmem : (nb : ℝ) + 1 / 2 ∈ Set.Icc (h b) (h a) := by
        rw [hna, hnb]
        have : (nb : ℝ) + 1 ≤ na := by exact_mod_cast hlt
        constructor <;> linarith
      obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' hab.le hcont hmem
      obtain ⟨m, hm⟩ := hint c hc
      rw [hm] at hcv
      have : ((2 * (m - nb) : ℤ) : ℝ) = 1 := by push_cast; linarith
      have : 2 * (m - nb) = 1 := by exact_mod_cast this
      omega
  subst heq
  have ga : (g a).2 = -1 + na * a := by
    have : ((g a).2 - Real.sin (1 / a)) / a = na := hna
    rw [sina] at this
    field_simp at this
    linarith
  have gb : (g b).2 = 1 + na * b := by
    have : ((g b).2 - Real.sin (1 / b)) / b = na := hnb
    rw [sinb] at this
    field_simp at this
    linarith
  have hda := hball a (by rw [Real.dist_eq, sub_zero, abs_of_pos ha0]; linarith)
  have hdb := hball b (by rw [Real.dist_eq, sub_zero, abs_of_pos hb0]; linarith)
  rw [Real.dist_eq, hzero, sub_zero, ga] at hda
  rw [Real.dist_eq, hzero, sub_zero, gb] at hdb
  rw [abs_lt] at hda hdb
  rcases le_or_gt (na : ℝ) 0 with hn | hn
  · nlinarith
  · nlinarith

end OMA.P358376

open OMA.P358376 in
theorem OMA.solution : type_of% @OMA.S_mo_358376.main :=
  ⟨G, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, act,
    inferInstance, orbit_closed,
    ⟨⟨fun t => P t, P_cont.comp continuous_subtype_val⟩, fun ⟨γ, hγ⟩ => no_lift γ hγ⟩⟩
