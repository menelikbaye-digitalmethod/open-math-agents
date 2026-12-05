import OMAStatements.S_mo_385666

namespace OMA.P_mo_385666

open Set OMA.S_mo_385666

private lemma intrinsicDist_le {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {y y' : X}
    (γ : ℝ → X) (hc : ContinuousOn γ (Icc (0 : ℝ) 1)) (h0 : γ 0 = y) (h1 : γ 1 = y')
    (hΩ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ω) : intrinsicDist Ω y y' ≤ curveLength γ :=
  iInf_le_of_le γ (iInf_le_of_le hc (iInf_le_of_le h0 (iInf_le_of_le h1
    (iInf_le_of_le hΩ le_rfl))))

private lemma edist_le_length {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    edist (γ s) (γ s') ≤ curveLength γ :=
  eVariationOn.edist_le γ hs hs'

private lemma split_le_length {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    edist (γ 0) (γ s) + edist (γ s) (γ 1) ≤ curveLength γ := by
  have h := eVariationOn.Icc_add_Icc γ (s := Icc (0 : ℝ) 1) hs.1 hs.2 hs
  rw [inter_self] at h
  unfold curveLength
  rw [← h]
  gcongr
  · exact eVariationOn.edist_le γ ⟨left_mem_Icc.2 zero_le_one, le_refl 0, hs.1⟩
      ⟨hs, hs.1, le_refl s⟩
  · exact eVariationOn.edist_le γ ⟨hs, le_refl s, hs.2⟩
      ⟨right_mem_Icc.2 zero_le_one, hs.2, le_refl 1⟩

private lemma exists_short {X : Type*} [PseudoMetricSpace X] (hX : IsLengthSpace X) (a b : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ γ : ℝ → X, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = a ∧ γ 1 = b ∧
      curveLength γ < ENNReal.ofReal (dist a b + ε) := by
  have h : intrinsicDist univ a b < ENNReal.ofReal (dist a b + ε) := by
    rw [hX a b, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  unfold intrinsicDist at h
  obtain ⟨γ, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hc, h⟩ := iInf_lt_iff.1 h
  obtain ⟨h0, h⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h⟩ := iInf_lt_iff.1 h
  obtain ⟨_, h⟩ := iInf_lt_iff.1 h
  exact ⟨γ, hc, h0, h1, h⟩

/-- Concatenation of two curves. -/
private lemma concat {X : Type*} [PseudoMetricSpace X] (U : Set X) (γ₁ γ₂ : ℝ → X)
    (hc₁ : ContinuousOn γ₁ (Icc (0 : ℝ) 1)) (hc₂ : ContinuousOn γ₂ (Icc (0 : ℝ) 1))
    (hm : γ₁ 1 = γ₂ 0) (hU₁ : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ∈ U)
    (hU₂ : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ∈ U) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ curveLength γ ≤ curveLength γ₁ + curveLength γ₂ := by
  classical
  set γ : ℝ → X := fun s => if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1) with hγ
  have e₁ : EqOn γ (γ₁ ∘ fun s => 2 * s) (Icc 0 (1 / 2)) := by
    intro s hs
    simp only [hγ, Function.comp_apply, if_pos hs.2]
  have e₂ : EqOn γ (γ₂ ∘ fun s => 2 * s - 1) (Icc (1 / 2) 1) := by
    intro s hs
    simp only [hγ, Function.comp_apply]
    split_ifs with h
    · have : s = 1 / 2 := le_antisymm h hs.1
      subst this
      norm_num [hm]
    · rfl
  have m₁ : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have m₂ : MapsTo (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have c₁ : ContinuousOn γ (Icc 0 (1 / 2)) :=
    (hc₁.comp (continuous_const.mul continuous_id).continuousOn m₁).congr e₁
  have c₂ : ContinuousOn γ (Icc (1 / 2) 1) :=
    (hc₂.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn m₂).congr
      e₂
  have hsplit : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsplit]
    exact c₁.union_of_isClosed c₂ isClosed_Icc isClosed_Icc
  · simp [hγ]
  · simp only [hγ]
    norm_num
  · intro s hs
    by_cases h : s ≤ 1 / 2
    · rw [e₁ ⟨hs.1, h⟩]
      exact hU₁ _ (m₁ ⟨hs.1, h⟩)
    · have h' : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt (not_le.1 h), hs.2⟩
      rw [e₂ h']
      exact hU₂ _ (m₂ h')
  · have h := eVariationOn.Icc_add_Icc γ (s := Icc (0 : ℝ) 1) (a := 0) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    rw [inter_self] at h
    unfold curveLength
    rw [← h]
    gcongr
    · calc eVariationOn γ (Icc 0 1 ∩ Icc 0 (1 / 2))
          ≤ eVariationOn γ (Icc 0 (1 / 2)) := eVariationOn.mono γ inter_subset_right
        _ = eVariationOn (γ₁ ∘ fun s => 2 * s) (Icc 0 (1 / 2)) := eVariationOn.eq_of_eqOn e₁
        _ ≤ eVariationOn γ₁ (Icc 0 1) :=
          eVariationOn.comp_le_of_monotoneOn γ₁ _
            (fun a _ b _ hab => by linarith) m₁
    · calc eVariationOn γ (Icc 0 1 ∩ Icc (1 / 2) 1)
          ≤ eVariationOn γ (Icc (1 / 2) 1) := eVariationOn.mono γ inter_subset_right
        _ = eVariationOn (γ₂ ∘ fun s => 2 * s - 1) (Icc (1 / 2) 1) := eVariationOn.eq_of_eqOn e₂
        _ ≤ eVariationOn γ₂ (Icc 0 1) :=
          eVariationOn.comp_le_of_monotoneOn γ₂ _
            (fun a _ b _ hab => by linarith) m₂

private lemma upper_eps {X : Type*} [PseudoMetricSpace X] (hX : IsLengthSpace X)
    (Ω : Set X) (x : X) (r δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : Metric.ball x r ⊆ Ω) (y y' : X)
    (hy : y ∈ Metric.ball x (δ * r)) (hy' : y' ∈ Metric.ball x (δ * r))
    (ε : ℝ) (hε : 0 < ε) :
    intrinsicDist Ω y y' ≤ ENNReal.ofReal (dist y y' / (1 - δ) + ε) := by
  rw [Metric.mem_ball] at hy hy'
  have h1d : 0 < 1 - δ := by linarith
  have ha0 := dist_nonneg (x := y) (y := x)
  have hb0 := dist_nonneg (x := y') (y := x)
  have hr : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have hρ0 := dist_nonneg (x := y) (y := y')
  have hρle : dist y y' ≤ dist y y' / (1 - δ) := by
    rw [le_div_iff₀ h1d]
    nlinarith
  set ε₁ : ℝ := ε * (1 - δ) / 2 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨γ, hc, h0, h1, hlen⟩ := exists_short hX y y' hε₁0
  by_cases hin : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Metric.ball x r
  · -- the almost minimizing curve stays in the ball
    calc intrinsicDist Ω y y' ≤ curveLength γ :=
          intrinsicDist_le γ hc h0 h1 (fun s hs => hB (hin s hs))
      _ ≤ ENNReal.ofReal (dist y y' + ε₁) := hlen.le
      _ ≤ ENNReal.ofReal (dist y y' / (1 - δ) + ε) := by
          apply ENNReal.ofReal_le_ofReal
          have : ε₁ ≤ ε := by rw [hε₁]; nlinarith
          linarith
  · -- the almost minimizing curve leaves the ball, so `ρ` is large
    push Not at hin
    obtain ⟨s, hs, hout⟩ := hin
    rw [Metric.mem_ball, not_lt] at hout
    have hsp := split_le_length γ hs
    rw [h0, h1, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsp
    have hlong : dist y (γ s) + dist (γ s) y' < dist y y' + ε₁ :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (lt_of_le_of_lt hsp hlen)
    have t1 := dist_triangle (γ s) y x
    have t2 := dist_triangle (γ s) y' x
    rw [dist_comm (γ s) y] at t1
    have key : 2 * r - dist y x - dist y' x < dist y y' + ε₁ := by linarith
    -- a short curve through the centre `x`
    set η : ℝ := min (ε / 4) ((1 - δ) * r / 2) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η ≤ ε / 4 := min_le_left _ _
    have hη2 : η ≤ (1 - δ) * r / 2 := min_le_right _ _
    obtain ⟨γ₁, hc₁, h0₁, h1₁, hlen₁⟩ := exists_short hX y x hη0
    obtain ⟨γ₂, hc₂, h0₂, h1₂, hlen₂⟩ := exists_short hX x y' hη0
    have hU₁ : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ∈ Metric.ball x r := by
      intro s hs
      have e := lt_of_le_of_lt (edist_le_length γ₁ hs (right_mem_Icc.2 zero_le_one)) hlen₁
      rw [h1₁, edist_lt_ofReal] at e
      rw [Metric.mem_ball]
      nlinarith
    have hU₂ : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ∈ Metric.ball x r := by
      intro s hs
      have e := lt_of_le_of_lt (edist_le_length γ₂ (left_mem_Icc.2 zero_le_one) hs) hlen₂
      rw [h0₂, edist_lt_ofReal] at e
      rw [Metric.mem_ball, dist_comm]
      rw [dist_comm x y'] at e
      nlinarith
    obtain ⟨γ', hc', h0', h1', hU', hlen'⟩ :=
      concat (Metric.ball x r) γ₁ γ₂ hc₁ hc₂ (by rw [h1₁, h0₂]) hU₁ hU₂
    calc intrinsicDist Ω y y' ≤ curveLength γ' :=
          intrinsicDist_le γ' hc' (by rw [h0', h0₁]) (by rw [h1', h1₂])
            (fun s hs => hB (hU' s hs))
      _ ≤ curveLength γ₁ + curveLength γ₂ := hlen'
      _ ≤ ENNReal.ofReal (dist y x + η) + ENNReal.ofReal (dist x y' + η) :=
          add_le_add hlen₁.le hlen₂.le
      _ = ENNReal.ofReal (dist y x + η + (dist x y' + η)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (dist y y' / (1 - δ) + ε) := by
          apply ENNReal.ofReal_le_ofReal
          rw [dist_comm x y']
          have hk : (dist y x + dist y' x + 2 * η - ε) * (1 - δ) ≤ dist y y' := by
            have hab : (2 - δ) * (dist y x + dist y' x) ≤ 2 * r := by
              nlinarith [mul_pos hr (mul_pos h1d h1d)]
            nlinarith
          have hk' : dist y x + dist y' x + 2 * η - ε ≤ dist y y' / (1 - δ) := by
            rw [le_div_iff₀ h1d]
            exact hk
          linarith

theorem main_aux {X : Type*} [PseudoMetricSpace X] (hX : IsLengthSpace X)
    (Ω : Set X) (x : X) (r δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : Metric.ball x r ⊆ Ω) (y y' : X)
    (hy : y ∈ Metric.ball x (δ * r)) (hy' : y' ∈ Metric.ball x (δ * r)) :
    edist y y' ≤ intrinsicDist Ω y y' ∧
    intrinsicDist Ω y y' ≤ ENNReal.ofReal (1 / (1 - δ)) * edist y y' ∧
    ∀ C t : ℝ, 0 ≤ C → 0 < t →
      Real.exp (-(C / (1 - δ) ^ 2) * dist y y' ^ 2 / t) ≤
        Real.exp (-C * (intrinsicDist Ω y y').toReal ^ 2 / t) := by
  have h1d : 0 < 1 - δ := by linarith
  have hlow : edist y y' ≤ intrinsicDist Ω y y' := by
    unfold intrinsicDist
    refine le_iInf fun γ => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun _ => ?_
    rw [← h0, ← h1]
    exact edist_le_length γ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hup : intrinsicDist Ω y y' ≤ ENNReal.ofReal (dist y y' / (1 - δ)) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) ε.coe_nonneg]
    exact upper_eps hX Ω x r δ hδ0 hδ1 hB y y' hy hy' ε hε
  refine ⟨hlow, ?_, ?_⟩
  · rw [edist_dist, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
    exact hup
  · intro C t hC ht
    have hd : (intrinsicDist Ω y y').toReal ≤ dist y y' / (1 - δ) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hup
    have hd0 : 0 ≤ (intrinsicDist Ω y y').toReal := ENNReal.toReal_nonneg
    apply Real.exp_le_exp.2
    have e1 : -(C / (1 - δ) ^ 2) * dist y y' ^ 2 / t = -(C * (dist y y' / (1 - δ)) ^ 2 / t) := by
      field_simp
    have e2 : -C * (intrinsicDist Ω y y').toReal ^ 2 / t
        = -(C * (intrinsicDist Ω y y').toReal ^ 2 / t) := by ring
    rw [e1, e2, neg_le_neg_iff]
    gcongr

end OMA.P_mo_385666

theorem OMA.solution : type_of% @OMA.S_mo_385666.main :=
  @OMA.P_mo_385666.main_aux

