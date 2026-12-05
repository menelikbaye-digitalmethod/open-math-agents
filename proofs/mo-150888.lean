import OMAStatements.S_mo_150888

private lemma step_inv (p : Set.Icc (-1 : ℝ) 1) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    let u' := u + (p : ℝ) * u * (1 - u)
    let v' := v + (p : ℝ) * v * (1 - v)
    0 < u' ∧ u' < v' ∧ v' < 1 ∧
      u' * (1 - v') * (v * (1 - u)) ≤ v' * (1 - u') * (u * (1 - v)) := by
  have hp1 : -1 ≤ (p : ℝ) := p.property.1
  have hp2 : (p : ℝ) ≤ 1 := p.property.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 0 < 1 + (p : ℝ) * (1 - u) := by nlinarith
    have heq : u + (p : ℝ) * u * (1 - u) = u * (1 + (p : ℝ) * (1 - u)) := by ring
    rw [heq]
    exact mul_pos hu h1
  · have h1 : 0 < 1 + (p : ℝ) * (1 - u - v) := by
      by_cases h : 0 ≤ 1 - u - v <;> nlinarith
    have heq : (v + (p : ℝ) * v * (1 - v)) - (u + (p : ℝ) * u * (1 - u)) =
        (v - u) * (1 + (p : ℝ) * (1 - u - v)) := by ring
    linarith [mul_pos (sub_pos.mpr huv) h1]
  · have h1 : 0 < 1 - (p : ℝ) * v := by nlinarith
    have heq : 1 - (v + (p : ℝ) * v * (1 - v)) = (1 - v) * (1 - (p : ℝ) * v) := by ring
    linarith [mul_pos (sub_pos.mpr hv) h1]
  · have hdiff :
        (v + (p : ℝ) * v * (1 - v)) * (1 - (u + (p : ℝ) * u * (1 - u))) * (u * (1 - v)) -
        (u + (p : ℝ) * u * (1 - u)) * (1 - (v + (p : ℝ) * v * (1 - v))) * (v * (1 - u)) =
        u * (1 - u) * v * (1 - v) * (p : ℝ) ^ 2 * (v - u) := by ring
    have hnn : 0 ≤ u * (1 - u) * v * (1 - v) * (p : ℝ) ^ 2 * (v - u) := by
      have hv0 : 0 < v := lt_trans hu huv
      have h1u : 0 < 1 - u := by linarith
      have h1v : 0 < 1 - v := by linarith
      have hvu : 0 < v - u := by linarith
      positivity
    linarith

private lemma evalParams_inv (a : List (Set.Icc (-1 : ℝ) 1)) :
    ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      0 < OMA.S_mo_150888.evalParams a u ∧
      OMA.S_mo_150888.evalParams a u < OMA.S_mo_150888.evalParams a v ∧
      OMA.S_mo_150888.evalParams a v < 1 ∧
      OMA.S_mo_150888.evalParams a u * (1 - OMA.S_mo_150888.evalParams a v) * (v * (1 - u)) ≤
        OMA.S_mo_150888.evalParams a v * (1 - OMA.S_mo_150888.evalParams a u) * (u * (1 - v)) := by
  induction a with
  | nil =>
    intro u v hu huv hv
    exact ⟨hu, huv, hv, le_of_eq (mul_comm _ _)⟩
  | cons p rest ih =>
    intro u v hu huv hv
    obtain ⟨hu', huv', hv', hcr1⟩ := step_inv p hu huv hv
    obtain ⟨hU, hUV, hV, hcr2⟩ :=
      ih (u + (p : ℝ) * u * (1 - u)) (v + (p : ℝ) * v * (1 - v)) hu' huv' hv'
    refine ⟨hU, hUV, hV, ?_⟩
    set u' : ℝ := u + (p : ℝ) * u * (1 - u)
    set v' : ℝ := v + (p : ℝ) * v * (1 - v)
    set U : ℝ := OMA.S_mo_150888.evalParams rest u'
    set V : ℝ := OMA.S_mo_150888.evalParams rest v'
    have hpos : 0 < v' * (1 - u') := mul_pos (lt_trans hu' huv') (by linarith)
    have hvu : 0 < v * (1 - u) := mul_pos (lt_trans hu huv) (by linarith)
    have hVU : 0 < V * (1 - U) := mul_pos (lt_trans hU hUV) (by linarith)
    have hmul : U * (1 - V) * (v * (1 - u)) * (v' * (1 - u')) ≤
        V * (1 - U) * (u * (1 - v)) * (v' * (1 - u')) := by
      calc U * (1 - V) * (v * (1 - u)) * (v' * (1 - u'))
          = (U * (1 - V) * (v' * (1 - u'))) * (v * (1 - u)) := by ring
        _ ≤ (V * (1 - U) * (u' * (1 - v'))) * (v * (1 - u)) :=
            mul_le_mul_of_nonneg_right hcr2 hvu.le
        _ = (V * (1 - U)) * (u' * (1 - v') * (v * (1 - u))) := by ring
        _ ≤ (V * (1 - U)) * (v' * (1 - u') * (u * (1 - v))) :=
            mul_le_mul_of_nonneg_left hcr1 hVU.le
        _ = V * (1 - U) * (u * (1 - v)) * (v' * (1 - u')) := by ring
    exact le_of_mul_le_mul_right hmul hpos

theorem OMA.solution : type_of% @OMA.S_mo_150888.main := by
  intro hall
  let f : ℝ → ℝ := fun x => (7 / 2 : ℝ) * (x - 1 / 2) ^ 3 + (1 / 8 : ℝ) * (x - 1 / 2) + 1 / 2
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    ((((continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).add
      (continuous_const.mul (continuous_id.sub continuous_const))).add
      continuous_const).continuousOn)
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    intro x _ y _ hxy
    dsimp only [f]
    have hdiff : ((7 / 2 : ℝ) * (y - 1 / 2) ^ 3 + (1 / 8 : ℝ) * (y - 1 / 2) + 1 / 2) -
        ((7 / 2 : ℝ) * (x - 1 / 2) ^ 3 + (1 / 8 : ℝ) * (x - 1 / 2) + 1 / 2) =
        (y - x) * ((7 / 2 : ℝ) * ((y - 1 / 2 + (x - 1 / 2) / 2) ^ 2 +
          (3 / 4 : ℝ) * (x - 1 / 2) ^ 2) + 1 / 8) := by ring
    have hpos : 0 < (7 / 2 : ℝ) * ((y - 1 / 2 + (x - 1 / 2) / 2) ^ 2 +
        (3 / 4 : ℝ) * (x - 1 / 2) ^ 2) + 1 / 8 := by positivity
    linarith [mul_pos (sub_pos.mpr hxy) hpos]
  have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
  have hf1 : f 1 = 1 := by dsimp only [f]; norm_num
  have hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · rw [hf0]
      · rw [← hf0]
        exact (hmono ⟨le_refl 0, zero_le_one⟩ hx hlt).le
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [hf1]
      · rw [← hf1]
        exact (hmono hx ⟨zero_le_one, le_refl 1⟩ hlt).le
  obtain ⟨a, ha⟩ := hall f hcont hmono hmaps hf0 hf1 (1 / 16) (by norm_num)
  have h14 := ha (1 / 4) ⟨by norm_num, by norm_num⟩
  have h34 := ha (3 / 4) ⟨by norm_num, by norm_num⟩
  have hf14 : f (1 / 4) = 53 / 128 := by dsimp only [f]; norm_num
  have hf34 : f (3 / 4) = 75 / 128 := by dsimp only [f]; norm_num
  rw [hf14, abs_lt] at h14
  rw [hf34, abs_lt] at h34
  have hcr := (evalParams_inv a (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  have hl : (45 / 128 : ℝ) ^ 2 <
      OMA.S_mo_150888.evalParams a (1 / 4) * (1 - OMA.S_mo_150888.evalParams a (3 / 4)) := by
    nlinarith
  have hr : OMA.S_mo_150888.evalParams a (3 / 4) * (1 - OMA.S_mo_150888.evalParams a (1 / 4)) <
      (83 / 128 : ℝ) ^ 2 := by
    nlinarith
  linarith
