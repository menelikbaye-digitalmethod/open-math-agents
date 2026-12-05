import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `InscribedSquare.inscribed_square_problem.R1.H2.R1.H1`: rescales any null-area
Jordan embedding `γ : Circle → ℝ²` to `γ' t = c⁻¹ • (γ t - γ 1)` (`c = dist (γ 1) (γ (-1)) > 0`),
verifies `IsEmbedding γ'` and `volume (Set.range γ') = 0` via `Measure.addHaar_smul` and
`measure_preimage_add_right`, and snaps the rescaled grid square onto a finer lattice `h'`
using `round` with per-vector error `≤ h'` and total vertex distance `≤ 4 * h'`. -/

open Filter MeasureTheory Set Topology
open scoped ENNReal EuclideanGeometry Pointwise

private lemma dist_add_le_add_dist (x₁ y₁ x₂ y₂ : ℝ²) :
    dist (x₁ + x₂) (y₁ + y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by abel
  rw [h]
  exact norm_add_le (x₁ - y₁) (x₂ - y₂)

private lemma dist_round_grid_le {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    dist (!₂[((round (x / h) : ℤ) : ℝ) * h, ((round (y / h) : ℤ) : ℝ) * h]) (!₂[x, y]) ≤ h := by
  have hx : |((round (x / h) : ℤ) : ℝ) * h - x| ≤ h / 2 := by
    have h1 : |x / h - (round (x / h) : ℤ)| ≤ 1 / 2 := abs_sub_round (x / h)
    have heq : ((round (x / h) : ℤ) : ℝ) * h - x = -(x / h - (round (x / h) : ℤ)) * h := by
      field_simp
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hh]
    nlinarith
  have hy : |((round (y / h) : ℤ) : ℝ) * h - y| ≤ h / 2 := by
    have h1 : |y / h - (round (y / h) : ℤ)| ≤ 1 / 2 := abs_sub_round (y / h)
    have heq : ((round (y / h) : ℤ) : ℝ) * h - y = -(y / h - (round (y / h) : ℤ)) * h := by
      field_simp
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hh]
    nlinarith
  apply (sq_le_sq₀ dist_nonneg hh.le).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hsqx : (((round (x / h) : ℤ) : ℝ) * h - x) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsqy : (((round (y / h) : ℤ) : ℝ) * h - y) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  change (((round (x / h) : ℤ) : ℝ) * h - x) ^ 2 + (((round (y / h) : ℤ) : ℝ) * h - y) ^ 2 ≤ h ^ 2
  nlinarith

private lemma dist_round_rot_le {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    dist (!₂[((-round (y / h) : ℤ) : ℝ) * h, ((round (x / h) : ℤ) : ℝ) * h]) (!₂[-y, x]) ≤ h := by
  have hx : |((round (x / h) : ℤ) : ℝ) * h - x| ≤ h / 2 := by
    have h1 : |x / h - (round (x / h) : ℤ)| ≤ 1 / 2 := abs_sub_round (x / h)
    have heq : ((round (x / h) : ℤ) : ℝ) * h - x = -(x / h - (round (x / h) : ℤ)) * h := by
      field_simp
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hh]
    nlinarith
  have hy : |((round (y / h) : ℤ) : ℝ) * h - y| ≤ h / 2 := by
    have h1 : |y / h - (round (y / h) : ℤ)| ≤ 1 / 2 := abs_sub_round (y / h)
    have heq : ((round (y / h) : ℤ) : ℝ) * h - y = -(y / h - (round (y / h) : ℤ)) * h := by
      field_simp
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hh]
    nlinarith
  apply (sq_le_sq₀ dist_nonneg hh.le).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Int.cast_neg, neg_mul]
  have hsqx : (((round (x / h) : ℤ) : ℝ) * h - x) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsqy : (((round (y / h) : ℤ) : ℝ) * h - y) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hneg : (-(((round (y / h) : ℤ) : ℝ) * h) - -y) ^ 2 =
      (((round (y / h) : ℤ) : ℝ) * h - y) ^ 2 := by ring
  change (-(((round (y / h) : ℤ) : ℝ) * h) - -y) ^ 2 +
      (((round (x / h) : ℤ) : ℝ) * h - x) ^ 2 ≤ h ^ 2
  rw [hneg]
  nlinarith

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H1 := by
  intro h2 γ hγ hnull
  have h1ne : (1 : Circle) ≠ (-1 : Circle) := by
    intro heq
    have hc := congrArg (fun z : Circle => (z : ℂ)) heq
    simp only [Circle.coe_one, Circle.coe_neg] at hc
    norm_num at hc
  let p₀ : ℝ² := γ 1
  let c : ℝ := dist (γ 1) (γ (-1))
  have hc_pos : 0 < c := dist_pos.mpr (hγ.injective.ne h1ne)
  let γ' : Circle → ℝ² := fun t => c⁻¹ • (γ t - p₀)
  have hγ'_emb : IsEmbedding γ' := by
    have hcomp : γ' =
        (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc_pos.ne')) ∘ (Homeomorph.subRight p₀) ∘ γ := by
      ext t i
      rfl
    rw [hcomp]
    exact ((Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc_pos.ne')).isEmbedding.comp
      (Homeomorph.subRight p₀).isEmbedding).comp hγ
  have hγ'_null : volume (Set.range γ') = 0 := by
    have hrange : Set.range γ' = c⁻¹ • ((fun x : ℝ² => x + p₀) ⁻¹' Set.range γ) := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨γ t - p₀, ?_, rfl⟩
        show (γ t - p₀) + p₀ ∈ Set.range γ
        rw [sub_add_cancel]
        exact ⟨t, rfl⟩
      · rintro ⟨x, ⟨t, ht⟩, rfl⟩
        refine ⟨t, ?_⟩
        dsimp only at ht
        change c⁻¹ • (γ t - p₀) = c⁻¹ • x
        rw [ht, add_sub_cancel_right]
    rw [hrange, MeasureTheory.Measure.addHaar_smul, measure_preimage_add_right volume p₀,
      hnull, mul_zero]
  have hγ'_one : γ' 1 = 0 := by
    change c⁻¹ • (γ 1 - γ 1) = 0
    rw [sub_self, smul_zero]
  have hγ'_dist : dist (γ' 1) (γ' (-1)) = 1 := by
    rw [hγ'_one, dist_eq_norm, zero_sub, norm_neg]
    change ‖c⁻¹ • (γ (-1) - γ 1)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hc_pos.ne']
  obtain ⟨K, hK⟩ := h2 γ' hγ'_emb hγ'_null hγ'_one hγ'_dist
  let ρ : ℝ := c / (2 * ((K : ℝ) + 1))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  refine ⟨ρ, hρ_pos, fun ε hε => ?_⟩
  obtain ⟨m', hm'⟩ := exists_nat_ge (max (4 / ε) (1 / ρ))
  let h' : ℝ := 1 / ((m' : ℝ) + 1)
  have hh'_pos : 0 < h' := by dsimp only [h']; positivity
  have h4h'_le : 4 * h' ≤ ε := by
    have h1 : 4 / ε ≤ (m' : ℝ) := (le_max_left _ _).trans hm'
    have h2' : 4 ≤ (m' : ℝ) * ε := (div_le_iff₀ hε).mp h1
    dsimp only [h']
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hh'_le_ρ : h' ≤ ρ := by
    have h1 : 1 / ρ ≤ (m' : ℝ) := (le_max_right _ _).trans hm'
    have h2' : 1 ≤ (m' : ℝ) * ρ := (div_le_iff₀ hρ_pos).mp h1
    dsimp only [h']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_ge (c / h')
  have hcN : c * (1 / ((N : ℝ) + 1)) ≤ h' := by
    have h1 : c ≤ (N : ℝ) * h' := (div_le_iff₀ hh'_pos).mp hN
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨m, i, j, u, v, hmesh, hside, hnear⟩ := hK N
  let h : ℝ := 1 / ((m : ℝ) + 1)
  let a : ℝ² := !₂[(i : ℝ) * h, (j : ℝ) * h]
  let b : ℝ² := !₂[(u : ℝ) * h, (v : ℝ) * h]
  let d : ℝ² := !₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h]
  let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
  let a_tgt : ℝ² := c • a + p₀
  let b_tgt : ℝ² := c • b
  let d_tgt : ℝ² := c • d
  let i' : ℤ := round (a_tgt 0 / h')
  let j' : ℤ := round (a_tgt 1 / h')
  let u' : ℤ := round (b_tgt 0 / h')
  let v' : ℤ := round (b_tgt 1 / h')
  let a' : ℝ² := !₂[(i' : ℝ) * h', (j' : ℝ) * h']
  let b' : ℝ² := !₂[(u' : ℝ) * h', (v' : ℝ) * h']
  let d' : ℝ² := !₂[((-v' : ℤ) : ℝ) * h', (u' : ℝ) * h']
  let z' : Fin 4 → ℝ² := ![a', a' + b', a' + b' + d', a' + d']
  have ha_err : dist a' a_tgt ≤ h' := by
    have ha_eq : a_tgt = !₂[a_tgt 0, a_tgt 1] := by
      apply PiLp.ext
      intro idx
      fin_cases idx
      · rfl
      · rfl
    rw [ha_eq]
    exact dist_round_grid_le hh'_pos (a_tgt 0) (a_tgt 1)
  have hb_err : dist b' b_tgt ≤ h' := by
    have hb_eq : b_tgt = !₂[b_tgt 0, b_tgt 1] := by
      apply PiLp.ext
      intro idx
      fin_cases idx
      · rfl
      · rfl
    rw [hb_eq]
    exact dist_round_grid_le hh'_pos (b_tgt 0) (b_tgt 1)
  have hd_err : dist d' d_tgt ≤ h' := by
    have hd_eq : d_tgt = !₂[-b_tgt 1, b_tgt 0] := by
      apply PiLp.ext
      intro idx
      fin_cases idx
      · simp only [d_tgt, b_tgt, d, b, PiLp.smul_apply, smul_eq_mul]
        change c * (((-v : ℤ) : ℝ) * h) = -(c * ((v : ℝ) * h))
        push_cast
        ring
      · simp only [d_tgt, b_tgt, d, b, PiLp.smul_apply, smul_eq_mul]
        rfl
    rw [hd_eq]
    exact dist_round_rot_le hh'_pos (b_tgt 0) (b_tgt 1)
  refine ⟨m', i', j', u', v', h4h'_le, ?_, ?_⟩
  · have hside_z : dist (z 0) (z 1) = ‖b‖ := by
      change dist a (a + b) = ‖b‖
      rw [dist_eq_norm, show a - (a + b) = -b by abel, norm_neg]
    have hside_z' : dist (z' 0) (z' 1) = ‖b'‖ := by
      change dist a' (a' + b') = ‖b'‖
      rw [dist_eq_norm, show a' - (a' + b') = -b' by abel, norm_neg]
    have hbtgt_norm : 2 * ρ ≤ ‖b_tgt‖ := by
      have hnb : ‖b_tgt‖ = c * ‖b‖ := by
        change ‖c • b‖ = c * ‖b‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      rw [hnb, ← hside_z]
      have hmul := mul_le_mul_of_nonneg_left hside hc_pos.le
      have h2ρ : 2 * ρ = c * (1 / ((K : ℝ) + 1)) := by
        dsimp only [ρ]
        field_simp
      linarith
    have htri : ‖b_tgt‖ - ‖b'‖ ≤ dist b' b_tgt := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le b_tgt b'
    change ρ ≤ dist (z' 0) (z' 1)
    rw [hside_z']
    linarith
  · intro k
    obtain ⟨t, ht⟩ := hnear k
    refine ⟨t, ?_⟩
    have hscale : dist (c • z k + p₀) (γ t) ≤ h' := by
      have hγ_eq : γ t = c • γ' t + p₀ := by
        change γ t = c • (c⁻¹ • (γ t - p₀)) + p₀
        rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, sub_add_cancel]
      rw [hγ_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, ← dist_eq_norm]
      have hstep : c * dist (z k) (γ' t) ≤ c * (4 * h) :=
        mul_le_mul_of_nonneg_left ht hc_pos.le
      have hstep2 : c * (4 * h) ≤ c * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hmesh hc_pos.le
      exact (hstep.trans hstep2).trans hcN
    have hsnap : dist (z' k) (c • z k + p₀) ≤ 3 * h' := by
      fin_cases k
      · change dist a' (c • a + p₀) ≤ 3 * h'
        linarith
      · change dist (a' + b') (c • (a + b) + p₀) ≤ 3 * h'
        rw [smul_add, show c • a + c • b + p₀ = (c • a + p₀) + c • b by abel]
        have h1 := dist_add_le_add_dist a' a_tgt b' b_tgt
        linarith
      · change dist (a' + b' + d') (c • (a + b + d) + p₀) ≤ 3 * h'
        rw [smul_add, smul_add,
          show c • a + c • b + c • d + p₀ = ((c • a + p₀) + c • b) + c • d by abel]
        have h1 := dist_add_le_add_dist (a' + b') (a_tgt + b_tgt) d' d_tgt
        have h2' := dist_add_le_add_dist a' a_tgt b' b_tgt
        linarith
      · change dist (a' + d') (c • (a + d) + p₀) ≤ 3 * h'
        rw [smul_add, show c • a + c • d + p₀ = (c • a + p₀) + c • d by abel]
        have h1 := dist_add_le_add_dist a' a_tgt d' d_tgt
        linarith
    have hfull := dist_triangle (z' k) (c • z k + p₀) (γ t)
    change dist (z' k) (γ t) ≤ 4 * h'
    linarith
