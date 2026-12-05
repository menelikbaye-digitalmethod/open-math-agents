import OMAStatements.S_arxiv_2609_13926

namespace Arxiv260913926Proof

open MeasureTheory OMA.S_arxiv_2609_13926

private lemma prox_unique {d : ℕ} {R : EuclideanSpace ℝ (Fin d) → EReal}
    (hR : IsProper R) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {y z z' : EuclideanSpace ℝ (Fin d)}
    (hz : IsProxMinimizer R t y z)
    (hz' : IsProxMinimizer R s ((s / t) • y + (1 - s / t) • z) z') :
    z' = z := by
  have ht : 0 < t := hs.trans hst
  rcases hR with ⟨hbot, x₀, htop⟩
  have hRz_top : R z ≠ ⊤ := by
    intro htop_z
    have hle := hz x₀
    rw [htop_z, EReal.coe_add_top] at hle
    have hfin : (((‖y - x₀‖ ^ 2 / (2 * t) : ℝ) : EReal) + R x₀) < ⊤ :=
      EReal.add_lt_top (EReal.coe_ne_top _) htop
    exact (not_le_of_gt hfin) hle
  have hRz'_top : R z' ≠ ⊤ := by
    intro htop_z'
    let w := (s / t) • y + (1 - s / t) • z
    have hle := hz' x₀
    change (((‖w - z'‖ ^ 2 / (2 * s) : ℝ) : EReal) + R z') ≤
      (((‖w - x₀‖ ^ 2 / (2 * s) : ℝ) : EReal) + R x₀) at hle
    rw [htop_z', EReal.coe_add_top] at hle
    have hfin : (((‖w - x₀‖ ^ 2 / (2 * s) : ℝ) : EReal) + R x₀) < ⊤ :=
      EReal.add_lt_top (EReal.coe_ne_top _) htop
    exact (not_le_of_gt hfin) hle
  let rz : ℝ := (R z).toReal
  let rz' : ℝ := (R z').toReal
  have hrz : R z = (rz : EReal) := (EReal.coe_toReal hRz_top (hbot z)).symm
  have hrz' : R z' = (rz' : EReal) := (EReal.coe_toReal hRz'_top (hbot z')).symm
  have ht_ineq : ‖y - z‖ ^ 2 / (2 * t) + rz ≤ ‖y - z'‖ ^ 2 / (2 * t) + rz' := by
    have h := hz z'
    rwa [hrz, hrz', ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  let w := (s / t) • y + (1 - s / t) • z
  have hs_ineq : ‖w - z'‖ ^ 2 / (2 * s) + rz' ≤ ‖w - z‖ ^ 2 / (2 * s) + rz := by
    have h := hz' z
    change (((‖w - z'‖ ^ 2 / (2 * s) : ℝ) : EReal) + R z') ≤
      (((‖w - z‖ ^ 2 / (2 * s) : ℝ) : EReal) + R z) at h
    rwa [hrz, hrz', ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hwz : w - z = (s / t) • (y - z) := by
    dsimp [w]
    module
  have hwz' : w - z' = (s / t) • (y - z) + (z - z') := by
    calc w - z' = (w - z) + (z - z') := by abel
      _ = (s / t) • (y - z) + (z - z') := by rw [hwz]
  have hyz' : y - z' = (y - z) + (z - z') := by abel
  have hsq : ‖w - z'‖ ^ 2 - ‖w - z‖ ^ 2 =
      (s / t) * (‖y - z'‖ ^ 2 - ‖y - z‖ ^ 2) + (1 - s / t) * ‖z - z'‖ ^ 2 := by
    rw [hwz', hyz', norm_add_sq_real, norm_add_sq_real, hwz, inner_smul_left]
    simp only [conj_trivial]
    ring
  have hdiv : (‖w - z'‖ ^ 2 - ‖w - z‖ ^ 2) / (2 * s) =
      (‖y - z'‖ ^ 2 - ‖y - z‖ ^ 2) / (2 * t) +
        (1 / (2 * s) - 1 / (2 * t)) * ‖z - z'‖ ^ 2 := by
    rw [hsq]
    field_simp [hs.ne', ht.ne']
  have hcomb : (1 / (2 * s) - 1 / (2 * t)) * ‖z - z'‖ ^ 2 ≤ 0 := by
    linarith [div_sub_div_same (‖w - z'‖ ^ 2) (‖w - z‖ ^ 2) (2 * s),
      div_sub_div_same (‖y - z'‖ ^ 2) (‖y - z‖ ^ 2) (2 * t)]
  have hcoeff_pos : 0 < 1 / (2 * s) - 1 / (2 * t) := by
    rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hnorm_sq_le : ‖z - z'‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖z - z'‖]
  have hnorm_zero : ‖z - z'‖ = 0 := by
    nlinarith [norm_nonneg (z - z')]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

private noncomputable def e1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

private lemma norm_e1 : ‖e1‖ = 1 := by
  have hsq : ‖e1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e1]
  nlinarith [norm_nonneg e1]

private lemma e1_ne_neg : e1 ≠ -e1 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
  simp [e1] at h0
  linarith

private noncomputable def twoPointPrior : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ENNReal) • Measure.dirac (-e1) + (1 / 2 : ENNReal) • Measure.dirac e1

private lemma twoPointPrior_prob : IsProbabilityMeasure twoPointPrior := by
  refine ⟨?_⟩
  simp [twoPointPrior, ENNReal.inv_two_add_inv_two]

private lemma twoPointPrior_compact :
    ∃ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K ∧ twoPointPrior Kᶜ = 0 := by
  refine ⟨{-e1, e1}, (Set.toFinite _).isCompact, ?_⟩
  simp [twoPointPrior]

private lemma twoPointPrior_not_dirac :
    ∀ x₀ : EuclideanSpace ℝ (Fin 1), twoPointPrior ≠ Measure.dirac x₀ := by
  intro x₀ h
  have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) => μ {e1}) h
  have hlhs : twoPointPrior {e1} = (1 / 2 : ENNReal) := by
    simp [twoPointPrior, e1_ne_neg]
  rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton _)] at heval
  by_cases hx : x₀ ∈ ({e1} : Set (EuclideanSpace ℝ (Fin 1)))
  · rw [Set.indicator_of_mem hx, Pi.one_apply] at heval
    have : (1 / 2 : ENNReal) < 1 := by norm_num
    exact this.ne heval
  · rw [Set.indicator_of_notMem hx] at heval
    have : (0 : ENNReal) < 1 / 2 := by norm_num
    exact this.ne' heval

private lemma integral_twoPointPrior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : EuclideanSpace ℝ (Fin 1) → F) :
    ∫ x, f x ∂twoPointPrior = (1 / 2 : ℝ) • f (-e1) + (1 / 2 : ℝ) • f e1 := by
  have hint1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac (-e1)) :=
    (integrable_dirac (by norm_num)).smul_measure (by simp)
  have hint2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac e1) :=
    (integrable_dirac (by norm_num)).smul_measure (by simp)
  dsimp [twoPointPrior]
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

private lemma posteriorMean_twoPointPrior {u : ℝ} (hu : 0 < u) (c : ℝ) :
    posteriorMean twoPointPrior u (c • e1) =
      ((Real.exp (2 * c / u) - 1) / (Real.exp (2 * c / u) + 1)) • e1 := by
  dsimp [posteriorMean]
  rw [integral_twoPointPrior, integral_twoPointPrior]
  have hneg_sq : ‖c • e1 - (-e1)‖ ^ 2 = (c + 1) ^ 2 := by
    have hsub : c • e1 - (-e1) = (c + 1) • e1 := by
      rw [add_smul, one_smul]; abel
    rw [hsub, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]
  have hpos_sq : ‖c • e1 - e1‖ ^ 2 = (c - 1) ^ 2 := by
    have hsub : c • e1 - e1 = (c - 1) • e1 := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul, hneg_sq, hpos_sq]
  have hnum_vec : (1 / 2 : ℝ) • (Real.exp (-(c + 1) ^ 2 / (2 * u)) • (-e1)) +
      (1 / 2 : ℝ) • (Real.exp (-(c - 1) ^ 2 / (2 * u)) • e1) =
      ((1 / 2 : ℝ) * (Real.exp (-(c - 1) ^ 2 / (2 * u)) -
        Real.exp (-(c + 1) ^ 2 / (2 * u)))) • e1 := by
    rw [smul_neg]
    module
  rw [hnum_vec, smul_smul]
  congr 1
  have hexp_eq : Real.exp (-(c - 1) ^ 2 / (2 * u)) =
      Real.exp (-(c + 1) ^ 2 / (2 * u)) * Real.exp (2 * c / u) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hu.ne']
    ring
  rw [hexp_eq]
  have hE : Real.exp (-(c + 1) ^ 2 / (2 * u)) ≠ 0 := Real.exp_ne_zero _
  have hden : Real.exp (-(c + 1) ^ 2 / (2 * u)) +
      Real.exp (-(c + 1) ^ 2 / (2 * u)) * Real.exp (2 * c / u) ≠ 0 := by positivity
  have hexp2 : Real.exp (2 * c / u) + 1 ≠ 0 := by positivity
  field_simp [hE, hden, hexp2]
  ring

private lemma main_disproof : ¬ (∀ (d : ℕ) [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure μ →
    (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ μ Kᶜ = 0) →
    (∀ x₀ : EuclideanSpace ℝ (Fin d), μ ≠ Measure.dirac x₀) →
    ∀ (s t : ℝ), 0 < s → s < t →
    ∃ R : EuclideanSpace ℝ (Fin d) → EReal, IsProper R ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        IsProxMinimizer R s y (posteriorMean μ s y) ∧
        IsProxMinimizer R t y (posteriorMean μ t y)) := by
  intro h
  obtain ⟨R, hR, hprox⟩ := h 1 twoPointPrior twoPointPrior_prob twoPointPrior_compact
    twoPointPrior_not_dirac 1 2 zero_lt_one one_lt_two
  let y : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e1
  let z := posteriorMean twoPointPrior 2 y
  let w := ((1 : ℝ) / 2) • y + (1 - (1 : ℝ) / 2) • z
  let z' := posteriorMean twoPointPrior 1 w
  have hz_eq : z = ((Real.exp 2 - 1) / (Real.exp 2 + 1)) • e1 := by
    dsimp [z, y]
    simpa [show (2 : ℝ) * 2 / 2 = 2 by norm_num] using
      posteriorMean_twoPointPrior (u := 2) (by norm_num) 2
  let α := (Real.exp 2 - 1) / (Real.exp 2 + 1)
  have hw_eq : w = (1 + α / 2) • e1 := by
    dsimp [w, y]
    rw [hz_eq, smul_smul, smul_smul, ← add_smul]
    congr 1
    dsimp [α]
    ring
  have hz'_eq : z' = ((Real.exp (2 + α) - 1) / (Real.exp (2 + α) + 1)) • e1 := by
    dsimp [z']
    rw [hw_eq]
    simpa [show 2 * (1 + α / 2) / 1 = 2 + α by ring] using
      posteriorMean_twoPointPrior (u := 1) one_pos (1 + α / 2)
  have huniq : z' = z :=
    prox_unique hR zero_lt_one one_lt_two (hprox y).2 (hprox w).1
  rw [hz'_eq, hz_eq] at huniq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) huniq
  simp only [PiLp.smul_apply, smul_eq_mul, e1, mul_one] at h0
  have hexp2_gt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hlt : Real.exp 2 < Real.exp (2 + α) := Real.exp_lt_exp.mpr (by linarith)
  have hne : (Real.exp (2 + α) - 1) / (Real.exp (2 + α) + 1) ≠
      (Real.exp 2 - 1) / (Real.exp 2 + 1) := by
    have hd1 : 0 < Real.exp (2 + α) + 1 := by positivity
    have hd2 : 0 < Real.exp 2 + 1 := by positivity
    intro heq
    have hmul : (Real.exp (2 + α) - 1) * (Real.exp 2 + 1) =
        (Real.exp 2 - 1) * (Real.exp (2 + α) + 1) := (div_eq_div_iff hd1.ne' hd2.ne').mp heq
    nlinarith
  exact hne h0

end Arxiv260913926Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_13926.main) :=
  Arxiv260913926Proof.main_disproof
