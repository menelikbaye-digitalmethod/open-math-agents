import OMAStatements.S_mo_511197

-- Problem: bounded selections of surjective homogeneous quadratic maps from ℝ⁴ to ℝ³.
-- Credit: @Ico-NLE

/-! Sufficient conditions for bounded selections of homogeneous quadratic maps. -/

open Set Metric Filter
open scoped Topology InnerProductSpace

namespace Mo511197

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem selection_of_sqrt_bound (Q : E → F)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ∃ x : E, Q x = y ∧ ‖x‖ ≤ C * Real.sqrt ‖y‖) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  choose s hs hs_bound using h
  refine ⟨s, hs, ?_⟩
  intro B hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  refine isBounded_iff_forall_norm_le.mpr ⟨C * Real.sqrt R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hs_bound y).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hR y hy)) hC)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem sqrt_bound_of_ball (Q : QuadraticMap ℝ E F) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R)
    (h : ball (0 : F) ε ⊆ Q '' closedBall (0 : E) R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ∃ x : E, Q x = y ∧ ‖x‖ ≤ C * Real.sqrt ‖y‖ := by
  refine ⟨Real.sqrt (2 / ε) * R, by positivity, ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, Q.map_zero, by simp⟩
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let a : ℝ := ε / (2 * ‖y‖)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a • y ∈ ball (0 : F) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have heq : a * ‖y‖ = ε / 2 := by dsimp [a]; field_simp
    rw [heq]
    linarith
  obtain ⟨x, hx, hxy⟩ := h hab
  have hax : Real.sqrt a⁻¹ * Real.sqrt a⁻¹ = a⁻¹ := Real.mul_self_sqrt (by positivity)
  refine ⟨Real.sqrt a⁻¹ • x, ?_, ?_⟩
  · rw [Q.map_smul, hax, hxy, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · have hainv : a⁻¹ = (2 / ε) * ‖y‖ := by dsimp [a]; field_simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hainv,
      Real.sqrt_mul (by positivity : 0 ≤ 2 / ε)]
    calc
      Real.sqrt (2 / ε) * Real.sqrt ‖y‖ * ‖x‖ ≤
          Real.sqrt (2 / ε) * Real.sqrt ‖y‖ * R :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by positivity)
      _ = Real.sqrt (2 / ε) * R * Real.sqrt ‖y‖ := by ring

theorem ball_of_bounded_selection (Q : QuadraticMap ℝ E F)
    (h : ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B)) :
    ∃ R : ℝ, 0 ≤ R ∧ ball (0 : F) 1 ⊆ Q '' closedBall (0 : E) R := by
  obtain ⟨s, hs, hb⟩ := h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (hb (ball 0 1) isBounded_ball)
  refine ⟨max 0 R, le_max_left _ _, fun y hy ↦ ⟨s y, ?_, hs y⟩⟩
  exact mem_closedBall_zero_iff.mpr ((hR _ (mem_image_of_mem _ hy)).trans (le_max_right _ _))

theorem quadratic_add_smul_of_zero (Q : QuadraticMap ℝ E F) {z : E}
    (hz : Q z = 0) (x : E) (t : ℝ) :
    Q (x + t • z) = Q x + t • Q.polarBilin z x := by
  rw [QuadraticMap.map_add (Q : E → F), Q.map_smul, hz, smul_zero, add_zero,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, Q.polarBilin_apply_apply]

variable [FiniteDimensional ℝ E]

theorem continuous_quadratic (Q : QuadraticMap ℝ E F) : Continuous (Q : E → F) := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  convert B.continuous.clm_apply continuous_id using 1
  ext x
  exact (Q.associated_eq_self_apply ℝ x).symm

theorem bound_of_trivial_zero_fiber (Q : QuadraticMap ℝ E F)
    (hQ : ∀ x, Q x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖Q x‖ := by
  by_cases h : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h
      (continuous_norm.comp (continuous_quadratic Q)).continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hc : 0 < ‖Q u‖ :=
      norm_pos_iff.mpr fun hQu ↦ by
        have hu_zero := hQ u hQu
        simp [hu_zero] at hu_norm
    refine ⟨‖Q u‖, hc, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst x
      simp
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_sphere : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm),
        inv_mul_cancel₀ hx_norm.ne']
    have hh : ‖Q u‖ ≤ ‖Q (‖x‖⁻¹ • x)‖ := hmin hx_sphere
    rw [Q.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹ * ‖x‖⁻¹)] at hh
    field_simp at hh ⊢
    exact hh
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply h
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm),
        inv_mul_cancel₀ hx_norm.ne']
    simp [hx]

theorem selection_of_trivial_zero_fiber (Q : QuadraticMap ℝ E F)
    (hQ : ∀ x, Q x = 0 → x = 0) (hsur : Function.Surjective Q) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  obtain ⟨c, hc, hbound⟩ := bound_of_trivial_zero_fiber Q hQ
  apply selection_of_sqrt_bound Q
  refine ⟨Real.sqrt c⁻¹, by positivity, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsur y
  refine ⟨x, rfl, ?_⟩
  rw [← Real.sqrt_mul (inv_nonneg.mpr hc.le), ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  calc
    ‖x‖ ^ 2 = c⁻¹ * (c * ‖x‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖Q x‖ := mul_le_mul_of_nonneg_left (hbound x) (by positivity)

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem selection_of_locally_bounded_unit_fibers (Q : QuadraticMap ℝ E F)
    (h : ∀ y ∈ sphere (0 : F) 1, ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ball y ε ⊆ Q '' closedBall (0 : E) R) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  classical
  let S := sphere (0 : F) 1
  have hloc (y : S) : ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ball (y : F) ε ⊆ Q '' closedBall (0 : E) R := h y y.property
  choose ε R hε hR hball using hloc
  let U (i : S) := ball (i : F) (ε i)
  have hcover : S ⊆ ⋃ i, U i := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hε _)⟩
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : F) 1).elim_finite_subcover U
    (fun _ ↦ isOpen_ball) hcover
  let C := ∑ i ∈ t, R i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ ↦ hR i)
  have hunit (y : F) (hy : y ∈ S) : ∃ x : E, Q x = y ∧ ‖x‖ ≤ C := by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    obtain ⟨x, hx, hxy⟩ := hball i hyi
    refine ⟨x, hxy, (mem_closedBall_zero_iff.mp hx).trans ?_⟩
    exact Finset.single_le_sum (f := R) (fun j _ ↦ hR j) hi
  apply selection_of_sqrt_bound Q
  refine ⟨C, hC, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst y
    exact ⟨0, Q.map_zero, by simp⟩
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmem : ‖y‖⁻¹ • y ∈ S := by
    change ‖y‖⁻¹ • y ∈ sphere (0 : F) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  obtain ⟨x, hx, hbound⟩ := hunit _ hmem
  refine ⟨Real.sqrt ‖y‖ • x, ?_, ?_⟩
  · rw [Q.map_smul, Real.mul_self_sqrt hnorm.le, hx, smul_smul, mul_inv_cancel₀ hnorm.ne',
      one_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)

/-- A failure of bounded selection yields a convergent sequence of targets whose fibers
escape every bounded ball, with a normalized subsequence converging to a unit zero. -/
theorem normalized_escape_of_no_bounded_selection (Q : QuadraticMap ℝ E F)
    (hQ : Function.Surjective Q)
    (hbad : ¬ ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B)) :
    ∃ (y₀ : F) (z : E) (y : ℕ → F) (x : ℕ → E),
      y₀ ∈ sphere 0 1 ∧ z ∈ sphere 0 1 ∧ Q z = 0 ∧
      Tendsto y atTop (𝓝 y₀) ∧ (∀ n, Q (x n) = y n) ∧
      (∀ R : ℝ, ∀ᶠ n in atTop, y n ∉ Q '' closedBall 0 R) ∧
      Tendsto (fun n ↦ ‖x n‖) atTop atTop ∧
      Tendsto (fun n ↦ ‖x n‖⁻¹ • x n) atTop (𝓝 z) := by
  classical
  have hbadUnit : ∃ y₀ ∈ sphere (0 : F) 1, ∀ ε R : ℝ, 0 < ε → 0 ≤ R →
      ∃ y ∈ ball y₀ ε, y ∉ Q '' closedBall 0 R := by
    by_contra h
    apply hbad
    apply selection_of_locally_bounded_unit_fibers Q
    intro y₀ hy₀
    by_contra hloc
    refine h ⟨y₀, hy₀, fun ε R hε hR ↦ ?_⟩
    by_contra hc
    exact hloc ⟨ε, R, hε, hR, by
      intro y hy
      by_contra hy'
      exact hc ⟨y, hy, hy'⟩⟩
  obtain ⟨y₀, hy₀, havoid⟩ := hbadUnit
  let N (n : ℕ) : ℝ := (n : ℝ) + 1
  have hNpos (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hy (n : ℕ) : ∃ y ∈ ball y₀ (N n)⁻¹, y ∉ Q '' closedBall 0 (N n) :=
    havoid _ _ (inv_pos.mpr (hNpos n)) (hNpos n).le
  choose y hymem hynot using hy
  choose x hx using (fun n : ℕ ↦ hQ (y n))
  have hnorm (n : ℕ) : N n < ‖x n‖ := by
    refine lt_of_not_ge fun hle ↦ hynot n ⟨x n, mem_closedBall_zero_iff.mpr hle, hx n⟩
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hNt : Tendsto (fun n ↦ (N n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hNtop
  have hy₂ : Tendsto y atTop (𝓝 y₀) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ eventually_atTop.1 ?_
    have hlim := (tendsto_order.1 hNt).2 ε hε
    filter_upwards [hlim] with n hn
    exact (mem_ball.mp (hymem n)).trans hn
  have hnt : Tendsto (fun n ↦ ‖x n‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hnorm n).le) hNtop
  have hinv : Tendsto (fun n ↦ ‖x n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hnt
  let u (n : ℕ) := ‖x n‖⁻¹ • x n
  have hu (n : ℕ) : u n ∈ sphere (0 : E) 1 := by
    have hn : 0 < ‖x n‖ := (hNpos n).trans (hnorm n)
    change ‖x n‖⁻¹ • x n ∈ sphere (0 : E) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨z, hz, φ, hφ, hconv⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  have hφt := hφ.tendsto_atTop
  have hQlim : Tendsto (fun n ↦ Q (u n)) atTop (𝓝 (0 : F)) := by
    have hp := (hinv.mul hinv).smul hy₂
    simpa only [zero_mul, zero_smul, u, Q.map_smul, hx] using hp
  have hzQ : Q z = 0 :=
    tendsto_nhds_unique ((continuous_quadratic Q).continuousAt.tendsto.comp hconv)
      (hQlim.comp hφt)
  refine ⟨y₀, z, y ∘ φ, x ∘ φ, hy₀, hz, hzQ, hy₂.comp hφt, fun n ↦ hx (φ n),
    ?_, hnt.comp hφt, hconv⟩
  intro R
  have hsub : ∀ᶠ n in atTop, y n ∉ Q '' closedBall 0 R := by
    filter_upwards [hNtop.eventually_ge_atTop R] with n hn
    intro hmem
    exact hynot n (image_mono (closedBall_subset_closedBall hn) hmem)
  exact hφt.eventually hsub

theorem selection_of_regular_zero (Q : QuadraticMap ℝ E F) {a : E} (ha : Q a = 0)
    (hQ : Function.Surjective (QuadraticMap.associated Q a)) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  let L := (B a).comp (ContinuousLinearMap.id ℝ E) + B.flip a
  have hderiv : HasStrictFDerivAt (Q : E → F) L a := by
    have hb := B.hasStrictFDerivAt (x := a)
    have hi := (ContinuousLinearMap.id ℝ E).hasStrictFDerivAt (x := a)
    convert hb.clm_apply hi using 1
    · ext x
      exact (Q.associated_eq_self_apply ℝ x).symm
    · rfl
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := hQ ((2 : ℝ)⁻¹ • y)
    refine ⟨x, ?_⟩
    change QuadraticMap.associated Q a x + QuadraticMap.associated Q x a = y
    rw [Q.associated_isSymm ℝ x a, hx, ← two_smul ℝ, smul_smul]
    norm_num
  have hopen := hderiv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hL)
  have himg : Q '' ball a 1 ∈ 𝓝 (0 : F) := by
    rw [← ha, ← hopen]
    exact image_mem_map (ball_mem_nhds _ zero_lt_one)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp himg
  apply selection_of_sqrt_bound Q
  apply sqrt_bound_of_ball Q hε (by positivity : 0 ≤ 1 + ‖a‖)
  apply hsub.trans
  apply image_mono
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add x a
    _ ≤ 1 + ‖a‖ := by
      rw [← dist_eq_norm]
      exact add_le_add_left (le_of_lt (mem_ball.mp hx)) _

theorem binary_surjection_zero_fiber (Q : QuadraticMap ℝ E F)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2)
    (hsur : Function.Surjective Q) {z : E} (hz : Q z = 0) : z = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℝ E by omega) hne
  let basis := basisOfLinearIndependentOfCardEqFinrank hw (by simpa using hE.symm)
  have h0 : basis 0 = z := by simp [basis]
  have h1 : basis 1 = w := by simp [basis]
  let polar := QuadraticMap.polar Q z w
  let L : E →ₗ[ℝ] F := (basis.coord 0).smulRight polar + (basis.coord 1).smulRight (Q w)
  have hfactor (x : E) : Q x = basis.repr x 1 • L x := by
    let a := basis.repr x 0
    let b := basis.repr x 1
    have hx : a • z + b • w = x := by
      have hsum := basis.sum_repr x
      rw [Fin.sum_univ_two, h0, h1] at hsum
      exact hsum
    have hLx : L x = a • polar + b • Q w := rfl
    calc
      Q x = Q (a • z + b • w) := congrArg Q hx.symm
      _ = b • (a • polar + b • Q w) := by
        rw [QuadraticMap.map_add (Q : E → F), Q.map_smul, Q.map_smul, hz, smul_zero, zero_add,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_add, smul_smul, smul_smul]
        rw [mul_comm a b, add_comm, smul_smul]
      _ = basis.repr x 1 • L x := by rw [hLx]
  have hLsur : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := hsur y
    refine ⟨basis.repr x 1 • x, ?_⟩
    rw [map_smul, ← hfactor, hx]
  have hLinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hE.trans hF.symm)).mpr hLsur
  obtain ⟨x, hx⟩ := hsur (L (-w))
  have heq : basis.repr x 1 • x = -w := hLinj (by rw [map_smul, ← hfactor, hx])
  have hcoord := congrArg (fun y ↦ basis.repr y 1) heq
  have hw1 : basis.repr w 1 = 1 := by rw [← h1]; simp
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_neg, Finsupp.neg_apply, hw1] at hcoord
  nlinarith

section InnerProduct

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]

theorem exists_orthogonal_add_smul (z x : E₀) :
    ∃ (v : (ℝ ∙ z)ᗮ) (t : ℝ), (v : E₀) + t • z = x := by
  let U : Submodule ℝ E₀ := ℝ ∙ z
  let v : Uᗮ := ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (U.orthogonalProjectionOnto x).property
  change t • z = U.starProjection x at ht
  refine ⟨v, t, ?_⟩
  change x - U.starProjection x + t • z = x
  rw [ht, sub_add_cancel]

theorem quadratic_expansion_on_complement (Q : QuadraticMap ℝ E₀ F₀)
    {z : E₀} (hz : Q z = 0) (x : E₀) :
    ∃ (v : (ℝ ∙ z)ᗮ) (t : ℝ), Q x = Q v + t • Q.polarBilin z v := by
  obtain ⟨v, t, hx⟩ := exists_orthogonal_add_smul z x
  exact ⟨v, t, (congrArg Q hx).symm.trans (quadratic_add_smul_of_zero Q hz _ _)⟩

variable [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ F₀]

theorem three_dimensional_zero_rank_at_least_two
    (hE : Module.finrank ℝ E₀ = 3) (hF : Module.finrank ℝ F₀ = 3)
    (Q : QuadraticMap ℝ E₀ F₀) (hQ : Function.Surjective Q)
    {z : E₀} (hz : Q z = 0) (hz' : z ≠ 0) :
    2 ≤ Module.finrank ℝ (Q.polarBilin z).range := by
  classical
  by_contra hsmall
  have hrank : Module.finrank ℝ (Q.polarBilin z).range ≤ 1 := by omega
  have hW : ∃ W : Submodule ℝ F₀, Module.finrank ℝ W = 1 ∧ (Q.polarBilin z).range ≤ W := by
    by_cases hdim : Module.finrank ℝ (Q.polarBilin z).range = 1
    · exact ⟨_, hdim, le_rfl⟩
    · have hzero : (Q.polarBilin z).range = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      obtain ⟨w, hw⟩ : ∃ w : F₀, w ≠ 0 :=
        (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp (by omega)
      refine ⟨ℝ ∙ w, finrank_span_singleton hw, ?_⟩
      rw [hzero]
      exact bot_le
  obtain ⟨W, hWdim, hWD⟩ := hW
  let U : Submodule ℝ E₀ := ℝ ∙ z
  have hU : Module.finrank ℝ Uᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [U, finrank_span_singleton hz', hE]
  have hT : Module.finrank ℝ Wᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [hWdim, hF]
  let π := Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hkill (y : F₀) (hy : y ∈ W) : π y = 0 := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    exact W.le_orthogonal_orthogonal hy
  let P : QuadraticMap ℝ Uᗮ Wᗮ := π.compQuadraticMap (Q.comp Uᗮ.subtype)
  have hproj (x : E₀) :
      ∃ v : Uᗮ, π (Q x) = P v ∧ ∃ t : ℝ, Q x = Q v + t • Q.polarBilin z v := by
    obtain ⟨v, t, heq⟩ := quadratic_expansion_on_complement Q hz x
    refine ⟨v, ?_, t, heq⟩
    have hkill' : π (Q.polarBilin z v) = 0 := hkill _ (hWD ⟨v, rfl⟩)
    rw [heq, map_add, map_smul, hkill', smul_zero, add_zero]
    rfl
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨x, hx⟩ := hQ (y : F₀)
    obtain ⟨v, hv, _⟩ := hproj x
    refine ⟨v, ?_⟩
    rw [← hv, hx]
    exact Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y
  obtain ⟨w, hw⟩ : ∃ w : W, w ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp (by omega)
  obtain ⟨x, hx⟩ := hQ (w : F₀)
  obtain ⟨v, hv, t, ht⟩ := hproj x
  have hva : P v = 0 := by
    rw [← hv, hx]
    exact hkill _ w.property
  have hvz := binary_surjection_zero_fiber P hU hT hP hva
  rw [hvz] at ht
  simp at ht
  apply hw
  apply Subtype.ext
  simpa [hx] using ht

theorem indefinite_binary_null_basis (H : QuadraticForm ℝ E₀)
    (hE : Module.finrank ℝ E₀ = 2)
    (hpos : ∃ x, 0 < H x) (hneg : ∃ x, H x < 0) :
    ∃ b : Module.Basis (Fin 2) ℝ E₀, (∀ i, H (b i) = 0) ∧
      ∀ x, H x = 0 → b.repr x 0 = 0 ∨ b.repr x 1 = 0 := by
  classical
  obtain ⟨b₀, horth⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℝ H)
  let e : Fin 2 ≃ Fin (Module.finrank ℝ E₀) := finCongr hE.symm
  let b : Module.Basis (Fin 2) ℝ E₀ := b₀.reindex e.symm
  have he (i : Fin 2) : b i = b₀ (e i) := by simp [b]
  have hcross : QuadraticMap.associated H (b 0) (b 1) = 0 := by
    rw [he, he]
    exact horth (e.injective.ne (by decide))
  have hpolar : QuadraticMap.polar H (b 0) (b 1) = 0 := by
    calc
      QuadraticMap.polar H (b 0) (b 1) = H.polarBilin (b 0) (b 1) :=
        (H.polarBilin_apply_apply _ _).symm
      _ = (2 • QuadraticMap.associatedHom ℝ H) (b 0) (b 1) := by
        rw [QuadraticMap.two_nsmul_associated ℝ H]
      _ = 0 := by
        have hcross' : QuadraticMap.associatedHom ℝ H (b 0) (b 1) = 0 := hcross
        simp only [LinearMap.smul_apply, hcross', smul_zero]
  let α := H (b 0)
  let β := H (b 1)
  have hdiag (x y : ℝ) : H (x • b 0 + y • b 1) = α * x ^ 2 + β * y ^ 2 := by
    rw [QuadraticMap.map_add (H : E₀ → ℝ), H.map_smul, H.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpolar]
    simp [α, β, pow_two, mul_comm]
  have hcoeff (x : E₀) : H x = α * (b.repr x 0) ^ 2 + β * (b.repr x 1) ^ 2 := by
    have h := b.sum_repr x
    rw [Fin.sum_univ_two] at h
    exact (congrArg H h).symm.trans (hdiag _ _)
  have hap : 0 < α ∨ 0 < β := by
    by_contra! h
    obtain ⟨x, hx⟩ := hpos
    rw [hcoeff] at hx
    have h0 := mul_nonpos_of_nonpos_of_nonneg h.1 (sq_nonneg (b.repr x 0))
    have h1 := mul_nonpos_of_nonpos_of_nonneg h.2 (sq_nonneg (b.repr x 1))
    linarith
  have han : α < 0 ∨ β < 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hneg
    rw [hcoeff] at hx
    have h0 := mul_nonneg h.1 (sq_nonneg (b.repr x 0))
    have h1 := mul_nonneg h.2 (sq_nonneg (b.repr x 1))
    linarith
  have hs : 0 < -α / β := by
    rcases hap with ha|hb <;> rcases han with ha'|hb'
    · linarith
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb'
    · exact div_pos (neg_pos_of_neg ha') hb
    · linarith
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hs
    exact (lt_irrefl 0) hs
  let r := Real.sqrt (-α / β)
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hroot : β * r ^ 2 = -α := by
    dsimp [r]
    rw [Real.sq_sqrt hs.le]
    field_simp
  let v := b 0 + r • b 1
  let w := b 0 - r • b 1
  have hv : H v = 0 := by
    change H (b 0 + r • b 1) = 0
    simpa [hroot] using hdiag 1 r
  have hw : H w = 0 := by
    change H (b 0 - r • b 1) = 0
    simpa [sub_eq_add_neg, hroot] using hdiag 1 (-r)
  have hind : LinearIndependent ℝ ![v,w] := by
    rw [linearIndependent_fin2]
    change w ≠ 0 ∧ ∀ s : ℝ, s • w ≠ v
    constructor
    · intro h
      have := congrArg (fun x ↦ b.repr x 0) h
      simp [w] at this
    · intro s h
      have h0 := congrArg (fun x ↦ b.repr x 0) h
      have h1 := congrArg (fun x ↦ b.repr x 1) h
      simp [v, w] at h0 h1
      rw [h0] at h1
      linarith
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simpa using hE.symm)
  have hB0 : B 0 = v := by simp [B]
  have hB1 : B 1 = w := by simp [B]
  have hform (x y : ℝ) :
      H (x • B 0 + y • B 1) = x * y * QuadraticMap.polar H v w := by
    rw [hB0, hB1, QuadraticMap.map_add (H : E₀ → ℝ), H.map_smul, H.map_smul,
      hv, hw, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
    simp [mul_assoc]
  have hcoeff' (x : E₀) : H x = B.repr x 0 * B.repr x 1 * QuadraticMap.polar H v w := by
    have h := B.sum_repr x
    rw [Fin.sum_univ_two] at h
    exact (congrArg H h).symm.trans (hform _ _)
  have hpolar' : QuadraticMap.polar H v w ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := hpos
    simp [hcoeff' x, hz] at hx
  refine ⟨B, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hB0 ▸ hv
    · exact hB1 ▸ hw
  · intro x hx
    rw [hcoeff'] at hx
    exact mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hpolar')

theorem three_dimensional_surjection_zero_fiber
    (hE : Module.finrank ℝ E₀ = 3) (hF : Module.finrank ℝ F₀ = 3)
    (Q : QuadraticMap ℝ E₀ F₀) (hQ : Function.Surjective Q)
    {z : E₀} (hz : Q z = 0) : z = 0 := by
  classical
  by_contra hz'
  let U : Submodule ℝ E₀ := ℝ ∙ z
  have hU : Module.finrank ℝ Uᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [U, finrank_span_singleton hz', hE]
  let D : Uᗮ →ₗ[ℝ] F₀ := (Q.polarBilin z).comp Uᗮ.subtype
  have hDz : Q.polarBilin z z = 0 := by
    rw [Q.polarBilin_apply_apply, QuadraticMap.polar_self, hz, smul_zero]
  have hD_range : D.range = (Q.polarBilin z).range := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨v, t, hv⟩ := exists_orthogonal_add_smul z x
      refine ⟨v, ?_⟩
      change Q.polarBilin z v = Q.polarBilin z x
      rw [← hv, map_add, map_smul, hDz, smul_zero, add_zero]
  have hrank : Module.finrank ℝ D.range = 2 := by
    have hmin := three_dimensional_zero_rank_at_least_two hE hF Q hQ hz hz'
    have hmax := D.finrank_range_le
    rw [hU] at hmax
    rw [← hD_range] at hmin
    omega
  have hDker : D.ker = ⊥ := Submodule.finrank_eq_zero.mp (by
    have h := D.finrank_range_add_finrank_ker
    rw [hrank, hU] at h
    omega)
  let W := D.range
  let e := LinearEquiv.ofInjective D (LinearMap.ker_eq_bot.mp hDker)
  have hWorth : Module.finrank ℝ Wᗮ = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    change Module.finrank ℝ D.range + 1 = Module.finrank ℝ F₀
    rw [hrank, hF]
  let eW : Wᗮ ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [hWorth])
  let L : F₀ →ₗ[ℝ] ℝ := eW.toLinearMap.comp Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hkill (v : Uᗮ) : L (D v) = 0 := by
    change eW (Wᗮ.orthogonalProjectionOnto (D v)) = 0
    have hmem : D v ∈ W := ⟨v, rfl⟩
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (W.le_orthogonal_orthogonal hmem),
      map_zero]
  let H : QuadraticForm ℝ Uᗮ := L.compQuadraticMap (Q.comp Uᗮ.subtype)
  have heval (x : E₀) :
      ∃ (v : Uᗮ) (t : ℝ), Q x = Q v + t • D v ∧ L (Q x) = H v := by
    obtain ⟨v, t, hv⟩ := quadratic_expansion_on_complement Q hz x
    refine ⟨v, t, hv, ?_⟩
    change Q x = Q v + t • D v at hv
    rw [hv, map_add, map_smul, hkill, smul_zero, add_zero]
    rfl
  have hH : Function.Surjective H := by
    intro y
    let w := eW.symm y
    obtain ⟨x, hx⟩ := hQ (w : F₀)
    obtain ⟨v, t, _, hv⟩ := heval x
    refine ⟨v, ?_⟩
    rw [← hv, hx]
    change eW (Wᗮ.orthogonalProjectionOnto (w : F₀)) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact eW.apply_symm_apply y
  obtain ⟨B, hB, hBzero⟩ := indefinite_binary_null_basis H hU
    (by obtain ⟨x, hx⟩ := hH 1; exact ⟨x, hx ▸ zero_lt_one⟩)
    (by obtain ⟨x, hx⟩ := hH (-1); exact ⟨x, hx ▸ by norm_num⟩)
  let T : F₀ →ₗ[ℝ] Uᗮ := e.symm.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  have hTD (v : Uᗮ) : T (D v) = v := by
    change e.symm (W.orthogonalProjectionOnto (D v)) = v
    change e.symm (W.orthogonalProjectionOnto ((e v : W) : F₀)) = v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply]
  have hsign (s : ℝ) : ∃ y : ℝ, ∀ r : ℝ, y ≠ r ^ 2 * s := by
    by_cases hs : 0 ≤ s
    · refine ⟨-1, fun r h ↦ ?_⟩
      linarith [mul_nonneg (sq_nonneg r) hs]
    · refine ⟨1, fun r h ↦ ?_⟩
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_ge hs)]
  obtain ⟨u, hu⟩ := hsign (B.repr (T (Q (B 1))) 0)
  obtain ⟨v, hv⟩ := hsign (B.repr (T (Q (B 0))) 1)
  let y := u • B 0 + v • B 1
  obtain ⟨x, hx⟩ := hQ (D y)
  obtain ⟨p, t, hp, hpL⟩ := heval x
  have hp0 : H p = 0 := by rw [← hpL, hx, hkill]
  have hpT : y = T (Q p) + t • p := by
    have hs := congrArg T (hx.symm.trans hp)
    simpa only [hTD, map_add, map_smul] using hs
  have hrepr := B.sum_repr p
  rw [Fin.sum_univ_two] at hrepr
  rcases hBzero p hp0 with h0 | h1
  · have heq : p = B.repr p 1 • B 1 := by simpa [h0] using hrepr.symm
    have h := congrArg (fun r ↦ B.repr r 0) hpT
    unfold y at h
    rw [heq, Submodule.coe_smul, Q.map_smul] at h
    simp at h
    exact hu ((B.repr p) 1) (by simpa [pow_two] using h)
  · have heq : p = B.repr p 0 • B 0 := by simpa [h1] using hrepr.symm
    have h := congrArg (fun r ↦ B.repr r 1) hpT
    unfold y at h
    rw [heq, Submodule.coe_smul, Q.map_smul] at h
    simp at h
    exact hv ((B.repr p) 0) (by simpa [pow_two] using h)

end InnerProduct

theorem selection_of_nonzero_radical
    (Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)))
    (hsur : Function.Surjective Q) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0)
    (hzero : QuadraticMap.associated Q z = 0) :
    ∃ s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4),
      (∀ y, Q (s y) = y) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin 3)), Bornology.IsBounded B →
        Bornology.IsBounded (s '' B) := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ℝ ∙ z
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hdim : Module.finrank ℝ Uᗮ = 3 := Submodule.finrank_orthogonal_span_singleton hz
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] Uᗮ :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hdim])
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Uᗮ.subtype.comp e.toLinearMap
  let P := Q.comp L
  have hL : ∀ x : EuclideanSpace ℝ (Fin 4), Q (x - U.starProjection x) = Q x := by
    intro x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (U.orthogonalProjectionOnto x).property
    change t • z = U.starProjection x at ht
    have hR : ∀ v, Q (v + t • z) = Q v := by
      intro v
      let B := QuadraticMap.associated Q
      have hBz : B z = 0 := hzero
      have hvz : B v z = 0 := by
        change QuadraticMap.associated Q v z = 0
        rw [Q.associated_isSymm ℝ v z, hzero]
        rfl
      have hv : B (v + t • z) = B v := by rw [map_add, map_smul, hBz, smul_zero, add_zero]
      calc
        Q (v + t • z) = B (v + t • z) (v + t • z) :=
          (Q.associated_eq_self_apply ℝ _).symm
        _ = B v v := by rw [hv, map_add, map_smul, hvz, smul_zero, add_zero]
        _ = Q v := Q.associated_eq_self_apply ℝ _
    simpa only [ht, sub_add_cancel] using (hR (x - U.starProjection x)).symm
  have hPsur : Function.Surjective P := by
    intro y
    obtain ⟨x, rfl⟩ := hsur y
    let v : Uᗮ := ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x⟩
    refine ⟨e.symm v, ?_⟩
    change Q ((e (e.symm v) : Uᗮ) : EuclideanSpace ℝ (Fin 4)) = Q x
    rw [e.apply_symm_apply]
    exact hL x
  have htrivial : ∀ x, P x = 0 → x = 0 :=
    fun _ hx ↦ three_dimensional_surjection_zero_fiber (by simp) (by simp) P hPsur hx
  obtain ⟨s, hs, hbounded⟩ := selection_of_trivial_zero_fiber P htrivial hPsur
  refine ⟨L ∘ s, hs, ?_⟩
  intro B hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hbounded B hB)
  refine isBounded_iff_forall_norm_le.mpr ⟨‖L.toContinuousLinearMap‖ * R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change ‖L (s y)‖ ≤ _
  exact (L.toContinuousLinearMap.le_opNorm (s y)).trans
    (mul_le_mul_of_nonneg_left (hR _ (mem_image_of_mem s hy)) (norm_nonneg _))


theorem rank_two_secant_obstruction (A B C D E F ρ δ : ℝ)
    (hend : ∀ a b : ℝ, b ≠ 0 → ∀ r : ℝ, (r = 1 ∨ r = -1) →
      A * a ^ 2 + B * b ^ 2 + C * (r * b) ^ 2 + D * a * b + E * a * (r * b) +
        F * b * (r * b) - ρ * r * a ^ 2 - δ * a * b ≤ 0) :
    ∃ w < (0 : ℝ), ¬ ∃ t a b c : ℝ,
      t * a + A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * a * b + E * a * c + F * b * c = 1 ∧
      t * b + ρ * a * c + δ * c ^ 2 = δ * w ∧ c ^ 2 - b ^ 2 = w := by
  let K : ℝ := |C| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let w : ℝ := -1 / K
  have hw : w < 0 := div_neg_of_neg_of_pos (by norm_num) hK
  have hsmall : C * w < 1 := by
    rw [show C * w = -C / K by dsimp [w]; ring, div_lt_iff₀ hK]
    dsimp [K]
    linarith [neg_le_abs C]
  refine ⟨w, hw, ?_⟩
  rintro ⟨t, a, b, c, hu, hv, hw'⟩
  have hb : b ≠ 0 := by
    intro hb
    rw [hb] at hw'
    nlinarith [sq_nonneg c]
  let r : ℝ := c / b
  have hrb : r * b = c := div_mul_cancel₀ c hb
  have hr2 : r ^ 2 < 1 := by
    dsimp [r]
    rw [div_pow, div_lt_one (sq_pos_of_ne_zero hb)]
    linarith
  have hr_neg : -1 < r := by
    by_contra hr'
    have hh : 0 ≤ -(r + 1) := by push Not at hr'; linarith
    nlinarith [mul_nonneg hh (show 0 ≤ 1-r by linarith)]
  have hr_pos : r < 1 := by
    by_contra hr'
    have hh : 0 ≤ r - 1 := by push Not at hr'; linarith
    nlinarith [mul_nonneg hh (show 0 ≤ r+1 by linarith)]
  have ht : t = - ρ * r * a - δ * b := by
    apply mul_right_cancel₀ hb
    rw [sub_mul]
    have hterm : (-ρ * r * a) * b = -(ρ * a * c) := by
      calc
        (-ρ * r * a) * b = -(ρ * a * (r * b)) := by ring
        _ = _ := by rw [hrb]
    rw [hterm]
    linear_combination hv - δ * hw'
  let P (s : ℝ) := A * a ^ 2 + B * b ^ 2 + C * (s * b) ^ 2 + D * a * b +
    E * a * (s * b) + F * b * (s * b) - ρ * s * a ^ 2 - δ * a * b
  have hpos : P 1 ≤ 0 := hend a b hb _ (Or.inl rfl)
  have hneg : P (-1) ≤ 0 := hend a b hb _ (Or.inr rfl)
  have hvalue : P r = 1 := by
    rw [ht, ← hrb] at hu
    dsimp [P]
    linear_combination hu
  have hgap : P r = (1+r)/2 * P 1 + (1-r)/2 * P (-1) + C * w := by
    rw [← hw', ← hrb]
    dsimp [P]
    ring
  rw [hgap] at hvalue
  have hleft := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1+r)/2 by linarith) hpos
  have hright := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1-r)/2 by linarith) hneg
  linarith

end Mo511197

-- Rank-one chart lemmas from open-math-agents PR #142964.

open Set Filter Metric
open scoped Topology

namespace OMA.RankOne

abbrev Target := (ℝ × ℝ) × ℝ
abbrev Coordinates := ℝ × ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E]

def sweepPolynomial (k d l c : ℝ) : ℝ := c * (k + d * c + l * c ^ 2)

lemma cubic_positive_tails {k d l : ℝ} (hl : 0 < l) (v : ℝ) :
    ∃ r : ℝ, 0 < r ∧ sweepPolynomial k d l (-r) < v ∧
      v < sweepPolynomial k d l r := by
  let s := |k| + |d| + |v|
  let r := 1 + s / l
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith [div_nonneg hs hl.le]
  have hrp : 0 < r := by linarith
  have hr₂ : r ≤ r ^ 2 := by nlinarith [mul_nonneg hrp.le (sub_nonneg.mpr hr)]
  have hrl : l * r = l + s := by
    dsimp [r]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hl.ne']
  have hmain : (|k| * r + |d| * r ^ 2 + |v|) < l * r ^ 3 := by
    calc
      _ ≤ s * r ^ 2 := by
        dsimp [s]
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr₂ (abs_nonneg k)) le_rfl)
          (by simpa using mul_le_mul_of_nonneg_left (hr.trans hr₂) (abs_nonneg v))
      _ < _ := by
        have h := mul_lt_mul_of_pos_right (show s < l * r by linarith) (sq_pos_of_pos hrp)
        nlinarith only [h]
  have hk₁ := mul_le_mul_of_nonneg_right (le_abs_self k) hrp.le
  have hk₂ := mul_le_mul_of_nonneg_right (neg_le_abs k) hrp.le
  have hd₁ := mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg r)
  have hd₂ := mul_le_mul_of_nonneg_right (neg_le_abs d) (sq_nonneg r)
  refine ⟨r, hrp, ?_, ?_⟩ <;> unfold sweepPolynomial
  · nlinarith only [hmain, hk₂, hd₁, neg_le_abs v]
  · nlinarith only [hmain, hk₂, hd₂, le_abs_self v]

lemma cubic_tails {k d l : ℝ} (hl : l ≠ 0) (v : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ((sweepPolynomial k d l (-r) < v ∧ v < sweepPolynomial k d l r) ∨
      (sweepPolynomial k d l r < v ∧ v < sweepPolynomial k d l (-r))) := by
  rcases lt_or_gt_of_ne hl with h | h
  · obtain ⟨r, hr, hlo, hhi⟩ := cubic_positive_tails (k := -k) (d := -d) (l := -l)
      (neg_pos.mpr h) (-v)
    refine ⟨r, hr, Or.inr ⟨?_, ?_⟩⟩
    · unfold sweepPolynomial at hhi ⊢
      linarith only [show r * (-k + -d * r + -l * r ^ 2) =
        -(r * (k + d * r + l * r ^ 2)) by ring, hhi]
    · unfold sweepPolynomial at hlo ⊢
      linarith only [show -r * (-k + -d * -r + -l * (-r) ^ 2) =
        -(-r * (k + d * -r + l * (-r) ^ 2)) by ring, hlo]
  · obtain ⟨r, hr, hlo, hhi⟩ := cubic_positive_tails (k := k) (d := d) h v
    exact ⟨r, hr, Or.inl ⟨hlo, hhi⟩⟩

lemma sample_ray (c : ℝ) {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) :
    ∃ t : ℝ, 0 < t ∧ p (t * c) := by
  have hc : ContinuousAt (fun t : ℝ => t * c) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 0) := by
    convert hc.tendsto using 1
    simp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (ht.eventually hp)
  refine ⟨ε / 2, half_pos hε, hsub ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

lemma cubic_brackets_away {k d l v : ℝ} (hl : l ≠ 0) (hv : v ≠ 0) :
    ∃ a b : ℝ, 0 < a * b ∧ sweepPolynomial k d l a < v ∧
      v < sweepPolynomial k d l b := by
  let f := sweepPolynomial k d l
  have hcont : Continuous f := by unfold f sweepPolynomial; fun_prop
  have hzero : f 0 = 0 := by simp [f, sweepPolynomial]
  obtain ⟨r, hr, h⟩ := cubic_tails (k := k) (d := d) hl v
  rcases lt_or_gt_of_ne hv with hv | hv
  · obtain ⟨a, ha, hav⟩ : ∃ a : ℝ, a ≠ 0 ∧ f a < v := by
      rcases h with ⟨hlo, _⟩ | ⟨hlo, _⟩
      · exact ⟨-r, neg_ne_zero.mpr hr.ne', hlo⟩
      · exact ⟨r, hr.ne', hlo⟩
    have hh : ∀ᶠ x in 𝓝 (0 : ℝ), v < f x :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa [hzero] using hv)
    obtain ⟨t, ht, hb⟩ := sample_ray a hh
    refine ⟨a, t * a, ?_, hav, hb⟩
    rw [show a * (t * a) = t * a ^ 2 by ring]
    exact mul_pos ht (sq_pos_of_ne_zero ha)
  · obtain ⟨b, hb, hbv⟩ : ∃ b : ℝ, b ≠ 0 ∧ v < f b := by
      rcases h with ⟨_, hhi⟩ | ⟨_, hhi⟩
      · exact ⟨r, hr.ne', hhi⟩
      · exact ⟨-r, neg_ne_zero.mpr hr.ne', hhi⟩
    have hh : ∀ᶠ x in 𝓝 (0 : ℝ), f x < v :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa [hzero] using hv)
    obtain ⟨t, ht, ha⟩ := sample_ray b hh
    refine ⟨t * b, b, ?_, ha, hbv⟩
    rw [show (t * b) * b = t * b ^ 2 by ring]
    exact mul_pos ht (sq_pos_of_ne_zero hb)

lemma cubic_brackets_zero {k d l : ℝ} (h : k ≠ 0 ∨ l ≠ 0) :
    ∃ a b : ℝ, sweepPolynomial k d l a < 0 ∧ 0 < sweepPolynomial k d l b := by
  by_cases hl : l = 0
  · have hk := h.resolve_right (fun hne => hne hl)
    let g : ℝ → ℝ := fun c => k + d * c + l * c ^ 2
    have hcont : Continuous g := by unfold g; fun_prop
    have hg : g 0 = k := by simp [g]
    rcases lt_or_gt_of_ne hk with hk | hk
    · have hh : ∀ᶠ x in 𝓝 (0 : ℝ), g x < 0 :=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa [hg] using hk)
      obtain ⟨a, ha, hga⟩ := sample_ray 1 hh
      obtain ⟨b, hb, hgb⟩ := sample_ray (-1) hh
      exact ⟨a * 1, b * (-1), mul_neg_of_pos_of_neg (by positivity) hga,
        mul_pos_of_neg_of_neg (by nlinarith) hgb⟩
    · have hh : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < g x :=
        continuousAt_const.eventually_lt hcont.continuousAt (by simpa [hg] using hk)
      obtain ⟨a, ha, hga⟩ := sample_ray (-1) hh
      obtain ⟨b, hb, hgb⟩ := sample_ray 1 hh
      exact ⟨a * (-1), b * 1, mul_neg_of_neg_of_pos (by nlinarith) hga,
        mul_pos (by positivity) hgb⟩
  · obtain ⟨r, _, h | h⟩ := cubic_tails (k := k) (d := d) hl 0
    · exact ⟨-r, r, h⟩
    · exact ⟨r, -r, h⟩

-- A fixed interval with strict endpoint inequalities gives a compact family of lifts.
lemma bounded_sweep (F : E → Target) (hF : Continuous F)
    (x : (ℝ × ℝ) × ℝ → E) {p₀ : ℝ × ℝ} {v₀ a b : ℝ}
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 p₀)
    (hx : ∀ p ∈ V, ∀ c ∈ uIcc a b, ContinuousAt x (p, c))
    (hfst : ∀ p ∈ V, ∀ c ∈ uIcc a b, (F (x (p, c))).1 = p)
    (ha : (F (x (p₀, a))).2 < v₀) (hb : v₀ < (F (x (p₀, b))).2) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 (p₀, v₀) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let K := closedBall p₀ (r / 2)
  have hK : K ⊆ V := fun p hp => hsub (lt_of_le_of_lt hp (half_lt_self hr))
  have hKn : K ∈ 𝓝 p₀ := closedBall_mem_nhds _ (half_pos hr)
  have hcomp : IsCompact (x '' (K ×ˢ uIcc a b)) := by
    apply ((isCompact_closedBall p₀ (r / 2)).prod isCompact_uIcc).image_of_continuousOn
    rintro ⟨p, c⟩ ⟨hp, hc⟩
    exact (hx p (hK hp) c hc).continuousWithinAt
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  refine ⟨R, ?_⟩
  have hpaira : Continuous (fun y : Target => (y.1, a)) :=
    continuous_fst.prodMk continuous_const
  have hlifta : ContinuousAt (fun y : Target => x (y.1, a)) (p₀, v₀) :=
    ContinuousAt.comp (f := fun y : Target => (y.1, a)) (g := x)
      (hx p₀ (mem_of_mem_nhds hV) a left_mem_uIcc) hpaira.continuousAt
  have hxa : ContinuousAt (fun y : Target => (F (x (y.1, a))).2) (p₀, v₀) :=
    (continuous_snd.comp hF).continuousAt.comp hlifta
  have hpairb : Continuous (fun y : Target => (y.1, b)) :=
    continuous_fst.prodMk continuous_const
  have hliftb : ContinuousAt (fun y : Target => x (y.1, b)) (p₀, v₀) :=
    ContinuousAt.comp (f := fun y : Target => (y.1, b)) (g := x)
      (hx p₀ (mem_of_mem_nhds hV) b right_mem_uIcc) hpairb.continuousAt
  have hxb : ContinuousAt (fun y : Target => (F (x (y.1, b))).2) (p₀, v₀) :=
    (continuous_snd.comp hF).continuousAt.comp hliftb
  filter_upwards [continuousAt_fst.preimage_mem_nhds hKn,
    hxa.eventually_lt continuousAt_snd ha, continuousAt_snd.eventually_lt hxb hb]
    with y hy hya hyb
  have hc : ContinuousOn (fun c => (F (x (y.1, c))).2) (uIcc a b) := by
    intro c hc
    exact ((continuous_snd.comp hF).continuousAt.comp
      ((hx y.1 (hK hy) c hc).comp (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  obtain ⟨c, hc, hcy⟩ := intermediate_value_uIcc hc
    (show y.2 ∈ uIcc (F (x (y.1, a))).2 (F (x (y.1, b))).2 from
      Icc_subset_uIcc ⟨hya.le, hyb.le⟩)
  refine ⟨x (y.1, c), mem_closedBall_zero_iff.mpr (hR _ ⟨(y.1, c), ⟨hy, hc⟩, rfl⟩), ?_⟩
  exact Prod.ext (hfst _ (hK hy) _ hc) hcy

lemma binary_root {α β κ u w : ℝ} (hα : α ≠ 0) (hβ : β / α < 0)
    (hw : u ≠ 0 ∨ 0 < (w - κ * u) / α) :
    (let s := (w - κ * u) / α
     let q := (s + Real.sqrt (s ^ 2 - 4 * (β / α) * u ^ 2)) / 2
     let a := Real.sqrt q
     0 < a ∧ α * a ^ 2 + β * (u / a) ^ 2 + κ * (a * (u / a)) = w) := by
  dsimp only
  let s := (w - κ * u) / α
  let D := s ^ 2 - 4 * (β / α) * u ^ 2
  let q := (s + Real.sqrt D) / 2
  let a := Real.sqrt q
  change 0 < a ∧ α * a ^ 2 + β * (u / a) ^ 2 + κ * (a * (u / a)) = w
  have hD : s ^ 2 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hβ.le (sq_nonneg u)]
  have hDs := Real.sq_sqrt ((sq_nonneg s).trans hD)
  have hq : 0 < q := by
    rcases hw with hu | hs
    · have hlt : s ^ 2 < D := by
        dsimp [D]
        nlinarith [mul_neg_of_neg_of_pos hβ (sq_pos_of_ne_zero hu)]
      have hn : -s < Real.sqrt D := by
        by_contra! hh
        have hs' : 0 ≤ -s := (Real.sqrt_nonneg D).trans hh
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg D) hh
        nlinarith only [hDs, hsq, hlt]
      dsimp [q]
      linarith
    · change 0 < s at hs
      dsimp [q]
      positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hq
  have ha₂ : a ^ 2 = q := Real.sq_sqrt hq.le
  have hqeq : q ^ 2 - s * q + (β / α) * u ^ 2 = 0 := by
    dsimp [q, D, s] at hDs ⊢
    nlinarith only [hDs]
  have hs : α * s = w - κ * u := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hα]
  have hβeq : α * (β / α) = β := mul_div_cancel₀ _ hα
  refine ⟨ha, ?_⟩
  have hh : α * q ^ 2 - (w - κ * u) * q + β * u ^ 2 = 0 := by
    linear_combination α * hqeq + q * hs - u ^ 2 * hβeq
  rw [mul_div_cancel₀ _ ha.ne']
  apply (mul_right_cancel₀ (pow_ne_zero 2 ha.ne'))
  calc
    _ = α * q ^ 2 + β * u ^ 2 + κ * u * q := by
      rw [add_mul, add_mul, div_pow, mul_assoc β, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
      rw [ha₂]
      ring
    _ = w * a ^ 2 := by rw [ha₂]; linarith only [hh]

end OMA.RankOne

namespace OMA.RankOne

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def swapCoordinates : Coordinates →ₗ[ℝ] Coordinates :=
  ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))

lemma swapCoordinates_apply (a b c : ℝ) :
    swapCoordinates (a, b, c) = (b, a, c) := rfl

lemma not_zero_of_uIcc_of_mul_pos {a b : ℝ} (hab : 0 < a * b)
    {c : ℝ} (hc : c ∈ uIcc a b) : c ≠ 0 := by
  intro h
  subst c
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (lt_irrefl 0) ((lt_min ha hb).trans_le hc.1)
  · exact (lt_irrefl 0) (hc.2.trans_lt (max_lt ha hb))

lemma chart_local_off_plane [FiniteDimensional ℝ E]
    (F : E → Target) (hF : Continuous F)
    (L : Coordinates →ₗ[ℝ] E) (z : E) (C : QuadraticMap ℝ Coordinates ℝ)
    {γ A B δ : ℝ} (hγ : γ ≠ 0) (hB : B ≠ 0)
    (hchart : ∀ a b c t, F (L (a, b, c) + t • z) =
      ((a * b + γ * c ^ 2, C (a, b, c) + t * c), c * (A * a + B * b + δ * c)))
    (u w v : ℝ) (hv : v ≠ 0) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 ((u, w), v) := by
  obtain ⟨a, b, hab, ha, hb⟩ := cubic_brackets_away (k := A + B * u) (d := δ)
    (l := -(B * γ)) (neg_ne_zero.mpr (mul_ne_zero hB hγ)) hv
  let par (y : (ℝ × ℝ) × ℝ) : Coordinates := (1, y.1.1 - γ * y.2 ^ 2, y.2)
  let lift (y : (ℝ × ℝ) × ℝ) : E := L (par y) + ((y.1.2 - C (par y)) / y.2) • z
  have hcL : Continuous L := L.toContinuousLinearMap.continuous
  have hcC : Continuous C := Mo511197.continuous_quadratic C
  have hpar : Continuous par := by unfold par; fun_prop
  have hform (p : ℝ × ℝ) (c : ℝ) (hc : c ≠ 0) :
      F (lift (p, c)) = (p, sweepPolynomial (A + B * p.1) δ (-(B * γ)) c) := by
    unfold lift par
    rw [hchart]
    refine Prod.ext (Prod.ext (by simp) ?_) ?_
    · change C (1, p.1 - γ * c ^ 2, c) +
        (p.2 - C (1, p.1 - γ * c ^ 2, c)) / c * c = p.2
      rw [div_mul_cancel₀ _ hc]
      ring
    · dsimp [sweepPolynomial]
      ring
  refine bounded_sweep F hF lift (a := a) (b := b) (V := Set.univ) univ_mem ?_ ?_ ?_ ?_
  · intro p _ c hc
    have hcn : c ≠ 0 := not_zero_of_uIcc_of_mul_pos hab hc
    exact (hcL.comp hpar).continuousAt.add
      (((continuous_snd.comp continuous_fst).continuousAt.sub (hcC.comp hpar).continuousAt).div
        continuousAt_snd hcn |>.smul continuousAt_const)
  · intro p _ c hc
    rw [hform p c (not_zero_of_uIcc_of_mul_pos hab hc)]
  · rw [hform _ a (not_zero_of_uIcc_of_mul_pos hab left_mem_uIcc)]
    exact ha
  · rw [hform _ b (not_zero_of_uIcc_of_mul_pos hab right_mem_uIcc)]
    exact hb

lemma chart_local_on_plane (F : E → Target) (hF : Continuous F)
    (L : Coordinates →ₗ[ℝ] E) (z : E) (C : QuadraticMap ℝ Coordinates ℝ)
    {γ A B δ α β κ : ℝ} (hγ : γ ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hα : α ≠ 0) (hβ : β / α < 0)
    (hchart : ∀ a b c t, F (L (a, b, c) + t • z) =
      ((a * b + γ * c ^ 2, C (a, b, c) + t * c), c * (A * a + B * b + δ * c)))
    (hC : ∀ a b, C (a, b, 0) = α * a ^ 2 + β * b ^ 2 + κ * (a * b))
    (u w : ℝ) (hw : u ≠ 0 ∨ 0 < (w - κ * u) / α) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 ((u, w), 0) := by
  let s (p : ℝ × ℝ) := (p.2 - κ * p.1) / α
  let a (p : ℝ × ℝ) := Real.sqrt ((s p + Real.sqrt ((s p) ^ 2 - 4 * (β / α) * p.1 ^ 2)) / 2)
  let V : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∨ 0 < s p}
  have hs : Continuous s := by unfold s; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hV : V ∈ 𝓝 (u, w) := by
    rcases hw with h | h
    · exact mem_of_superset (continuousAt_fst.eventually_ne h) fun p hp => Or.inl hp
    · exact mem_of_superset (continuousAt_const.eventually_lt hs.continuousAt h)
        fun p hp => Or.inr hp
  have hA (p : ℝ × ℝ) (hp : p ∈ V) : 0 < a p ∧ C (a p, p.1 / a p, 0) = p.2 := by
    rw [hC]
    exact binary_root hα hβ hp
  have h0 := (hA (u, w) (mem_of_mem_nhds hV)).1
  let k (p : ℝ × ℝ) := A * a p + B * (p.1 / a p)
  let l (p : ℝ × ℝ) := -(B * γ / a p)
  have hkl : k (u, w) ≠ 0 ∨ l (u, w) ≠ 0 := by
    by_cases hB : B = 0
    · left
      simpa [k, hB] using mul_ne_zero (hAB.resolve_right (fun hne => hne hB)) h0.ne'
    · exact Or.inr (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hB hγ) h0.ne'))
  obtain ⟨ca, cb, hca, hcb⟩ := cubic_brackets_zero (d := δ) hkl
  let base (p : ℝ × ℝ) : Coordinates := (a p, p.1 / a p, 0)
  let step (y : (ℝ × ℝ) × ℝ) : Coordinates := (0, -γ * y.2 / a y.1, 1)
  let par (y : (ℝ × ℝ) × ℝ) : Coordinates := base y.1 + y.2 • step y
  -- Polarization cancels the change in the height coordinate even when c is zero.
  let t (y : (ℝ × ℝ) × ℝ) : ℝ := -(y.2 * C (step y) + C.polarBilin (base y.1) (step y))
  let lift (y : (ℝ × ℝ) × ℝ) : E := L (par y) + t y • z
  have hcL : Continuous L := L.toContinuousLinearMap.continuous
  have hcC : Continuous C := Mo511197.continuous_quadratic C
  have hpB : Continuous (fun x : Coordinates × Coordinates => C.polarBilin x.1 x.2) := by
    let bil := C.polarBilin.toContinuousBilinearMap
    exact (bil.continuous.comp continuous_fst).clm_apply continuous_snd
  have heval (p : ℝ × ℝ) (hp : p ∈ V) (c : ℝ) :
      F (lift (p, c)) = (p, sweepPolynomial (k p) δ (l p) c) := by
    obtain ⟨hap, hb⟩ := hA p hp
    have hpar : par (p, c) = (a p, (p.1 - γ * c ^ 2) / a p, c) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [par, base, step, smul_eq_mul]
      · simp [par, base, step, smul_eq_mul]
        ring
      · simp [par, base, step, smul_eq_mul]
    have hpv : C (par (p, c)) + t (p, c) * c = p.2 := by
      unfold par t
      rw [QuadraticMap.map_add C, C.map_smul, smul_eq_mul,
        QuadraticMap.polar_smul_right, smul_eq_mul, ← C.polarBilin_apply_apply]
      change C (base p) + c * c * C (step (p, c)) +
        c * C.polarBilin (base p) (step (p, c)) +
        -(c * C (step (p, c)) + C.polarBilin (base p) (step (p, c))) * c = p.2
      rw [show C (base p) = p.2 from hb]
      ring
    unfold lift
    rw [hpar, hchart]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change a p * ((p.1 - γ * c ^ 2) / a p) + γ * c ^ 2 = p.1
      rw [mul_div_cancel₀ _ hap.ne']
      ring
    · rw [← hpar]
      exact hpv
    · dsimp [sweepPolynomial, k, l]
      ring
  refine bounded_sweep F hF lift (a := ca) (b := cb) hV ?_ ?_ ?_ ?_
  · intro p hp c _
    have hn := (hA p hp).1.ne'
    have hca' : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => a y.1) (p, c) :=
      (ha.comp continuous_fst).continuousAt
    have hcbase : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => base y.1) (p, c) :=
      hca'.prodMk (((continuous_fst.comp continuous_fst).continuousAt.div hca' hn).prodMk
        continuousAt_const)
    have hcstep : ContinuousAt step (p, c) :=
      continuousAt_const.prodMk (((continuousAt_const.mul continuousAt_snd).div hca' hn).prodMk
        continuousAt_const)
    have hcpar : ContinuousAt par (p, c) := hcbase.add (continuousAt_snd.smul hcstep)
    have hct : ContinuousAt t (p, c) :=
      ((continuousAt_snd.mul (hcC.continuousAt.comp hcstep)).add
        (hpB.continuousAt.comp (hcbase.prodMk hcstep))).neg
    exact (hcL.continuousAt.comp hcpar).add (hct.smul continuousAt_const)
  · intro p hp c _
    rw [heval p hp c]
  · rw [heval _ (mem_of_mem_nhds hV) ca]
    exact hca
  · rw [heval _ (mem_of_mem_nhds hV) cb]
    exact hcb

lemma chart_local [FiniteDimensional ℝ E] (F : E → Target) (hF : Continuous F)
    (L : Coordinates →ₗ[ℝ] E) (z : E) (C : QuadraticMap ℝ Coordinates ℝ)
    {γ A B δ α β κ : ℝ} (hγ : γ ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hα : 0 < α) (hβ : β < 0)
    (hchart : ∀ a b c t, F (L (a, b, c) + t • z) =
      ((a * b + γ * c ^ 2, C (a, b, c) + t * c), c * (A * a + B * b + δ * c)))
    (hC : ∀ a b, C (a, b, 0) = α * a ^ 2 + β * b ^ 2 + κ * (a * b))
    (y : Target) (hy : y ≠ 0) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 y := by
  rcases y with ⟨⟨u, w⟩, v⟩
  have hs (a b c t : ℝ) :
      F ((L.comp swapCoordinates) (a, b, c) + t • z) =
        ((a * b + γ * c ^ 2, (C.comp swapCoordinates) (a, b, c) + t * c),
          c * (B * a + A * b + δ * c)) := by
    simp only [LinearMap.comp_apply, QuadraticMap.comp_apply, swapCoordinates_apply, hchart]
    rw [mul_comm b a, add_comm (A * b) (B * a)]
  have hsC (a b : ℝ) : (C.comp swapCoordinates) (a, b, 0) =
      β * a ^ 2 + α * b ^ 2 + κ * (a * b) := by
    simp only [QuadraticMap.comp_apply, swapCoordinates_apply, hC]
    rw [add_comm (α * b ^ 2) (β * a ^ 2), mul_comm b a]
  by_cases hv : v = 0
  · subst v
    by_cases h : u ≠ 0 ∨ 0 < w
    · apply chart_local_on_plane F hF L z C hγ hAB hα.ne'
        (div_neg_of_neg_of_pos hβ hα) hchart hC u w
      rcases h with hu | hw
      · exact Or.inl hu
      · by_cases hu : u = 0
        · exact Or.inr (by simpa [hu] using div_pos hw hα)
        · exact Or.inl hu
    · push Not at h
      have hw : w ≠ 0 := by
        intro hw
        apply hy
        simp [h.1, hw]
      exact chart_local_on_plane F hF (L.comp swapCoordinates) z
        (C.comp swapCoordinates) hγ hAB.symm hβ.ne (div_neg_of_pos_of_neg hα hβ) hs hsC
        u w (Or.inr (by simpa [h.1] using div_pos_of_neg_of_neg (lt_of_le_of_ne h.2 hw) hβ))
  · by_cases hB : B = 0
    · exact chart_local_off_plane F hF (L.comp swapCoordinates) z
        (C.comp swapCoordinates) hγ (hAB.resolve_right (fun hne => hne hB)) hs u w v hv
    · exact chart_local_off_plane F hF L z C hγ hB hchart u w v hv

end OMA.RankOne

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace OMA.RankOne

open Mo511197

variable {E F G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma polar_swap (Q : QuadraticMap ℝ E F) (x y : E) :
    Q.polarBilin x y = Q.polarBilin y x := by
  simp only [Q.polarBilin_apply_apply]
  exact QuadraticMap.polar_comm Q x y

lemma polar_post (Q : QuadraticMap ℝ E F) (L : F →ₗ[ℝ] G) (x y : E) :
    (L.compQuadraticMap Q).polarBilin x y = L (Q.polarBilin x y) := by
  simp only [QuadraticMap.polarBilin_apply_apply]
  exact QuadraticMap.polar_comp Q L x y

lemma polar_range (Q : QuadraticMap ℝ E F) (x : E) :
    (Q.polarBilin x).range = (QuadraticMap.associated Q x).range := by
  have heq : Q.polarBilin x = (2 : ℝ) • QuadraticMap.associated Q x := by
    rw [← Q.two_nsmul_associated ℝ]
    ext y
    simp [two_smul]
  rw [heq, LinearMap.range_smul _ _ (by norm_num)]

lemma polar_self_zero (Q : QuadraticMap ℝ E F) {x : E} (hx : Q x = 0) :
    Q.polarBilin x x = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hx, smul_zero]

lemma quadratic_two (Q : QuadraticMap ℝ E F) (a b : ℝ) (x y : E) :
    Q (a • x + b • y) =
      a ^ 2 • Q x + b ^ 2 • Q y + (a * b) • Q.polarBilin x y := by
  rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, ← Q.polarBilin_apply_apply, smul_smul, pow_two, pow_two]

lemma quadratic_three (Q : QuadraticMap ℝ E F) (a b c : ℝ) (x y z : E) :
    Q (a • x + b • y + c • z) =
      a ^ 2 • Q x + b ^ 2 • Q y + c ^ 2 • Q z +
        (a * b) • Q.polarBilin x y + (a * c) • Q.polarBilin x z +
          (b * c) • Q.polarBilin y z := by
  rw [QuadraticMap.map_add Q, quadratic_two, Q.map_smul, pow_two c,
    ← Q.polarBilin_apply_apply]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
    mul_comm c a, mul_comm c b]
  abel

lemma bounded_local_pullback {X : Type*} [NormedAddCommGroup X] [FiniteDimensional ℝ F]
    (f : X → F)
    (e : F ≃ₗ[ℝ] G) (y : F) {R : ℝ}
    (hR : (fun x => e (f x)) '' closedBall 0 R ∈ 𝓝 (e y)) :
    f '' closedBall 0 R ∈ 𝓝 y := by
  have hc : Continuous e := e.toContinuousLinearEquiv.continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds hR] with y' hy'
  obtain ⟨x, hx, heq⟩ := hy'
  exact ⟨x, hx, e.injective heq⟩

lemma bounded_at_zero_of_nonzero [ProperSpace F] (Q : QuadraticMap ℝ E F)
    (h : ∀ y ≠ 0, ∃ R : ℝ, (Q : E → F) '' closedBall 0 R ∈ 𝓝 y) :
    ∃ R : ℝ, (Q : E → F) '' closedBall 0 R ∈ 𝓝 (0 : F) := by
  classical
  let V (n : ℕ) := interior ((Q : E → F) '' closedBall 0 (n : ℝ))
  have hcov : sphere (0 : F) 1 ⊆ ⋃ n, V n := by
    intro y hy
    have hy' : y ≠ 0 := by
      intro h0
      simp [h0] at hy
    obtain ⟨R, hR⟩ := h y hy'
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hR (image_mono (closedBall_subset_closedBall hn)))⟩
  obtain ⟨S, hS⟩ := (isCompact_sphere (0 : F) 1).elim_finite_subcover V
    (fun _ => isOpen_interior) hcov
  let N := S.sup id
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨N, mem_of_superset (ball_mem_nhds _ zero_lt_one) ?_⟩
  intro y hy
  by_cases h0 : y = 0
  · subst y
    exact ⟨0, mem_closedBall_zero_iff.mpr (by simp [hN]), Q.map_zero⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr h0
  have hs : ‖y‖⁻¹ • y ∈ sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨n, hnS⟩ := mem_iUnion.mp (hS hs)
  obtain ⟨hnS, hnV⟩ := mem_iUnion.mp hnS
  obtain ⟨x, hx, hxy⟩ := interior_subset hnV
  have hxN : ‖x‖ ≤ (N : ℝ) :=
    (mem_closedBall_zero_iff.mp hx).trans (by exact_mod_cast Finset.le_sup (f := id) hnS)
  refine ⟨Real.sqrt ‖y‖ • x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · have ht : Real.sqrt ‖y‖ ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (mem_ball_zero_iff.mp hy).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hxN
  · rw [Q.map_smul, ← pow_two, Real.sq_sqrt (norm_nonneg _), hxy, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]

lemma ker_dimension [FiniteDimensional ℝ U] (ℓ : U →ₗ[ℝ] ℝ) (hU : Module.finrank ℝ U = 3)
    {n : U} (hn : ℓ n = 1) : Module.finrank ℝ ℓ.ker = 2 := by
  have hsur : Function.Surjective ℓ := fun r => ⟨r • n, by simp [hn]⟩
  have h := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, hU] at h
  omega

lemma ker_decomposition (ℓ : U →ₗ[ℝ] ℝ) {n : U} (hn : ℓ n = 1) (x : U) :
    ∃ w : ℓ.ker, (w : U) + ℓ x • n = x := by
  refine ⟨⟨x - ℓ x • n, ?_⟩, sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

lemma radical_bounded_at_zero [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]
    (f : E → ℝ × G) (L : U →ₗ[ℝ] E) (z : E) (ℓ : U →ₗ[ℝ] ℝ)
    (C : QuadraticMap ℝ U ℝ) (P : QuadraticMap ℝ U G) (hP : Function.Surjective P)
    (hU : Module.finrank ℝ U = 3) (hG : Module.finrank ℝ G = 2)
    (hchart : ∀ (x : U) (t : ℝ), f (L x + t • z) = (C x + t * ℓ x, P x))
    {v : U} (hv : ℓ v ≠ 0) (hvP : P v = 0) (hrad : P.polarBilin v = 0) :
    ∃ R : ℝ, f '' closedBall 0 R ∈ 𝓝 (0 : ℝ × G) := by
  let n := (ℓ v)⁻¹ • v
  have hn : ℓ n = 1 := by simp [n, hv]
  let K := ℓ.ker
  have hK : Module.finrank ℝ K = 2 := ker_dimension ℓ hU hn
  have hshift (x : U) (t : ℝ) : P (x + t • n) = P x := by
    have hp : P n = 0 := by rw [show n = (ℓ v)⁻¹ • v from rfl, P.map_smul, hvP, smul_zero]
    have hb : P.polarBilin n x = 0 := by
      rw [show n = (ℓ v)⁻¹ • v from rfl, map_smul, hrad, smul_zero]
      rfl
    rw [quadratic_add_smul_of_zero P hp, hb, smul_zero, add_zero]
  let P' := P.comp K.subtype
  have hP' : Function.Surjective P' := by
    intro y
    obtain ⟨x, hx⟩ := hP y
    obtain ⟨w, hw⟩ := ker_decomposition ℓ hn x
    exact ⟨w, (hshift w (ℓ x)).symm.trans ((congrArg P hw).trans hx)⟩
  obtain ⟨s, hs, hb⟩ := selection_of_trivial_zero_fiber P'
    (fun _ hx => binary_surjection_zero_fiber P' hK hG hP' hx) hP'
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hb _ (isBounded_closedBall (x := (0 : G)) (r := 1)))
  let D : ℝ × K → E := fun p =>
    L ((p.2 : U) + n) + (p.1 - C ((p.2 : U) + n)) • z
  have hD : Continuous D := by
    have h₁ : Continuous (fun p : ℝ × K => (p.2 : U) + n) :=
      (continuous_subtype_val.comp continuous_snd).add continuous_const
    exact (L.toContinuousLinearMap.continuous.comp h₁).add
      ((continuous_fst.sub ((continuous_quadratic C).comp h₁)).smul continuous_const)
  have hcomp : IsCompact (D '' (closedBall 0 1 ×ˢ closedBall 0 M)) :=
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : K) M)).image hD
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  refine ⟨R, mem_of_superset (closedBall_mem_nhds _ zero_lt_one) ?_⟩
  intro y hy
  have hy₁ : y.1 ∈ closedBall (0 : ℝ) 1 := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hy
    exact hy.1
  have hy₂ : y.2 ∈ closedBall (0 : G) 1 := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hy
    exact hy.2
  have hsR : s y.2 ∈ closedBall (0 : K) M :=
    mem_closedBall_zero_iff.mpr (hM _ (mem_image_of_mem _ hy₂))
  refine ⟨D (y.1, s y.2), mem_closedBall_zero_iff.mpr (hR _ ⟨_, ⟨hy₁, hsR⟩, rfl⟩), ?_⟩
  have he : ℓ ((s y.2 : U) + n) = 1 := by rw [map_add, (s y.2).property, hn, zero_add]
  dsimp only [D]
  have hp : P ((s y.2 : U) + n) = y.2 := by
    simpa only [one_smul] using (hshift (s y.2) (1 : ℝ)).trans (hs y.2)
  rw [hchart, he, mul_one, hp]
  simp

lemma projected_restriction_nonzero [FiniteDimensional ℝ U]
    (ℓ : U →ₗ[ℝ] ℝ) (P : QuadraticMap ℝ U G) (hP : Function.Surjective P)
    {n : U} (hn : ℓ n = 1) (hz : ∀ x, P x = 0 → ℓ x = 0)
    (hflat : ∀ x : ℓ.ker, P x = 0) : False := by
  let D : ℓ.ker →ₗ[ℝ] G := (P.polarBilin n).comp ℓ.ker.subtype
  have hform (w : ℓ.ker) (c : ℝ) :
      P ((w : U) + c • n) = c ^ 2 • P n + c • D w := by
    rw [QuadraticMap.map_add P, hflat, zero_add, P.map_smul, ← pow_two,
      QuadraticMap.polar_smul_right, ← P.polarBilin_apply_apply, polar_swap P (w : U) n]
    rfl
  obtain ⟨x, hx⟩ := hP (-P n)
  obtain ⟨w, hw⟩ := ker_decomposition ℓ hn x
  have hm : (-1 - ℓ x ^ 2) • P n ∈ D.range := by
    have heq := (hform w (ℓ x)).symm.trans (congrArg P hw |>.trans hx)
    refine ⟨ℓ x • w, ?_⟩
    rw [map_smul, sub_smul, neg_one_smul, ← heq, add_sub_cancel_left]
  have hscalar : (-1 - ℓ x ^ 2) ≠ 0 := by nlinarith [sq_nonneg (ℓ x)]
  have hm' := D.range.smul_mem (-(-1 - ℓ x ^ 2)⁻¹) hm
  rw [smul_smul, neg_mul, inv_mul_cancel₀ hscalar, neg_one_smul] at hm'
  obtain ⟨w', hw'⟩ := hm'
  have hz' : P ((w' : U) + (1 : ℝ) • n) = 0 := by rw [hform, hw']; simp
  have he := hz _ hz'
  rw [map_add, map_smul, w'.property, hn] at he
  simp at he

lemma coordinates_of_nonzero [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = 2)
    {p : G} (hp : p ≠ 0) : ∃ e : G ≃ₗ[ℝ] ℝ × ℝ, e p = (1, 0) := by
  obtain ⟨q, hq⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℝ G by omega) hp
  let b := basisOfLinearIndependentOfCardEqFinrank hq (by simpa using hG.symm)
  have hbp : b 0 = p := by simp [b]
  refine ⟨b.equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ), ?_⟩
  rw [← hbp]
  ext <;> simp [LinearEquiv.finTwoArrow]

end OMA.RankOne

namespace OMA.RankOne

open Mo511197

variable {E G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]

lemma normal_chart_bounded (f : E → ℝ × G) (hf : Continuous f)
    (hfs : Function.Surjective f) (L : U →ₗ[ℝ] E) (z : E) (ℓ : U →ₗ[ℝ] ℝ)
    (C : QuadraticMap ℝ U ℝ) (P : QuadraticMap ℝ U G) (hP : Function.Surjective P)
    (hU : Module.finrank ℝ U = 3) (hG : Module.finrank ℝ G = 2)
    (hdecomp : ∀ x, ∃ (v : U) (t : ℝ), L v + t • z = x)
    (hchart : ∀ (x : U) (t : ℝ), f (L x + t • z) = (C x + t * ℓ x, P x))
    {n₀ : U} (hn₀ : ℓ n₀ = 1) (hz : ∀ x, P x = 0 → ℓ x = 0)
    (y : ℝ × G) (hy : y ≠ 0) :
    ∃ R : ℝ, f '' closedBall 0 R ∈ 𝓝 y := by
  classical
  let K := ℓ.ker
  have hK : Module.finrank ℝ K = 2 := ker_dimension ℓ hU hn₀
  have haxis (w : ℝ) : ∃ x : K, P (x : U) = 0 ∧ C (x : U) = w := by
    obtain ⟨x, hx⟩ := hfs (w, 0)
    obtain ⟨v, t, hv⟩ := hdecomp x
    have he := (hchart v t).symm.trans ((congrArg f hv).trans hx)
    have hPv : P v = 0 := congrArg Prod.snd he
    have hℓv : ℓ v = 0 := hz v hPv
    refine ⟨⟨v, hℓv⟩, hPv, ?_⟩
    have hc : C v + t * ℓ v = w := congrArg Prod.fst he
    simpa [hℓv] using hc
  obtain ⟨e₁, he₁, hC₁⟩ := haxis 1
  obtain ⟨e₂, he₂, hC₂⟩ := haxis (-1)
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [linearIndependent_fin2]
    change e₂ ≠ 0 ∧ ∀ a : ℝ, a • e₂ ≠ e₁
    constructor
    · intro h
      simp [h, C.map_zero] at hC₂
    · intro a h
      have h' := congrArg (fun w : K => C (w : U)) h
      change C (a • (e₂ : U)) = C (e₁ : U) at h'
      rw [C.map_smul, hC₂, hC₁, smul_eq_mul] at h'
      nlinarith [sq_nonneg a]
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simpa using hK.symm)
  have hb₁ : bas 0 = e₁ := by simp [bas]
  have hb₂ : bas 1 = e₂ := by simp [bas]
  have hspan (w : K) : ∃ a b : ℝ, a • (e₁ : U) + b • (e₂ : U) = (w : U) := by
    have h := bas.sum_repr w
    rw [Fin.sum_univ_two, hb₁, hb₂] at h
    exact ⟨_, _, congrArg (fun v : K => (v : U)) h⟩
  let p := P.polarBilin (e₁ : U) (e₂ : U)
  have hp : p ≠ 0 := by
    intro hp
    apply projected_restriction_nonzero ℓ P hP hn₀ hz
    intro w
    obtain ⟨a, b, hw⟩ := hspan w
    rw [← hw, quadratic_two, he₁, he₂, smul_zero, smul_zero, zero_add]
    change 0 + (a * b) • p = 0
    simp [hp]
  obtain ⟨e, he⟩ := coordinates_of_nonzero hG hp
  let m₁ := (LinearMap.fst ℝ ℝ ℝ).comp e.toLinearMap
  let m₂ := (LinearMap.snd ℝ ℝ ℝ).comp e.toLinearMap
  let P₁ := m₁.compQuadraticMap P
  let P₂ := m₂.compQuadraticMap P
  have hP₁eval (x : U) : P₁ x = (e (P x)).1 := rfl
  have hP₂eval (x : U) : P₂ x = (e (P x)).2 := rfl
  have hP₁₁ : P₁ (e₁ : U) = 0 := by rw [hP₁eval, he₁, map_zero]; rfl
  have hP₁₂ : P₁ (e₂ : U) = 0 := by rw [hP₁eval, he₂, map_zero]; rfl
  have hP₂₁ : P₂ (e₁ : U) = 0 := by rw [hP₂eval, he₁, map_zero]; rfl
  have hP₂₂ : P₂ (e₂ : U) = 0 := by rw [hP₂eval, he₂, map_zero]; rfl
  have hB₁ : P₁.polarBilin (e₁ : U) (e₂ : U) = 1 := by
    change (m₁.compQuadraticMap P).polarBilin _ _ = 1
    rw [polar_post]
    exact congrArg Prod.fst he
  have hB₂ : P₂.polarBilin (e₁ : U) (e₂ : U) = 0 := by
    change (m₂.compQuadraticMap P).polarBilin _ _ = 0
    rw [polar_post]
    exact congrArg Prod.snd he
  let r₁ := P₁.polarBilin (e₁ : U) n₀
  let r₂ := P₁.polarBilin (e₂ : U) n₀
  -- Shift the transverse vector to eliminate the two mixed terms in the first form.
  let n := n₀ - r₂ • (e₁ : U) - r₁ • (e₂ : U)
  have hL₁ : ℓ (e₁ : U) = 0 := e₁.property
  have hL₂ : ℓ (e₂ : U) = 0 := e₂.property
  have hn : ℓ n = 1 := by simp [n, hL₁, hL₂, hn₀]
  have hn₁ : P₁.polarBilin (e₁ : U) n = 0 := by
    show P₁.polarBilin (e₁ : U) (n₀ - r₂ • (e₁ : U) - r₁ • (e₂ : U)) = 0
    simp only [map_sub, map_smul, polar_self_zero P₁ hP₁₁, hB₁, mul_zero, sub_zero,
      smul_eq_mul, mul_one, show P₁.polarBilin (e₁ : U) n₀ = r₁ from rfl, sub_self]
  have hn₂ : P₁.polarBilin (e₂ : U) n = 0 := by
    have hcross := (polar_swap P₁ (e₂ : U) (e₁ : U)).trans hB₁
    show P₁.polarBilin (e₂ : U) (n₀ - r₂ • (e₁ : U) - r₁ • (e₂ : U)) = 0
    simp only [map_sub, map_smul, polar_self_zero P₁ hP₁₂, hcross, mul_zero,
      smul_eq_mul, mul_one, show P₁.polarBilin (e₂ : U) n₀ = r₂ from rfl, sub_self]
  let γ := P₁ n
  let δ := P₂ n
  let A := P₂.polarBilin (e₁ : U) n
  let B := P₂.polarBilin (e₂ : U) n
  let X (a b c : ℝ) : U := a • (e₁ : U) + b • (e₂ : U) + c • n
  have hX₁ (a b c : ℝ) : P₁ (X a b c) = a * b + γ * c ^ 2 := by
    dsimp only [X]
    rw [quadratic_three, hP₁₁, hP₁₂, hB₁, hn₁, hn₂]
    simp [γ, smul_eq_mul, mul_comm, add_comm]
  have hX₂ (a b c : ℝ) : P₂ (X a b c) = c * (A * a + B * b + δ * c) := by
    dsimp only [X]
    rw [quadratic_three, hP₂₁, hP₂₂, hB₂]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    change c ^ 2 * δ + a * c * A + b * c * B = _
    ring
  have hXℓ (a b c : ℝ) : ℓ (X a b c) = c := by simp [X, hL₁, hL₂, hn]
  have hXsur (x : U) : ∃ a b c : ℝ, X a b c = x := by
    obtain ⟨w, hw⟩ := ker_decomposition ℓ hn x
    obtain ⟨a, b, hab⟩ := hspan w
    exact ⟨a, b, ℓ x, by dsimp [X]; rw [hab, hw]⟩
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    have hs (v : ℝ) : ∃ c : ℝ, c ^ 2 * δ = v := by
      obtain ⟨x, hx⟩ := hP (e.symm (0, v))
      obtain ⟨a, b, c, habc⟩ := hXsur x
      have heq : P₂ (X a b c) = v := by rw [habc, hP₂eval, hx, e.apply_symm_apply]
      rw [hX₂, h.1, h.2] at heq
      exact ⟨c, by linear_combination heq⟩
    obtain ⟨c₁, hc₁⟩ := hs 1
    obtain ⟨c₂, hc₂⟩ := hs (-1)
    rcases le_total 0 δ with hδ | hδ
    · have hh := mul_nonneg (sq_nonneg c₂) hδ
      linarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₁) hδ
      linarith
  have hγ : γ ≠ 0 := by
    intro hγ
    have hc (a b : ℝ) (hab : a * b = 0) (hlin : A * a + B * b + δ = 0) : False := by
      have h₁ := hX₁ a b 1
      have h₂ := hX₂ a b 1
      have h₁' : P₁ (X a b 1) = 0 := by simp [h₁, hγ, hab]
      have h₂' : P₂ (X a b 1) = 0 := by simpa [hlin] using h₂
      have hQ : P (X a b 1) = 0 := by
        apply e.injective
        simpa only [hP₁eval, hP₂eval, map_zero] using Prod.ext h₁' h₂'
      have hzero := hz _ hQ
      rw [hXℓ] at hzero
      exact one_ne_zero hzero
    rcases hAB with hA | hB
    · apply hc (-δ / A) 0 (mul_zero _)
      rw [mul_div_cancel₀ _ hA, mul_zero, add_zero, neg_add_cancel]
    · apply hc 0 (-δ / B) (zero_mul _)
      rw [mul_div_cancel₀ _ hB, mul_zero, zero_add, neg_add_cancel]
  let T : (ℝ × G) ≃ₗ[ℝ] Target :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) e).trans
      ((LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
        (LinearEquiv.prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ) (LinearEquiv.refl ℝ ℝ)))
  have hT (w : ℝ) (g : G) : T (w, g) = (((e g).1, w), (e g).2) := rfl
  let J₁ := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  let J₂ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let J₃ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let J : Coordinates →ₗ[ℝ] U :=
    J₁.smulRight (e₁ : U) + J₂.smulRight (e₂ : U) + J₃.smulRight n
  have hJ (a b c : ℝ) : J (a, b, c) = X a b c := rfl
  let C' := C.comp J
  let F : E → Target := fun x => T (f x)
  have hF : Continuous F := T.toContinuousLinearEquiv.continuous.comp hf
  let κ := C.polarBilin (e₁ : U) (e₂ : U)
  have hC' (a b : ℝ) : C' (a, b, 0) = 1 * a ^ 2 + (-1) * b ^ 2 + κ * (a * b) := by
    change C (J (a, b, 0)) = _
    rw [hJ]
    simp only [X, zero_smul, add_zero, quadratic_two, hC₁, hC₂, smul_eq_mul]
    dsimp [κ]
    ring
  have hchart' (a b c t : ℝ) :
      F ((L.comp J) (a, b, c) + t • z) =
        ((a * b + γ * c ^ 2, C' (a, b, c) + t * c), c * (A * a + B * b + δ * c)) := by
    change T (f (L (J (a, b, c)) + t • z)) = _
    rw [hchart, hT]
    change ((P₁ (J (a, b, c)), C (J (a, b, c)) + t * ℓ (J (a, b, c))),
      P₂ (J (a, b, c))) = ((_, C (J (a, b, c)) + _), _)
    rw [hJ, hX₁, hX₂, hXℓ]
  have hy' : T y ≠ 0 := fun h => hy (T.injective (by simpa using h))
  obtain ⟨R, hR⟩ := chart_local F hF (L.comp J) z C' hγ hAB
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0) hchart' hC' (T y) hy'
  exact ⟨R, bounded_local_pullback f T y hR⟩

end OMA.RankOne


open Set Filter Metric
open scoped Topology InnerProductSpace NNReal

namespace Mo511197.RankTwo

abbrev Plane := ℝ × ℝ
abbrev Coordinates := Plane × ℝ
abbrev Source := Coordinates × ℝ
abbrev Target := Coordinates

def chart (P R S : QuadraticForm ℝ Coordinates) (x : Source) : Target :=
  ((x.2 * x.1.1.1 + P x.1, x.2 * x.1.1.2 + R x.1), S x.1)

theorem continuous_chart (P R S : QuadraticForm ℝ Coordinates) :
    Continuous (chart P R S) := by
  have hP : Continuous (P : Coordinates → ℝ) := continuous_quadratic P
  have hR : Continuous (R : Coordinates → ℝ) := continuous_quadratic R
  have hS : Continuous (S : Coordinates → ℝ) := continuous_quadratic S
  unfold chart
  fun_prop

theorem chart_smul (P R S : QuadraticForm ℝ Coordinates) (k : ℝ) (x : Source) :
    chart P R S (k • x) = (k * k) • chart P R S x := by
  rcases x with ⟨⟨⟨a, b⟩, c⟩, t⟩
  have hP := P.map_smul k ((a,b),c)
  have hR := R.map_smul k ((a,b),c)
  have hS := S.map_smul k ((a,b),c)
  simp only [Prod.smul_mk, smul_eq_mul] at hP hR hS
  simp only [chart, Prod.smul_mk, smul_eq_mul, hP, hR, hS, Prod.mk.injEq]
  constructor
  · constructor <;> ring
  · trivial

def LocallyBounded {E F : Type*} [NormedAddCommGroup E] [TopologicalSpace F]
    (f : E → F) (y : F) : Prop :=
  ∃ R : ℝ, f '' closedBall 0 R ∈ 𝓝 y

theorem exists_pos_mem_nhds_zero {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∃ t ∈ U, 0 < t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hhalf : 0 < ε / 2 := half_pos hε
  refine ⟨ε / 2, hsub ?_, hhalf⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hhalf]
  exact half_lt_self hε

theorem quadratic_has_positive_near_zero (S : QuadraticForm ℝ Coordinates) {v : Coordinates}
    (hv : S v = 0) (hpos : ∃ p, 0 < S p) {U : Set Coordinates} (hU : U ∈ 𝓝 v) :
    ∃ p ∈ U, 0 < S p := by
  have hparameter (e : Coordinates) : ∀ᶠ t : ℝ in 𝓝 0, v + t • e ∈ U := by
    have hcont : Continuous (fun t : ℝ ↦ v + t • e) := by fun_prop
    have ht := hcont.continuousAt (x := (0 : ℝ))
    have hbase : v + (0 : ℝ) • e = v := by simp
    exact ht.tendsto.eventually (hbase.symm ▸ hU)
  have hexpand (e : Coordinates) (t : ℝ) :
      S (v + t • e) = t * (QuadraticMap.polar S v e + t * S e) := by
    rw [QuadraticMap.map_add (S : Coordinates → ℝ), hv, S.map_smul,
      QuadraticMap.polar_smul_right]
    simp only [smul_eq_mul, zero_add]
    ring
  by_cases hrad : ∀ e, QuadraticMap.polar S v e = 0
  · obtain ⟨e, he⟩ := hpos
    obtain ⟨t, ht, htpos⟩ := exists_pos_mem_nhds_zero (hparameter e)
    refine ⟨v + t • e, ht, ?_⟩
    rw [hexpand, hrad, zero_add]
    exact mul_pos htpos (mul_pos htpos he)
  · obtain ⟨e, he⟩ := not_forall.mp hrad
    have he' : ∃ e, 0 < QuadraticMap.polar S v e := by
      rcases lt_or_gt_of_ne he with hlt | hgt
      · refine ⟨(-1 : ℝ) • e, ?_⟩
        rw [QuadraticMap.polar_smul_right, smul_eq_mul]
        linarith
      · exact ⟨e, hgt⟩
    obtain ⟨d, hd⟩ := he'
    have hc : Continuous (fun t : ℝ ↦ QuadraticMap.polar S v d + t * S d) := by fun_prop
    have hd' : ∀ᶠ t : ℝ in 𝓝 0, 0 < QuadraticMap.polar S v d + t * S d :=
      continuousAt_const.eventually_lt hc.continuousAt (by simpa using hd)
    obtain ⟨t, ht, htpos⟩ := exists_pos_mem_nhds_zero ((hparameter d).and hd')
    exact ⟨v + t • d, ht.1, hexpand d t ▸ mul_pos htpos ht.2⟩

theorem quadratic_signs_near_zero (S : QuadraticForm ℝ Coordinates) {v : Coordinates}
    (hv : S v = 0) (hpos : ∃ p, 0 < S p) (hneg : ∃ p, S p < 0)
    {U : Set Coordinates} (hU : U ∈ 𝓝 v) :
    (∃ p ∈ U, S p < 0) ∧ (∃ p ∈ U, 0 < S p) := by
  refine ⟨?_, quadratic_has_positive_near_zero S hv hpos hU⟩
  have hv' : (-S) v = 0 := by simp [hv]
  have hpos' : ∃ p, 0 < (-S) p := by simpa using hneg
  simpa using quadratic_has_positive_near_zero (-S) hv' hpos' hU

-- The compact interval sweep is adapted from julianibarz, PR 142964.

variable {E : Type*} [NormedAddCommGroup E]

lemma bounded_sweep (F : E → Target) (hF : Continuous F)
    (x : (ℝ × ℝ) × ℝ → E) {p₀ : ℝ × ℝ} {v₀ a b : ℝ}
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 p₀)
    (hx : ∀ p ∈ V, ∀ c ∈ uIcc a b, ContinuousAt x (p, c))
    (hfst : ∀ p ∈ V, ∀ c ∈ uIcc a b, (F (x (p, c))).1 = p)
    (ha : (F (x (p₀, a))).2 < v₀) (hb : v₀ < (F (x (p₀, b))).2) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 (p₀, v₀) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let K := closedBall p₀ (r / 2)
  have hK : K ⊆ V := fun p hp => hsub (lt_of_le_of_lt hp (half_lt_self hr))
  have hKn : K ∈ 𝓝 p₀ := closedBall_mem_nhds _ (half_pos hr)
  have hcomp : IsCompact (x '' (K ×ˢ uIcc a b)) := by
    apply ((isCompact_closedBall p₀ (r / 2)).prod isCompact_uIcc).image_of_continuousOn
    rintro ⟨p, c⟩ ⟨hp, hc⟩
    exact (hx p (hK hp) c hc).continuousWithinAt
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  refine ⟨R, ?_⟩
  have hpaira : Continuous (fun y : Target => (y.1, a)) :=
    continuous_fst.prodMk continuous_const
  have hlifta : ContinuousAt (fun y : Target => x (y.1, a)) (p₀, v₀) :=
    ContinuousAt.comp (f := fun y : Target => (y.1, a)) (g := x)
      (hx p₀ (mem_of_mem_nhds hV) a left_mem_uIcc) hpaira.continuousAt
  have hxa : ContinuousAt (fun y : Target => (F (x (y.1, a))).2) (p₀, v₀) :=
    (continuous_snd.comp hF).continuousAt.comp hlifta
  have hpairb : Continuous (fun y : Target => (y.1, b)) :=
    continuous_fst.prodMk continuous_const
  have hliftb : ContinuousAt (fun y : Target => x (y.1, b)) (p₀, v₀) :=
    ContinuousAt.comp (f := fun y : Target => (y.1, b)) (g := x)
      (hx p₀ (mem_of_mem_nhds hV) b right_mem_uIcc) hpairb.continuousAt
  have hxb : ContinuousAt (fun y : Target => (F (x (y.1, b))).2) (p₀, v₀) :=
    (continuous_snd.comp hF).continuousAt.comp hliftb
  filter_upwards [continuousAt_fst.preimage_mem_nhds hKn,
    hxa.eventually_lt continuousAt_snd ha, continuousAt_snd.eventually_lt hxb hb]
    with y hy hya hyb
  have hc : ContinuousOn (fun c => (F (x (y.1, c))).2) (uIcc a b) := by
    intro c hc
    exact ((continuous_snd.comp hF).continuousAt.comp
      ((hx y.1 (hK hy) c hc).comp (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  obtain ⟨c, hc, hcy⟩ := intermediate_value_uIcc hc
    (show y.2 ∈ uIcc (F (x (y.1, a))).2 (F (x (y.1, b))).2 from
      Icc_subset_uIcc ⟨hya.le, hyb.le⟩)
  refine ⟨x (y.1, c), mem_closedBall_zero_iff.mpr (hR _ ⟨(y.1, c), ⟨hy, hc⟩, rfl⟩), ?_⟩
  exact Prod.ext (hfst _ (hK hy) _ hc) hcy

def slopeDenom (r : ℝ) (p : Coordinates) : ℝ := p.1.2 - r * p.1.1

noncomputable def slopeLift (P R : QuadraticForm ℝ Coordinates) (r : ℝ) (p : Coordinates) : Source :=
  (p, (r * P p - R p) / slopeDenom r p)

theorem continuousAt_slopeLift (P R : QuadraticForm ℝ Coordinates) {r : ℝ} {p : Coordinates}
    (hn : slopeDenom r p ≠ 0) :
    ContinuousAt (fun x : ℝ × Coordinates ↦ slopeLift P R x.1 x.2) (r,p) := by
  have hP : Continuous (P : Coordinates → ℝ) := continuous_quadratic P
  have hR : Continuous (R : Coordinates → ℝ) := continuous_quadratic R
  unfold slopeLift
  apply continuousAt_snd.prodMk
  apply ContinuousAt.div
  · fun_prop
  · unfold slopeDenom
    fun_prop
  · exact hn

theorem chart_slope (P R S : QuadraticForm ℝ Coordinates) {r : ℝ} {p : Coordinates}
    (hn : slopeDenom r p ≠ 0) :
    (chart P R S (slopeLift P R r p)).1.2 =
      r * (chart P R S (slopeLift P R r p)).1.1 := by
  have heq := div_mul_cancel₀ (r * P p - R p) hn
  change (r * P p - R p) / slopeDenom r p * (p.1.2 - r * p.1.1) = r * P p - R p at heq
  unfold chart slopeLift
  change (r * P p - R p) / slopeDenom r p * p.1.2 + R p =
    r * ((r * P p - R p) / slopeDenom r p * p.1.1 + P p)
  linear_combination heq

theorem locally_bounded_of_off_axis_preimage
    (P R S : QuadraticForm ℝ Coordinates)
    (hpos : ∃ p, 0 < S p) (hneg : ∃ p, S p < 0)
    {p₀ : Coordinates} {t₀ : ℝ} (hb : p₀.1.2 ≠ 0)
    (hy : chart P R S (p₀,t₀) = ((1,0),0)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  let f := chart P R S
  have hf : Continuous f := continuous_chart P R S
  have hr0 : t₀ * p₀.1.2 + R p₀ = 0 := congrArg (fun x : Target ↦ x.1.2) hy
  have hs0 : S p₀ = 0 := congrArg Prod.snd hy
  have hbase : slopeLift P R 0 p₀ = (p₀,t₀) := by
    refine Prod.ext rfl ?_
    change (0 * P p₀ - R p₀) / (p₀.1.2 - 0 * p₀.1.1) = t₀
    simp only [zero_mul, zero_sub, sub_zero]
    exact (div_eq_iff hb).mpr (by linarith)
  let J (x : ℝ × Coordinates) : ℝ := (f (slopeLift P R x.1 x.2)).1.1
  have hdcont : Continuous (fun x : ℝ × Coordinates ↦ slopeDenom x.1 x.2) := by
    unfold slopeDenom
    fun_prop
  have hden0 : slopeDenom 0 p₀ ≠ 0 := by simpa [slopeDenom] using hb
  have hlift0 := continuousAt_slopeLift P R hden0
  have hjcont : ContinuousAt J (0,p₀) :=
    (continuous_fst.comp (continuous_fst.comp hf)).continuousAt.comp hlift0
  have hj0 : J (0,p₀) = 1 := by
    change (f (slopeLift P R 0 p₀)).1.1 = 1
    rw [hbase]
    simp [f,hy]
  have hnear : {x : ℝ × Coordinates | slopeDenom x.1 x.2 ≠ 0 ∧ 0 < J x} ∈
      𝓝 (0,p₀) :=
    (hdcont.continuousAt.eventually_ne hden0).and
      (continuousAt_const.eventually_lt hjcont (by rw [hj0]; norm_num))
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hrectangle (r : ℝ) (p : Coordinates) (hr : r ∈ ball 0 d) (hp : p ∈ ball p₀ d) :
      slopeDenom r p ≠ 0 ∧ 0 < J (r,p) := by
    refine hdsub (show (r,p) ∈ ball (0,p₀) d from ?_)
    change dist (r,p) (0,p₀) < d
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.mp hr) (mem_ball.mp hp)
  obtain ⟨⟨pNeg, hpNeg, hn⟩, ⟨pPos, hpPos, hp⟩⟩ :=
    quadratic_signs_near_zero S hs0 hpos hneg (ball_mem_nhds _ hd)
  let line (s : ℝ) := (1-s) • pNeg + s • pPos
  have hlinecont : Continuous line := by unfold line; fun_prop
  have hline0 : line 0 = pNeg := by simp [line]
  have hline1 : line 1 = pPos := by simp [line]
  have hline (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : line s ∈ ball p₀ d := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
    exact (convex_ball p₀ d) hpNeg hpPos (sub_nonneg.mpr hs'.2) hs'.1 (by ring)
  let slope (q : Plane) : ℝ := q.2 / q.1
  let p : Plane := (1,0)
  have hsc : ContinuousAt slope p := continuousAt_snd.div continuousAt_fst (by norm_num [p])
  have hsbase : slope p = 0 := by simp [slope,p]
  let V : Set Plane := {q | 0 < q.1 ∧ slope q ∈ ball 0 d}
  have hV : V ∈ 𝓝 p := by
    refine (continuousAt_const.eventually_lt continuousAt_fst (by norm_num [p])).and ?_
    exact hsc.tendsto.eventually (hsbase.symm ▸ ball_mem_nhds 0 hd)
  let G (x : Plane × ℝ) : Source := slopeLift P R (slope x.1) (line x.2)
  let lift (x : Plane × ℝ) : Source := Real.sqrt (x.1.1 / (f (G x)).1.1) • G x
  have hcontrol (q : Plane) (hq : q ∈ V) (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      slopeDenom (slope q) (line s) ≠ 0 ∧ 0 < (f (G (q,s))).1.1 :=
    hrectangle _ _ hq.2 (hline s hs)
  have hratio (q : Plane) (hq : q ∈ V) (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      0 < q.1 / (f (G (q,s))).1.1 :=
    div_pos hq.1 (hcontrol q hq s hs).2
  have hLift (q : Plane) (hq : q ∈ V) (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      f (lift (q,s)) = (q.1 / (f (G (q,s))).1.1) • f (G (q,s)) := by
    change chart P R S (_ • _) = _
    rw [chart_smul, Real.mul_self_sqrt (hratio q hq s hs).le]
  apply bounded_sweep f hf lift (p₀ := p) (v₀ := 0) (a := 0) (b := 1) hV
  · intro q hq s hs
    have htc : ContinuousAt slope q := continuousAt_snd.div continuousAt_fst hq.1.ne'
    have hfq : ContinuousAt (fun x : Plane × ℝ ↦ x.1) (q,s) := continuousAt_fst
    have hpc₁ : ContinuousAt (fun x : Plane × ℝ ↦ slope x.1) (q,s) :=
      ContinuousAt.comp (g := slope) htc hfq
    have hpc₂ : ContinuousAt (fun x : Plane × ℝ ↦ line x.2) (q,s) :=
      (hlinecont.comp continuous_snd).continuousAt
    have hpc : ContinuousAt (fun x : Plane × ℝ ↦ (slope x.1,line x.2)) (q,s) :=
      hpc₁.prodMk hpc₂
    have hc : ContinuousAt G (q,s) :=
      ContinuousAt.comp (g := fun y : ℝ × Coordinates ↦ slopeLift P R y.1 y.2)
        (f := fun x : Plane × ℝ ↦ (slope x.1,line x.2))
        (continuousAt_slopeLift P R (hcontrol q hq s hs).1) hpc
    have hq1 : ContinuousAt (fun x : Plane × ℝ ↦ x.1.1) (q,s) := by fun_prop
    have hf1 : ContinuousAt (fun x : Plane × ℝ ↦ (f (G x)).1.1) (q,s) :=
      (continuous_fst.comp (continuous_fst.comp hf)).continuousAt.comp hc
    unfold lift
    exact (hq1.div hf1 (hcontrol q hq s hs).2.ne').sqrt.smul hc
  · intro q hq s hs
    rw [hLift q hq s hs]
    have hsecond := chart_slope P R S (hcontrol q hq s hs).1
    change (f (G (q,s))).1.2 = slope q * (f (G (q,s))).1.1 at hsecond
    apply Prod.ext
    · change q.1 / (f (G (q,s))).1.1 * (f (G (q,s))).1.1 = q.1
      exact div_mul_cancel₀ _ (hcontrol q hq s hs).2.ne'
    · change q.1 / (f (G (q,s))).1.1 * (f (G (q,s))).1.2 = q.2
      rw [hsecond]
      unfold slope
      field_simp [hq.1.ne', (hcontrol q hq s hs).2.ne']
  · have hpV := mem_of_mem_nhds hV
    rw [hLift p hpV 0 left_mem_uIcc]
    change (p.1 / (f (G (p,0))).1.1) * S (line 0) < 0
    rw [hline0]
    exact mul_neg_of_pos_of_neg (hratio p hpV 0 left_mem_uIcc) hn
  · have hpV := mem_of_mem_nhds hV
    rw [hLift p hpV 1 right_mem_uIcc]
    change 0 < (p.1 / (f (G (p,1))).1.1) * S (line 1)
    rw [hline1]
    exact mul_pos (hratio p hpV 1 right_mem_uIcc) hp

theorem quadratic_coordinates (P : QuadraticForm ℝ Coordinates) :
    ∃ A B C D E F : ℝ, ∀ a b c : ℝ,
      P ((a,b),c) = A*a^2 + B*b^2 + C*c^2 + D*a*b + E*a*c + F*b*c := by
  let e₁ : Coordinates := ((1,0),0)
  let e₂ : Coordinates := ((0,1),0)
  let e₃ : Coordinates := ((0,0),1)
  refine ⟨P e₁, P e₂, P e₃, QuadraticMap.polar P e₁ e₂,
    QuadraticMap.polar P e₁ e₃, QuadraticMap.polar P e₂ e₃, ?_⟩
  intro a b c
  have heq : ((a,b),c) = a • e₁ + b • e₂ + c • e₃ := by
    simp [e₁,e₂,e₃,Prod.smul_mk,smul_eq_mul]
  rw [heq, QuadraticMap.map_add (P : Coordinates → ℝ),
    QuadraticMap.map_add (P : Coordinates → ℝ), P.map_smul, P.map_smul, P.map_smul,
    QuadraticMap.polar_add_left]
  simp only [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul]
  ring

theorem off_axis_preimage_of_positive_first
    (P R S : QuadraticForm ℝ Coordinates) {x : Source} (hb : x.1.1.2 ≠ 0)
    (hu : 0 < (chart P R S x).1.1)
    (hv : (chart P R S x).1.2 = 0) (hw : (chart P R S x).2 = 0) :
    ∃ (p : Coordinates) (t : ℝ), p.1.2 ≠ 0 ∧ chart P R S (p,t) = ((1,0),0) := by
  let q := Real.sqrt (chart P R S x).1.1⁻¹
  have hq : 0 < q := Real.sqrt_pos.2 (inv_pos.mpr hu)
  have hq2 : q*q = (chart P R S x).1.1⁻¹ := Real.mul_self_sqrt (by positivity)
  refine ⟨q • x.1, q * x.2, ?_,?_⟩
  · change q * x.1.1.2 ≠ 0
    exact mul_ne_zero hq.ne' hb
  · change chart P R S (q • x) = _
    rw [chart_smul, hq2]
    apply Prod.ext
    · apply Prod.ext
      · exact inv_mul_cancel₀ hu.ne'
      · change (chart P R S x).1.1⁻¹ * (chart P R S x).1.2 = 0
        rw [hv,mul_zero]
    · change (chart P R S x).1.1⁻¹ * (chart P R S x).2 = 0
      rw [hw,mul_zero]

theorem locally_bounded_difference_of_squares_axis
    (P R S : QuadraticForm ℝ Coordinates) (hsur : Function.Surjective (chart P R S))
    (ρ δ : ℝ)
    (hR : ∀ a b c : ℝ, R ((a,b),c) = ρ*a*c + δ*c^2)
    (hS : ∀ a b c : ℝ, S ((a,b),c) = c^2 - b^2) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  have hspos : ∃ x, 0 < S x := ⟨((0,0),1), by rw [hS]; norm_num⟩
  have hsneg : ∃ x, S x < 0 := ⟨((0,1),0), by rw [hS]; norm_num⟩
  by_contra hbad
  have hnone {p : Coordinates} {t : ℝ} (hb : p.1.2 ≠ 0) :
      chart P R S (p,t) ≠ ((1,0),0) :=
    fun h ↦ hbad (locally_bounded_of_off_axis_preimage P R S hspos hsneg hb h)
  obtain ⟨A,B,C,D,E,F,hP⟩ := quadratic_coordinates P
  have hend (a b : ℝ) (hb : b ≠ 0) (r : ℝ) (hr : r=1 ∨ r= -1) :
      A*a^2 + B*b^2 + C*(r*b)^2 + D*a*b + E*a*(r*b) + F*b*(r*b) -
        ρ*r*a^2 - δ*a*b ≤ 0 := by
    let p : Coordinates := ((a,b),r*b)
    let t := -ρ*r*a - δ*b
    have hr2 : r^2=1 := by rcases hr with rfl | rfl <;> norm_num
    have he2 : (chart P R S (p,t)).1.2 = 0 := by
      change t*b + R ((a,b),r*b) = 0
      rw [hR]
      dsimp [t]
      linear_combination (δ * b^2) * hr2
    have he3 : (chart P R S (p,t)).2 = 0 := by
      change S ((a,b),r*b) = 0
      rw [hS, mul_pow, hr2, one_mul, sub_self]
    have hp := not_lt.mp (fun hv : 0 < (chart P R S (p,t)).1.1 ↦ by
      obtain ⟨p',t',hb',hy'⟩ := off_axis_preimage_of_positive_first P R S hb hv he2 he3
      exact hnone hb' hy')
    change t*a + P ((a,b),r*b) ≤ 0 at hp
    rw [hP] at hp
    dsimp [t] at hp
    nlinarith only [hp]
  obtain ⟨w, hw, hw'⟩ := rank_two_secant_obstruction A B C D E F ρ δ hend
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩,h⟩ := hsur ((1,δ*w),w)
  apply hw'
  refine ⟨t,a,b,c,?_,?_,?_⟩
  · simpa [chart,hP,add_assoc] using congrArg (fun x : Target ↦ x.1.1) h
  · simpa [chart,hR,add_assoc] using congrArg (fun x : Target ↦ x.1.2) h
  · simpa [chart,hS] using congrArg Prod.snd h

theorem quadratic_strict_derivative_zero (Q : QuadraticForm ℝ Coordinates) :
    HasStrictFDerivAt (Q : Coordinates → ℝ) (0 : Coordinates →L[ℝ] ℝ) 0 := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  have hb := B.hasStrictFDerivAt (x := (0 : Coordinates))
  have hi := (ContinuousLinearMap.id ℝ Coordinates).hasStrictFDerivAt (x := (0 : Coordinates))
  have h := hb.clm_apply hi
  have hf : (fun x : Coordinates ↦ (B x) ((ContinuousLinearMap.id ℝ Coordinates) x)) =
      (Q : Coordinates → ℝ) := by
    funext x
    exact Q.associated_eq_self_apply ℝ x
  have hL : (B 0).comp (ContinuousLinearMap.id ℝ Coordinates) +
      B.flip ((ContinuousLinearMap.id ℝ Coordinates) 0) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_zero, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.flip_apply, add_zero]
  rw [hf, hL] at h
  exact h

private theorem quadratic_strict_derivative (Q : QuadraticForm ℝ Coordinates) (x : Coordinates) :
    HasStrictFDerivAt (Q : Coordinates → ℝ) ((Q.polarBilin x).toContinuousLinearMap) x := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  have h := (B.hasStrictFDerivAt (x := x)).clm_apply
    ((ContinuousLinearMap.id ℝ Coordinates).hasStrictFDerivAt (x := x))
  have hf : (fun p : Coordinates ↦ (B p) ((ContinuousLinearMap.id ℝ Coordinates) p)) =
      (Q : Coordinates → ℝ) := by
    funext p
    exact Q.associated_eq_self_apply ℝ p
  have hL : (B x).comp (ContinuousLinearMap.id ℝ Coordinates) +
      B.flip ((ContinuousLinearMap.id ℝ Coordinates) x) =
      (Q.polarBilin x).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    change QuadraticMap.associatedHom ℝ Q x p + QuadraticMap.associatedHom ℝ Q p x =
      Q.polarBilin x p
    rw [QuadraticMap.associated_isSymm ℝ Q p x, ← QuadraticMap.two_nsmul_associated ℝ Q]
    rw [two_nsmul, LinearMap.add_apply, LinearMap.add_apply]
  rw [hf,hL] at h
  exact h

theorem chart_strict_derivative (P R S : QuadraticForm ℝ Coordinates) (x : Source) :
    ∃ L : Source →L[ℝ] Target, HasStrictFDerivAt (chart P R S) L x ∧
      ∀ h : Source, L h =
        ((h.2*x.1.1.1+x.2*h.1.1.1+QuadraticMap.polar P x.1 h.1,
          h.2*x.1.1.2+x.2*h.1.1.2+QuadraticMap.polar R x.1 h.1),
          QuadraticMap.polar S x.1 h.1) := by
  let p := ContinuousLinearMap.fst ℝ Coordinates ℝ
  let t := ContinuousLinearMap.snd ℝ Coordinates ℝ
  let pair := (ContinuousLinearMap.fst ℝ Plane ℝ).comp p
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp pair
  let b := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp pair
  have hP := (quadratic_strict_derivative P (p x)).comp x p.hasStrictFDerivAt
  have hR := (quadratic_strict_derivative R (p x)).comp x p.hasStrictFDerivAt
  have hS := (quadratic_strict_derivative S (p x)).comp x p.hasStrictFDerivAt
  have hA := (t.hasStrictFDerivAt.mul a.hasStrictFDerivAt).add hP
  have hB := (t.hasStrictFDerivAt.mul b.hasStrictFDerivAt).add hR
  refine ⟨_, (hA.prodMk hB).prodMk hS, fun h ↦ ?_⟩
  simp [a,b,p,t,pair,QuadraticMap.polarBilin_apply_apply,smul_eq_mul,mul_comm,add_comm]

theorem locally_bounded_of_surjective_derivative {q : Source → Target} {x : Source}
    {L : Source →L[ℝ] Target} (h : HasStrictFDerivAt q L x) (hsurj : Function.Surjective L) :
    LocallyBounded q (q x) := by
  refine ⟨1 + ‖x‖, ?_⟩
  have heq := h.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  rw [← heq]
  apply mem_of_superset (image_mem_map (ball_mem_nhds x zero_lt_one))
  apply image_mono
  intro v hv
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖v‖ ≤ ‖v - x‖ + ‖x‖ := norm_le_norm_sub_add v x
    _ ≤ 1 + ‖x‖ := add_le_add_left (by simpa [dist_eq_norm] using (mem_ball.mp hv).le) _

def projectiveFirst (P R : QuadraticForm ℝ Coordinates) (p : Coordinates) : Coordinates :=
  ((p.1.1 + P p, p.1.2 + R p), p.2)

theorem strict_derivative_projectiveFirst (P R : QuadraticForm ℝ Coordinates) :
    HasStrictFDerivAt (projectiveFirst P R) (ContinuousLinearMap.id ℝ Coordinates) 0 := by
  have hz := ((quadratic_strict_derivative_zero P).prodMk
    (quadratic_strict_derivative_zero R)).prodMk
    (hasStrictFDerivAt_const (0 : ℝ) (0 : Coordinates))
  have h := (ContinuousLinearMap.id ℝ Coordinates).hasStrictFDerivAt (x := 0)
  have hsum := h.add hz
  have hf : ((ContinuousLinearMap.id ℝ Coordinates : Coordinates → Coordinates) +
      fun x ↦ ((P x, R x), (0 : ℝ))) = projectiveFirst P R := by
    funext p
    rcases p with ⟨⟨a,b⟩,c⟩
    simp [projectiveFirst]
  have hL : ((0 : Coordinates →L[ℝ] ℝ).prod (0 : Coordinates →L[ℝ] ℝ)).prod
      (0 : Coordinates →L[ℝ] ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [hf,hL,add_zero] at hsum
  exact hsum

theorem exists_projective_inverse (P R S : QuadraticForm ℝ Coordinates) :
    ∃ I : Coordinates → Coordinates, I 0 = 0 ∧
      HasStrictFDerivAt (fun x ↦ S (I x)) (0 : Coordinates →L[ℝ] ℝ) 0 ∧
      (∀ᶠ x in 𝓝 (0 : Coordinates), I (projectiveFirst P R x) = x) ∧
      ∃ d > (0 : ℝ), ∀ x ∈ ball (0 : Coordinates) d,
        ContinuousAt I x ∧ projectiveFirst P R (I x) = x := by
  let e := ContinuousLinearEquiv.refl ℝ Coordinates
  have h : HasStrictFDerivAt (projectiveFirst P R) (e : Coordinates →L[ℝ] Coordinates) 0 :=
    strict_derivative_projectiveFirst P R
  let g := h.toOpenPartialHomeomorph (projectiveFirst P R)
  let I := h.localInverse (projectiveFirst P R) e 0
  have hp0 : projectiveFirst P R 0 = 0 := by simp [projectiveFirst]
  have hi0 : I 0 = 0 := by simpa [I,hp0] using h.localInverse_apply_image
  have hit := h.to_localInverse
  rw [hp0] at hit
  have hg : HasStrictFDerivAt (fun x ↦ S (I x)) (0 : Coordinates →L[ℝ] ℝ) 0 := by
    have hs := hi0.symm ▸ quadratic_strict_derivative_zero S
    have hc := hs.comp 0 hit
    simpa only [ContinuousLinearMap.zero_comp] using hc
  have hgt : (0 : Coordinates) ∈ g.target := by
    simpa [g,hp0] using h.image_mem_toOpenPartialHomeomorph_target
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (g.open_target.mem_nhds hgt)
  refine ⟨I,hi0,hg,h.eventually_left_inverse,d,hd,fun x hx ↦ ?_⟩
  have hx' := hsub hx
  exact ⟨g.continuousAt_symm hx', g.right_inv hx'⟩

theorem locally_bounded_of_projective_bracket
    (P R S : QuadraticForm ℝ Coordinates) (I : Coordinates → Coordinates)
    {d : ℝ} (hI : ∀ x ∈ ball (0 : Coordinates) d,
      ContinuousAt I x ∧ projectiveFirst P R (I x) = x)
    {k a b : ℝ} (hk : k ≠ 0)
    {p₀ : Plane} {w₀ : ℝ}
    (hsmall : (k*k) • p₀ ∈ ball (0 : Plane) d)
    (ha : a ∈ ball (0 : ℝ) d) (hb : b ∈ ball (0 : ℝ) d)
    (hlo : S (I ((k*k) • p₀,a)) < (k*k) * w₀)
    (hhi : (k*k) * w₀ < S (I ((k*k) • p₀,b))) :
    LocallyBounded (chart P R S) (p₀,w₀) := by
  let V : Set Plane := {p | (k*k) • p ∈ ball (0 : Plane) d}
  have hv : V ∈ 𝓝 p₀ := by
    have hc : Continuous (fun p : Plane ↦ (k*k) • p) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hsmall)
  have hc (c : ℝ) (hc : c ∈ uIcc a b) : c ∈ ball (0 : ℝ) d := by
    have hball : ball (0 : ℝ) d = Ioo (-d) d := by
      ext x
      simp [mem_ball, abs_lt]
    rw [hball] at ha hb ⊢
    exact ordConnected_Ioo.uIcc_subset ha hb hc
  let key (x : Plane × ℝ) : Coordinates := ((k*k) • x.1,x.2)
  have hkey : Continuous key := by unfold key; fun_prop
  have hkeymem (p : Plane) (hp : p ∈ V) (c : ℝ) (ht : c ∈ uIcc a b) :
      key (p,c) ∈ ball (0 : Coordinates) d := by
    change dist ((k*k) • p,c) (0,0) < d
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.mp hp) (mem_ball.mp (hc c ht))
  let L (x : Plane × ℝ) : Source := k⁻¹ • (I (key x),1)
  have hscale : k⁻¹*k⁻¹*(k*k) = 1 := by field_simp
  have heval (p : Plane) (hp : p ∈ V) (c : ℝ) (ht : c ∈ uIcc a b) :
      chart P R S (L (p,c)) = (p, (k⁻¹*k⁻¹) * S (I (key (p,c)))) := by
    change chart P R S (k⁻¹ • (I (key (p,c)), 1)) = _
    rw [chart_smul]
    have hright := (hI _ (hkeymem p hp c ht)).2
    have hfirst : (chart P R S (I (key (p,c)),1)).1 = (k*k) • p := by
      simpa [chart,projectiveFirst,key] using congrArg (fun x : Coordinates ↦ x.1) hright
    apply Prod.ext
    · change (k⁻¹*k⁻¹) • (chart P R S (I (key (p,c)),1)).1 = p
      rw [hfirst, smul_smul, hscale, one_smul]
    · rfl
  apply bounded_sweep (chart P R S) (continuous_chart P R S) L hv
  · intro p hp c ht
    have hIk : ContinuousAt (fun x : Plane × ℝ ↦ I (key x)) (p,c) :=
      ContinuousAt.comp (g := I) (f := key) (hI _ (hkeymem p hp c ht)).1 hkey.continuousAt
    have hprod : ContinuousAt (fun x : Plane × ℝ ↦ (I (key x), (1 : ℝ))) (p,c) :=
      hIk.prodMk continuousAt_const
    exact (continuousAt_const (y := k⁻¹)).smul hprod
  · intro p hp c ht
    rw [heval p hp c ht]
  · rw [heval p₀ (mem_of_mem_nhds hv) a left_mem_uIcc]
    change (k⁻¹*k⁻¹) * S (I ((k*k) • p₀,a)) < w₀
    have hh := mul_lt_mul_of_pos_left hlo (show 0 < k⁻¹*k⁻¹ by
      simpa [pow_two] using sq_pos_of_ne_zero (inv_ne_zero hk))
    rwa [← mul_assoc,hscale,one_mul] at hh
  · rw [heval p₀ (mem_of_mem_nhds hv) b right_mem_uIcc]
    change w₀ < (k⁻¹*k⁻¹) * S (I ((k*k) • p₀,b))
    have hh := mul_lt_mul_of_pos_left hhi (show 0 < k⁻¹*k⁻¹ by
      simpa [pow_two] using sq_pos_of_ne_zero (inv_ne_zero hk))
    rwa [← mul_assoc,hscale,one_mul] at hh

theorem flat_bound_on_ball (G : Coordinates → ℝ)
    (hG : HasStrictFDerivAt G (0 : Coordinates →L[ℝ] ℝ) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ x ∈ ball (0 : Coordinates) d, ∀ y ∈ ball (0 : Coordinates) d,
      |G x - G y| ≤ ε * ‖x - y‖ := by
  let c : ℝ≥0 := ⟨ε,hε.le⟩
  obtain ⟨V,hV,hA⟩ := hG.approximates_deriv_on_nhds (c := c) (Or.inr hε)
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨d,hd,fun x hx y hy ↦ ?_⟩
  have h := hA x (hsub hx) y (hsub hy)
  change ‖G x - G y - (0 : Coordinates →L[ℝ] ℝ) (x-y)‖ ≤ ε * ‖x-y‖ at h
  simpa only [ContinuousLinearMap.zero_apply, sub_zero, Real.norm_eq_abs] using h

theorem locally_bounded_of_transverse_sign
    (P R S : QuadraticForm ℝ Coordinates) (I : Coordinates → Coordinates)
    (hI0 : I 0 = 0) {d : ℝ} (hd : 0 < d)
    (hI : ∀ x ∈ ball (0 : Coordinates) d,
      ContinuousAt I x ∧ projectiveFirst P R (I x) = x)
    (hG : HasStrictFDerivAt (fun x ↦ S (I x)) (0 : Coordinates →L[ℝ] ℝ) 0)
    {p₀ : Plane} {w₀ e : ℝ} (he : e ∈ ball (0 : ℝ) d)
    (hsign : 0 < w₀ * S (I ((0 : Plane),e))) :
    LocallyBounded (chart P R S) (p₀,w₀) := by
  let G (x : Coordinates) := S (I x)
  have hw₀ : w₀ ≠ 0 := fun hw ↦ (lt_irrefl 0) (by simpa [hw] using hsign)
  have hc₀ : G 0 = 0 := by change S (I 0)=0; rw [hI0,S.map_zero]
  let ε := |w₀| / (‖p₀‖+1)
  have hden : 0 < ‖p₀‖+1 := by positivity
  have hε : 0 < ε := div_pos (abs_pos.mpr hw₀) hden
  have hε' : ε * ‖p₀‖ < |w₀| := by
    calc
      ε * ‖p₀‖ < ε * (‖p₀‖+1) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = |w₀| := div_mul_cancel₀ _ hden.ne'
  obtain ⟨d',hd',hflat⟩ := flat_bound_on_ball G hG hε
  have hsc : Continuous (fun k : ℝ ↦ (k*k) • p₀) := by fun_prop
  have ht : Tendsto (fun k : ℝ ↦ (k*k) • p₀) (𝓝 0) (𝓝 (0 : Plane)) := by
    simpa [ContinuousAt] using hsc.continuousAt (x := (0 : ℝ))
  have hsmall : ∀ᶠ k : ℝ in 𝓝 0, (k*k) • p₀ ∈ ball (0 : Plane) (min d d') :=
    ht.eventually (ball_mem_nhds 0 (lt_min hd hd'))
  have he' : ((0 : Plane),e) ∈ ball (0 : Coordinates) d := by
    change dist ((0 : Plane),e) (0,0) < d
    rw [Prod.dist_eq,dist_self]
    exact max_lt hd (mem_ball.mp he)
  have hGcont : ContinuousAt G ((0 : Plane),e) :=
    (continuous_quadratic S).continuousAt.comp (hI _ he').1
  have hIlim : Tendsto (fun k : ℝ ↦ ((k*k) • p₀,e)) (𝓝 0) (𝓝 ((0 : Plane),e)) :=
    ht.prodMk_nhds tendsto_const_nhds
  have hGlim : Tendsto (fun k : ℝ ↦ G ((k*k) • p₀,e)) (𝓝 0) (𝓝 (G (0,e))) :=
    hGcont.tendsto.comp hIlim
  have hTcont : Continuous (fun k : ℝ ↦ (k*k)*w₀) := by fun_prop
  have hTlim : Tendsto (fun k : ℝ ↦ (k*k)*w₀) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using hTcont.continuousAt (x := (0 : ℝ))
  have hGsign :
      ∀ᶠ k : ℝ in 𝓝 0,
        (w₀ < 0 ∧ G ((k*k) • p₀,e) < (k*k)*w₀) ∨
        (0 < w₀ ∧ (k*k)*w₀ < G ((k*k) • p₀,e)) := by
    rcases lt_or_gt_of_ne hw₀ with hw|hw
    · have heNeg : G (0,e) < 0 := by
        by_contra! heNonneg
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hw.le heNonneg)) hsign
      filter_upwards [hGlim.eventually_lt hTlim heNeg] with k hk
      exact Or.inl ⟨hw,hk⟩
    · have hePos : 0 < G (0,e) := by
        by_contra! heNonpos
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hw.le heNonpos)) hsign
      filter_upwards [hTlim.eventually_lt hGlim hePos] with k hk
      exact Or.inr ⟨hw,hk⟩
  obtain ⟨k,hk,hkpos⟩ := exists_pos_mem_nhds_zero (hsmall.and hGsign)
  have ha : (k*k) • p₀ ∈ ball (0 : Plane) d :=
    lt_of_lt_of_le (mem_ball.mp hk.1) (min_le_left _ _)
  have ha' : ((k*k) • p₀,(0 : ℝ)) ∈ ball (0 : Coordinates) d' := by
    change dist ((k*k) • p₀,(0 : ℝ)) (0,0) < d'
    rw [Prod.dist_eq,dist_self]
    exact max_lt ((mem_ball.mp hk.1).trans_le (min_le_right _ _)) hd'
  have hs := hflat _ ha' 0 (mem_ball_self hd')
  have hNorm : ‖((k*k) • p₀,(0 : ℝ))‖ = (k*k) * ‖p₀‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg k)]
  rw [hc₀,sub_zero,sub_zero,hNorm] at hs
  have hsBound : |G ((k*k) • p₀,(0 : ℝ))| < (k*k)*|w₀| := by
    have hm := mul_lt_mul_of_pos_left hε' (mul_pos hkpos hkpos)
    nlinarith only [hs,hm]
  rcases hk.2 with ⟨hw,hlo⟩ | ⟨hw,hhi⟩
  · apply locally_bounded_of_projective_bracket P R S I hI hkpos.ne' ha he (mem_ball_self hd)
      hlo
    have hlow := (abs_lt.mp hsBound).1
    rwa [abs_of_neg hw, mul_neg, neg_neg] at hlow
  · apply locally_bounded_of_projective_bracket P R S I hI hkpos.ne' ha (mem_ball_self hd) he
      _ hhi
    have hhigh := (abs_lt.mp hsBound).2
    rwa [abs_of_pos hw] at hhigh

theorem locally_bounded_from_scaled_transverse_limit
    (P R S : QuadraticForm ℝ Coordinates)
    {p : ℕ → Coordinates} {k : ℕ → ℝ} {y : ℕ → Target} {y₀ : Target}
    (hp : Tendsto p atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≠ 0) (hy : Tendsto y atTop (𝓝 y₀))
    (heq : ∀ᶠ n in atTop,
      projectiveFirst P R (p n) = ((k n*k n) • (y n).1,(p n).2) ∧
      S (p n) = (k n*k n) * (y n).2)
    (hw : y₀.2 ≠ 0) : LocallyBounded (chart P R S) y₀ := by
  obtain ⟨I,hI0,hG,hleft,d,hd,hI⟩ := exists_projective_inverse P R S
  let G (x : Coordinates) := S (I x)
  let M := ‖y₀.1‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  let ε := (|y₀.2|/4) / M
  have hε : 0 < ε := div_pos (div_pos (abs_pos.mpr hw) (by norm_num)) hM
  have hεeq : ε*M = |y₀.2|/4 := div_mul_cancel₀ _ hM.ne'
  obtain ⟨d',hd',hflat⟩ := flat_bound_on_ball G hG hε
  let X (n : ℕ) : Coordinates := ((k n*k n) • (y n).1,(p n).2)
  let Y (n : ℕ) : Coordinates := (0,(p n).2)
  have hy1 : Tendsto (fun n ↦ (y n).1) atTop (𝓝 y₀.1) :=
    (continuous_fst.tendsto y₀).comp hy
  have hy2 : Tendsto (fun n ↦ (y n).2) atTop (𝓝 y₀.2) :=
    (continuous_snd.tendsto y₀).comp hy
  have heT : Tendsto (fun n ↦ (p n).2) atTop (𝓝 0) :=
    (continuous_snd.tendsto (0 : Coordinates)).comp hp
  have hX : Tendsto X atTop (𝓝 0) := by
    have h := ((hk.mul hk).smul hy1).prodMk_nhds heT
    change Tendsto X atTop (𝓝 ((0 : Plane), (0 : ℝ)))
    simpa [X] using h
  have hY : Tendsto Y atTop (𝓝 0) := tendsto_const_nhds.prodMk_nhds heT
  have hMbound : ∀ᶠ n in atTop, ‖(y n).1‖ < M :=
    hy1.norm.eventually_lt tendsto_const_nhds (by dsimp [M]; linarith)
  have hwbound : ∀ᶠ n in atTop, |(y n).2-y₀.2| < |y₀.2|/4 := by
    simpa only [mem_ball, Real.dist_eq] using
      hy2.eventually (ball_mem_nhds y₀.2 (div_pos (abs_pos.mpr hw) (by norm_num)))
  have hegood : ∃ e ∈ ball (0 : ℝ) d, 0 < y₀.2 * G (0,e) := by
    have hEv : ∀ᶠ n in atTop, (p n).2 ∈ ball (0 : ℝ) d ∧ 0 < y₀.2 * G (0,(p n).2) := by
      filter_upwards [heT.eventually (ball_mem_nhds _ hd),
        hX.eventually (ball_mem_nhds _ hd'), hY.eventually (ball_mem_nhds _ hd'),
        hp.eventually hleft, heq, hkn, hMbound, hwbound] with n he hxn hyn hleft' heq'
        hk' hnorm hdist
      refine ⟨he, ?_⟩
      have hk2 : 0 < k n * k n := by simpa [pow_two] using sq_pos_of_ne_zero hk'
      have hgX : G (X n) = (k n*k n) * (y n).2 := by
        change S (I ((k n*k n) • (y n).1,(p n).2)) = _
        rw [← heq'.1,hleft',heq'.2]
      have hnorm' : ‖X n-Y n‖ = (k n*k n)*‖(y n).1‖ := by
        change ‖(((k n*k n) • (y n).1 - 0),(p n).2-(p n).2)‖ = _
        rw [sub_zero,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
          norm_smul,Real.norm_eq_abs,abs_of_pos hk2]
      have herr := hflat _ hxn _ hyn
      rw [hgX,hnorm'] at herr
      have hErr : |(k n*k n)*(y n).2 - G (Y n)| ≤ (k n*k n)*(|y₀.2|/4) := by
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm.le hε.le) hk2.le
        rw [hεeq] at hmul
        nlinarith only [herr,hmul]
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · have hh := (abs_lt.mp hdist).2
        rw [abs_of_neg hneg] at hh
        have hs : (y n).2 < -(|y₀.2|/4) := by rw [abs_of_neg hneg]; linarith
        have hks := mul_lt_mul_of_pos_left hs hk2
        have hgNeg : G (Y n) < 0 := by
          have hu := (abs_le.mp hErr).1
          rw [mul_neg] at hks
          linarith
        exact mul_pos_of_neg_of_neg hneg hgNeg
      · have hh := (abs_lt.mp hdist).1
        rw [abs_of_pos hpos] at hh
        have hs : |y₀.2|/4 < (y n).2 := by rw [abs_of_pos hpos]; linarith
        have hks := mul_lt_mul_of_pos_left hs hk2
        have hgPos : 0 < G (Y n) := by linarith [(abs_le.mp hErr).2]
        exact mul_pos hpos hgPos
    obtain ⟨n,hn,hh⟩ := hEv.exists
    exact ⟨(p n).2,hn,hh⟩
  obtain ⟨e,he,hsgn⟩ := hegood
  rcases y₀ with ⟨u,w⟩
  exact locally_bounded_of_transverse_sign P R S I hI0 hd hI hG he hsgn

section Coordinates

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

theorem exists_linear_splitting (A : U →ₗ[ℝ] W) (hA : Function.Surjective A) :
    ∃ e : (W × A.ker) ≃ₗ[ℝ] U, ∀ p, A (e p) = p.1 := by
  classical
  obtain ⟨g,hg⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  have hAg (w : W) : A (g w) = w := LinearMap.congr_fun hg w
  let L := g.coprod A.ker.subtype
  have hAL (p : W × A.ker) : A (L p) = p.1 := by
    rw [show L p = g p.1 + (p.2 : U) by rfl, map_add, hAg,
      LinearMap.mem_ker.mp p.2.property, add_zero]
  have hLinj : Function.Injective L := by
    rintro ⟨w,k⟩ ⟨w',k'⟩ h
    have hw : w = w' := (hAL (w,k)).symm.trans ((congrArg A h).trans (hAL (w',k')))
    subst w'
    change g w + (k : U) = g w + (k' : U) at h
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  have hLsur : Function.Surjective L := by
    intro u
    refine ⟨(A u, ⟨u - g (A u), ?_⟩), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hAg, sub_self]
    · change g (A u) + (u - g (A u)) = u
      abel
  exact ⟨LinearEquiv.ofBijective L ⟨hLinj,hLsur⟩, hAL⟩

end Coordinates

section NormalForm

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
  [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ F₀]

theorem rank_two_normal_chart (Q : QuadraticMap ℝ E₀ F₀)
    (hE : Module.finrank ℝ E₀ = 4) (hF : Module.finrank ℝ F₀ = 3)
    {z : E₀} (hz : Q z = 0) (hnz : z ≠ 0)
    (hrank : Module.finrank ℝ (Q.polarBilin z).range = 2) :
    ∃ (e : Source ≃L[ℝ] E₀) (f : Target ≃L[ℝ] F₀)
      (P R S : QuadraticForm ℝ Coordinates),
      e (((0,0),0),1) = z ∧ ∀ x, Q (e x) = f (chart P R S x) := by
  classical
  let U : Submodule ℝ E₀ := ℝ ∙ z
  have hU : Module.finrank ℝ Uᗮ = 3 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [U, finrank_span_singleton hnz, hE]
  let D : Uᗮ →ₗ[ℝ] F₀ := (Q.polarBilin z).comp Uᗮ.subtype
  have hDz : Q.polarBilin z z = 0 := by
    rw [Q.polarBilin_apply_apply, QuadraticMap.polar_self, hz, smul_zero]
  have hD_range : D.range = (Q.polarBilin z).range := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨v, t, hv⟩ := exists_orthogonal_add_smul z x
      refine ⟨v, ?_⟩
      change Q.polarBilin z v = Q.polarBilin z x
      rw [← hv, map_add, map_smul, hDz, smul_zero, add_zero]
  let W := D.range
  have hW : Module.finrank ℝ W = 2 := by
    change Module.finrank ℝ D.range = 2
    rw [hD_range, hrank]
  have hWp : Module.finrank ℝ Wᗮ = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [hW, hF]
  let A : Uᗮ →ₗ[ℝ] W := D.rangeRestrict
  have hA : Function.Surjective A := LinearMap.range_eq_top.mp D.range_rangeRestrict
  have hAker : Module.finrank ℝ A.ker = 1 := by
    have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hA, finrank_top, hW, hU] at h
    omega
  obtain ⟨s,hs⟩ := exists_linear_splitting A hA
  let eP : Plane ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod,hW])
  let eK : ℝ ≃ₗ[ℝ] A.ker := LinearEquiv.ofFinrankEq _ _ (by simp [hAker])
  let eL : ℝ ≃ₗ[ℝ] Wᗮ := LinearEquiv.ofFinrankEq _ _ (by simp [hWp])
  let eC : Coordinates ≃ₗ[ℝ] Uᗮ := (eP.prodCongr eK).trans s
  let ez : ℝ ≃ₗ[ℝ] U := LinearEquiv.toSpanNonzeroSingleton ℝ E₀ z hnz
  let eS : Source ≃ₗ[ℝ] E₀ :=
    (eC.prodCongr ez).trans (Uᗮ.prodEquivOfIsCompl U U.isCompl_orthogonal.symm)
  let eT : Target ≃ₗ[ℝ] F₀ :=
    (eP.prodCongr eL).trans (W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal)
  have hS (p : Coordinates) (t : ℝ) : eS (p,t) = (eC p : E₀) + t • z := by
    change (eC p : E₀) + (ez t : E₀) = _
    rfl
  have hD (p : Coordinates) : Q.polarBilin z (eC p : E₀) = eT (p.1,0) := by
    have hAp : A (eC p) = eP p.1 := hs (eP p.1,eK p.2)
    change D (eC p) = (eP p.1 : F₀) + (eL 0 : F₀)
    simp only [map_zero, Submodule.coe_zero, add_zero]
    exact congrArg Subtype.val hAp
  let q := eT.symm.toLinearMap.compQuadraticMap (Q.comp (Uᗮ.subtype.comp eC.toLinearMap))
  let fst := LinearMap.fst ℝ Plane ℝ
  let P := ((LinearMap.fst ℝ ℝ ℝ).comp fst).compQuadraticMap q
  let R := ((LinearMap.snd ℝ ℝ ℝ).comp fst).compQuadraticMap q
  let S := (LinearMap.snd ℝ Plane ℝ).compQuadraticMap q
  have hq (p : Coordinates) : eT ((P p,R p),S p) = Q (eC p : E₀) := by
    change eT (q p) = _
    change eT (eT.symm (Q (eC p : E₀))) = _
    exact eT.apply_symm_apply _
  refine ⟨eS.toContinuousLinearEquiv,eT.toContinuousLinearEquiv,P,R,S,?_,?_⟩
  · change eS (((0,0),0),1) = z
    rw [hS]
    change ((eC (0 : Coordinates)) : E₀) + (1 : ℝ) • z = z
    simp
  · rintro ⟨p,t⟩
    change Q (eS (p,t)) = eT (chart P R S (p,t))
    rw [hS, quadratic_add_smul_of_zero Q hz, hD, ← hq, ← eT.map_smul, ← eT.map_add]
    congr 1
    rcases p with ⟨⟨a,b⟩,c⟩
    simp [chart,add_comm,smul_eq_mul]

theorem locally_bounded_congr
    {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : E ≃L[ℝ] E') (f : F ≃L[ℝ] F') {q : E → F} {q' : E' → F'}
    (hq : ∀ x, q' (e x) = f (q x)) {y : F} (h : LocallyBounded q y) :
    LocallyBounded q' (f y) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨‖(e : E →L[ℝ] E')‖ * R, ?_⟩
  have hN : f.symm ⁻¹' (q '' closedBall 0 R) ∈ 𝓝 (f y) :=
    f.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hR)
  apply mem_of_superset hN
  rintro w ⟨v, hv, hvw⟩
  refine ⟨e v, mem_closedBall_zero_iff.mpr ((e : E →L[ℝ] E').le_opNorm_of_le
    (mem_closedBall_zero_iff.mp hv)), ?_⟩
  rw [hq, hvw, f.apply_symm_apply]

theorem rank_two_escape_is_tangent (Q : QuadraticMap ℝ E₀ F₀)
    {z : E₀} {x : ℕ → E₀} {y : ℕ → F₀} {y₀ : F₀}
    (hx : Tendsto (fun n ↦ ‖x n‖) atTop atTop)
    (hzlim : Tendsto (fun n ↦ ‖x n‖⁻¹ • x n) atTop (𝓝 z))
    (hy : Tendsto y atTop (𝓝 y₀)) (hxy : ∀ n, Q (x n) = y n)
    (hesc : ∀ R : ℝ, ∀ᶠ n in atTop, y n ∉ Q '' closedBall 0 R)
    (e : Source ≃L[ℝ] E₀) (f : Target ≃L[ℝ] F₀) (P R S : QuadraticForm ℝ Coordinates)
    (he : e (((0,0),0),1) = z)
    (hchart : ∀ x, Q (e x) = f (chart P R S x)) : (f.symm y₀).2 = 0 := by
  by_contra hw
  let v (n : ℕ) : Source := e.symm (‖x n‖⁻¹ • x n)
  have hv : Tendsto v atTop (𝓝 ((0 : Coordinates), (1 : ℝ))) := by
    have h := (e.symm.continuous.tendsto z).comp hzlim
    rw [← he, e.symm_apply_apply] at h
    exact h
  have hv1 : Tendsto (fun n ↦ (v n).1) atTop (𝓝 (0 : Coordinates)) :=
    (continuous_fst.tendsto _).comp hv
  have hv2 : Tendsto (fun n ↦ (v n).2) atTop (𝓝 (1 : ℝ)) :=
    (continuous_snd.tendsto _).comp hv
  let k (n : ℕ) := (v n).2⁻¹ * ‖x n‖⁻¹
  let p (n : ℕ) : Coordinates := (v n).2⁻¹ • (v n).1
  have hInv := hv2.inv₀ one_ne_zero
  have hk : Tendsto k atTop (𝓝 (0 : ℝ)) := by
    simpa [k] using hInv.mul (tendsto_inv_atTop_zero.comp hx)
  have hp : Tendsto p atTop (𝓝 (0 : Coordinates)) := by
    simpa [p] using hInv.smul hv1
  have hvpos : ∀ᶠ n in atTop, 0 < (v n).2 :=
    tendsto_const_nhds.eventually_lt hv2 (by norm_num)
  have hxpos : ∀ᶠ n in atTop, 0 < ‖x n‖ := hx.eventually_gt_atTop 0
  have hkne : ∀ᶠ n in atTop, k n ≠ 0 := by
    filter_upwards [hvpos, hxpos] with n hn hn'
    exact mul_ne_zero (inv_ne_zero hn.ne') (inv_ne_zero hn'.ne')
  have hchart' (n : ℕ) : chart P R S (e.symm (x n)) = f.symm (y n) := by
    have h := hchart (e.symm (x n))
    rw [e.apply_symm_apply, hxy] at h
    rw [h, f.symm_apply_apply]
  have heq : ∀ᶠ n in atTop,
      projectiveFirst P R (p n) = ((k n * k n) • (f.symm (y n)).1, (p n).2) ∧
      S (p n) = (k n * k n) * (f.symm (y n)).2 := by
    filter_upwards [hvpos] with n hn
    have hvec : k n • e.symm (x n) = (p n, 1) := by
      change ((v n).2⁻¹ * ‖x n‖⁻¹) • e.symm (x n) = (p n, 1)
      rw [← smul_smul, ← e.symm.map_smul]
      apply Prod.ext
      · rfl
      · exact inv_mul_cancel₀ hn.ne'
    have h := chart_smul P R S (k n) (e.symm (x n))
    rw [hvec, hchart' n] at h
    refine ⟨Prod.ext ?_ rfl, congrArg Prod.snd h⟩
    simpa only [projectiveFirst, chart, one_mul, Prod.smul_fst] using congrArg Prod.fst h
  have hy' : Tendsto (fun n ↦ f.symm (y n)) atTop (𝓝 (f.symm y₀)) :=
    (f.symm.continuous.tendsto _).comp hy
  obtain ⟨D, hD⟩ := locally_bounded_congr e f hchart
    (locally_bounded_from_scaled_transverse_limit P R S hp hk hkne hy' heq hw)
  simp only [f.apply_symm_apply] at hD
  have hcontra : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hy.eventually hD, hesc D] with n hn hn'
    exact hn' hn
  obtain ⟨_, hfalse⟩ := hcontra.exists
  exact hfalse

end NormalForm

theorem plane_equiv_of_nonzero {w : Plane} (hw : w ≠ 0) :
    ∃ e : Plane ≃ₗ[ℝ] Plane, e (1,0) = w := by
  rcases w with ⟨u,v⟩
  have positiveColumn (a b : ℝ) (ha : a ≠ 0) :
      ∃ e : Plane ≃ₗ[ℝ] Plane, e (1,0) = (a,b) := by
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ a ha).skewProd (LinearEquiv.refl ℝ ℝ)
      (LinearMap.mulLeft ℝ b), ?_⟩
    simp [LinearEquiv.smulOfNeZero, LinearMap.mulLeft_apply]
    change a * 1 = a
    exact mul_one a
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      exact hw (by simp [hu,hv])
    obtain ⟨e, he⟩ := positiveColumn v u hv
    exact ⟨e.trans (LinearEquiv.prodComm ℝ ℝ ℝ), by simp [he]⟩
  · exact positiveColumn u v hu

theorem chart_plane_congr (P R S : QuadraticForm ℝ Coordinates) (g : Plane ≃ₗ[ℝ] Plane) :
    ∃ P' R' S' : QuadraticForm ℝ Coordinates,
      let f := g.prodCongr (LinearEquiv.refl ℝ ℝ)
      let e := f.prodCongr (LinearEquiv.refl ℝ ℝ)
      ∀ x, chart P R S (e x) = f (chart P' R' S' x) := by
  let f := g.prodCongr (LinearEquiv.refl ℝ ℝ)
  let P₀ := P.comp f.toLinearMap
  let R₀ := R.comp f.toLinearMap
  let g₁ := (LinearMap.fst ℝ ℝ ℝ).comp g.symm.toLinearMap
  let g₂ := (LinearMap.snd ℝ ℝ ℝ).comp g.symm.toLinearMap
  let i₁ := LinearMap.inl ℝ ℝ ℝ
  let i₂ := LinearMap.inr ℝ ℝ ℝ
  let P' := (g₁.comp i₁).compQuadraticMap P₀ + (g₁.comp i₂).compQuadraticMap R₀
  let R' := (g₂.comp i₁).compQuadraticMap P₀ + (g₂.comp i₂).compQuadraticMap R₀
  refine ⟨P', R', S.comp f.toLinearMap, ?_⟩
  dsimp only
  rintro ⟨p,t⟩
  change chart P R S (f p,t) = f (chart P' R' (S.comp f.toLinearMap) (p,t))
  have hfirst : g (P' p,R' p) = (P₀ p,R₀ p) := by
    have h : (P' p,R' p) = g.symm (P₀ p,R₀ p) := by
      have hp : (P₀ p,R₀ p) = i₁ (P₀ p) + i₂ (R₀ p) := by simp [i₁,i₂]
      apply Prod.ext
      · change g₁ (i₁ (P₀ p)) + g₁ (i₂ (R₀ p)) = g₁ (P₀ p,R₀ p)
        rw [← map_add, ← hp]
      · change g₂ (i₁ (P₀ p)) + g₂ (i₂ (R₀ p)) = g₂ (P₀ p,R₀ p)
        rw [← map_add, ← hp]
    rw [h, g.apply_symm_apply]
  apply Prod.ext
  · change t • (g p.1) + (P₀ p,R₀ p) = g (t • p.1 + (P' p,R' p))
    rw [map_add, map_smul,hfirst]
  · rfl

theorem chart_remove_second_mixed_terms (P R S : QuadraticForm ℝ Coordinates) :
    ∃ (e : Source ≃L[ℝ] Source) (P' R' : QuadraticForm ℝ Coordinates) (α ρ δ : ℝ),
      (∀ x, chart P R S (e x) = chart P' R' S x) ∧
      ∀ a b c, R' ((a,b),c) = α*a^2 + ρ*a*c + δ*c^2 := by
  obtain ⟨A,B,C,D,E,F,hR⟩ := quadratic_coordinates R
  let pq := LinearMap.fst ℝ Plane ℝ
  let a := (LinearMap.fst ℝ ℝ ℝ).comp pq
  let b := (LinearMap.snd ℝ ℝ ℝ).comp pq
  let c := LinearMap.snd ℝ Plane ℝ
  let L := D • a + B • b + F • c
  let e := (LinearEquiv.refl ℝ Coordinates).skewProd (LinearEquiv.refl ℝ ℝ) (-L)
  let P' := P - QuadraticMap.linMulLin L a
  let R' := R - QuadraticMap.linMulLin L b
  refine ⟨e.toContinuousLinearEquiv, P', R', A, E, C, ?_, ?_⟩
  · rintro ⟨⟨⟨x,y⟩,z⟩,t⟩
    change chart P R S (e (((x,y),z),t)) = chart P' R' S (((x,y),z),t)
    simp only [e,LinearEquiv.skewProd_apply,LinearEquiv.refl_apply,LinearMap.neg_apply,
      chart,P',R',sub_apply,QuadraticMap.linMulLin_apply,a,b,pq,
      LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply]
    congr 2 <;> ring
  · intro x y z
    simp [R',hR,L,a,b,c,pq,smul_eq_mul]
    ring

theorem chart_local_at_tangent_of_axis
    (haxis : ∀ P R S : QuadraticForm ℝ Coordinates,
      Function.Surjective (chart P R S) → LocallyBounded (chart P R S) ((1,0),0))
    (P R S : QuadraticForm ℝ Coordinates) (hsurj : Function.Surjective (chart P R S))
    {p : Plane} (hp : p ≠ 0) : LocallyBounded (chart P R S) (p,0) := by
  obtain ⟨g,hg⟩ := plane_equiv_of_nonzero hp
  obtain ⟨P',R',S',hEq⟩ := chart_plane_congr P R S g
  let f := (g.prodCongr (LinearEquiv.refl ℝ ℝ)).toContinuousLinearEquiv
  let e := f.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hform (x : Source) : chart P R S (e x) = f (chart P' R' S' x) := hEq x
  have hs' : Function.Surjective (chart P' R' S') := by
    intro y
    obtain ⟨x,hx⟩ := hsurj (f y)
    refine ⟨e.symm x, f.injective ?_⟩
    rw [← hform, e.apply_symm_apply, hx]
  have hlocal := locally_bounded_congr e f hform (haxis P' R' S' hs')
  have he : f ((1,0),0) = (p,0) := by
    change (g (1,0),(0 : ℝ)) = _
    rw [hg]
  rwa [he] at hlocal

theorem chart_axis_reduction
    (P R S : QuadraticForm ℝ Coordinates) (hsurj : Function.Surjective (chart P R S))
    (hremain : ∀ (P R : QuadraticForm ℝ Coordinates) (α ρ δ : ℝ),
      (∀ a b c, R ((a,b),c) = α*a^2 + ρ*a*c + δ*c^2) →
      Function.Surjective (chart P R S) →
      (∃ p, 0 < S p) → (∃ p, S p < 0) →
      (∀ a b c, b ≠ 0 → S ((a,b),c) = 0 →
        P ((a,b),c) - a/b*R ((a,b),c) ≤ 0) →
      LocallyBounded (chart P R S) ((1,0),0)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  obtain ⟨e,P',R',α,ρ,δ,he,hR⟩ := chart_remove_second_mixed_terms P R S
  let f := ContinuousLinearEquiv.refl ℝ Target
  apply locally_bounded_congr e f (show ∀ x, chart P R S (e x) = f (chart P' R' S x) from he)
  have hs' : Function.Surjective (chart P' R' S) := by
    intro y
    obtain ⟨x,hx⟩ := (hsurj.comp e.surjective) y
    exact ⟨x, (he x).symm.trans hx⟩
  obtain ⟨x,hx⟩ := hs' ((0,0),1)
  have hp : ∃ p, 0 < S p := ⟨x.1, by
    change 0 < (chart P' R' S x).2
    rw [hx]
    norm_num⟩
  obtain ⟨x,hx⟩ := hs' ((0,0),-1)
  have hn : ∃ p, S p < 0 := ⟨x.1, by
    change (chart P' R' S x).2 < 0
    rw [hx]
    norm_num⟩
  by_cases h : ∃ (p : Coordinates) (t : ℝ), p.1.2 ≠ 0 ∧ chart P' R' S (p,t) = ((1,0),0)
  · obtain ⟨p,t,hb,ht⟩ := h
    exact locally_bounded_of_off_axis_preimage P' R' S hp hn hb ht
  · apply hremain P' R' α ρ δ hR hs' hp hn
    intro a b c hb hS
    by_contra! hpos
    let p : Coordinates := ((a,b),c)
    let t := -R' p/b
    apply h
    apply off_axis_preimage_of_positive_first P' R' S (x := (p,t)) hb _ _ hS
    · change 0 < t*a + P' p
      have huv : t*a + P' p = P' p - a/b*R' p := by
        change (-R' p/b)*a + P' p = P' p - a/b*R' p
        ring
      rw [huv]
      exact hpos
    · change t*b + R' p = 0
      change (-R' p/b)*b + R' p = 0
      field_simp
      ring

theorem chart_axis_of_product_ab
    (P R S : QuadraticForm ℝ Coordinates) {α ρ δ : ℝ}
    (hR : ∀ a b c, R ((a,b),c) = α*a^2 + ρ*a*c + δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = a*b)
    (hsurj : Function.Surjective (chart P R S))
    (hbound : ∀ a b c, b ≠ 0 → S ((a,b),c) = 0 →
      P ((a,b),c) - a/b*R ((a,b),c) ≤ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  have hP (b c : ℝ) : P ((0,b),c) ≤ 0 := by
    have hne (b : ℝ) (hb : b ≠ 0) : P ((0,b),c) ≤ 0 := by
      simpa using hbound 0 b c hb (by rw [hS,zero_mul])
    by_cases hb : b = 0
    · subst b
      by_contra! hpos
      have hc : Continuous (fun s : ℝ ↦ (((0 : ℝ),s),c)) := by fun_prop
      have hPc := ((continuous_quadratic P).comp hc).continuousAt (x := (0 : ℝ))
      obtain ⟨s, hs, hh⟩ := exists_pos_mem_nhds_zero (continuousAt_const.eventually_lt hPc hpos)
      exact (not_lt_of_ge (hne s hh.ne')) hs
    · exact hne b hb
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩, hx⟩ := hsurj ((1,0),0)
  have hu : t*a + P ((a,b),c) = 1 := congrArg (fun v : Target ↦ v.1.1) hx
  have hv : t*b + R ((a,b),c) = 0 := congrArg (fun v : Target ↦ v.1.2) hx
  have hw : S ((a,b),c) = 0 := congrArg Prod.snd hx
  have ha : a ≠ 0 := by
    intro ha
    rw [ha,mul_zero,zero_add] at hu
    linarith [hP b c]
  rw [hS, mul_eq_zero] at hw
  have hb : b = 0 := hw.resolve_left ha
  subst b
  have hzero : α*a^2 + ρ*a*c + δ*c^2 = 0 := by rwa [mul_zero,zero_add,hR] at hv
  let d := ρ*a+2*δ*c
  by_cases hd : d = 0
  · have hρ : ρ = -2*δ*(c/a) := by
      field_simp [ha]
      dsimp [d] at hd
      linarith
    have hα : α = δ*(c/a)^2 := by
      apply (mul_right_cancel₀ (pow_ne_zero 2 ha))
      rw [hρ] at hzero
      field_simp [ha] at hzero ⊢
      nlinarith
    have hform (x y z : ℝ) : R ((x,y),z) = δ*(z-(c/a)*x)^2 := by
      rw [hR,hα,hρ]
      ring
    let v : ℝ := if 0 < δ then -1 else 1
    have hmiss (a' b' c' : ℝ) : R ((a',b'),c') ≠ v := by
      rw [hform]
      dsimp [v]
      split
      · rename_i h
        have hp := mul_nonneg h.le (sq_nonneg (c' - c/a*a'))
        linarith
      · rename_i h
        have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sq_nonneg (c' - c/a*a'))
        linarith
    obtain ⟨⟨⟨⟨a',b'⟩,c'⟩,t'⟩, hy⟩ := hsurj ((1,v),0)
    have hyu : t'*a' + P ((a',b'),c') = 1 := congrArg (fun x : Target ↦ x.1.1) hy
    have hyv : t'*b' + R ((a',b'),c') = v := congrArg (fun x : Target ↦ x.1.2) hy
    have hyw : S ((a',b'),c') = 0 := congrArg Prod.snd hy
    have hbn : b' ≠ 0 := by
      intro hb'
      rw [hb',mul_zero,zero_add] at hyv
      exact hmiss a' 0 c' hyv
    rw [hS,mul_eq_zero] at hyw
    rw [hyw.resolve_right hbn,mul_zero,zero_add] at hyu
    linarith [hP b' c']
  · rw [← hx]
    obtain ⟨L,hL,hL'⟩ := chart_strict_derivative P R S (((a,0),c),t)
    apply locally_bounded_of_surjective_derivative hL
    rintro ⟨⟨u,v⟩,w⟩
    let B := w/a
    let C := (v - t*B)/d
    let p : Coordinates := ((0,B),C)
    let T := (u - QuadraticMap.polar P ((a,0),c) p)/a
    have hB : a*B = w := by dsimp [B]; field_simp
    have hC : d*C = v - t*B := by dsimp [C]; field_simp
    have hT : T*a = u - QuadraticMap.polar P ((a,0),c) p := by
      dsimp [T]
      field_simp
    have hPR : QuadraticMap.polar R ((a,0),c) p = d*C := by
      simp only [QuadraticMap.polar,p,Prod.mk_add_mk,hR,add_zero,zero_mul,zero_pow
        (by decide : (2 : ℕ) ≠ 0),zero_add,d]
      ring
    have hPS : QuadraticMap.polar S ((a,0),c) p = a*B := by
      simp [QuadraticMap.polar,p,hS]
    refine ⟨(p,T), ?_⟩
    rw [hL']
    apply Prod.ext
    · apply Prod.ext
      · change T*a + t*0 + QuadraticMap.polar P ((a,0),c) p = u
        rw [hT]
        ring
      · change T*0 + t*B + QuadraticMap.polar R ((a,0),c) p = v
        rw [hPR,hC]
        ring
    · exact hPS.trans hB

private theorem quadratic_rotation_sum (Q : QuadraticForm ℝ Coordinates)
    (x y : Coordinates) {c s : ℝ} (hunit : c^2 + s^2 = 1) :
    Q (c • x + s • y) + Q (-s • x + c • y) = Q x + Q y := by
  rw [QuadraticMap.map_add (Q : Coordinates → ℝ),QuadraticMap.map_add (Q : Coordinates → ℝ)]
  simp only [Q.map_smul,QuadraticMap.polar_smul_left,QuadraticMap.polar_smul_right,smul_eq_mul]
  linear_combination (Q x+Q y)*hunit

/-- The homogeneous separation inequality for two real quadratic forms. -/
theorem quadratic_null_cone_separation (S P : QuadraticForm ℝ Coordinates)
    (hpos : ∃ x, 0 < S x) (hneg : ∃ y, S y < 0)
    (hnull : ∀ x, S x = 0 → P x ≤ 0) : ∃ L : ℝ, ∀ x, P x ≤ L*S x := by
  have hratio (x y : Coordinates) (hx : 0 < S x) (hy : S y < 0) :
      P x / S x ≤ P y / S y := by
    let X := Real.sqrt (-S y) • x
    let Y := Real.sqrt (S x) • y
    have hX (Q : QuadraticForm ℝ Coordinates) : Q X = (-S y)*Q x := by
      change Q (Real.sqrt (-S y) • x) = _
      rw [Q.map_smul,Real.mul_self_sqrt (by linarith : 0 ≤ -S y)]
      rfl
    have hY (Q : QuadraticForm ℝ Coordinates) : Q Y = S x*Q y := by
      change Q (Real.sqrt (S x) • y) = _
      rw [Q.map_smul,Real.mul_self_sqrt hx.le]
      rfl
    have hzero : S X + S Y = 0 := by rw [hX,hY]; ring
    let u (t : ℝ) := Real.sqrt (1-t) • X + Real.sqrt t • Y
    have huc : Continuous u := by unfold u; fun_prop
    have hu0 : S (u 0) = S X := by simp [u]
    have hu1 : S (u 1) = S Y := by simp [u]
    have hmem : 0 ∈ uIcc (S (u 0)) (S (u 1)) := by
      rw [hu0,hu1,uIcc_comm]
      apply Icc_subset_uIcc
      rw [mem_Icc,hX,hY]
      constructor
      · exact mul_nonpos_of_nonneg_of_nonpos hx.le hy.le
      · exact mul_nonneg (by linarith) hx.le
    obtain ⟨t,ht,htS⟩ := intermediate_value_uIcc
      ((continuous_quadratic S).comp huc).continuousOn hmem
    change S (u t) = 0 at htS
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    have hunit : (Real.sqrt (1-t))^2 + (Real.sqrt t)^2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr ht'.2),Real.sq_sqrt ht'.1]
      ring
    let V := -Real.sqrt t • X + Real.sqrt (1-t) • Y
    have hV : S V = 0 := by
      have hs := quadratic_rotation_sum S X Y hunit
      change S (u t) + S V = S X + S Y at hs
      rwa [htS,hzero,zero_add] at hs
    have hsum := quadratic_rotation_sum P X Y hunit
    change P (u t) + P V = P X + P Y at hsum
    rw [hX,hY] at hsum
    have hcross : S x*P y ≤ S y*P x := by
      linarith only [hsum,hnull _ htS,hnull _ hV]
    apply (le_div_iff_of_neg hy).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hx).2
    nlinarith only [hcross]
  let A : Set ℝ := {r | ∃ x : Coordinates, 0 < S x ∧ P x / S x = r}
  obtain ⟨x,hx⟩ := hpos
  obtain ⟨y,hy⟩ := hneg
  have hA : A.Nonempty := ⟨_,x,hx,rfl⟩
  have hB : ∀ y, S y < 0 → ∀ r ∈ A, r ≤ P y / S y := by
    rintro y hy r ⟨z,hz,rfl⟩
    exact hratio z y hz hy
  refine ⟨sSup A, fun z ↦ ?_⟩
  rcases lt_trichotomy 0 (S z) with hp | hz | hn
  · apply (div_le_iff₀ hp).1
    exact le_csSup ⟨_,hB y hy⟩ ⟨z,hp,rfl⟩
  · rw [← hz,mul_zero]
    exact hnull z hz.symm
  · exact (le_div_iff_of_neg hn).1 (csSup_le hA (hB z hn))

theorem chart_axis_of_mixed_square
    (P R S : QuadraticForm ℝ Coordinates) {ρ δ K l : ℝ} (hK : K ≠ 0)
    (hR : ∀ a b c, R ((a,b),c) = ρ*a*c + δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = c^2 + K*a*b + l*b^2)
    (hsurj : Function.Surjective (chart P R S))
    (hpos : ∃ x, 0 < S x) (hneg : ∃ x, S x < 0)
    (hbound : ∀ a b c, b ≠ 0 → S ((a,b),c) = 0 →
      P ((a,b),c) - a/b*R ((a,b),c) ≤ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  by_cases hρ : ρ = 0
  · let aₗ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ Plane ℝ)
    let bₗ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ Plane ℝ)
    let P' := P + δ • QuadraticMap.linMulLin aₗ (K • aₗ + l • bₗ)
    have hP' (a b c : ℝ) : P' ((a,b),c) = P ((a,b),c) + δ*(K*a^2+l*a*b) := by
      simp [P',aₗ,bₗ,smul_eq_mul]
      ring
    have hP0 (a b c : ℝ) (hb : b ≠ 0) (hzero : S ((a,b),c) = 0) :
        P' ((a,b),c) ≤ 0 := by
      have h := hbound a b c hb hzero
      rw [hR,hρ,zero_mul,zero_mul,zero_add] at h
      rw [hP']
      have he : a/b*(δ*c^2) = -(δ*(K*a^2+l*a*b)) := by
        field_simp
        rw [hS] at hzero
        linear_combination (a*δ)*hzero
      rwa [he,sub_neg_eq_add] at h
    have hnull (p : Coordinates) (hp : S p = 0) : P' p ≤ 0 := by
      rcases p with ⟨⟨a,b⟩,c⟩
      by_cases hb : b = 0
      · subst b
        have hc : c = 0 := by rw [hS] at hp; nlinarith
        subst c
        by_cases ha : a = 0
        · subst a; exact le_of_eq (P'.map_zero)
        by_contra! hbad
        let u (s : ℝ) : Coordinates := ((a, -K*a*s), Real.sqrt ((K*a)^2*s*(1-l*s)))
        have hu : Continuous u := by unfold u; fun_prop
        have hu0 : u 0 = ((a,0),0) := by simp [u]
        have h1 : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1-l*s := by
          have hv : Continuous (fun s : ℝ ↦ 1-l*s) := by fun_prop
          exact continuousAt_const.eventually_lt hv.continuousAt (by norm_num)
        have h2 : ∀ᶠ s : ℝ in 𝓝 0, 0 < P' (u s) := by
          have hv := ((continuous_quadratic P').comp hu).continuousAt (x := (0:ℝ))
          exact continuousAt_const.eventually_lt hv (by rwa [hu0])
        obtain ⟨s,⟨hs₁,hs₂⟩,hs⟩ := exists_pos_mem_nhds_zero (h1.and h2)
        have hSb : S (u s) = 0 := by
          change S ((a,-K*a*s),Real.sqrt ((K*a)^2*s*(1-l*s))) = 0
          rw [hS,Real.sq_sqrt (by positivity)]
          ring
        have hbs : -K*a*s ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hK) ha) hs.ne'
        exact (not_lt_of_ge (hP0 a (-K*a*s) _ hbs hSb)) hs₂
      · exact hP0 a b c hb hp
    obtain ⟨L,hL⟩ := quadratic_null_cone_separation S P' hpos hneg hnull
    let w : ℝ := -1/(|L|+1)
    have hw : w < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hLw : L*w < 1 := by
      rw [show L*w = -L/(|L|+1) by dsimp [w]; ring,div_lt_iff₀ (by positivity)]
      linarith [neg_le_abs L]
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩, hx⟩ := hsurj ((1,δ*w),w)
    have hu : t*a + P ((a,b),c) = 1 := congrArg (fun v : Target ↦ v.1.1) hx
    have hv : t*b + R ((a,b),c) = δ*w := congrArg (fun v : Target ↦ v.1.2) hx
    have hz : S ((a,b),c) = w := congrArg Prod.snd hx
    have hb : b ≠ 0 := by
      intro hb
      rw [hS,hb] at hz
      nlinarith only [hz,hw,sq_nonneg c]
    have ht : t = δ*(K*a+l*b) := by
      apply mul_right_cancel₀ hb
      rw [hR,hρ,zero_mul,zero_mul,zero_add] at hv
      rw [hS] at hz
      linear_combination hv - δ*hz
    have he := hL ((a,b),c)
    rw [hP',hz] at he
    rw [ht] at hu
    linarith only [he,hu,hLw,show δ*(K*a+l*b)*a = δ*(K*a^2+l*a*b) by ring]
  · let t := 1-P ((1,0),0)
    let x : Source := (((1,0),0),t)
    have hx : chart P R S x = ((1,0),0) := by
      simp only [x,chart,hR,hS]
      norm_num [t]
    rw [← hx]
    obtain ⟨L,hL,hL'⟩ := chart_strict_derivative P R S x
    apply locally_bounded_of_surjective_derivative hL
    rintro ⟨⟨u,v⟩,w⟩
    let B := w/K
    let C := (v-t*B)/ρ
    let p : Coordinates := ((0,B),C)
    let T := u - QuadraticMap.polar P ((1,0),0) p
    have hB : K*B = w := by dsimp [B]; field_simp
    have hC : ρ*C = v-t*B := by dsimp [C]; field_simp
    have hPR : QuadraticMap.polar R ((1,0),0) p = ρ*C := by
      simp [QuadraticMap.polar,p,hR]
    have hPS : QuadraticMap.polar S ((1,0),0) p = K*B := by
      simp [QuadraticMap.polar,p,hS]
    refine ⟨(p,T), ?_⟩
    rw [hL']
    apply Prod.ext
    · apply Prod.ext
      · change T*1 + t*0 + QuadraticMap.polar P ((1,0),0) p = u
        dsimp [T]
        ring
      · change T*0 + t*B + QuadraticMap.polar R ((1,0),0) p = v
        rw [hPR,hC]
        ring
    · exact hPS.trans hB

theorem chart_axis_of_square_a
    (P R S : QuadraticForm ℝ Coordinates) {α ρ δ β γ κ : ℝ}
    (hR : ∀ a b c, R ((a,b),c) = α*a^2 + ρ*a*c + δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = a^2 + b*(β*a+γ*b+κ*c))
    (hsurj : Function.Surjective (chart P R S))
    (hneg : ∃ x, S x < 0)
    (hbound : ∀ a b c, b ≠ 0 → S ((a,b),c) = 0 →
      P ((a,b),c) - a/b*R ((a,b),c) ≤ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩, hx⟩ := hsurj ((1,0),0)
  have hu : t*a + P ((a,b),c) = 1 := congrArg (fun x : Target ↦ x.1.1) hx
  have hv : t*b + R ((a,b),c) = 0 := congrArg (fun x : Target ↦ x.1.2) hx
  have hw : S ((a,b),c) = 0 := congrArg Prod.snd hx
  have hb : b = 0 := by
    by_contra hb
    have ht : t*a = -(a/b*R ((a,b),c)) := by
      field_simp
      linear_combination a*hv
    linarith only [hbound a b c hb hw,ht,hu]
  subst b
  have ha : a = 0 := by rw [hS] at hw; nlinarith
  subst a
  have hc₁ : P ((0,0),c) = 1 := by simpa using hu
  have hc : c ≠ 0 := by
    intro h
    subst c
    exact zero_ne_one (P.map_zero.symm.trans hc₁)
  have hδ : δ = 0 := by
    have h : δ*c^2 = 0 := by simpa [hR] using hv
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hc)
  subst δ
  let p₀ : Coordinates := ((0,0),1)
  have hPc (s : ℝ) : P ((0,0),s) = s^2 * P p₀ := by
    simpa [p₀,Prod.smul_mk,smul_eq_mul,pow_two] using P.map_smul s p₀
  have hPpos (s : ℝ) (hs : s ≠ 0) : 0 < P ((0,0),s) := by
    have hp : 0 < P p₀ := by
      by_contra! hn
      rw [hPc] at hc₁
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hn]
    rw [hPc]
    exact mul_pos (sq_pos_of_ne_zero hs) hp
  by_cases hκ : κ = 0
  · obtain ⟨⟨⟨a,b⟩,c'⟩,hneg⟩ := hneg
    rw [hS,hκ,zero_mul,add_zero] at hneg
    have hdisc : 0 < β^2-4*γ := by
      by_contra! hn
      have h := mul_nonneg (sub_nonneg.mpr (sub_nonpos.mp hn)) (sq_nonneg b)
      nlinarith only [sq_nonneg (2*a+β*b),h,hneg]
    let r := (-β+Real.sqrt (β^2-4*γ))/2
    have hr : r^2+β*r+γ = 0 := by
      dsimp [r]
      nlinarith only [Real.sq_sqrt hdisc.le]
    let p (s : ℝ) : Coordinates := ((r*s,s),1)
    let f (s : ℝ) := P (p s) - r*R (p s)
    have hcp : Continuous p := by unfold p; fun_prop
    have hf : Continuous f := ((continuous_quadratic P).comp hcp).sub
      (continuous_const.mul ((continuous_quadratic R).comp hcp))
    have hf0 : 0 < f 0 := by simpa [f,p,hR] using hPpos 1 one_ne_zero
    obtain ⟨s,hs,hs₀⟩ := exists_pos_mem_nhds_zero (continuousAt_const.eventually_lt hf.continuousAt hf0)
    have hpS : S (p s) = 0 := by
      change S ((r*s,s),1) = 0
      rw [hS,hκ]
      linear_combination (s^2)*hr
    have h := hbound (r*s) s 1 hs₀.ne' hpS
    rw [mul_div_cancel_right₀ _ hs₀.ne'] at h
    exact ((not_lt_of_ge h) hs).elim
  by_cases hρ : ρ = 0
  · let p (s : ℝ) : Coordinates := ((s,s^2), -(1+β*s+γ*s^2)/κ)
    let f (s : ℝ) := P (p s) - α*s
    have hcp : Continuous p := by unfold p; fun_prop
    have hf : Continuous f := ((continuous_quadratic P).comp hcp).sub
      (continuous_const.mul continuous_id)
    have hf0 : 0 < f 0 := by
      simpa [f,p] using hPpos (-1/κ) (div_ne_zero (by norm_num) hκ)
    obtain ⟨s,hs,hs₀⟩ := exists_pos_mem_nhds_zero (continuousAt_const.eventually_lt hf.continuousAt hf0)
    let z := (p s).2/s
    have hz : z = -(1+β*s+γ*s^2)/(κ*s) := by
      change (-(1+β*s+γ*s^2)/κ)/s = _
      ring
    have hS' : S ((1,s),z) = 0 := by rw [hS,hz]; field_simp [hκ,hs₀.ne']; ring
    have he : s • (((1,s),z) : Coordinates) = p s := by
      apply Prod.ext
      · change (s*1,s*s) = (s,s^2)
        simp [pow_two]
      · change s*((p s).2/s) = (p s).2
        rw [mul_comm,div_mul_cancel₀ _ hs₀.ne']
    have hp : P (p s) = s^2*P ((1,s),z) := by
      rw [← he,P.map_smul]
      simp [smul_eq_mul,pow_two]
    have h := hbound 1 s z hs₀.ne' hS'
    rw [hR,hρ] at h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h
    have hh : f s = s^2*(P ((1,s),z) - 1/s*(α*1^2+0*1*z+0*z^2)) := by
      unfold f
      rw [hp]
      field_simp [hs₀.ne']
      ring
    exact ((not_lt_of_ge (hh.symm ▸ h₁)) hs).elim
  · rw [← hx]
    obtain ⟨L,hL,hL'⟩ := chart_strict_derivative P R S (((0,0),c),t)
    apply locally_bounded_of_surjective_derivative hL
    rintro ⟨⟨u,v⟩,w⟩
    let B := w/(κ*c)
    let A := (v-t*B)/(ρ*c)
    let p : Coordinates := ((A,B),0)
    let C := (u-t*A-QuadraticMap.polar P ((0,0),c) p)/(2*c*P p₀)
    have hB : (κ*c)*B = w := by dsimp [B]; field_simp [hκ,hc]
    have hA : (ρ*c)*A = v-t*B := by dsimp [A]; field_simp [hρ,hc]
    have hPc₀ : P p₀ ≠ 0 := (hPpos 1 one_ne_zero).ne'
    have hC : (2*c*P p₀)*C = u-t*A-QuadraticMap.polar P ((0,0),c) p := by
      dsimp [C]
      field_simp [hc,hPc₀]
    have hPc' : QuadraticMap.polar P ((0,0),c) ((0,0),C) = (2*c*P p₀)*C := by
      simp only [QuadraticMap.polar,Prod.mk_add_mk,zero_add,hPc]
      ring
    have hPP : QuadraticMap.polar P ((0,0),c) ((A,B),C) =
        QuadraticMap.polar P ((0,0),c) p + (2*c*P p₀)*C := by
      rw [show (((A,B),C) : Coordinates) = p+((0,0),C) by simp [p]]
      rw [QuadraticMap.polar_add_right,hPc']
    have hPR : QuadraticMap.polar R ((0,0),c) ((A,B),C) = (ρ*c)*A := by
      simp [QuadraticMap.polar,hR]
      ring
    have hPS : QuadraticMap.polar S ((0,0),c) ((A,B),C) = (κ*c)*B := by
      simp [QuadraticMap.polar,hS]
      ring
    refine ⟨(((A,B),C),0), ?_⟩
    rw [hL']
    apply Prod.ext
    · apply Prod.ext
      · change 0*0 + t*A + QuadraticMap.polar P ((0,0),c) ((A,B),C) = u
        rw [hPP,hC]
        ring
      · change 0*0 + t*B + QuadraticMap.polar R ((0,0),c) ((A,B),C) = v
        rw [hPR,hA]
        ring
    · exact hPS.trans hB

theorem chart_locally_bounded_of_tbC_minor
    (P R S : QuadraticForm ℝ Coordinates) {a c t : ℝ} (ha : a ≠ 0)
    (hdet : let p : Coordinates := ((a,0),c)
      let eb : Coordinates := ((0,1),0)
      let ec : Coordinates := ((0,0),1)
      (t+QuadraticMap.polar R p eb) * QuadraticMap.polar S p ec -
        QuadraticMap.polar R p ec * QuadraticMap.polar S p eb ≠ 0) :
    LocallyBounded (chart P R S) (chart P R S (((a,0),c),t)) := by
  let p : Coordinates := ((a,0),c)
  let eb : Coordinates := ((0,1),0)
  let ec : Coordinates := ((0,0),1)
  let L := t+QuadraticMap.polar R p eb
  let M := QuadraticMap.polar R p ec
  let N := QuadraticMap.polar S p eb
  let O := QuadraticMap.polar S p ec
  let d := L*O-M*N
  have hd : d ≠ 0 := hdet
  obtain ⟨A,hA,hA'⟩ := chart_strict_derivative P R S (p,t)
  apply locally_bounded_of_surjective_derivative hA
  rintro ⟨⟨u,v⟩,w⟩
  let B := (v*O-M*w)/d
  let C := (L*w-N*v)/d
  let q : Coordinates := ((0,B),C)
  let T := (u-QuadraticMap.polar P p q)/a
  have hB : B*d = v*O-M*w := div_mul_cancel₀ _ hd
  have hC : C*d = L*w-N*v := div_mul_cancel₀ _ hd
  have h₂ : L*B+M*C = v := by
    apply mul_right_cancel₀ hd
    rw [add_mul,mul_assoc,mul_assoc,hB,hC]
    unfold d
    ring
  have h₃ : N*B+O*C = w := by
    apply mul_right_cancel₀ hd
    rw [add_mul,mul_assoc,mul_assoc,hB,hC]
    unfold d
    ring
  have hpol (Q : QuadraticForm ℝ Coordinates) :
      QuadraticMap.polar Q p q = B*QuadraticMap.polar Q p eb+C*QuadraticMap.polar Q p ec := by
    rw [show q = B • eb+C • ec by simp [q,eb,ec,Prod.smul_mk,smul_eq_mul]]
    rw [QuadraticMap.polar_add_right,QuadraticMap.polar_smul_right,QuadraticMap.polar_smul_right]
    rfl
  refine ⟨(q,T), ?_⟩
  rw [hA']
  apply Prod.ext
  · apply Prod.ext
    · change T*a+t*0+QuadraticMap.polar P p q = u
      dsimp [T]
      rw [div_mul_cancel₀ _ ha]
      ring
    · change T*0+t*B+QuadraticMap.polar R p q = v
      rw [hpol,← h₂]
      dsimp [L,M]
      ring
  · change QuadraticMap.polar S p q = w
    rw [hpol,← h₃]
    dsimp [N,O]
    ring

theorem chart_locally_bounded_of_nonzero_radial_minor
    (P R S : QuadraticForm ℝ Coordinates) {a c : ℝ} (ha : a ≠ 0)
    (hR : R ((a,0),c) = 0) (hS : S ((a,0),c) = 0)
    (hs : QuadraticMap.polar S ((a,0),c) ((0,0),1) ≠ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  let p : Coordinates := ((a,0),c)
  let b : Coordinates := ((0,1),0)
  let e : Coordinates := ((0,0),1)
  let m := QuadraticMap.polar S p e
  have hm : m ≠ 0 := hs
  let B := (QuadraticMap.polar R p b - P p/a)*m -
    QuadraticMap.polar R p e * QuadraticMap.polar S p b
  let r := Real.sqrt ((|m/a|/(|B|+1))/2)
  have hRpos : 0 < (|m/a|/(|B|+1))/2 :=
    div_pos (div_pos (abs_pos.mpr (div_ne_zero hm ha)) (by positivity)) (by norm_num)
  have hr : 0 < r := Real.sqrt_pos.2 hRpos
  have hr_sq : r^2 = (|m/a|/(|B|+1))/2 := Real.sq_sqrt hRpos.le
  have hsmall : |r^2*B| < |m/a| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r), hr_sq]
    have h := div_pos (abs_pos.mpr (div_ne_zero hm ha)) (by positivity : 0 < |B|+1)
    have hm' := mul_lt_mul_of_pos_left (show |B| < 2*(|B|+1) by linarith [abs_nonneg B]) (half_pos h)
    calc
      |m / a| / (|B| + 1) / 2 * |B| <
        |m / a| / (|B| + 1) / 2 * (2*(|B|+1)) := hm'
      _ = |m/a| := by field_simp
  let t := (1-P (r • p))/(r*a)
  have hra : r*a ≠ 0 := mul_ne_zero hr.ne' ha
  have hX : chart P R S (((r*a,0),r*c),t) = ((1,0),0) := by
    have hp : (((r*a,0),r*c) : Coordinates) = r • p := by simp [p,Prod.smul_mk,smul_eq_mul]
    apply Prod.ext
    · apply Prod.ext
      · change t*(r*a)+P (((r*a,0),r*c)) = 1
        rw [hp, show t*(r*a)=1-P (r • p) from div_mul_cancel₀ _ hra]
        ring
      · change t*0+R (((r*a,0),r*c)) = 0
        rw [hp,R.map_smul,hR]
        simp
    · change S (((r*a,0),r*c)) = 0
      rw [hp,S.map_smul,hS,smul_zero]
  rw [← hX]
  apply chart_locally_bounded_of_tbC_minor P R S hra
  change _ ≠ 0
  have hp : (((r*a,0),r*c) : Coordinates) = r • p := by simp [p,Prod.smul_mk,smul_eq_mul]
  have hD : (t+QuadraticMap.polar R ((r*a,0),r*c) b) *
        QuadraticMap.polar S ((r*a,0),r*c) e -
      QuadraticMap.polar R ((r*a,0),r*c) e * QuadraticMap.polar S ((r*a,0),r*c) b =
      m/a+r^2*B := by
    rw [hp]
    simp only [QuadraticMap.polar_smul_left,smul_eq_mul]
    change (t + r * QuadraticMap.polar R p b)*(r*m) -
      (r*QuadraticMap.polar R p e)*(r*QuadraticMap.polar S p b) = _
    unfold t B
    rw [P.map_smul,smul_eq_mul]
    field_simp [hr.ne',ha]
    ring
  change (t+QuadraticMap.polar R ((r*a,0),r*c) b) *
      QuadraticMap.polar S ((r*a,0),r*c) e -
      QuadraticMap.polar R ((r*a,0),r*c) e * QuadraticMap.polar S ((r*a,0),r*c) b ≠ 0
  rw [hD]
  intro hd
  have heq : r^2*B = -(m/a) := by linarith [hd]
  rw [heq,abs_neg] at hsmall
  exact (lt_irrefl _) hsmall

theorem chart_axis_of_cross_ac
    (P R S : QuadraticForm ℝ Coordinates) {α ρ δ A B D F G : ℝ} (hF : F ≠ 0)
    (hR : ∀ a b c, R ((a,b),c) = α*a^2 + ρ*a*c + δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = A*a^2+B*b^2+D*a*b+F*a*c+G*b*c)
    (hsurj : Function.Surjective (chart P R S))
    (hbound : ∀ a b c, b ≠ 0 → S ((a,b),c) = 0 →
      P ((a,b),c) - a/b*R ((a,b),c) ≤ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩, hx⟩ := hsurj ((1,0),0)
  have hu : t*a+P ((a,b),c)=1 := congrArg (fun x : Target ↦ x.1.1) hx
  have hv : t*b+R ((a,b),c)=0 := congrArg (fun x : Target ↦ x.1.2) hx
  have hs : S ((a,b),c)=0 := congrArg Prod.snd hx
  have hb : b = 0 := by
    by_contra h
    have ht : t*a = -(a/b*R ((a,b),c)) := by
      field_simp
      linear_combination a*hv
    linarith [hbound a b c h hs]
  subst b
  have hr : R ((a,0),c)=0 := by simpa using hv
  by_cases ha : a = 0
  · subst a
    have hp : P ((0,0),c)=1 := by simpa using hu
    have hc : c ≠ 0 := by
      intro hc
      subst c
      exact zero_ne_one (P.map_zero.symm.trans hp)
    let p₀ : Coordinates := ((0,0),1)
    have hP₀ : 0 < P p₀ := by
      have h := P.map_smul c p₀
      have h' : P ((0,0),c) = c^2*P p₀ := by
        simpa [p₀,Prod.smul_mk,smul_eq_mul,pow_two] using h
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hn]
    have hδ : δ = 0 := by
      have h : δ*c^2=0 := by simpa [hR] using hr
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hc)
    let g (s : ℝ) := F+D*s
    let j (s : ℝ) := G+B*s
    let Δ (s : ℝ) := (g s)^2-4*A*s*(j s)
    let sig : ℝ := if 0 < F then 1 else -1
    have hsig : sig^2=1 := by unfold sig; split <;> norm_num
    have hsigF : sig*|F|=F := by
      unfold sig
      split
      · rename_i h
        simp [abs_of_pos h]
      · rename_i h
        simp [abs_of_nonpos (le_of_not_gt h)]
    let W (s : ℝ) := g s+sig*Real.sqrt (Δ s)
    have hW0 : W 0 = 2*F := by
      simp [W,g,Δ,Real.sqrt_sq_eq_abs,hsigF]
      ring
    have hW0' : W 0 ≠ 0 := by rw [hW0]; exact mul_ne_zero (by norm_num) hF
    have hW : Continuous W := by unfold W Δ g j; fun_prop
    have hΔ : Continuous Δ := by unfold Δ g j; fun_prop
    have hΔ₀ : 0 < Δ 0 := by simpa [Δ,g] using sq_pos_of_ne_zero hF
    let r (s : ℝ) := -2*j s/W s
    have hrCont : ContinuousAt r 0 := by
      have hj : Continuous fun s : ℝ ↦ -2*j s := by unfold j; fun_prop
      exact hj.continuousAt.div hW.continuousAt hW0'
    let p (s : ℝ) : Coordinates := ((s*r s,s),1)
    have hcP : ContinuousAt p 0 :=
      ((continuous_id.continuousAt.mul hrCont).prodMk continuousAt_id).prodMk continuousAt_const
    have hp0 : p 0=p₀ := by simp [p,p₀]
    let val (s : ℝ) := P (p s)-r s*R (p s)
    have hcVal : ContinuousAt val 0 := ((continuous_quadratic P).continuousAt.comp hcP).sub
      (hrCont.mul ((continuous_quadratic R).continuousAt.comp hcP))
    have hVal0 : 0 < val 0 := by simpa [val,hp0,p₀,hR,hδ] using hP₀
    have hWn : ∀ᶠ s in 𝓝 (0 : ℝ), W s ≠ 0 :=
      hW.continuousAt.eventually_ne hW0'
    have hΔn : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < Δ s :=
      continuousAt_const.eventually_lt hΔ.continuousAt hΔ₀
    obtain ⟨s,⟨⟨hsW,hsΔ⟩,hval⟩,hs₀⟩ := exists_pos_mem_nhds_zero
      ((hWn.and hΔn).and (continuousAt_const.eventually_lt hcVal hVal0))
    have hWsq : (W s)^2-2*g s*W s = -4*A*s*j s := by
      have hroot := Real.sq_sqrt hsΔ.le
      have hprod := congrArg (fun x : ℝ ↦ x*(Real.sqrt (Δ s))^2) hsig
      change sig^2*(Real.sqrt (Δ s))^2=1*(Real.sqrt (Δ s))^2 at hprod
      unfold W
      dsimp [Δ] at hroot
      nlinarith only [hroot,hprod]
    have hrEq : A*s*(r s)^2+g s*r s+j s=0 := by
      change A*s*((-2*j s)/W s)^2+g s*((-2*j s)/W s)+j s=0
      field_simp [hsW]
      linear_combination (j s)*hWsq
    have hSp : S (p s)=0 := by
      change S ((s*r s,s),1)=0
      rw [hS]
      unfold g j at hrEq
      linear_combination s*hrEq
    have h := hbound (s*r s) s 1 hs₀.ne' hSp
    have he : s*r s/s = r s := by rw [mul_comm, mul_div_cancel_right₀ _ hs₀.ne']
    rw [he] at h
    exact ((not_lt_of_ge h) hval).elim
  · apply chart_locally_bounded_of_nonzero_radial_minor P R S ha hr hs
    have h : QuadraticMap.polar S ((a,0),c) ((0,0),1) = F*a := by
      simp [QuadraticMap.polar,hS]
      ring
    rw [h]
    exact mul_ne_zero hF ha

theorem chart_axis_bc_coefficients
    (P R S : QuadraticForm ℝ Coordinates) {α ρ δ : ℝ}
    (hR : ∀ a b c, R ((a,b),c) = α*a^2 + ρ*a*c + δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = b*c)
    (hbound : ∀ a b c, b ≠ 0 → S ((a,b),c) = 0 →
      P ((a,b),c) - a/b*R ((a,b),c) ≤ 0) :
    α = 0 ∧ ∀ a b, P ((a,b),0) ≤ 0 := by
  have hα : α = 0 := by
    have hc : Continuous fun b : ℝ ↦ (((1 : ℝ),b),(0 : ℝ)) := by fun_prop
    have hg : Continuous (fun b : ℝ ↦ b*P ((1,b),0)) :=
      continuous_id.mul ((continuous_quadratic P).comp hc)
    have hbasic (b : ℝ) (hb : b ≠ 0) :
        P ((1,b),0) - α/b ≤ 0 := by
      have h := hbound 1 b 0 hb (by rw [hS,mul_zero])
      simpa [hR,div_eq_mul_inv,mul_comm] using h
    rcases lt_trichotomy α 0 with hn | hz | hp
    · have h0 : α < (0 : ℝ)*P ((1,0),0) := by simpa using hn
      obtain ⟨b,hb,hbp⟩ := exists_pos_mem_nhds_zero (continuousAt_const.eventually_lt hg.continuousAt h0)
      have h := mul_nonpos_of_nonneg_of_nonpos hbp.le (hbasic b hbp.ne')
      rw [mul_sub,mul_comm b (α/b),div_mul_cancel₀ _ hbp.ne'] at h
      exact (not_lt_of_ge (sub_nonpos.mp h) hb).elim
    · exact hz
    · have h0 : -(0 : ℝ)*P ((1,-(0 : ℝ)),0) < α := by simpa using hp
      have hneg : Continuous (fun b : ℝ ↦ (-b)*P ((1,-b),0)) :=
        hg.comp continuous_neg
      obtain ⟨b,hb,hbp⟩ := exists_pos_mem_nhds_zero (hneg.continuousAt.eventually_lt continuousAt_const h0)
      have hbn : -b ≠ 0 := neg_ne_zero.mpr hbp.ne'
      have h := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hbp.le) (hbasic (-b) hbn)
      rw [mul_sub,mul_comm (-b) (α/(-b)),div_mul_cancel₀ _ hbn] at h
      exact (not_lt_of_ge (sub_nonneg.mp h) hb).elim
  refine ⟨hα,fun a b ↦ ?_⟩
  have hne (b : ℝ) (hb : b ≠ 0) : P ((a,b),0) ≤ 0 := by
    have h := hbound a b 0 hb (by rw [hS,mul_zero])
    simpa [hR,hα] using h
  by_cases hb : b = 0
  · subst b
    by_contra! H
    have hc : Continuous fun b : ℝ ↦ ((a,b),(0 : ℝ)) := by fun_prop
    obtain ⟨b,hb,hbp⟩ := exists_pos_mem_nhds_zero
      (continuousAt_const.eventually_lt ((continuous_quadratic P).comp hc).continuousAt H)
    exact not_lt_of_ge (hne b hbp.ne') hb
  · exact hne b hb

theorem chart_axis_bc_second_square
    (P R S : QuadraticForm ℝ Coordinates) {δ : ℝ} (hδ : δ ≠ 0)
    (hR : ∀ a b c, R ((a,b),c) = δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = b*c) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  obtain ⟨I,_,_,_,d,hd,hI⟩ := exists_projective_inverse P R S
  let k := Real.sqrt (d/2)
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr (half_pos hd)).ne'
  have hk' : k*k = d/2 := Real.mul_self_sqrt (half_pos hd).le
  have hscaled : (k*k) • ((1,0) : Plane) ∈ ball (0 : Plane) d := by
    rw [hk',Metric.mem_ball,Prod.dist_eq]
    change max (dist ((d/2)*1) 0) (dist ((d/2)*0) 0) < d
    rw [mul_one,mul_zero,dist_self,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
    exact max_lt (half_lt_self hd) hd
  let e := d/2
  have hep : e ∈ ball (0 : ℝ) d := by
    change |e-0| < d
    rw [sub_zero,abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  have hen : -e ∈ ball (0 : ℝ) d := by
    change |-e-0| < d
    rw [sub_zero,abs_neg,abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  have hval (s : ℝ) (hs : s ∈ ball (0 : ℝ) d) :
      S (I ((k*k) • ((1,0) : Plane),s)) = -δ*s^3 := by
    have hm : ((k*k) • ((1,0) : Plane),s) ∈ ball (0 : Coordinates) d := by
      change dist ((k*k) • ((1,0) : Plane),s) (0,0) < d
      rw [Prod.dist_eq]
      exact max_lt (mem_ball.mp hscaled) (mem_ball.mp hs)
    have h := (hI _ hm).2
    generalize I ((k*k) • ((1,0) : Plane),s) = p at h ⊢
    rcases p with ⟨⟨a,b⟩,c⟩
    have hc : c=s := congrArg Prod.snd h
    have hb : b+R ((a,b),c)=0 := by
      simpa [projectiveFirst,Prod.smul_mk,smul_zero] using congrArg (fun x : Coordinates ↦ x.1.2) h
    rw [hR] at hb
    rw [hS,← hc]
    linear_combination c*hb
  have hpe : 0 < e^3 := pow_pos (half_pos hd) _
  rcases lt_or_gt_of_ne hδ with hn | hp
  · apply locally_bounded_of_projective_bracket P R S I hI hk hscaled hen hep
    · rw [hval _ hen,mul_zero]
      rw [show (-e)^3 = -(e^3) by ring]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr hn) (neg_neg_of_pos hpe)
    · rw [hval _ hep,mul_zero]
      exact mul_pos (neg_pos.mpr hn) hpe
  · apply locally_bounded_of_projective_bracket P R S I hI hk hscaled hep hen
    · rw [hval _ hep,mul_zero]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hpe
    · rw [hval _ hen,mul_zero,show (-e)^3 = -(e^3) by ring]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (neg_neg_of_pos hpe)

theorem chart_axis_bc_mixed_second
    (P R S : QuadraticForm ℝ Coordinates) {ρ δ : ℝ} (hρ : ρ ≠ 0)
    (hR : ∀ a b c, R ((a,b),c) = ρ*a*c+δ*c^2)
    (hS : ∀ a b c, S ((a,b),c) = b*c)
    (hsurj : Function.Surjective (chart P R S))
    (hP0 : ∀ a b, P ((a,b),0) ≤ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  by_cases hδ : δ = 0
  · subst δ
    obtain ⟨A,B,C,D,E,F,hP⟩ := quadratic_coordinates P
    by_cases hC : 0 < C
    · let c := Real.sqrt C⁻¹
      have hc : 0 < c := Real.sqrt_pos.2 (inv_pos.mpr hC)
      have hc_sq : c^2 = C⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hC.le)
      let x : Source := (((0,0),c),0)
      have hx : chart P R S x = ((1,0),0) := by
        simp [chart,x,hP,hR,hS,hc_sq,mul_inv_cancel₀ hC.ne']
      rw [← hx]
      obtain ⟨L,hL,hL'⟩ := chart_strict_derivative P R S x
      apply locally_bounded_of_surjective_derivative hL
      rintro ⟨⟨u,v⟩,w⟩
      let a := v/(ρ*c)
      let b := w/c
      let z := (u-E*a*c-F*b*c)/(2*C*c)
      have ha : a*(ρ*c)=v := div_mul_cancel₀ _ (mul_ne_zero hρ hc.ne')
      have hb : b*c=w := div_mul_cancel₀ _ hc.ne'
      have hz : z*(2*C*c)=u-E*a*c-F*b*c :=
        div_mul_cancel₀ _ (by positivity)
      refine ⟨(((a,b),z),0), ?_⟩
      rw [hL']
      simp only [x,zero_mul,zero_add,Prod.mk.injEq]
      constructor
      · constructor
        · simp [QuadraticMap.polar,hP]
          linear_combination hz
        · simp [QuadraticMap.polar,hR]
          linear_combination ha
      · simp [QuadraticMap.polar,hS]
        linear_combination hb
    · have hCn : C ≤ 0 := le_of_not_gt hC
      let K := E^2/(4*ρ)+F
      let ε := (|K*ρ|+1)⁻¹
      let w := ρ*ε
      have hε : 0 < ε := inv_pos.mpr (by positivity)
      have hw : w ≠ 0 := mul_ne_zero hρ hε.ne'
      have hsmall : K*w < 1 := by
        change K*(ρ*(|K*ρ|+1)⁻¹) < 1
        rw [show K*(ρ*(|K*ρ|+1)⁻¹) = K*ρ/(|K*ρ|+1) by ring,
          div_lt_iff₀ (by positivity)]
        linarith [le_abs_self (K*ρ)]
      obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩,hx⟩ := hsurj ((1,0),w)
      have hu : t*a + P ((a,b),c)=1 := congrArg (fun x : Target ↦ x.1.1) hx
      have hv : t*b+R ((a,b),c)=0 := congrArg (fun x : Target ↦ x.1.2) hx
      have hz : b*c=w := by simpa [chart,hS] using congrArg Prod.snd hx
      have hb : b ≠ 0 := (mul_ne_zero_iff.mp (hz ▸ hw)).1
      rw [hR,zero_mul,add_zero] at hv
      let μ := ρ*c/b
      have hμ : 0 < μ := by
        change 0 < ρ*c/b
        have h : ρ*c/b = (ρ^2*ε)/b^2 := by
          field_simp [hb]
          change _ = _
          linear_combination hz
        rw [h]
        exact div_pos (mul_pos (sq_pos_of_ne_zero hρ) hε) (sq_pos_of_ne_zero hb)
      have ht : t*a = -μ*a^2 := by
        unfold μ
        field_simp [hb]
        linear_combination a*hv
      have hup : P ((a,b),c) ≤ E*a*c+F*w := by
        have hp := hP0 a b
        rw [hP] at hp ⊢
        have hh := mul_nonpos_of_nonpos_of_nonneg hCn (sq_nonneg c)
        nlinarith only [hp, hh, hz, show F*(b*c)=F*w by rw [hz]]
      have hcomp : -μ*a^2+E*a*c+F*w ≤ K*w := by
        have he : (K*w)-(-μ*a^2+E*a*c+F*w) = μ*(a-E*b/(2*ρ))^2 := by
          unfold K μ
          rw [← hz]
          field_simp [hρ,hb]
          ring
        exact sub_nonneg.mp (he.symm ▸ mul_nonneg hμ.le (sq_nonneg _))
      exact (by linarith only [hu,ht,hsmall,hup,hcomp] : False).elim
  · let c := -ρ/δ
    have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hρ) hδ
    have hroot : δ*c = -ρ := by unfold c; field_simp
    let t := 1-P ((1,0),c)
    have hx : chart P R S (((1,0),c),t) = ((1,0),0) := by
      simp [chart,hS,hR,t]
      linear_combination c*hroot
    rw [← hx]
    apply chart_locally_bounded_of_tbC_minor P R S one_ne_zero
    have hRc : QuadraticMap.polar R ((1,0),c) ((0,0),1) = -ρ := by
      simp [QuadraticMap.polar,hR]
      linear_combination 2*hroot
    have hSb : QuadraticMap.polar S ((1,0),c) ((0,1),0) = c := by
      simp [QuadraticMap.polar,hS]
    have hSc : QuadraticMap.polar S ((1,0),c) ((0,0),1) = 0 := by
      simp [QuadraticMap.polar,hS]
    simp [hRc,hSb,hSc,mul_ne_zero hρ hc]

theorem chart_axis_bc_zero_second
    (P R S : QuadraticForm ℝ Coordinates)
    (hR : ∀ a b c, R ((a,b),c) = 0) (hS : ∀ a b c, S ((a,b),c) = b*c)
    (hsurj : Function.Surjective (chart P R S)) (hP0 : ∀ a b, P ((a,b),0) ≤ 0) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  obtain ⟨A,B,C,D,E,F,hP⟩ := quadratic_coordinates P
  have hC : 0 < C := by
    by_contra! hCn
    let w := (|F|+1)⁻¹
    have hw : 0 < w := inv_pos.mpr (by positivity)
    have hFw : F*w < 1 := by
      rw [show F*w = F/(|F|+1) by rfl,div_lt_iff₀ (by positivity)]
      linarith [le_abs_self F]
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩,hx⟩ := hsurj ((1,-E*w),w)
    have hu : t*a+P ((a,b),c)=1 := congrArg (fun x : Target ↦ x.1.1) hx
    have hv : t*b=-E*w := by
      simpa [chart,hR] using congrArg (fun x : Target ↦ x.1.2) hx
    have hz : b*c=w := by simpa [chart,hS] using congrArg Prod.snd hx
    have hb : b ≠ 0 := (mul_ne_zero_iff.mp (hz ▸ hw.ne')).1
    have ht : t*a = -E*a*c := by
      apply mul_right_cancel₀ hb
      rw [← hz] at hv
      linear_combination a*hv
    have hp := hP0 a b
    rw [hP] at hp hu
    rw [ht] at hu
    nlinarith only [hp,hu,hFw,mul_nonpos_of_nonpos_of_nonneg hCn (sq_nonneg c),
      show F*(b*c)=F*w by rw [hz]]
  obtain ⟨I,_,_,_,d,hd,hI⟩ := exists_projective_inverse P R S
  let k := Real.sqrt (d/4)
  have hd₄ : 0 < d/4 := div_pos hd (by norm_num)
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr hd₄).ne'
  have hk' : k*k = d/4 := Real.mul_self_sqrt hd₄.le
  let M := 2/d
  have hM : 0 < M := div_pos (by norm_num) hd
  let L (p : Coordinates) : Source := k⁻¹ • (I p, (1 : ℝ))
  have hLC : ContinuousOn L (closedBall (0 : Coordinates) (d/2)) := by
    intro p hp
    have hpin : p ∈ ball (0 : Coordinates) d := (mem_closedBall.mp hp).trans_lt (half_lt_self hd)
    have hprod : ContinuousAt (fun p : Coordinates ↦ (I p, (1 : ℝ))) p :=
      (hI p hpin).1.prodMk continuousAt_const
    exact ((continuousAt_const (y := k⁻¹)).smul hprod).continuousWithinAt
  obtain ⟨R₁,hR₁⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0 : Coordinates) (d/2)).image_of_continuousOn hLC).isBounded
  let disc (q : Plane) := (q.1-F*q.2)^2-4*C*B*q.2^2
  let Z (q : Plane) := (q.1-F*q.2+Real.sqrt (disc q))/(2*C)
  let c (q : Plane) := Real.sqrt (Z q)
  have hdC : Continuous disc := by unfold disc; fun_prop
  have hZC : Continuous Z := by unfold Z disc; fun_prop
  have hcC : Continuous c := Real.continuous_sqrt.comp hZC
  have hd1 : 0 < disc (1,0) := by norm_num [disc]
  have hZ1 : 0 < Z (1,0) := by simpa [Z,disc] using (inv_pos.mpr hC)
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const.eventually_lt (hdC.continuousAt (x := (1,0))) hd1).and
      (continuousAt_const.eventually_lt (hZC.continuousAt (x := (1,0))) hZ1))
  let V := closedBall ((1,0) : Plane) (s/2)
  have hV (q : Plane) (hq : q ∈ V) : 0 < disc q ∧ 0 < Z q :=
    hsub ((mem_closedBall.mp hq).trans_lt (half_lt_self hs))
  let lift (x : Plane × ℝ) : Source :=
    (((0,x.1.2/c x.1),c x.1),x.2*c x.1)
  have hliftC : ContinuousOn lift (V ×ˢ Icc (-M) M) := by
    rintro ⟨q,r⟩ ⟨hq,hr⟩
    have hc : 0 < c q := Real.sqrt_pos.2 (hV q hq).2
    have hf : ContinuousAt (fun p : Plane × ℝ ↦ c p.1) (q,r) :=
      (hcC.comp continuous_fst).continuousAt
    have hx : ContinuousAt (fun p : Plane × ℝ ↦ p.1.2/c p.1) (q,r) :=
      (continuous_snd.comp continuous_fst).continuousAt.div hf hc.ne'
    exact (((continuousAt_const.prodMk hx).prodMk hf).prodMk
      (continuousAt_snd.mul hf)).continuousWithinAt
  obtain ⟨R₂,hR₂⟩ := isBounded_iff_forall_norm_le.mp
    (((isCompact_closedBall ((1,0) : Plane) (s/2)).prod
      isCompact_Icc).image_of_continuousOn hliftC).isBounded
  refine ⟨max R₁ R₂, ?_⟩
  have hPnear : ∀ᶠ y : Target in 𝓝 ((1,0),0), ‖y.1‖ < 2 := by
    have hh : ‖((1,0) : Plane)‖ < 2 := by norm_num [Prod.norm_def]
    exact (continuous_fst.norm.continuousAt (x := (((1,0),0) : Target))).eventually_lt
      continuousAt_const hh
  have hQnear : ∀ᶠ y : Target in 𝓝 ((1,0),0), (y.1.1,y.2) ∈ V :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds _ (half_pos hs))
  filter_upwards [hPnear,hQnear] with y hy hq
  rcases y with ⟨⟨u,v⟩,w⟩
  by_cases hvw : |v| ≤ M*|w|
  · let r := v/w
    have hvr : r*w=v := by
      by_cases hw : w=0
      · rw [hw,abs_zero,mul_zero] at hvw
        have hv : v = 0 := abs_eq_zero.mp (le_antisymm hvw (abs_nonneg v))
        simp [hw,hv]
      · exact div_mul_cancel₀ _ hw
    have hr : r ∈ Icc (-M) M := by
      apply abs_le.mp
      by_cases hw : w=0
      · simp [r,hw,hM.le]
      · change |v/w| ≤ M
        rw [abs_div,div_le_iff₀ (abs_pos.mpr hw)]
        exact hvw
    let q : Plane := (u,w)
    have hq' : q ∈ V := hq
    have hcpos : 0 < c q := Real.sqrt_pos.2 (hV q hq').2
    have hc_sq : (c q)^2=Z q := Real.sq_sqrt (hV q hq').2.le
    have hZE : C*(Z q)^2-(u-F*w)*Z q+B*w^2=0 := by
      have hs := Real.sq_sqrt (hV q hq').1.le
      change (Real.sqrt (disc q))^2 = (u-F*w)^2-4*C*B*w^2 at hs
      change C*((u-F*w+Real.sqrt (disc q))/(2*C))^2-
        (u-F*w)*((u-F*w+Real.sqrt (disc q))/(2*C))+B*w^2=0
      field_simp [hC.ne']
      linear_combination hs
    have hfirst : P ((0,w/c q),c q)=u := by
      rw [hP]
      have hh : (w/c q)*c q=w := div_mul_cancel₀ _ hcpos.ne'
      have hdiv : (w/c q)^2=w^2/(Z q) := by rw [div_pow,hc_sq]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_mul,zero_add,add_zero,hc_sq,hdiv]
      rw [mul_assoc,show F*(w/c q*c q)=F*w by rw [hh]]
      apply mul_right_cancel₀ (hV q hq').2.ne'
      rw [add_mul,add_mul,mul_assoc B,div_mul_cancel₀ _ (hV q hq').2.ne']
      linear_combination hZE
    refine ⟨lift (q,r),mem_closedBall_zero_iff.mpr
      ((hR₂ _ ⟨(q,r),⟨hq',hr⟩,rfl⟩).trans (le_max_right _ _)),?_⟩
    apply Prod.ext
    · apply Prod.ext
      · change r*c q*0+P ((0,w/c q),c q)=u
        simp [hfirst]
      · change r*c q*(w/c q)+R ((0,w/c q),c q)=v
        rw [hR,add_zero]
        rw [mul_assoc,mul_comm (c q),div_mul_cancel₀ _ hcpos.ne',hvr]
    · change S ((0,w/c q),c q)=w
      rw [hS,div_mul_cancel₀ _ hcpos.ne']
  · have hv : v ≠ 0 := by
      intro h
      rw [h,abs_zero] at hvw
      exact hvw (mul_nonneg hM.le (abs_nonneg _))
    let p : Coordinates := ((k*k) • ((u,v) : Plane),w/v)
    have hsmall : |w/v| ≤ d/2 := by
      have hh := lt_of_not_ge hvw
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hv)]
      have h := mul_le_mul_of_nonneg_left hh.le (le_of_lt (half_pos hd))
      have hMd : (d/2)*M=1 := by unfold M; field_simp
      rwa [← mul_assoc,hMd,one_mul] at h
    have hp : p ∈ closedBall 0 (d/2) := by
      apply mem_closedBall_zero_iff.mpr
      change max ‖(k*k) • ((u,v) : Plane)‖ ‖w/v‖ ≤ d/2
      rw [max_le_iff,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,hk',abs_of_pos hd₄]
      exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hy.le hd₄.le],hsmall⟩
    have hpd : p ∈ ball (0 : Coordinates) d := (mem_closedBall.mp hp).trans_lt (half_lt_self hd)
    refine ⟨L p,mem_closedBall_zero_iff.mpr
      ((hR₁ _ ⟨p,hp,rfl⟩).trans (le_max_left _ _)),?_⟩
    have hEq := (hI _ hpd).2
    have hc : (I p).2 = w/v := congrArg Prod.snd hEq
    have hb : (I p).1.2 = (k*k)*v := by
      have h : (I p).1.2+R (I p) = (k*k)*v := congrArg (fun x : Coordinates ↦ x.1.2) hEq
      have hz (x : Coordinates) : R x = 0 := by
        rcases x with ⟨⟨a,b⟩,c⟩
        exact hR a b c
      simpa only [hz,add_zero] using h
    have hfst : (chart P R S (I p,1)).1 = (k*k) • ((u,v) : Plane) := by
      simpa [projectiveFirst,chart,p] using congrArg Prod.fst hEq
    have hthird : S (I p) = (k*k)*w := by
      have he (x : Coordinates) : S x = x.1.2*x.2 := by
        rcases x with ⟨⟨a,b⟩,c⟩
        exact hS a b c
      rw [he,hb,hc,mul_assoc,mul_comm v,div_mul_cancel₀ _ hv]
    have hkcancel : k⁻¹*k⁻¹*(k*k)=1 := by field_simp
    change chart P R S (k⁻¹ • (I p,1)) = _
    rw [chart_smul]
    apply Prod.ext
    · change (k⁻¹*k⁻¹) • (chart P R S (I p,1)).1 = (u,v)
      rw [hfst,smul_smul,hkcancel,one_smul]
    · change (k⁻¹*k⁻¹) * S (I p) = w
      rw [hthird,← mul_assoc,hkcancel,one_mul]

theorem chart_axis_of_product_bc (P R S : QuadraticForm ℝ Coordinates)
    (hS : ∀ a b c, S ((a,b),c) = b*c)
    (hsurj : Function.Surjective (chart P R S)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  apply chart_axis_reduction P R S hsurj
  intro P' R' α ρ δ hR hs' _ _ hbound
  obtain ⟨hα,hP0⟩ := chart_axis_bc_coefficients P' R' S hR hS hbound
  have hR' (a b c : ℝ) : R' ((a,b),c)=ρ*a*c+δ*c^2 := by simp [hR,hα]
  by_cases hρ : ρ = 0
  · by_cases hδ : δ = 0
    · exact chart_axis_bc_zero_second P' R' S (by intro a b c; simp [hR',hρ,hδ]) hS hs' hP0
    · exact chart_axis_bc_second_square P' R' S hδ (by intro a b c; simp [hR',hρ]) hS
  · exact chart_axis_bc_mixed_second P' R' S hρ hR' hS hs' hP0

theorem chart_axis_transport (e : Source ≃L[ℝ] Source) (f : Target ≃L[ℝ] Target)
    {P R S P' R' S' : QuadraticForm ℝ Coordinates}
    (he : ∀ x, chart P R S (e x) = f (chart P' R' S' x))
    (hf : f ((1,0),0) = ((1,0),0))
    (hsurj : Function.Surjective (chart P R S))
    (hlocal : Function.Surjective (chart P' R' S') → LocallyBounded (chart P' R' S') ((1,0),0)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  have hs' : Function.Surjective (chart P' R' S') := by
    intro y
    obtain ⟨x,hx⟩ := hsurj (f y)
    refine ⟨e.symm x,f.injective ?_⟩
    rw [← he,e.apply_symm_apply,hx]
  rw [← hf]
  exact locally_bounded_congr e f he (hlocal hs')

theorem chart_axis_change_vertical
    (P R S : QuadraticForm ℝ Coordinates) (hsur : Function.Surjective (chart P R S))
    (g : Coordinates ≃ₗ[ℝ] Coordinates) (hg : ∀ p, (g p).1 = p.1)
    {s : ℝ} (hs : s ≠ 0)
    (hlocal : let P' := P.comp g.toLinearMap
      let R' := R.comp g.toLinearMap
      let S' := s • S.comp g.toLinearMap
      Function.Surjective (chart P' R' S') → LocallyBounded (chart P' R' S') ((1,0),0)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  let e := (g.prodCongr (LinearEquiv.refl ℝ ℝ)).toContinuousLinearEquiv
  let f := ((LinearEquiv.refl ℝ Plane).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ s⁻¹ (inv_ne_zero hs))).toContinuousLinearEquiv
  have hf : f ((1,0),0)=((1,0),0) := by
    change ( ((1,0) : Plane), s⁻¹*0) = ((1,0),0)
    simp
  apply chart_axis_transport e f _ hf hsur hlocal
  rintro ⟨p,t⟩
  apply Prod.ext
  · change t • (g p).1 + (P (g p),R (g p)) = t • p.1 + (P (g p),R (g p))
    rw [hg]
  · change S (g p) = s⁻¹*(s*S (g p))
    rw [← mul_assoc,inv_mul_cancel₀ hs,one_mul]

theorem chart_axis_of_pure_c_square
    (P R S : QuadraticForm ℝ Coordinates) {A B D : ℝ}
    (hS : ∀ a b c, S ((a,b),c)=c^2+A*a^2+D*a*b+B*b^2)
    (hsur : Function.Surjective (chart P R S)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  apply chart_axis_reduction P R S hsur
  intro P' R' α ρ δ hR hsur' hpos hneg hbound
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩,hx⟩ := hsur' ((1,0),0)
  have hu : t*a+P' ((a,b),c)=1 := congrArg (fun x : Target ↦ x.1.1) hx
  have hv : t*b+R' ((a,b),c)=0 := congrArg (fun x : Target ↦ x.1.2) hx
  have hw : S ((a,b),c)=0 := congrArg Prod.snd hx
  have hb : b=0 := by
    by_contra hb
    have ht : t*a=-(a/b*R' ((a,b),c)) := by
      field_simp
      linear_combination a*hv
    linarith [hbound a b c hb hw]
  subst b
  have hw' : c^2+A*a^2=0 := by simpa [hS] using hw
  have ha : a ≠ 0 := by
    intro ha
    have hc : c=0 := by rw [ha] at hw'; nlinarith
    subst a
    subst c
    have ht : P' (0 : Coordinates)=1 := by
      change t*0+P' (0 : Coordinates)=1 at hu
      rwa [mul_zero,zero_add] at hu
    exact zero_ne_one ((P'.map_zero).symm.trans ht)
  have hr : R' ((a,0),c)=0 := by simpa using hv
  by_cases hA : A=0
  · have hc : c=0 := by rw [hA] at hw'; nlinarith
    subst c
    have hα : α=0 := by
      have hr' : α*a^2=0 := by simpa [hR] using hr
      exact (mul_eq_zero.mp hr').resolve_right (pow_ne_zero _ ha)
    have hR' (a b c : ℝ) : R' ((a,b),c)=ρ*a*c+δ*c^2 := by simp [hR,hα]
    by_cases hD : D=0
    · have hB : B<0 := by
        obtain ⟨⟨⟨a,b⟩,c⟩,hn⟩ := hneg
        rw [hS,hA,hD] at hn
        by_contra! h
        nlinarith only [hn,mul_nonneg h (sq_nonneg b),sq_nonneg c]
      let d := Real.sqrt (-B)
      have hd : 0 < d := Real.sqrt_pos.2 (neg_pos.mpr hB)
      have hd_sq : d^2 = -B := Real.sq_sqrt (neg_nonneg.mpr hB.le)
      let g := (LinearEquiv.refl ℝ ℝ).prodCongr
        (LinearEquiv.smulOfNeZero ℝ ℝ d⁻¹ (inv_ne_zero hd.ne'))
      obtain ⟨P₁,R₁,S₁,he⟩ := chart_plane_congr P' R' S g
      let f := (g.prodCongr (LinearEquiv.refl ℝ ℝ)).toContinuousLinearEquiv
      let e := f.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
      have hf : f ((1,0),0)=((1,0),0) := by
        change (((1,d⁻¹*0),0) : Target)=_
        simp
      apply chart_axis_transport e f (fun x ↦ he x) hf hsur'
      intro hsur₁
      apply locally_bounded_difference_of_squares_axis P₁ R₁ S₁ hsur₁ (d*ρ) (d*δ)
      · intro a b c
        have h := congrArg (fun x : Target ↦ x.1.2) (he ((((a,b),c),0)))
        change 0*(d⁻¹*b)+R' ((a,d⁻¹*b),c) = d⁻¹*(0*b+R₁ ((a,b),c)) at h
        rw [hR',zero_mul,zero_mul,zero_add,zero_add] at h
        have hm : d*d⁻¹=1 := mul_inv_cancel₀ hd.ne'
        calc
          R₁ ((a,b),c) = d*(d⁻¹*R₁ ((a,b),c)) := by rw [← mul_assoc,hm,one_mul]
          _ = _ := by rw [← h]; ring
      · intro a b c
        have h := congrArg Prod.snd (he ((((a,b),c),0)))
        change S ((a,d⁻¹*b),c) = S₁ ((a,b),c) at h
        have hB' : B = -(d^2) := by linarith only [hd_sq]
        rw [← h,hS,hA,hD,zero_mul,zero_mul,zero_mul,add_zero,add_zero,hB']
        field_simp [hd.ne']
        ring
    · exact chart_axis_of_mixed_square P' R' S (l := B) hD hR'
        (by intro a b c; simp [hS,hA]) hsur' hpos hneg hbound
  · have hc : c ≠ 0 := by
      intro hc
      rw [hc] at hw'
      have h : A*a^2=0 := by simpa using hw'
      exact (mul_ne_zero hA (pow_ne_zero _ ha)) h
    apply chart_locally_bounded_of_nonzero_radial_minor P' R' S ha hr hw
    have h : QuadraticMap.polar S ((a,0),c) ((0,0),1) = 2*c := by
      simp [QuadraticMap.polar,hS]
      ring
    rw [h]
    exact mul_ne_zero (by norm_num) hc

theorem chart_locally_bounded_at_axis (P R S : QuadraticForm ℝ Coordinates)
    (hsur : Function.Surjective (chart P R S)) :
    LocallyBounded (chart P R S) ((1,0),0) := by
  obtain ⟨A,B,C,D,E,F,hS⟩ := quadratic_coordinates S
  let aₗ := LinearMap.fst ℝ ℝ ℝ
  let bₗ := LinearMap.snd ℝ ℝ ℝ
  by_cases hC : C=0
  · by_cases hE : E=0
    · by_cases hA : A=0
      · by_cases hF : F=0
        · have hD : D ≠ 0 := by
            intro hD
            let w : ℝ := if 0 < B then -1 else 1
            obtain ⟨⟨⟨⟨a,b⟩,c⟩,t⟩,hx⟩ := hsur ((0,0),w)
            have h : S ((a,b),c)=w := congrArg Prod.snd hx
            rw [hS,hA,hC,hD,hE,hF] at h
            dsimp [w] at h
            split at h
            · rename_i hB
              nlinarith only [h,mul_nonneg hB.le (sq_nonneg b)]
            · rename_i hB
              nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hB) (sq_nonneg b)]
          let swap := LinearEquiv.prodComm ℝ ℝ ℝ
          let h := (LinearEquiv.refl ℝ ℝ).skewProd (LinearEquiv.refl ℝ ℝ)
            (LinearMap.mulLeft ℝ (-B/D))
          let g := (swap.trans h).trans swap
          have hg (a b : ℝ) : g (a,b) = (a+(-B/D)*b,b) := by
            simp [g,swap,h,LinearMap.mulLeft_apply]
          obtain ⟨P',R',S',he⟩ := chart_plane_congr P R S g
          let f := (g.prodCongr (LinearEquiv.refl ℝ ℝ)).toContinuousLinearEquiv
          let e := f.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
          have hf : f ((1,0),0)=((1,0),0) := by
            change (g (1,0),(0:ℝ)) = _
            simp [hg]
          apply chart_axis_transport e f (fun x ↦ he x) hf hsur
          intro hsur'
          apply chart_axis_change_vertical P' R' S' hsur' (LinearEquiv.refl ℝ Coordinates) (fun _ ↦ rfl)
            (inv_ne_zero hD)
          dsimp only
          intro hsur''
          apply chart_axis_reduction _ _ _ hsur''
          intro P₁ R₁ α ρ δ hR hsur₁ _ _ hb
          apply chart_axis_of_product_ab P₁ R₁ _ hR _ hsur₁ hb
          intro a b c
          have h := congrArg Prod.snd (he ((((a,b),c),0)))
          change S (g (a,b),c)=S' ((a,b),c) at h
          change D⁻¹*S' ((a,b),c)=a*b
          rw [← h,hg,hS,hA,hC,hE,hF]
          field_simp [hD]
          ring
        · let g := (LinearEquiv.refl ℝ Plane).skewProd
            (LinearEquiv.smulOfNeZero ℝ ℝ F⁻¹ (inv_ne_zero hF))
            ((-D/F) • aₗ + (-B/F) • bₗ)
          apply chart_axis_change_vertical P R S hsur g (fun _ ↦ rfl) one_ne_zero
          dsimp only
          intro hsur'
          apply chart_axis_of_product_bc _ _ _ _ hsur'
          intro a b c
          change 1*S ((a,b),F⁻¹*c+((-D/F)*a+(-B/F)*b))=b*c
          rw [hS,hA,hC,hE]
          field_simp [hF]
          ring
      · apply chart_axis_change_vertical P R S hsur (LinearEquiv.refl ℝ Coordinates) (fun _ ↦ rfl)
          (inv_ne_zero hA)
        dsimp only
        intro hsur'
        apply chart_axis_reduction _ _ _ hsur'
        intro P' R' α ρ δ hR hsur'' _ hn hb
        apply chart_axis_of_square_a P' R' _ (β := D/A) (γ := B/A) (κ := F/A) hR _ hsur'' hn hb
        intro a b c
        change A⁻¹*S ((a,b),c) = a^2 + b*((D/A)*a+(B/A)*b+(F/A)*c)
        rw [hS,hC,hE]
        field_simp [hA]
        ring
    · apply chart_axis_reduction P R S hsur
      intro P' R' α ρ δ hR hsur' _ _ hb
      exact chart_axis_of_cross_ac P' R' S (A := A) (B := B) (D := D) (G := F)
        hE hR (by intro a b c; simp [hS,hC]) hsur' hb
  · let g := (LinearEquiv.refl ℝ Plane).skewProd (LinearEquiv.refl ℝ ℝ)
      ((-E/(2*C)) • aₗ + (-F/(2*C)) • bₗ)
    apply chart_axis_change_vertical P R S hsur g (fun _ ↦ rfl) (inv_ne_zero hC)
    dsimp only
    intro hsur'
    apply chart_axis_of_pure_c_square _ _ _
      (A := A/C-E^2/(4*C^2)) (B := B/C-F^2/(4*C^2)) (D := D/C-E*F/(2*C^2)) _ hsur'
    intro a b c
    change C⁻¹*S ((a,b),c+ ((-E/(2*C))*a+(-F/(2*C))*b)) = _
    rw [hS]
    field_simp [hC]
    ring

section ExclusionOfRankTwoLimits

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem locally_bounded_at_rank_two_tangent (Q : QuadraticMap ℝ E F)
    (hE : Module.finrank ℝ E = 4) (hF : Module.finrank ℝ F = 3)
    (hQ : Function.Surjective Q) {z : E} (hz : Q z = 0) (hnz : z ≠ 0)
    (hrank : Module.finrank ℝ (Q.polarBilin z).range = 2)
    {y : F} (hy : y ≠ 0) (hyr : y ∈ (Q.polarBilin z).range) :
    LocallyBounded (Q : E → F) y := by
  obtain ⟨e,f,P,R,S,he,hchart⟩ := rank_two_normal_chart Q hE hF hz hnz hrank
  obtain ⟨x,hx⟩ := hyr
  obtain ⟨⟨p,t⟩,rfl⟩ := e.surjective x
  have hstep : e (p,t)+z = e (p,t+1) := by
    rw [← he,← map_add]
    have h : (p,t) + ((((0,0),0),1) : Source) = (p,t+1) := by
      change (p+(0 : Coordinates),t+1)=(p,t+1)
      rw [add_zero]
    rw [h]
  have hstep' := quadratic_add_smul_of_zero Q hz (e (p,t)) 1
  rw [one_smul,one_smul,hstep,hchart,hchart] at hstep'
  have hY : y = f (p.1,0) := by
    apply (add_left_cancel (a := f (chart P R S (p,t))))
    rw [← hx,← hstep',← map_add]
    congr 1
    rcases p with ⟨⟨a,b⟩,c⟩
    simp [chart,add_mul,add_right_comm]
  have hp : p.1 ≠ 0 := by
    intro hp
    have h0 : (p.1,(0 : ℝ))=0 := by rw [hp]; rfl
    rw [h0,map_zero] at hY
    exact hy hY
  have hsur : Function.Surjective (chart P R S) := by
    intro u
    obtain ⟨v,hv⟩ := hQ (f u)
    refine ⟨e.symm v,f.injective ?_⟩
    rw [← hchart,e.apply_symm_apply,hv]
  rw [hY]
  exact locally_bounded_congr e f hchart
    (chart_local_at_tangent_of_axis chart_locally_bounded_at_axis P R S hsur hp)

theorem rank_two_limit_absurd (Q : QuadraticMap ℝ E F)
    (hE : Module.finrank ℝ E = 4) (hF : Module.finrank ℝ F = 3)
    (hQ : Function.Surjective Q) {z : E} (hz : Q z = 0) (hnz : z ≠ 0)
    (hrank : Module.finrank ℝ (Q.polarBilin z).range = 2)
    {x : ℕ → E} {y : ℕ → F} {y₀ : F} (hy₀ : y₀ ≠ 0)
    (hx : Tendsto (fun n ↦ ‖x n‖) atTop atTop)
    (hzlim : Tendsto (fun n ↦ ‖x n‖⁻¹ • x n) atTop (𝓝 z))
    (hy : Tendsto y atTop (𝓝 y₀)) (hxy : ∀ n, Q (x n) = y n)
    (hesc : ∀ D : ℝ, ∀ᶠ n in atTop, y n ∉ Q '' closedBall 0 D) : False := by
  obtain ⟨e,f,P,R,S,he,hchart⟩ := rank_two_normal_chart Q hE hF hz hnz hrank
  have ht := rank_two_escape_is_tangent Q hx hzlim hy hxy hesc e f P R S he hchart
  let p : Plane := (f.symm y₀).1
  have hf : f.symm y₀ = (p,0) := Prod.ext rfl ht
  have hp : p ≠ 0 := by
    intro hp
    rw [hp] at hf
    exact hy₀ (f.symm.injective (hf.trans f.symm.map_zero.symm))
  have hsur : Function.Surjective (chart P R S) := by
    intro u
    obtain ⟨v,hv⟩ := hQ (f u)
    refine ⟨e.symm v,f.injective ?_⟩
    rw [← hchart,e.apply_symm_apply,hv]
  obtain ⟨D,hD⟩ := locally_bounded_congr e f hchart
    (chart_local_at_tangent_of_axis chart_locally_bounded_at_axis P R S hsur hp)
  rw [← hf,f.apply_symm_apply] at hD
  have hfalse : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hy.eventually hD,hesc D] with n hn hnot
    exact hnot hn
  exact hfalse.exists.choose_spec

theorem selection_of_rank_two_zeros (Q : QuadraticMap ℝ E F)
    (hE : Module.finrank ℝ E = 4) (hF : Module.finrank ℝ F = 3)
    (hQ : Function.Surjective Q)
    (hrank : ∀ z, z ≠ 0 → Q z = 0 → Module.finrank ℝ (Q.polarBilin z).range = 2) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  by_contra hbad
  obtain ⟨y₀,z,y,x,hy₀,hz₁,hz,hy,hxy,hesc,hx,hzlim⟩ :=
    normalized_escape_of_no_bounded_selection Q hQ hbad
  have hzn : z ≠ 0 := by
    intro h
    subst z
    simpa using hz₁
  have hyn : y₀ ≠ 0 := by
    intro h
    subst y₀
    simpa using hy₀
  exact rank_two_limit_absurd Q hE hF hQ hz hzn (hrank z hzn hz) hyn hx hzlim hy hxy hesc

end ExclusionOfRankTwoLimits

end Mo511197.RankTwo

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace Mo511197.Mixed

open Mo511197.RankTwo

abbrev T := OMA.RankOne.Target
abbrev X := OMA.RankOne.Coordinates

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem bounded_of_local_lift (F : E → T) {y₀ : T} (lift : T → E)
    (hc : ContinuousAt lift y₀) (hlift : ∀ᶠ y in 𝓝 y₀, F (lift y)=y) :
    LocallyBounded F y₀ := by
  refine ⟨‖lift y₀‖+1,?_⟩
  have h : ∀ᶠ y in 𝓝 y₀, ‖lift y‖ < ‖lift y₀‖+1 :=
    hc.norm.eventually_lt continuousAt_const (by linarith)
  filter_upwards [hlift,h] with y hy hy'
  exact ⟨lift y,mem_closedBall_zero_iff.mpr hy'.le,hy⟩

theorem locally_bounded_cubic (F : E → T) (hF : Continuous F)
    (L : X →ₗ[ℝ] E) (z : E) (C : QuadraticForm ℝ X)
    {B D : ℝ} (hB : B ≠ 0) (hD : D ≠ 0)
    (hchart : ∀ a b c t, F (L (a,b,c)+t • z) =
      ((a*b,C (a,b,c)+t*c),B*b*c+D*a^2)) (y₀ : T) :
    LocallyBounded F y₀ := by
  rcases y₀ with ⟨⟨u,w⟩,v⟩
  let swap (y : T) : T := ((y.2,y.1.2),y.1.1)
  have hswap : Continuous swap := by unfold swap; fun_prop
  let par (p : T) : X := (p.2,(p.1.1-D*p.2^2)/B,1)
  let lift (p : T) : E := L (par p)+(p.1.2-C (par p)) • z
  have hp : Continuous par := by unfold par; fun_prop
  have hlift : Continuous lift := (L.toContinuousLinearMap.continuous.comp hp).add
    (((continuous_snd.comp continuous_fst).sub ((continuous_quadratic C).comp hp)).smul continuous_const)
  have hval (p : Plane) (a : ℝ) :
      swap (F (lift (p,a))) = (p, OMA.RankOne.sweepPolynomial (p.1/B) 0 (-D/B) a) := by
    unfold lift par
    rw [hchart]
    apply Prod.ext
    · apply Prod.ext
      · change B*((p.1-D*a^2)/B)*1+D*a^2 = p.1
        rw [mul_one,mul_div_cancel₀ _ hB]
        ring
      · change C (a,(p.1-D*a^2)/B,1)+(p.2-C (a,(p.1-D*a^2)/B,1))*1=p.2
        ring
    · change a*((p.1-D*a^2)/B) = _
      unfold OMA.RankOne.sweepPolynomial
      ring
  obtain ⟨r,_,h⟩ := OMA.RankOne.cubic_tails
    (k := v/B) (d := 0) (div_ne_zero (neg_ne_zero.mpr hD) hB) u
  obtain ⟨a,b,ha,hb⟩ : ∃ a b,
      OMA.RankOne.sweepPolynomial (v/B) 0 (-D/B) a < u ∧
        u < OMA.RankOne.sweepPolynomial (v/B) 0 (-D/B) b := by
    rcases h with h|h
    · exact ⟨-r,r,h.1,h.2⟩
    · exact ⟨r,-r,h.1,h.2⟩
  obtain ⟨R,hR⟩ := bounded_sweep (swap ∘ F) (hswap.comp hF) lift (V := Set.univ) univ_mem
    (fun _ _ _ _ ↦ hlift.continuousAt)
    (fun p _ c _ ↦ congrArg Prod.fst (hval p c))
    (by change (swap (F (lift ((v,w),a)))).2 < u; rw [hval]; exact ha)
    (by change u < (swap (F (lift ((v,w),b)))).2; rw [hval]; exact hb)
  refine ⟨R,?_⟩
  have hN := hswap.continuousAt.preimage_mem_nhds
    (show (swap ∘ F) '' closedBall 0 R ∈ 𝓝 (swap ((u,w),v)) from hR)
  apply mem_of_superset hN
  rintro y ⟨x,hx,hxy⟩
  refine ⟨x,hx,?_⟩
  exact (show Function.Injective swap from fun a b h ↦ by
    have h' := congrArg swap h
    exact h') hxy

theorem locally_bounded_affine_product (F : E → T)
    (hFsurj : Function.Surjective F)
    (L : X →ₗ[ℝ] E) (z : E) (C : QuadraticForm ℝ X)
    {A B α β κ : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hchart : ∀ a b c t, F (L (a,b,c)+t • z) =
      ((a*b,C (a,b,c)+t*c),c*(A*a+B*b)))
    (hdecomp : ∀ x, ∃ (a b c t : ℝ), L (a,b,c)+t • z = x)
    (hC : ∀ a b, C (a,b,0)=α*a^2+β*b^2+κ*(a*b))
    {u w v : ℝ} (hu : u ≠ 0) :
    LocallyBounded F ((u,w),v) := by
  have hL : Continuous L := L.toContinuousLinearMap.continuous
  have hCC : Continuous C := continuous_quadratic C
  by_cases hv : v = 0
  · subst v
    by_cases hABu : A*B*u < 0
    · have hA : A ≠ 0 := by intro ha; simp [ha] at hABu
      have hB : B ≠ 0 := by intro hb; simp [hb] at hABu
      let disc (y : T) : ℝ := y.2^2-4*A*B*y.1.1
      let a (y : T) : ℝ := (y.2+Real.sqrt (disc y))/(2*A)
      let b (y : T) : ℝ := (y.2-A*a y)/B
      let p (y : T) : X := (a y,b y,1)
      let lift (y : T) : E := L (p y)+(y.1.2-C (p y)) • z
      have hd : Continuous disc := by unfold disc; fun_prop
      have ha : Continuous a := by unfold a disc; fun_prop
      have hb : Continuous b := by unfold b; fun_prop
      have hp : Continuous p := by unfold p; fun_prop
      have hlift : Continuous lift := (hL.comp hp).add
        (((continuous_snd.comp continuous_fst).sub (hCC.comp hp)).smul continuous_const)
      apply bounded_of_local_lift F lift hlift.continuousAt
      have hposit : 0 < disc ((u,w),0) := by unfold disc; nlinarith only [hABu]
      filter_upwards [continuousAt_const.eventually_lt (hd.continuousAt (x := ((u,w),0))) hposit]
        with y hy
      have he : A*(a y)^2-y.2*a y+B*y.1.1=0 := by
        have hs := Real.sq_sqrt hy.le
        unfold disc at hs
        unfold a
        field_simp [hA]
        linear_combination hs
      unfold lift p
      rw [hchart]
      apply Prod.ext
      · apply Prod.ext
        · unfold b
          field_simp [hB]
          linear_combination -he
        · ring
      · unfold b
        rw [mul_div_cancel₀ _ hB]
        ring
    · have hk (a b : ℝ) (hab : a*b=u) : A*a+B*b ≠ 0 := by
        intro hz
        have ha : a ≠ 0 := (mul_ne_zero_iff.mp (hab ▸ hu)).1
        have hb : b ≠ 0 := (mul_ne_zero_iff.mp (hab ▸ hu)).2
        have hAa : A*a ≠ 0 := by
          intro h
          have hA : A=0 := (mul_eq_zero.mp h).resolve_right ha
          have hh : B*b=0 := by rw [h,zero_add] at hz; exact hz
          exact (hAB.resolve_left (fun hA' ↦ hA' hA)) ((mul_eq_zero.mp hh).resolve_right hb)
        have hneg : A*B*u < 0 := by
          rw [← hab]
          nlinarith only [sq_pos_of_ne_zero hAa, congrArg (fun v : ℝ ↦ (A*a)*v) hz]
        exact hABu hneg
      have hlift0 (w' : ℝ) : ∃ a b, a*b=u ∧ C (a,b,0)=w' := by
        obtain ⟨x,hx⟩ := hFsurj ((u,w'),0)
        obtain ⟨a,b,c,t,rfl⟩ := hdecomp x
        rw [hchart] at hx
        have hab : a*b=u := congrArg (fun x : T ↦ x.1.1) hx
        have hcz : c*(A*a+B*b)=0 := congrArg Prod.snd hx
        have hc : c=0 := (mul_eq_zero.mp hcz).resolve_right (hk a b hab)
        refine ⟨a,b,hab,?_⟩
        have h := congrArg (fun x : T ↦ x.1.2) hx
        simpa [hc] using h
      have hαβ : α≠0 ∧ β/α<0 := by
        have hn : α<0 ∨ β<0 := by
          by_contra! h
          obtain ⟨a,b,hab,hw⟩ := hlift0 (κ*u-1)
          rw [hC,hab] at hw
          nlinarith only [hw,mul_nonneg h.1 (sq_nonneg a),mul_nonneg h.2 (sq_nonneg b)]
        have hp : 0<α ∨ 0<β := by
          by_contra! h
          obtain ⟨a,b,hab,hw⟩ := hlift0 (κ*u+1)
          rw [hC,hab] at hw
          nlinarith only [hw,mul_nonpos_of_nonpos_of_nonneg h.1 (sq_nonneg a),
            mul_nonpos_of_nonpos_of_nonneg h.2 (sq_nonneg b)]
        rcases hn with hn|hn <;> rcases hp with hp|hp
        · linarith
        · exact ⟨hn.ne,div_neg_of_pos_of_neg hp hn⟩
        · exact ⟨hp.ne',div_neg_of_neg_of_pos hn hp⟩
        · linarith
      let s (y : T) := (y.1.2-κ*y.1.1)/α
      let a (y : T) := Real.sqrt ((s y+Real.sqrt ((s y)^2-4*(β/α)*y.1.1^2))/2)
      let b (y : T) := y.1.1/a y
      let k (y : T) := A*a y+B*b y
      let c (y : T) := y.2/k y
      let p (y : T) : X := (a y,b y,0)
      let e : X := (0,0,1)
      let t (y : T) := -QuadraticMap.polar C (p y) e - c y*C e
      let lift (y : T) : E := L (p y+c y • e)+t y • z
      have ha (y : T) (hu : y.1.1 ≠ 0) : 0 < a y ∧ C (a y,b y,0)=y.1.2 := by
        rw [hC]
        exact OMA.RankOne.binary_root hαβ.1 hαβ.2 (Or.inl hu)
      have hA : Continuous a := by unfold a s; fun_prop
      have h₀ := ha ((u,w),0) hu
      have hB : ContinuousAt b ((u,w),0) :=
        (continuous_fst.comp continuous_fst).continuousAt.div hA.continuousAt h₀.1.ne'
      have hK : ContinuousAt k ((u,w),0) :=
        (continuousAt_const.mul hA.continuousAt).add (continuousAt_const.mul hB)
      have hk₀ : k ((u,w),0) ≠ 0 :=
        hk _ _ (mul_div_cancel₀ _ h₀.1.ne')
      have hC' : ContinuousAt c ((u,w),0) := continuousAt_snd.div hK hk₀
      have hP : ContinuousAt p ((u,w),0) :=
        hA.continuousAt.prodMk (hB.prodMk continuousAt_const)
      let pol := C.polarBilin.toContinuousBilinearMap
      have hpol : Continuous (fun q : X ↦ QuadraticMap.polar C q e) := by
        change Continuous (fun q : X ↦ pol q e)
        exact pol.continuous.clm_apply (continuous_const (y := e))
      have hT : ContinuousAt t ((u,w),0) :=
        (hpol.continuousAt.comp hP).neg.sub (hC'.mul continuousAt_const)
      have hlift : ContinuousAt lift ((u,w),0) :=
        (hL.continuousAt.comp (hP.add (hC'.smul continuousAt_const))).add
          (hT.smul continuousAt_const)
      apply bounded_of_local_lift F lift hlift
      filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually_ne hu,
        hK.eventually_ne hk₀] with y hy hky
      have ha' := ha y hy
      have hp : p y+c y • e=(a y,b y,c y) := by simp [p,e,Prod.smul_mk,smul_eq_mul]
      have hheight : C (p y+c y • e)+t y*c y=y.1.2 := by
        rw [QuadraticMap.map_add (C : X → ℝ),C.map_smul,QuadraticMap.polar_smul_right]
        change C (p y)+c y*c y*C e+c y*QuadraticMap.polar C (p y) e+t y*c y=_
        rw [show C (p y)=y.1.2 from ha'.2]
        unfold t
        ring
      unfold lift
      rw [hp,hchart]
      exact Prod.ext (Prod.ext (mul_div_cancel₀ _ ha'.1.ne') (hp ▸ hheight))
        (div_mul_cancel₀ _ hky)
  · have ha₀ : ∃ a : ℝ, a≠0 ∧ A*a+B*(u/a)≠0 := by
      by_cases h : A+B*u=0
      · refine ⟨2,by norm_num,?_⟩
        intro hh
        have hA : A=0 := by nlinarith only [h,hh]
        have hB : B ≠ 0 := hAB.resolve_left (fun hne ↦ hne hA)
        have H : B*u=0 := by linarith only [h,hA]
        exact (mul_ne_zero hB hu) H
      · exact ⟨1,one_ne_zero,by simpa using h⟩
    obtain ⟨a,ha,hk₀⟩ := ha₀
    let b (y : T) := y.1.1/a
    let k (y : T) := A*a+B*b y
    let c (y : T) := y.2/k y
    let p (y : T) : X := (a,b y,c y)
    let lift (y : T) : E := L (p y)+((y.1.2-C (p y))/c y) • z
    have hB : Continuous b := by unfold b; fun_prop
    have hK : Continuous k := by unfold k; fun_prop
    have hC' : ContinuousAt c ((u,w),v) := continuousAt_snd.div hK.continuousAt hk₀
    have hc₀ : c ((u,w),v)≠0 := div_ne_zero hv hk₀
    have hP : ContinuousAt p ((u,w),v) :=
      continuousAt_const.prodMk (hB.continuousAt.prodMk hC')
    have hlift : ContinuousAt lift ((u,w),v) :=
      (hL.continuousAt.comp hP).add
      ((((continuous_snd.comp continuous_fst).continuousAt.sub (hCC.continuousAt.comp hP)).div
        hC' hc₀).smul continuousAt_const)
    apply bounded_of_local_lift F lift hlift
    filter_upwards [hC'.eventually_ne hc₀,hK.continuousAt.eventually_ne hk₀] with y hy hky
    unfold lift p
    rw [hchart]
    apply Prod.ext
    · apply Prod.ext
      · exact mul_div_cancel₀ _ ha
      · rw [div_mul_cancel₀ _ hy]
        ring
    · exact div_mul_cancel₀ _ hky

end Chart

section AffineRoot

variable {E F U G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem affine_root_range (Q : QuadraticMap ℝ E F)
    (e : F ≃ₗ[ℝ] ℝ × G) (I : U →ₗ[ℝ] E) (z : E)
    (ℓ : U →ₗ[ℝ] ℝ) (C : QuadraticForm ℝ U) (P : QuadraticMap ℝ U G)
    (hchart : ∀ (v : U) (t : ℝ), e (Q (I v+t • z)) = (C v+t*ℓ v,P v))
    (hdecomp : ∀ x : E, ∃ (v : U) (t : ℝ), I v+t • z=x)
    {v : U} (hv : ℓ v ≠ 0) (hP : P v=0) :
    ∃ x : E, Q x=0 ∧ x ≠ 0 ∧
      (∀ y : F, y ∈ (Q.polarBilin x).range ↔ (e y).2 ∈ (P.polarBilin v).range) := by
  let t := -C v/ℓ v
  let x := I v+t • z
  have hx : Q x=0 := by
    apply e.injective
    change e (Q (I v+t • z)) = e 0
    rw [map_zero,hchart,hP]
    have ht : t*ℓ v = -C v := div_mul_cancel₀ _ hv
    rw [ht,add_neg_cancel]
    rfl
  have hZ : e (Q.polarBilin x z)=(ℓ v,0) := by
    have hqz : e (Q z)=0 := by
      change e (Q z) = ((0 : ℝ),(0 : G))
      simpa only [map_zero,one_smul,zero_add,mul_zero] using hchart 0 1
    have hs : x+z=I v+(t+1) • z := by
      rw [add_smul,one_smul]
      exact add_assoc _ _ _
    rw [Q.polarBilin_apply_apply,QuadraticMap.polar,map_sub,map_sub,hx,map_zero,sub_zero,hqz,sub_zero,hs,hchart,hP]
    have ht : t*ℓ v = -C v := div_mul_cancel₀ _ hv
    rw [add_mul,one_mul,← add_assoc,ht,add_neg_cancel,zero_add]
  have hU (u : U) : (e (Q.polarBilin x (I u))).2=P.polarBilin v u := by
    have hxu : x+I u=I (v+u)+t • z := by
      rw [map_add]
      exact add_right_comm _ _ _
    have hu : e (Q (I u)) = (C u,P u) := by simpa using hchart u 0
    rw [Q.polarBilin_apply_apply,QuadraticMap.polar,map_sub,map_sub,hxu,hchart,hu,hx,map_zero,sub_zero,
      P.polarBilin_apply_apply,QuadraticMap.polar,hP,sub_zero]
    rfl
  have hxn : x ≠ 0 := by
    intro hn
    rw [hn,map_zero,LinearMap.zero_apply,map_zero] at hZ
    exact hv ((congrArg Prod.fst hZ).symm)
  refine ⟨x,hx,hxn,fun y ↦ ?_⟩
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨u,s,rfl⟩ := hdecomp w
    refine ⟨u,?_⟩
    rw [map_add,map_smul,map_add,map_smul,hZ]
    change P.polarBilin v u = (e (Q.polarBilin x (I u))).2+s • (0 : G)
    rw [hU,smul_zero,add_zero]
  · rintro ⟨u,hu⟩
    let s := ((e y).1-(e (Q.polarBilin x (I u))).1)/ℓ v
    refine ⟨I u+s • z,e.injective ?_⟩
    rw [map_add,map_smul,map_add,map_smul,hZ]
    apply Prod.ext
    · change (e (Q.polarBilin x (I u))).1+s*ℓ v=(e y).1
      rw [show s*ℓ v=_ from div_mul_cancel₀ _ hv]
      ring
    · change (e (Q.polarBilin x (I u))).2+s • (0 : G)=(e y).2
      rw [hU,smul_zero,add_zero,hu]

theorem affine_projected_rank_le_one (Q : QuadraticMap ℝ E F)
    (e : F ≃ₗ[ℝ] ℝ × G) (I : U →ₗ[ℝ] E) (z : E)
    (ℓ : U →ₗ[ℝ] ℝ) (C : QuadraticForm ℝ U) (P : QuadraticMap ℝ U G)
    (hG : Module.finrank ℝ G=2)
    (hchart : ∀ (v : U) (t : ℝ), e (Q (I v+t • z)) = (C v+t*ℓ v,P v))
    (hdecomp : ∀ x : E, ∃ (v : U) (t : ℝ), I v+t • z=x)
    (hno : ∀ x, Q x=0 → ¬Function.Surjective (Q.polarBilin x))
    {v : U} (hv : ℓ v ≠ 0) (hvP : P v=0) :
    Module.finrank ℝ (P.polarBilin v).range ≤ 1 := by
  obtain ⟨x,hx,_,hR⟩ := affine_root_range Q e I z ℓ C P hchart hdecomp hv hvP
  have hle := (P.polarBilin v).range.finrank_le
  by_contra! hn
  have heq : Module.finrank ℝ (P.polarBilin v).range = Module.finrank ℝ G := by omega
  have htop := Submodule.eq_top_of_finrank_eq heq
  apply hno x hx
  apply LinearMap.range_eq_top.mp
  ext y
  rw [hR,htop]
  simp

theorem affine_tangent_locally_bounded (Q : QuadraticMap ℝ E F)
    (e : F ≃ₗ[ℝ] ℝ × G) (I : U →ₗ[ℝ] E) (z : E)
    (ℓ : U →ₗ[ℝ] ℝ) (C : QuadraticForm ℝ U) (P : QuadraticMap ℝ U G)
    (hE : Module.finrank ℝ E=4) (hF : Module.finrank ℝ F=3)
    (hchart : ∀ (v : U) (t : ℝ), e (Q (I v+t • z)) = (C v+t*ℓ v,P v))
    (hdecomp : ∀ x : E, ∃ (v : U) (t : ℝ), I v+t • z=x)
    (hsur : Function.Surjective Q)
    (hno : ∀ x, Q x=0 → ¬Function.Surjective (Q.polarBilin x))
    {v : U} (hv : ℓ v ≠ 0) (hvP : P v=0) (hPv : P.polarBilin v ≠ 0)
    {y : F} (hy : y ≠ 0) (hyP : (e y).2 ∈ (P.polarBilin v).range) :
    LocallyBounded (Q : E → F) y := by
  obtain ⟨x,hx,hxn,hR⟩ := affine_root_range Q e I z ℓ C P hchart hdecomp hv hvP
  let W := (Q.polarBilin x).range
  have hw₀ : e.symm ((1 : ℝ),(0 : G)) ∈ W := by
    rw [hR,e.apply_symm_apply]
    exact Submodule.zero_mem _
  have hw₀' : e.symm ((1 : ℝ),(0 : G)) ≠ 0 := by
    intro h
    have he := congrArg e h
    rw [e.apply_symm_apply,map_zero] at he
    exact one_ne_zero (congrArg Prod.fst he)
  have hd : 1 < Module.finrank ℝ W := by
    by_contra! hle
    have hW := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw₀)
      (by rw [finrank_span_singleton hw₀']; exact hle)
    apply hPv
    ext u
    let w := e.symm (0,P.polarBilin v u)
    have hw : w ∈ W := by
      rw [hR]
      change (e (e.symm (0,P.polarBilin v u))).2 ∈ _
      rw [e.apply_symm_apply]
      exact ⟨u,rfl⟩
    rw [← hW,Submodule.mem_span_singleton] at hw
    obtain ⟨r,hr⟩ := hw
    apply_fun e at hr
    rw [map_smul,e.apply_symm_apply] at hr
    have heq := congrArg Prod.snd hr
    change P.polarBilin v u=0
    dsimp only [w] at heq
    rw [e.apply_symm_apply] at heq
    change r • (0 : G) = P.polarBilin v u at heq
    simpa using heq.symm
  have hle := W.finrank_le
  have hr : Module.finrank ℝ W=2 := by
    have hn : Module.finrank ℝ W ≠ 3 := by
      intro he
      apply hno x hx
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (he.trans hF.symm))
    omega
  exact locally_bounded_at_rank_two_tangent Q hE hF hsur hx hxn hr hy ((hR y).2 hyP)

end AffineRoot

section AffineClassification

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

private theorem forbidden_square_on_affine_axis
    (P : QuadraticMap ℝ U Plane) (J : X →ₗ[ℝ] U) (ℓ : U →ₗ[ℝ] ℝ)
    {D E K A B : ℝ}
    (hP : ∀ a b c, P (J (a,b,c)) = (a*b,D*a^2+E*b^2+K*a*b+A*a*c+B*b*c))
    (hℓ : ∀ a b c, ℓ (J (a,b,c))=c)
    (hn : ∀ v, ℓ v ≠ 0 → P v=0 → ¬Function.Surjective (P.polarBilin v))
    (hA : A ≠ 0) : D = 0 := by
  by_contra hD
  let a := -A/D
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA) hD
  have hDa : D*a = -A := by dsimp [a]; field_simp
  let v := J (a,0,1)
  have hv : ℓ v ≠ 0 := by unfold v; rw [hℓ]; exact one_ne_zero
  have hp : P v=0 := by unfold v; rw [hP]; simp; linear_combination a*hDa
  apply hn v hv hp
  let u₁ := J (1,0,0)
  let u₂ := J (0,1,0)
  have h₁ : P.polarBilin v u₁=(0,-A) := by
    have h : v+u₁=J (a+1,0,1) := by
      unfold v u₁
      rw [← map_add]
      congr
      simp
    rw [P.polarBilin_apply_apply,QuadraticMap.polar,h,hp,sub_zero]
    simp [u₁,hP]
    linear_combination (a+2)*hDa
  have h₂ : (P.polarBilin v u₂).1=a := by
    have h : v+u₂=J (a,1,1) := by
      unfold v u₂
      rw [← map_add]
      congr
      simp
    rw [P.polarBilin_apply_apply,QuadraticMap.polar,h,hp,sub_zero]
    simp [u₂,hP]
  rintro ⟨u,w⟩
  let b := u/a
  let c := (w-b*(P.polarBilin v u₂).2)/(-A)
  refine ⟨b • u₂+c • u₁,?_⟩
  rw [map_add,map_smul,map_smul,h₁]
  apply Prod.ext
  · change b*(P.polarBilin v u₂).1+c*0=u
    rw [h₂,mul_zero,add_zero]
    exact div_mul_cancel₀ _ ha
  · change b*(P.polarBilin v u₂).2+c*(-A)=w
    rw [show c*(-A)=_ from div_mul_cancel₀ _ (neg_ne_zero.mpr hA)]
    ring

private theorem quadratic_coordinates_right_product (C : QuadraticForm ℝ X) :
    ∃ α β κ : ℝ, ∀ a b, C (a,b,0)=α*a^2+β*b^2+κ*(a*b) := by
  let u : X := (1,0,0)
  let v : X := (0,1,0)
  refine ⟨C u,C v,QuadraticMap.polar C u v,fun a b ↦ ?_⟩
  have h : (a,b,(0:ℝ))=a • u+b • v := by simp [u,v,Prod.smul_mk,smul_eq_mul]
  rw [h,QuadraticMap.map_add (C : X → ℝ),C.map_smul,C.map_smul,
    QuadraticMap.polar_smul_left,QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]
  ring

theorem affine_normal_coordinates (P : QuadraticMap ℝ U Plane) (ℓ : U →ₗ[ℝ] ℝ)
    (hU : Module.finrank ℝ U=3) (hP : Function.Surjective P)
    {n : U} (hn : ℓ n=1) (hnP : P n=0)
    (hpolar : ∀ u, (P.polarBilin n u).1=0) (hnz : P.polarBilin n ≠ 0) :
    ∃ (J : X →ₗ[ℝ] U) (D E K A B : ℝ), Function.Surjective J ∧
      (∀ a b c, ℓ (J (a,b,c))=c) ∧
      (∀ a b c, P (J (a,b,c)) = (a*b,D*a^2+E*b^2+K*a*b+A*a*c+B*b*c)) ∧
      (A ≠ 0 ∨ B ≠ 0) := by
  let V := ℓ.ker
  let P₁ := (LinearMap.fst ℝ ℝ ℝ).compQuadraticMap P
  let P₂ := (LinearMap.snd ℝ ℝ ℝ).compQuadraticMap P
  let H := P₁.comp V.subtype
  have hV : Module.finrank ℝ V=2 := OMA.RankOne.ker_dimension ℓ hU hn
  have hP₁ (u : U) (c : ℝ) : P₁ (u+c • n)=P₁ u := by
    rw [quadratic_add_smul_of_zero P₁ (show P₁ n=0 by change (P n).1=0; rw [hnP]; rfl)]
    have hh : P₁.polarBilin n u=0 := by
      exact (OMA.RankOne.polar_post P (LinearMap.fst ℝ ℝ ℝ) n u).trans (hpolar u)
    rw [hh,smul_zero,add_zero]
  have hH : Function.Surjective H := by
    intro r
    obtain ⟨u,hu⟩ := hP (r,0)
    obtain ⟨q,hq⟩ := OMA.RankOne.ker_decomposition ℓ hn u
    refine ⟨q,?_⟩
    change P₁ q=r
    rw [← hP₁ q (ℓ u),hq]
    exact congrArg Prod.fst hu
  obtain ⟨b,hb,hzero⟩ := indefinite_binary_null_basis H hV
    (by obtain ⟨q,hq⟩ := hH 1; exact ⟨q,hq.symm ▸ zero_lt_one⟩)
    (by obtain ⟨q,hq⟩ := hH (-1); exact ⟨q,hq.symm ▸ neg_lt_zero.mpr zero_lt_one⟩)
  let m := H.polarBilin (b 0) (b 1)
  have hm : m≠0 := by
    intro hm
    obtain ⟨u,hu⟩ := hH 1
    have h := b.sum_repr u
    rw [Fin.sum_univ_two] at h
    rw [← h,OMA.RankOne.quadratic_two H,hb,hb,smul_zero,smul_zero,add_zero,zero_add,
      show H.polarBilin (b 0) (b 1)=0 from hm,smul_zero] at hu
    exact zero_ne_one hu
  let u₁ : U := b 0
  let u₂ : U := m⁻¹ • ((b 1 : V) : U)
  let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let J : X →ₗ[ℝ] U := (idR.smulRight u₁).coprod
    ((idR.smulRight u₂).coprod (idR.smulRight n))
  have hJ (a b c : ℝ) : J (a,b,c)=a • u₁+b • u₂+c • n := by
    change a • u₁+(b • u₂+c • n)=_
    rw [add_assoc]
  have hℓ₁ : ℓ u₁=0 := (b 0).property
  have hℓ₂ : ℓ u₂=0 := by
    change ℓ (m⁻¹ • (b 1 : U))=0
    rw [map_smul,(b 1).property,smul_zero]
  have hℓJ (a b c : ℝ) : ℓ (J (a,b,c))=c := by
    rw [hJ,map_add,map_add,ℓ.map_smul a u₁,ℓ.map_smul b u₂,ℓ.map_smul c n,hℓ₁,hℓ₂,hn]
    simp
  have hJsurj : Function.Surjective J := by
    intro u
    obtain ⟨w,hw⟩ := OMA.RankOne.ker_decomposition ℓ hn u
    refine ⟨(b.repr w 0,m*b.repr w 1,ℓ u),?_⟩
    have h := b.sum_repr w
    rw [Fin.sum_univ_two] at h
    have h' := congrArg Subtype.val h
    rw [hJ]
    change b.repr w 0 • (b 0 : U)+(m*b.repr w 1) • (m⁻¹ • (b 1 : U))+ℓ u • n = u
    rw [smul_smul,show m*b.repr w 1*m⁻¹=b.repr w 1 by field_simp]
    exact (congrArg (fun x : U ↦ x+ℓ u • n) h').trans hw
  have hprod (a b c : ℝ) : (P (J (a,b,c))).1=a*b := by
    change P₁ (J (a,b,c))=a*b
    rw [hJ,hP₁]
    change H (a • ‹Module.Basis (Fin 2) ℝ V› 0 + b • (m⁻¹ • ‹Module.Basis (Fin 2) ℝ V› 1))=_
    rw [smul_smul,OMA.RankOne.quadratic_two H,hb,hb]
    simp only [smul_zero,zero_add,add_zero]
    change (a*(b*m⁻¹))*m=a*b
    field_simp [hm]
  let D := P₂ u₁
  let E := P₂ u₂
  let K := P₂.polarBilin u₁ u₂
  let A := P₂.polarBilin n u₁
  let B := P₂.polarBilin n u₂
  have hP₂n : P₂ n=0 := by change (P n).2=0; rw [hnP]; rfl
  have hsnd (a b c : ℝ) :
      (P (J (a,b,c))).2=D*a^2+E*b^2+K*a*b+A*a*c+B*b*c := by
    change P₂ (J (a,b,c))=_
    rw [hJ,OMA.RankOne.quadratic_three P₂,hP₂n]
    unfold D E K A B
    rw [OMA.RankOne.polar_swap P₂ u₁ n,OMA.RankOne.polar_swap P₂ u₂ n]
    simp only [smul_eq_mul,mul_zero]
    ring
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    apply hnz
    apply LinearMap.ext
    intro u
    obtain ⟨⟨a,b,c⟩,rfl⟩ := hJsurj u
    apply Prod.ext
    · exact hpolar _
    · change (P.polarBilin n (J (a,b,c))).2=0
      have he := OMA.RankOne.polar_post P (LinearMap.snd ℝ ℝ ℝ) n (J (a,b,c))
      change P₂.polarBilin n (J (a,b,c)) = (P.polarBilin n (J (a,b,c))).2 at he
      rw [← he,hJ,map_add,map_add,(P₂.polarBilin n).map_smul a u₁,
        (P₂.polarBilin n).map_smul b u₂,(P₂.polarBilin n).map_smul c n]
      have hz : P₂.polarBilin n n=0 := OMA.RankOne.polar_self_zero P₂ hP₂n
      change a • A+b • B+c • P₂.polarBilin n n=0
      rw [h.1,h.2,hz]
      simp
  exact ⟨J,D,E,K,A,B,hJsurj,hℓJ,fun a b c ↦ Prod.ext (hprod a b c) (hsnd a b c),hAB⟩

end AffineClassification

section MixedRank

variable {E F U G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem rank_one_affine_locally_bounded (Q : QuadraticMap ℝ E F)
    (e : F ≃ₗ[ℝ] ℝ × G) (I : U →ₗ[ℝ] E) (z : E)
    (ℓ : U →ₗ[ℝ] ℝ) (C : QuadraticForm ℝ U) (P : QuadraticMap ℝ U G)
    (hE : Module.finrank ℝ E=4) (hF : Module.finrank ℝ F=3)
    (hU : Module.finrank ℝ U=3) (hG : Module.finrank ℝ G=2)
    (hchart : ∀ (v : U) (t : ℝ), e (Q (I v+t • z)) = (C v+t*ℓ v,P v))
    (hdecomp : ∀ x : E, ∃ (v : U) (t : ℝ), I v+t • z=x)
    (hsur : Function.Surjective Q) (hP : Function.Surjective P)
    (hno : ∀ x, Q x=0 → ¬Function.Surjective (Q.polarBilin x))
    {n : U} (hn : ℓ n=1) (hnP : P n=0) (hnz : P.polarBilin n ≠ 0)
    {y : F} (hy : y ≠ 0) :
    LocallyBounded (Q : E → F) y := by
  have rank_le (v : U) (hv : ℓ v ≠ 0) (hvP : P v=0) :
      Module.finrank ℝ (P.polarBilin v).range ≤ 1 :=
    affine_projected_rank_le_one Q e I z ℓ C P hG hchart hdecomp hno hv hvP
  obtain ⟨u,hu⟩ : ∃ u, P.polarBilin n u ≠ 0 := by
    by_contra! h
    exact hnz (LinearMap.ext h)
  let p := P.polarBilin n u
  have hp : p ≠ 0 := hu
  have hspan : ℝ ∙ p = (P.polarBilin n).range :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨u,rfl⟩)
      (by rw [finrank_span_singleton hp]; exact rank_le n (hn ▸ one_ne_zero) hnP)
  obtain ⟨g₀,hg₀⟩ := OMA.RankOne.coordinates_of_nonzero hG hp
  let g := g₀.trans (LinearEquiv.prodComm ℝ ℝ ℝ)
  have hg : g p=(0,1) := by simp [g,hg₀]
  by_cases hy₁ : (g (e y).2).1=0
  · apply affine_tangent_locally_bounded Q e I z ℓ C P hE hF hchart hdecomp hsur hno
      (show ℓ n ≠ 0 by rw [hn]; exact one_ne_zero) hnP hnz hy
    rw [← hspan,Submodule.mem_span_singleton]
    refine ⟨(g (e y).2).2,g.injective ?_⟩
    rw [map_smul,hg]
    exact Prod.ext (by simpa using hy₁.symm) (by simp [smul_eq_mul])
  let P' := g.toLinearMap.compQuadraticMap P
  have hP' : Function.Surjective P' := g.surjective.comp hP
  have hnP' : P' n=0 := by change g (P n)=0; rw [hnP,map_zero]
  have hpolar (v w : U) : P'.polarBilin v w=g (P.polarBilin v w) :=
    OMA.RankOne.polar_post P g.toLinearMap v w
  have hnz' : P'.polarBilin n ≠ 0 := by
    intro h
    have hu' : P'.polarBilin n u=0 := by rw [h,LinearMap.zero_apply]
    rw [hpolar,hg] at hu'
    exact one_ne_zero (congrArg Prod.snd hu')
  have hfirst (v : U) : (P'.polarBilin n v).1=0 := by
    have hv : P.polarBilin n v ∈ ℝ ∙ p := by rw [hspan]; exact ⟨v,rfl⟩
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hv
    rw [hpolar,← hr,map_smul,hg]
    simp [smul_eq_mul]
  have hn' (v : U) (hv : ℓ v ≠ 0) (hvP : P' v=0) :
      ¬Function.Surjective (P'.polarBilin v) := by
    intro hs
    have hpv : P v=0 := by
      apply g.injective
      change P' v = g 0
      rw [hvP,map_zero]
    have htop : (P.polarBilin v).range=⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro u
      obtain ⟨w,hw⟩ := hs (g u)
      rw [hpolar] at hw
      exact ⟨w,g.injective hw⟩
    have hh := rank_le v hv hpv
    rw [htop,finrank_top,hG] at hh
    omega
  obtain ⟨J,D,H,K,A,B,hJsur,hJℓ,hJP,hAB⟩ :=
    affine_normal_coordinates P' ℓ hU hP' hn hnP' hfirst hnz'
  have hD (hA : A ≠ 0) : D=0 := forbidden_square_on_affine_axis P' J ℓ hJP hJℓ hn' hA
  let J' := J.comp OMA.RankOne.swapCoordinates
  have hJ' (a b c : ℝ) : J' (a,b,c) = J (b,a,c) := rfl
  have hH (hB : B ≠ 0) : H=0 := by
    apply forbidden_square_on_affine_axis P' J' ℓ (E := D) (K := K) (A := B) (B := A)
      _ (fun a b c ↦ by rw [hJ',hJℓ]) hn' hB
    intro a b c
    rw [hJ',hJP]
    apply Prod.ext <;> dsimp <;> ring
  let rearrange :=
    ((LinearEquiv.refl ℝ ℝ).prodCongr g).trans
      (((LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm).trans
        ((LinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)))
  let shear := (LinearEquiv.refl ℝ Plane).skewProd (LinearEquiv.refl ℝ ℝ)
    ((-K) • LinearMap.fst ℝ ℝ ℝ)
  let T₀ := e.trans (rearrange.trans shear)
  have hT (v : F) :
      T₀ v=(((g (e v).2).1,(e v).1),(g (e v).2).2-K*(g (e v).2).1) := by
    simp [T₀,rearrange,shear,smul_eq_mul,sub_eq_add_neg]
    exact ⟨rfl,rfl⟩
  let f (v : E) : T := T₀ (Q v)
  have hf : Continuous f := T₀.toContinuousLinearEquiv.continuous.comp (continuous_quadratic Q)
  have hfs : Function.Surjective f := T₀.surjective.comp hsur
  let L := I.comp J
  let C' := C.comp J
  have hdecomp' (x : E) : ∃ a b c t : ℝ, L (a,b,c)+t • z=x := by
    obtain ⟨v,t,rfl⟩ := hdecomp x
    obtain ⟨⟨a,b,c⟩,rfl⟩ := hJsur v
    exact ⟨a,b,c,t,rfl⟩
  have hform (a b c t : ℝ) :
      f (L (a,b,c)+t • z)=((a*b,C' (a,b,c)+t*c),D*a^2+H*b^2+c*(A*a+B*b)) := by
    change T₀ (Q (I (J (a,b,c))+t • z)) = _
    rw [hT,hchart,hJℓ]
    have h := hJP a b c
    change g (P (J (a,b,c))) = _ at h
    rw [h]
    apply Prod.ext
    · rfl
    · change D*a^2+H*b^2+K*a*b+A*a*c+B*b*c-K*(a*b)=D*a^2+H*b^2+c*(A*a+B*b)
      ring
  have hlocal : LocallyBounded f (T₀ y) := by
    by_cases h₁ : D=0
    · by_cases h₂ : H=0
      · obtain ⟨α,β,κ,hC⟩ := quadratic_coordinates_right_product C'
        rcases hT₀ : T₀ y with ⟨⟨u,w⟩,v⟩
        have hu : u ≠ 0 := by
          have heq : (g (e y).2).1=u := by
            rw [hT y] at hT₀
            exact congrArg (fun p : T ↦ p.1.1) hT₀
          rwa [heq] at hy₁
        apply locally_bounded_affine_product f hfs L z C' hAB _ hdecomp' hC hu
        intro a b c t
        simpa [h₁,h₂] using hform a b c t
      · have hB : B=0 := by by_contra h; exact h₂ (hH h)
        have hA : A≠0 := hAB.resolve_right (fun hn ↦ hn hB)
        apply locally_bounded_cubic f hf (L.comp OMA.RankOne.swapCoordinates) z
          (C'.comp OMA.RankOne.swapCoordinates) hA h₂ _ (T₀ y)
        intro a b c t
        simp only [LinearMap.comp_apply,QuadraticMap.comp_apply,OMA.RankOne.swapCoordinates_apply,hform]
        rw [hB,h₁]
        apply Prod.ext
        · apply Prod.ext
          · change b*a=a*b
            ring
          · rfl
        · change 0*b^2+H*a^2+c*(A*b+0*a)=A*b*c+H*a^2
          ring
    · have hA : A=0 := by by_contra h; exact h₁ (hD h)
      have hB : B≠0 := hAB.resolve_left (fun hn ↦ hn hA)
      apply locally_bounded_cubic f hf L z C' hB h₁ _ (T₀ y)
      intro a b c t
      rw [hform,hA,hH hB]
      apply Prod.ext
      · rfl
      · change D*a^2+0*b^2+c*(0*a+B*b)=B*b*c+D*a^2
        ring
  obtain ⟨R,hR⟩ := hlocal
  exact ⟨R,OMA.RankOne.bounded_local_pullback Q T₀ y hR⟩

end MixedRank

section Selection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem selection_of_rank_one_zero (Q : QuadraticMap ℝ E F)
    (hE : Module.finrank ℝ E=4) (hF : Module.finrank ℝ F=3)
    (hQ : Function.Surjective Q)
    (hno : ∀ x, Q x=0 → ¬Function.Surjective (Q.polarBilin x))
    {z : E} (hzne : z ≠ 0) (hz : Q z=0)
    (hW : Module.finrank ℝ (Q.polarBilin z).range=1) :
    ∃ s : F → E, (∀ y, Q (s y)=y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  classical
  let V : Submodule ℝ E := ℝ ∙ z
  let U := Vᗮ
  have hU : Module.finrank ℝ U=3 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [V,finrank_span_singleton hzne,hE]
  let D := Q.polarBilin z
  let W := D.range
  let G := Wᗮ
  have hG : Module.finrank ℝ G=2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [show Module.finrank ℝ W=1 from hW,hF]
  let de : (W × G) ≃ₗ[ℝ] F := W.prodEquivOfIsCompl G W.isCompl_orthogonal
  let eW : W ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simpa using hW)
  let e := de.symm.trans (eW.prodCongr (LinearEquiv.refl ℝ G))
  have hout (w : F) (hw : w ∈ W) : (e w).2=0 := by
    have h := de.symm_apply_apply ((⟨w,hw⟩ : W),(0 : G))
    have hde : de ((⟨w,hw⟩ : W),(0 : G))=w := by
      change w+((0 : G) : F)=w
      simp
    rw [hde] at h
    change (de.symm w).2=0
    rw [h]
  let I : U →ₗ[ℝ] E := U.subtype
  let π₁ := (LinearMap.fst ℝ ℝ G).comp e.toLinearMap
  let π₂ := (LinearMap.snd ℝ ℝ G).comp e.toLinearMap
  let C := (π₁.compQuadraticMap Q).comp I
  let P := (π₂.compQuadraticMap Q).comp I
  let ℓ := π₁.comp (D.comp I)
  let f := e.toLinearMap.compQuadraticMap Q
  have hfs : Function.Surjective f := e.surjective.comp hQ
  have hdecomp (x : E) : ∃ (u : U) (t : ℝ), I u+t • z=x :=
    exists_orthogonal_add_smul z x
  have hDz : D z=0 := OMA.RankOne.polar_self_zero Q hz
  have hchart (u : U) (t : ℝ) : e (Q (I u+t • z))=(C u+t*ℓ u,P u) := by
    change e (Q ((u : E)+t • z))=_
    rw [quadratic_add_smul_of_zero Q hz,map_add,map_smul]
    refine Prod.ext rfl ?_
    change (e (Q (u : E))).2+t • (e (D u)).2=(e (Q (u : E))).2
    rw [hout _ ⟨(u : E),rfl⟩,smul_zero,add_zero]
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨x,hx⟩ := hfs (0,y)
    obtain ⟨u,t,hu⟩ := hdecomp x
    have hh : e (Q x)=(0,y) := hx
    rw [← hu,hchart] at hh
    exact ⟨u,congrArg Prod.snd hh⟩
  obtain ⟨u,hu⟩ : ∃ u : U, ℓ u ≠ 0 := by
    by_contra! hn
    have hD : D=0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨v,t,hv⟩ := hdecomp x
      change D x=0
      rw [← hv,map_add,map_smul,hDz,smul_zero,add_zero]
      apply e.injective
      rw [map_zero]
      exact Prod.ext (hn v) (hout _ ⟨I v,rfl⟩)
    have hh : Module.finrank ℝ D.range=1 := hW
    rw [hD,LinearMap.range_zero] at hh
    simp at hh
  have hsuff
      (h : ∀ y : F, y≠0 → LocallyBounded (Q : E → F) y) :
      ∃ s : F → E, (∀ y, Q (s y)=y) ∧
        ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
    apply selection_of_locally_bounded_unit_fibers Q
    intro y hy
    have hne : y≠0 := by intro h; subst y; simp at hy
    obtain ⟨R,hR⟩ := h y hne
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hR
    exact ⟨ε,max R 0,hε,le_max_right _ _,hsub.trans
      (image_mono (closedBall_subset_closedBall (le_max_left _ _)))⟩
  by_cases hroot : ∃ n : U, ℓ n ≠ 0 ∧ P n=0
  · obtain ⟨v,hv,hvP⟩ := hroot
    by_cases hrad : P.polarBilin v=0
    · obtain ⟨R,hR⟩ := OMA.RankOne.radical_bounded_at_zero
        f I z ℓ C P hP hU hG hchart hv hvP hrad
      have hR' : (Q : E → F) '' closedBall 0 R ∈ 𝓝 (0 : F) := by
        apply OMA.RankOne.bounded_local_pullback Q e 0
        rw [map_zero]
        change (f : E → ℝ × G) '' closedBall 0 R ∈ 𝓝 (0 : ℝ × G)
        exact hR
      obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hR'
      exact selection_of_sqrt_bound Q (sqrt_bound_of_ball Q hε (le_max_right R 0)
        (hb.trans (image_mono (closedBall_subset_closedBall (le_max_left R 0)))))
    · let n := (ℓ v)⁻¹ • v
      have hn : ℓ n=1 := by simp [n,hv]
      have hnP : P n=0 := by rw [show n=(ℓ v)⁻¹ • v from rfl,P.map_smul,hvP,smul_zero]
      have hnz : P.polarBilin n ≠ 0 := by
        rw [show n=(ℓ v)⁻¹ • v from rfl,map_smul]
        exact smul_ne_zero (inv_ne_zero hv) hrad
      apply hsuff
      intro y hy
      exact rank_one_affine_locally_bounded Q e I z ℓ C P hE hF hU hG hchart hdecomp
        hQ hP hno hn hnP hnz hy
  · let n := (ℓ u)⁻¹ • u
    have hn : ℓ n=1 := by simp [n,hu]
    have hzero (v : U) (hv : P v=0) : ℓ v=0 := by
      by_contra hc
      exact hroot ⟨v,hc,hv⟩
    apply hsuff
    intro y hy
    have hey : e y ≠ 0 := fun hh ↦ hy (e.injective (hh.trans e.map_zero.symm))
    obtain ⟨R,hR⟩ := OMA.RankOne.normal_chart_bounded f (continuous_quadratic f)
      hfs I z ℓ C P hP hU hG hdecomp hchart hn hzero (e y) hey
    exact ⟨R,OMA.RankOne.bounded_local_pullback Q e y hR⟩

theorem bounded_selection : type_of% @OMA.S_mo_511197.main := by
  classical
  intro Q hQ
  let E := EuclideanSpace ℝ (Fin 4)
  let F := EuclideanSpace ℝ (Fin 3)
  have hE : Module.finrank ℝ E=4 := by simp [E]
  have hF : Module.finrank ℝ F=3 := by simp [F]
  by_cases hreg : ∃ x, Q x=0 ∧ Function.Surjective (Q.polarBilin x)
  · obtain ⟨x,hx,hs⟩ := hreg
    apply selection_of_regular_zero Q hx
    apply LinearMap.range_eq_top.mp
    rw [← OMA.RankOne.polar_range Q x]
    exact LinearMap.range_eq_top.mpr hs
  have hno (x : E) (hx : Q x=0) : ¬Function.Surjective (Q.polarBilin x) :=
    fun h ↦ hreg ⟨x,hx,h⟩
  by_cases hrad : ∃ x : E, x≠0 ∧ Q.polarBilin x=0
  · obtain ⟨x,hx,hr⟩ := hrad
    apply selection_of_nonzero_radical Q hQ hx
    apply LinearMap.range_eq_bot.mp
    rw [← OMA.RankOne.polar_range,hr,LinearMap.range_zero]
  by_cases h₁ : ∃ z, z≠0 ∧ Q z=0 ∧ Module.finrank ℝ (Q.polarBilin z).range=1
  · obtain ⟨z,hzne,hz,hrank⟩ := h₁
    exact selection_of_rank_one_zero Q hE hF hQ hno hzne hz hrank
  · apply selection_of_rank_two_zeros Q hE hF hQ
    intro z hzne hz
    let W := (Q.polarBilin z).range
    have hle := W.finrank_le
    rw [hF] at hle
    have hn₀ : Module.finrank ℝ W ≠ 0 := by
      intro h
      apply hrad
      exact ⟨z,hzne,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)⟩
    have hn₁ : Module.finrank ℝ W ≠ 1 := fun h ↦ h₁ ⟨z,hzne,hz,h⟩
    have hn₃ : Module.finrank ℝ W ≠ 3 := by
      intro h
      exact hno z hz (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans hF.symm)))
    change Module.finrank ℝ W=2
    omega

end Selection

end Mo511197.Mixed

theorem OMA.solution : type_of% @OMA.S_mo_511197.main :=
  Mo511197.Mixed.bounded_selection
