import OMAReductions.R_mo_104645_R1
import Mathlib

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix OMA.S_mo_104645

namespace OMA.MatrixPolynomialExistence

open Set Metric MeasureTheory Filter Topology Function
open scoped NNReal RealInnerProductSpace

private abbrev Eucl (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The integral of `det (I + t A(x))` is polynomial in `t`. -/
private theorem determinant_integral_polynomial {m : ℕ}
    (A : Eucl m → Eucl m →L[ℝ] Eucl m) {K s : Set (Eucl m)}
    (hK : IsCompact K) (hsub : s ⊆ K) (hA : ContinuousOn A K) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t =
      ∫ x in s, (ContinuousLinearMap.id ℝ (Eucl m) + t • A x).det := by
  classical
  let B := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let M (x : Eucl m) := LinearMap.toMatrix B B (A x : Eucl m →ₗ[ℝ] Eucl m)
  let P (x : Eucl m) : Polynomial ℝ :=
    (1 + (Polynomial.X : Polynomial ℝ) • (M x).map Polynomial.C).det
  have hcM : ContinuousOn M K := by
    let forget : (Eucl m →L[ℝ] Eucl m) →ₗ[ℝ] (Eucl m →ₗ[ℝ] Eucl m) :=
      { toFun := fun f => (f : Eucl m →ₗ[ℝ] Eucl m)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L : (Eucl m →L[ℝ] Eucl m) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      (LinearMap.toMatrix B B).toLinearMap.comp forget
    exact L.continuous_of_finiteDimensional.comp_continuousOn hA
  have coeff (k : ℕ) : ContinuousOn (fun x => (P x).coeff k) K := by
    simp only [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    apply continuousOn_finsetSum
    intro I _
    exact (by fun_prop : Continuous (fun Z : Matrix (Fin m) (Fin m) ℝ =>
      (Z.submatrix (Subtype.val : I → Fin m) (Subtype.val : I → Fin m)).det)).comp_continuousOn hcM
  have degree (x : Eucl m) : (P x).natDegree < m + 1 := by
    apply Nat.lt_succ_of_le
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hempty : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hk)
    simp [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, hempty]
  have eval (t : ℝ) (x : Eucl m) :
      (P x).eval t = (ContinuousLinearMap.id ℝ (Eucl m) + t • A x).det := by
    rw [← Polynomial.coe_evalRingHom]
    dsimp only [P]
    rw [RingHom.map_det]
    change _ = LinearMap.det (1 + t • (A x : Eucl m →ₗ[ℝ] Eucl m))
    rw [← LinearMap.det_toMatrix B]
    simp only [map_add, map_smul, LinearMap.toMatrix_one]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> exact mul_comm _ _
  refine ⟨∑ k ∈ Finset.range (m + 1),
    Polynomial.C (∫ x in s, (P x).coeff k) * Polynomial.X ^ k, fun t => ?_⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [← eval, Polynomial.eval_eq_sum_range' (degree _) t]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · intro k _
    apply Integrable.mul_const
    exact (ContinuousOn.integrableOn_compact hK (coeff k)).mono_set hsub

private theorem extend_zero_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {L : ℝ≥0} (hg : LipschitzOnWith L g (closedBall 0 1))
    (hzero : ∀ x, ‖x‖ = 1 → g x = 0) :
    ∃ f : E → E, LipschitzWith (2 * L) f ∧
      EqOn f g (closedBall 0 1) ∧ ∀ x, x ∉ ball 0 1 → f x = 0 := by
  classical
  let f (x : E) := if x ∈ closedBall (0 : E) 1 then g x else 0
  have same : EqOn f g (closedBall 0 1) := fun x hx => if_pos hx
  have outside : ∀ x, x ∉ ball (0 : E) 1 → f x = 0 := by
    intro x hx
    by_cases h : x ∈ closedBall (0 : E) 1
    · rw [same h]
      apply hzero
      simp only [mem_ball, mem_closedBall, dist_zero_right, not_lt] at *
      exact le_antisymm h hx
    · exact if_neg h
  have cross (x y : E) (hx : x ∈ closedBall (0 : E) 1)
      (hy : y ∉ closedBall (0 : E) 1) :
      dist (f x) (f y) ≤ ((2 * L : ℝ≥0) : ℝ) * dist x y := by
    have hy' : 1 < ‖y‖ := by simpa [not_le] using hy
    have hp : 0 < ‖y‖ := by linarith
    let z : E := ‖y‖⁻¹ • y
    have hz : ‖z‖ = 1 := by
      rw [show z = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hyz : dist y z = ‖y‖ - 1 := by
      rw [dist_eq_norm, show y - z = (1 - ‖y‖⁻¹) • y by simp [z, sub_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy'.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
    have hnormx : ‖x‖ ≤ 1 := by simpa using hx
    have hd : dist y z ≤ dist x y := by
      rw [hyz, dist_comm x y, dist_eq_norm]
      linarith only [norm_sub_norm_le y x, hnormx]
    have hz' : z ∈ closedBall (0 : E) 1 := by simp [hz]
    rw [same hx, show f y = 0 from if_neg hy, ← hzero z hz]
    calc
      _ ≤ (L : ℝ) * dist x z := hg.dist_le_mul x hx z hz'
      _ ≤ _ := by
        push_cast
        rw [mul_comm (2 : ℝ) (L : ℝ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ L.2
        linarith only [dist_triangle x y z, hd]
  refine ⟨f, LipschitzWith.of_dist_le_mul fun x y => ?_, same, outside⟩
  by_cases hx : x ∈ closedBall (0 : E) 1
  · by_cases hy : y ∈ closedBall (0 : E) 1
    · rw [same hx, same hy]
      exact (hg.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (by push_cast; linarith only [L.2]) dist_nonneg)
    · exact cross x y hx hy
  · by_cases hy : y ∈ closedBall (0 : E) 1
    · simpa only [dist_comm] using cross y x hy hx
    · simp only [f, if_neg hx, if_neg hy, dist_self]
      positivity

set_option maxHeartbeats 1500000 in
/-- N. V. Krylov's change-of-variables argument for the impossibility of a smooth
retraction of the closed unit ball onto its sphere. -/
private theorem no_smooth_retraction {m : ℕ} (r : Eucl m → Eucl m)
    (hr : ∀ x ∈ closedBall (0 : Eucl m) 1, ContDiffAt ℝ 1 r x)
    (hnorm : ∀ x ∈ closedBall (0 : Eucl m) 1, ‖r x‖ = 1)
    (hfix : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  let E := Eucl m
  let K := closedBall (0 : E) 1
  let s := ball (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs : MeasurableSet s := isOpen_ball.measurableSet
  have hsub : s ⊆ K := ball_subset_closedBall
  have zero_mem : (0 : E) ∈ K := by simp [K]
  have : Nontrivial E := nontrivial_of_ne (r 0) 0 (by
    intro he
    simpa [he] using hnorm 0 zero_mem)
  let g (x : E) := r x - x
  have hg (x : E) (hx : x ∈ K) : ContDiffAt ℝ 1 g x :=
    (hr x hx).sub contDiffAt_id
  obtain ⟨L, hL⟩ :=
    ContDiffOn.exists_lipschitzOnWith (fun x hx => (hg x hx).contDiffWithinAt)
      one_ne_zero (convex_closedBall (0 : E) 1) hK
  obtain ⟨f, hf, heq, hzero⟩ := extend_zero_ball hL (fun x hx => by simp [g, hfix x hx])
  let A := fderiv ℝ g
  let J := ContinuousLinearMap.id ℝ E
  have hA (x : E) (hx : x ∈ K) : ContinuousAt A x :=
    (hg x hx).continuousAt_fderiv one_ne_zero
  obtain ⟨p, hp⟩ := determinant_integral_polynomial A hK hsub
    (fun x hx => (hA x hx).continuousWithinAt)
  have hdet : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < (J + t • A x).det := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hc : ContinuousAt (fun z : ℝ × E => (J + z.1 • A z.2).det) (0, x) := by
      exact ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_const.add (continuousAt_fst.smul ((hA x hx).comp continuousAt_snd)))
    exact continuousAt_const.eventually_lt hc (by simp [J, ContinuousLinearMap.det])
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * ((2 * L : ℝ≥0) : ℝ) < 1 := by
    apply (show ContinuousAt (fun t : ℝ => ‖t‖ * ((2 * L : ℝ≥0) : ℝ)) 0 by fun_prop).eventually_lt
      continuousAt_const
    simp
  have hvolume : ∀ᶠ t : ℝ in 𝓝 0, p.eval t = (volume : Measure E).real s := by
    filter_upwards [hdet, hsmall] with t ht ht'
    let φ (x : E) := x + t • f x
    let C : ℝ≥0 := ‖t‖₊ * (2 * L)
    let e := ContinuousLinearEquiv.refl ℝ E
    have hC : C < 1 := ht'
    have happrox : ApproximatesLinearOn φ (e : E →L[ℝ] E) univ C := by
      intro x _ y _
      change ‖x + t • f x - (y + t • f y) - (x - y)‖ ≤ (C : ℝ) * ‖x - y‖
      rw [show x + t • f x - (y + t • f y) - (x - y) = t • (f x - f y) by rw [smul_sub]; abel,
        norm_smul]
      simpa only [C, NNReal.coe_mul, coe_nnnorm, mul_assoc] using
        mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hf x y) (norm_nonneg t)
    have hthreshold : C < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
      change C < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rwa [ContinuousLinearMap.nnnorm_id, inv_one]
    have hinj : Injective φ := Set.injOn_univ.mp (happrox.injOn (Or.inr hthreshold))
    have hsurj : Surjective φ := happrox.surjective (Or.inr hthreshold)
    have hφout (x : E) (hx : x ∉ s) : φ x = x := by simp [φ, hzero x hx]
    have image : φ '' s = s := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        by_contra hb
        have he : φ x = x := hinj (hφout (φ x) hb)
        exact hb (by rwa [he])
      · intro x hx
        obtain ⟨y, hy⟩ := hsurj x
        refine ⟨y, ?_, hy⟩
        by_contra hb
        rw [hφout y hb] at hy
        exact hb (hy ▸ hx)
    have hder (x : E) (hx : x ∈ s) : HasFDerivWithinAt φ (J + t • A x) s x := by
      apply HasFDerivAt.hasFDerivWithinAt
      apply ((hasFDerivAt_id x).add
        (((hg x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [φ, heq (hsub hy), id_eq, Pi.smul_apply, Pi.add_apply]
    have hchange :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hs hder hinj.injOn
        (fun _ : E => (1 : ℝ))
    rw [image] at hchange
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at hchange
    rw [hp t, hchange]
    exact setIntegral_congr_fun hs fun x hx => (abs_of_pos (ht x (hsub hx))).symm
  obtain ⟨ε, hε, hεvol⟩ := Metric.eventually_nhds_iff_ball.mp hvolume
  -- The change-of-variables identity near zero determines the whole polynomial.
  have poly : p = Polynomial.C ((volume : Measure E).real s) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite hε).mono fun t ht => ?_
    change p.eval t = (Polynomial.C ((volume : Measure E).real s)).eval t
    rw [Polynomial.eval_C]
    exact hεvol t (by simpa [mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2)
  have hsing (x : E) (hx : x ∈ s) : (J + (1 : ℝ) • A x).det = 0 := by
    have dr := ((hr x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hder : J + (1 : ℝ) • A x = fderiv ℝ r x := by
      have h := (dr.sub (hasFDerivAt_id x)).fderiv
      rw [one_smul, show A x = fderiv ℝ r x - J from h]
      abel
    rw [hder]
    have hfconst : (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 x] fun y => ‖r y‖ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp [hnorm y (hsub hy)]
    have hz := (dr.norm_sq.congr_of_eventuallyEq hfconst).unique
      (hasFDerivAt_const (1 : ℝ) x)
    change LinearMap.det (fderiv ℝ r x : E →ₗ[ℝ] E) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    simp only [ne_eq, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj (r x)
    have he := congrArg (fun l : E →L[ℝ] ℝ => l v) hz
    change (fderiv ℝ r x) v = r x at hv
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv,
      hnorm x (hsub hx)] at he
  have hzero' : p.eval 1 = 0 := by
    rw [hp]
    calc
      _ = ∫ _ in s, (0 : ℝ) := setIntegral_congr_fun hs hsing
      _ = 0 := integral_zero _ _
  rw [poly, Polynomial.eval_C] at hzero'
  exact (ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume (0 : E) zero_lt_one))
    measure_ball_lt_top.ne).ne' hzero'

set_option maxHeartbeats 1500000 in
private theorem fixedPoint_unit_ball {m : ℕ} (f : Eucl m → Eucl m) (hf : Continuous f)
    (hbound : ∀ x ∈ closedBall (0 : Eucl m) 1, ‖f x‖ ≤ 1) :
    ∃ x, f x = x := by
  by_contra! hn
  let E := Eucl m
  let K := closedBall (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hnK : K.Nonempty := ⟨0, by simp [K]⟩
  have cd : Continuous (fun x => dist (f x) x) := hf.dist continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hnK cd.continuousOn
  let δ := dist (f x₀) x₀
  have hδ : 0 < δ := dist_pos.mpr (hn x₀)
  let ε := min (δ / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε₁ : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  let f₀ (x : E) := (1 - ε) • f x
  have hf₀ : Continuous f₀ := by unfold f₀; fun_prop
  obtain ⟨g, hg, hclose, _⟩ := hf₀.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const (fun _ => by positivity)
  have hgNorm (x : E) (hx : x ∈ K) : ‖g x‖ ≤ 1 - ε / 2 := by
    have d := (hclose x).le
    rw [dist_eq_norm] at d
    have hfx : ‖f₀ x‖ ≤ 1 - ε := by
      rw [show ‖f₀ x‖ = (1 - ε) * ‖f x‖ by
        simp only [f₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound x hx) (by linarith : 0 ≤ 1 - ε)
    calc
      ‖g x‖ = ‖g x - f₀ x + f₀ x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - f₀ x‖ + ‖f₀ x‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [d, hfx]
  have hgNe (x : E) (hx : x ∈ K) : g x ≠ x := by
    have step : dist (f₀ x) (f x) ≤ ε := by
      rw [dist_eq_norm, show f₀ x - f x = (-ε) • f x by
        change (1 - ε) • f x - f x = (-ε) • f x
        rw [sub_smul, one_smul, neg_smul]
        abel, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hε]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound x hx) hε.le
    have close := dist_triangle (g x) (f₀ x) (f x)
    intro eq
    rw [eq, dist_comm x (f x)] at close
    have hcl := hclose x
    rw [eq] at hcl
    have hle : δ ≤ dist (f x) x := hmin hx
    linarith only [hcl, step, close, hle, hεδ, hδ]
  let bump : ContDiffBump (0 : E) := ⟨1 - ε / 2, 1, by linarith, by linarith⟩
  let v (x : E) := x - bump x • g x
  have hv : ContDiff ℝ 1 v := contDiff_id.sub (bump.contDiff.smul hg)
  have hne (x : E) (hx : x ∈ K) : v x ≠ 0 := by
    by_cases h : x ∈ closedBall (0 : E) bump.rIn
    · change x - bump x • g x ≠ 0
      rw [bump.one_of_mem_closedBall h, one_smul]
      exact sub_ne_zero.mpr (hgNe x hx).symm
    · have hlt : 1 - ε / 2 < ‖x‖ := by simpa [bump, not_le] using h
      have hb : ‖bump x • g x‖ ≤ 1 - ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
        calc
          _ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right bump.le_one (norm_nonneg _)
          _ ≤ _ := by simpa using hgNorm x hx
      exact sub_ne_zero.mpr fun eq => (hlt.not_ge (eq ▸ hb))
  let r (x : E) := ‖v x‖⁻¹ • v x
  apply no_smooth_retraction r
  · intro x hx
    exact (((contDiffAt_norm ℝ (hne x hx)).comp x hv.contDiffAt).inv
      (norm_ne_zero_iff.mpr (hne x hx))).smul hv.contDiffAt
  · intro x hx
    have hp := norm_pos_iff.mpr (hne x hx)
    simp only [r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  · intro x hx
    have hz : bump x = 0 := bump.zero_of_le_dist (by simp [bump, hx])
    simp [r, v, hz, hx]

private theorem fixedPoint_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E → E) (hf : Continuous f)
    (b : ℝ) (hb : ∀ x, ‖f x‖ ≤ b) : ∃ x, f x = x := by
  let F := Eucl (Module.finrank ℝ E)
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F, finrank_euclideanSpace])
  let L : E →L[ℝ] F := e
  let B : ℝ := max 1 (‖L‖ * b)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let g (x : F) : F := B⁻¹ • e (f (e.symm (B • x)))
  have hg : Continuous g := by unfold g; fun_prop
  have hgNorm (x : F) : ‖g x‖ ≤ 1 := by
    rw [show ‖g x‖ = B⁻¹ * ‖e (f (e.symm (B • x)))‖ by
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]]
    calc
      _ ≤ B⁻¹ * (‖L‖ * ‖f (e.symm (B • x))‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) (inv_nonneg.mpr hB.le)
      _ ≤ B⁻¹ * B := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) (inv_nonneg.mpr hB.le)
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg L)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  obtain ⟨x, hx⟩ := fixedPoint_unit_ball g hg (fun x _ => hgNorm x)
  refine ⟨e.symm (B • x), e.injective ?_⟩
  calc
    _ = B • g x := by rw [show g x = _ from rfl, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
    _ = _ := by rw [hx, e.apply_symm_apply]

private theorem hermitian_polynomial {d n : ℕ} (C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    {X : Matrix (Fin d) (Fin d) ℝ} (hC : ∀ i, (C i).IsHermitian)
    (hX : X.IsHermitian) : (G C X).IsHermitian := by
  change star (G C X) = G C X
  have hx : star X = X := hX.eq
  have hc : ∀ i, star (C i) = C i := fun i => (hC i).eq
  simp only [G, star_sub, star_pow, hx, star_sum, star_add, star_mul, hc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

private theorem polynomial_at_diagonal {d n : ℕ}
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) :
    G C (diagonal x) j j = x j ^ n - ∑ i : Fin n, 2 * C i j j * x j ^ i.val := by
  simp only [G, Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_pow,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Pi.pow_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem scalar_at_upper {n : ℕ} (c m : Fin n → ℝ)
    (hc : ∀ i, c i ≤ m i) (hm : ∀ i, 0 ≤ m i)
    {b : ℝ} (hb : 1 ≤ b) (hbig : (∑ i, 2 * m i) < b) :
    0 < b ^ n - ∑ i : Fin n, 2 * c i * b ^ i.val := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have each (i : Fin n) : 2 * c i * b ^ i.val ≤ 2 * m i * b ^ (n - 1) := by
    calc
      _ ≤ 2 * m i * b ^ i.val := by gcongr; exact hc i
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by have := i.isLt; omega))
        (mul_nonneg (by norm_num) (hm i))
  have both := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  rw [← Finset.sum_mul] at both
  by_cases hn : n = 0
  · subst n
    simp
  have hp : b ^ n = b ^ (n - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have strict := mul_lt_mul_of_pos_right hbig (pow_pos hbp (n - 1))
  rw [hp]
  linarith only [both, strict]

set_option maxHeartbeats 1500000 in
private theorem exists_root {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ) (hC : ∀ i, (C i).PosDef) :
    ∃ X, X.PosDef ∧ G C X = 0 := by
  classical
  let M := Matrix (Fin d) (Fin d) ℝ
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let b : ℝ := 1 + ∑ i, 2 * ‖C i‖
  have hb₁ : 1 ≤ b := by
    have hs : 0 ≤ ∑ i, 2 * ‖C i‖ := Finset.sum_nonneg fun i _ => by positivity
    dsimp [b]
    linarith
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  let clip (t : ℝ) := max 0 (min b t)
  let sym (X : M) : M := (1 / 2 : ℝ) • (X + star X)
  have hsym (X : M) : (sym X).IsHermitian := by
    have h : IsSelfAdjoint (X + star X) := IsSelfAdjoint.add_star_self X
    change star ((1 / 2 : ℝ) • (X + star X)) = _
    rw [star_smul, star_trivial, h.star_eq]
  have sym_eq {X : M} (hX : X.IsHermitian) : sym X = X := by
    change (1 / 2 : ℝ) • (X + star X) = X
    rw [show star X = X from hX.eq, ← two_smul ℝ X, smul_smul]
    norm_num
  let Y (X : M) := sym X - G C (sym X)
  have hY (X : M) : (Y X).IsHermitian :=
    (hsym X).sub (hermitian_polynomial C (fun i => (hC i).isHermitian) (hsym X))
  let F (X : M) : M := cfc clip (Y X)
  have hF : Continuous F := by
    have cy : Continuous Y := by unfold Y sym G; fun_prop
    exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) clip
      (Filter.univ_mem) cy (fun X => (hY X).isSelfAdjoint)
      (by dsimp [clip]; fun_prop)
  have hbound (X : M) : ‖F X‖ ≤ b := by
    apply norm_cfc_le hb.le
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hb.le (min_le_left _ _)
  obtain ⟨X, hXfix⟩ := fixedPoint_of_bounded F hF b hbound
  have hX : X.IsHermitian := hXfix ▸ cfc_predicate clip (Y X)
  -- The clipping and its argument are diagonal in the same orthonormal basis.
  let U := (hY X).eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℝ M (star U)
  let S := Unitary.conjStarAlgAut ℝ M U
  have inverse (A : M) : T (S A) = A := by
    change (Unitary.conjStarAlgAut ℝ M (star U)) (S A) = A
    rw [← Unitary.conjStarAlgAut_symm]
    exact S.symm_apply_apply A
  let y := (hY X).eigenvalues
  let x (j : Fin d) := clip (y j)
  have TY : T (Y X) = diagonal y := (hY X).conjStarAlgAut_star_eigenvectorUnitary
  have TX : T X = diagonal x := by
    rw [← hXfix]
    change T (cfc clip (Y X)) = _
    rw [(hY X).cfc_eq]
    exact inverse _
  let D (i : Fin n) := T (C i)
  have TD (i : Fin n) : (D i).PosDef := by
    change (T (C i)).PosDef
    rw [show T (C i) = _ from Unitary.conjStarAlgAut_star_apply U (C i)]
    exact (Units.isUnit (Unitary.toUnits U)).posDef_star_left_conjugate_iff.mpr (hC i)
  have transform : T (G C X) = G D (diagonal x) := by
    simp only [G, map_sub, map_pow, map_sum, map_mul, map_add, TX, D]
  have equation : diagonal x - G D (diagonal x) = diagonal y := by
    rw [← transform, ← TX, ← map_sub, ← TY]
    simp only [Y, sym_eq hX]
  have entry (j : Fin d) :
      x j - (x j ^ n - ∑ i : Fin n, 2 * D i j j * x j ^ i.val) = y j := by
    have h := congrArg (fun A : M => A j j) equation
    simpa [Matrix.sub_apply, polynomial_at_diagonal] using h
  have upper (i : Fin n) (j : Fin d) : D i j j ≤ ‖C i‖ := by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (D i)
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
    have hentry : (WithLp.ofLp (L e)) j = D i j j := by
      simp [L, e, EuclideanSpace.single, Matrix.mulVec, dotProduct]
    have hnorm : ‖D i‖ = ‖C i‖ := by
      dsimp only [D, T]
      rw [Unitary.conjStarAlgAut_star_apply, CStarRing.norm_mul_coe_unitary,
        ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
    calc
      _ ≤ ‖D i j j‖ := le_abs_self _
      _ ≤ ‖L e‖ := by
        rw [← hentry]
        exact PiLp.norm_apply_le _ _
      _ ≤ ‖C i‖ := by
        have hL : ‖L‖ = ‖C i‖ := hnorm
        simpa only [he, hL, mul_one] using L.le_opNorm e
  have interior (j : Fin d) : 0 < x j ∧ x j < b := by
    have hx0 : 0 ≤ x j := le_max_left _ _
    have hxb : x j ≤ b := max_le hb.le (min_le_left _ _)
    constructor
    · refine lt_of_le_of_ne hx0 ?_
      intro hz
      have hy : y j ≤ 0 := by
        by_contra! h
        have : 0 < min b (y j) := lt_min hb h
        exact this.not_ge (show min b (y j) ≤ 0 from hz ▸ le_max_right 0 (min b (y j)))
      let k : Fin n := ⟨0, hn⟩
      have term (i : Fin n) : 0 ≤ 2 * D i j j * (0 : ℝ) ^ i.val :=
        mul_nonneg (by linarith only [(TD i).diag_pos (i := j)]) (pow_nonneg (by norm_num) _)
      have hs := Finset.single_le_sum (fun i _ => term i) (Finset.mem_univ k)
      have hk : 0 < 2 * D k j j * (0 : ℝ) ^ k.val := by
        change 0 < 2 * D k j j * (0 : ℝ) ^ 0
        simp only [pow_zero, mul_one]
        linarith only [(TD k).diag_pos (i := j)]
      have h := entry j
      rw [← hz, zero_pow hn.ne'] at h
      linarith only [hy, hs, hk, h]
    · refine lt_of_le_of_ne hxb ?_
      intro he
      have hy : b ≤ y j := by
        by_contra! h
        have : x j < b := max_lt hb (min_lt_of_right_lt h)
        exact this.ne he
      have h := entry j
      rw [he] at h
      have big := scalar_at_upper (fun i => D i j j) (fun i => ‖C i‖)
        (fun i => upper i j) (fun i => norm_nonneg _) hb₁ (by dsimp [b]; linarith)
      linarith only [h, hy, big]
  have xy : x = y := by
    funext j
    have hi := interior j
    by_cases h0 : y j ≤ 0
    · have h : x j = 0 := max_eq_left ((min_le_right b (y j)).trans h0)
      exact (hi.1.ne' h).elim
    by_cases h1 : b ≤ y j
    · have h : x j = b := by simp [x, clip, min_eq_left h1, max_eq_right hb.le]
      exact (hi.2.ne h).elim
    change max 0 (min b (y j)) = y j
    rw [min_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
  refine ⟨X, ?_, ?_⟩
  · have hp : (T X).PosDef := TX ▸ (Matrix.posDef_diagonal_iff.mpr fun j => (interior j).1)
    change (Unitary.conjStarAlgAut ℝ M (star U) X).PosDef at hp
    rw [Unitary.conjStarAlgAut_star_apply] at hp
    exact (Units.isUnit (Unitary.toUnits U)).posDef_star_left_conjugate_iff.mp hp
  · apply T.injective
    change T (G C X) = T 0
    rw [map_zero, transform]
    rw [← xy, sub_eq_self] at equation
    exact equation

end OMA.MatrixPolynomialExistence

theorem OMA.solution : OMA.R_mo_104645_R1.H1 := by
  intro d n hd hn C hC _
  exact OMA.MatrixPolynomialExistence.exists_root hd (by omega) C hC
