import OMAStatements.S_mo_157396

namespace TensorLpCounterexample

open OMA.S_mo_157396
open MeasureTheory Set
open scoped TensorProduct RealInnerProductSpace ENNReal

noncomputable abbrev H := Lp ℝ 2 (volume : Measure ℝ)

lemma interval_finite (a b : ℝ) : (volume : Measure ℝ) (Ioc a b) ≠ ∞ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

noncomputable def f₀ : H :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (interval_finite 0 1) 1

noncomputable def f₁ : H :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (1 : ℝ)) (b := 2)) (interval_finite 1 2) 1

lemma f₀_inner : ⟪f₀, f₀⟫ = 1 := by
  rw [f₀, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc
    measurableSet_Ioc (interval_finite 0 1) (interval_finite 0 1), inter_self]
  simp [Measure.real, Real.volume_Ioc]

lemma f₁_inner : ⟪f₁, f₁⟫ = 1 := by
  rw [f₁, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc
    measurableSet_Ioc (interval_finite 1 2) (interval_finite 1 2), inter_self]
  norm_num [Measure.real, Real.volume_Ioc]

lemma f₀_f₁_inner : ⟪f₀, f₁⟫ = 0 := by
  rw [f₀, f₁, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc
    measurableSet_Ioc (interval_finite 0 1) (interval_finite 1 2)]
  have h : Ioc (0 : ℝ) 1 ∩ Ioc 1 2 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.2.1.not_ge hx.1.2
  simp [h]

lemma f₀_norm : ‖f₀‖ = 1 := by
  have h := f₀_inner
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg f₀]

lemma f₁_norm : ‖f₁‖ = 1 := by
  have h := f₁_inner
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg f₁]

noncomputable abbrev E : Submodule ℝ H := Submodule.span ℝ {f₀, f₁}

instance : FiniteDimensional ℝ E :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_singleton f₁ |>.insert f₀)

noncomputable def e₀ : E := ⟨f₀, Submodule.subset_span (by simp)⟩
noncomputable def e₁ : E := ⟨f₁, Submodule.subset_span (by simp)⟩

noncomputable abbrev Algebraic := ⨂[ℝ] i, Factors E H i

noncomputable def pure (x : E) (y : H) : Algebraic :=
  ⨂ₜ[ℝ] i, Bool.rec (motive := Factors E H) x y i

lemma pure_le (x : E) (y : H) : ‖pure x y‖ ≤ ‖x‖ * ‖y‖ := by
  have h := PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℝ)
      (E := Factors E H) (fun i => Bool.rec (motive := Factors E H) x y i)
  rw [Fintype.prod_bool] at h
  exact h.trans_eq (mul_comm ‖y‖ ‖x‖)

noncomputable def asMultilinear (b : E →ₗ[ℝ] H →ₗ[ℝ] ℝ) :
    MultilinearMap ℝ (Factors E H) ℝ where
  toFun m := b (m false) (m true)
  map_update_add' m i x y := by
    cases i <;> simp
  map_update_smul' m i c x := by
    cases i <;> simp

noncomputable def bounded (b : E →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hb : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖) : ContinuousMultilinearMap ℝ (Factors E H) ℝ :=
  (asMultilinear b).mkContinuous 1 (fun m => by
    simpa [asMultilinear, Fintype.prod_bool, mul_comm] using hb (m false) (m true))

lemma lift_le (b : E →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hb : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖) (z : Algebraic) :
    ‖PiTensorProduct.lift (asMultilinear b) z‖ ≤ ‖z‖ := by
  have h := PiTensorProduct.norm_eval_le_projectiveSeminorm (bounded b hb) z
  have hn : ‖bounded b hb‖ ≤ 1 := by
    apply (bounded b hb).opNorm_le_bound zero_le_one
    intro m
    simpa [bounded, asMultilinear, Fintype.prod_bool, mul_comm] using hb (m false) (m true)
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg z))

lemma lift_pure (b : E →ₗ[ℝ] H →ₗ[ℝ] ℝ) (x : E) (y : H) :
    PiTensorProduct.lift (asMultilinear b) (pure x y) = b x y := by
  simp [pure, asMultilinear]

noncomputable def pairing : E →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪(x : H), y⟫)
    (fun x y z => by simp [inner_add_left])
    (fun c x y => by simp [real_inner_smul_left])
    (fun x y z => by simp [inner_add_right])
    (fun c x y => by simp [real_inner_smul_right])

lemma pairing_le (x : E) (y : H) : ‖pairing x y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_inner_le_norm (𝕜 := ℝ) (x : H) y

noncomputable def firstPairing : E →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪(x : H), f₀⟫ * ⟪f₀, y⟫)
    (fun x y z => by simp [inner_add_left, add_mul])
    (fun c x y => by simp [real_inner_smul_left, mul_assoc])
    (fun x y z => by simp [inner_add_right, mul_add])
    (fun c x y => by simp [real_inner_smul_right]; ring)

lemma firstPairing_le (x : E) (y : H) : ‖firstPairing x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖⟪(x : H), f₀⟫ * ⟪f₀, y⟫‖ ≤ ‖(x : H)‖ * ‖y‖
  rw [norm_mul]
  have h₁ := norm_inner_le_norm (𝕜 := ℝ) (x : H) f₀
  have h₂ := norm_inner_le_norm (𝕜 := ℝ) f₀ y
  rw [f₀_norm, mul_one] at h₁
  rw [f₀_norm, one_mul] at h₂
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)

noncomputable def u : Algebraic := pure e₀ f₀
noncomputable def v : Algebraic := pure e₁ f₁

lemma u_le : ‖u‖ ≤ 1 := by
  have h : ‖e₀‖ = 1 := f₀_norm
  simpa [u, h, f₀_norm] using pure_le e₀ f₀

lemma v_le : ‖v‖ ≤ 1 := by
  have h : ‖e₁‖ = 1 := f₁_norm
  simpa [v, h, f₁_norm] using pure_le e₁ f₁

lemma sum_ge : 2 ≤ ‖u + v‖ := by
  have h := lift_le pairing pairing_le (u + v)
  have hnum : |(1 : ℝ) + 1| = 2 := by norm_num
  simpa [u, v, map_add, lift_pure, pairing, e₀, e₁, f₀_inner, f₁_inner, f₀_norm, f₁_norm, hnum]
    using h

lemma sub_ge : 1 ≤ ‖u - v‖ := by
  have h := lift_le firstPairing firstPairing_le (u - v)
  simpa [u, v, map_sub, lift_pure, firstPairing, e₀, e₁, f₀_inner, f₀_f₁_inner, f₀_norm] using h

lemma midpoints_eq {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {a b c d : K} (hab : dist a b = 2) (hac : dist a c ≤ 1) (hcb : dist c b ≤ 1)
    (had : dist a d ≤ 1) (hdb : dist d b ≤ 1) : c = d := by
  have mid (z : K) (haz : dist a z ≤ 1) (hzb : dist z b ≤ 1) :
      z + z = a + b := by
    have h := parallelogram_law_with_norm ℝ (z - a) (b - z)
    have hsum : z - a + (b - z) = b - a := by abel
    have hza : ‖z - a‖ = dist a z := by rw [← dist_eq_norm, dist_comm]
    have hzb' : ‖b - z‖ = dist z b := by rw [← dist_eq_norm, dist_comm]
    rw [hsum, ← dist_eq_norm b a, dist_comm b a, hab, hza, hzb'] at h
    have hnorm : ‖z - a - (b - z)‖ = 0 := by
      have hz₁ : dist a z ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ (dist_nonneg : 0 ≤ dist a z) zero_le_one).2 haz
      have hz₂ : dist z b ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ (dist_nonneg : 0 ≤ dist z b) zero_le_one).2 hzb
      nlinarith [norm_nonneg (z - a - (b - z))]
    calc
      z + z = (z - a - (b - z)) + (a + b) := by abel
      _ = a + b := by rw [norm_eq_zero.mp hnorm, zero_add]
  apply smul_right_injective K (by norm_num : (2 : ℝ) ≠ 0)
  simpa only [two_smul] using (mid c hac hcb).trans (mid d had hdb).symm

lemma impossible (p : ℝ≥0∞) (hp : 1 ≤ p) (h₂ : p = 2)
    (hex : letI : Fact (1 ≤ p) := ⟨hp⟩
      Nonempty (ProjectiveTensor E (Lp ℝ p (volume : Measure ℝ))
        ≃ᵢ Lp E p (volume : Measure ℝ))) : False := by
  subst p
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨hp⟩
  obtain ⟨f⟩ := hex
  let g : Algebraic → Lp E 2 (volume : Measure ℝ) := fun x => f (x : ProjectiveTensor E H)
  have hd (x y : Algebraic) : dist (g x) (g y) = ‖x - y‖ := by
    change dist (f (x : ProjectiveTensor E H)) (f (y : ProjectiveTensor E H)) = _
    exact (f.isometry.dist_eq _ _).trans
      ((UniformSpace.Completion.dist_eq x y).trans (dist_eq_norm x y))
  have hn (x : Algebraic) : ‖-x‖ = ‖x‖ := norm_neg x
  have hz (x : Algebraic) : dist (g 0) (g x) = ‖x‖ := by
    rw [hd, zero_sub, hn]
  have hsum : dist (g 0) (g (u + v)) = 2 := by
    rw [hz]
    linarith [sum_ge, norm_add_le u v, u_le, v_le]
  have hmid : g u = g v := by
    apply midpoints_eq hsum
    · exact (hz u).le.trans u_le
    · rw [hd, show u - (u + v) = -v by abel, hn]
      exact v_le
    · exact (hz v).le.trans v_le
    · rw [hd, show v - (u + v) = -u by abel, hn]
      exact u_le
  have he := hd u v
  rw [hmid] at he
  have hs : dist (g v) (g v) = 0 := dist_self (g v)
  linarith [hs.symm.trans he, sub_ge]

lemma refute : ¬ (type_of% @OMA.S_mo_157396.main) := by
  intro h
  exact impossible (ENNReal.ofReal 2) (ENNReal.one_le_ofReal.mpr (by norm_num))
    (by norm_num) (h E 2 (by norm_num))

end TensorLpCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157396.main) :=
  TensorLpCounterexample.refute
