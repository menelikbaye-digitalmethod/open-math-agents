import OMAStatements.S_mo_259420

/-!
Proof of MathOverflow #259420: completeness of the `L^p` space `ℒ^p(M, k)` of measurable
`k`-tensors on any (not necessarily compact) Riemannian manifold `(M, g)` for all `1 ≤ p < ∞`.

Proof outline:
1. Establish a fiberwise linear isometry from `k`-tensors at `x ∈ M` to
   `EuclideanSpace ℝ (Fin k → Fin m)` via `stdOrthonormalBasis`, giving the triangle inequality,
   coordinate-wise convergence, and fiberwise completeness.
2. In every chart `φ`, show that `metricMatrix φ x = Cᵀ * C` has strictly positive determinant and
   continuous inverse, and that `|T(x)|² = ∑_{i, j} T_i T_j ∏_r (g⁻¹)_{i_r j_r}`.
3. Using the Riemannian volume formula, deduce mutual absolute continuity of `μ` and Lebesgue
   measure on every chart `φ`, hence `AEMeasurable (tensorNorm T) μ` via a countable subcover of
   charts (second-countability of `M`), and preservation of `IsMeasurableTensor` under `μ`-a.e.
   fiberwise limits.
4. Run the Riesz-Fischer argument: extract a subsequence with `‖T_{n_{m+1}} - T_{n_m}‖_p ≤ 2⁻ᵐ`,
   apply Minkowski (`ENNReal.lintegral_Lp_add_le`) and monotone convergence (`lintegral_iSup'`) to
   get `μ`-a.e. summability of `|T_{n_{m+1}}(x) - T_{n_m}(x)|`, take the fiberwise limit `T_lim`
   outside the null set `N`, verify `IsMeasurableTensor T_lim`, and apply Fatou's lemma
   (`lintegral_liminf_le'`) to obtain `‖T_n - T_lim‖_p → 0` and `MemTensorLp μ p T_lim`.
-/

namespace MO259420

open OMA.S_mo_259420 MeasureTheory Filter Manifold Bundle Set
open scoped ENNReal ContDiff Topology Bundle Matrix
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev I (d : ℕ) := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
variable {d k : ℕ} {M : Type}
  [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace (E d) M]
  [IsManifold (I d) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace (I d) x)]
  [IsContinuousRiemannianBundle (E d) (fun x : M => TangentSpace (I d) x)]

section Fiberwise

private lemma q23
    (x : M) :
    Module.finrank ℝ (TangentSpace (I d) x) = d := by
  change Module.finrank ℝ (E d) = d
  simp


private noncomputable def q24 (k : ℕ) (x : M) :
    MultilinearMap ℝ (fun _ : Fin k => TangentSpace (I d) x) ℝ ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x))) :=
  letI : FiniteDimensional ℝ (TangentSpace (I d) x) :=
    inferInstanceAs (FiniteDimensional ℝ (E d))
  let e := stdOrthonormalBasis ℝ (TangentSpace (I d) x)
  { toFun := fun S => WithLp.toLp 2 (fun idx => S (fun r => e (idx r)))
    map_add' := fun S₁ S₂ => by ext idx; simp
    map_smul' := fun c S => by ext idx; simp
    invFun := fun c =>
      { toFun := fun w =>
          ∑ idx : Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x)),
            c idx * ∏ r : Fin k, inner ℝ (e (idx r)) (w r)
        map_update_add' := fun w r u v => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [← mul_add]
          congr 1
          have h1 : ∀ a : TangentSpace (I d) x,
              (∏ s : Fin k, inner ℝ (e (idx s)) (Function.update w r a s)) =
                inner ℝ (e (idx r)) a *
                  ∏ s ∈ Finset.univ.erase r, inner ℝ (e (idx s)) (w s) := by
            intro a
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
            simp only [Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun s hs => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
          rw [h1 (u + v), h1 u, h1 v, inner_add_right, add_mul]
        map_update_smul' := fun w r a v => by
          rw [smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have h1 : ∀ u : TangentSpace (I d) x,
              (∏ s : Fin k, inner ℝ (e (idx s)) (Function.update w r u s)) =
                inner ℝ (e (idx r)) u *
                  ∏ s ∈ Finset.univ.erase r, inner ℝ (e (idx s)) (w s) := by
            intro u
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
            simp only [Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun s hs => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
          rw [h1 (a • v), h1 v, inner_smul_right]
          ring }
    left_inv := fun S => by
      ext w
      have hw : w = fun r => ∑ a, inner ℝ (e a) (w r) • e a := by
        funext r
        exact (e.sum_repr' (w r)).symm
      conv_rhs => rw [hw]
      rw [S.map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [S.map_smul_univ]
      simp [smul_eq_mul, mul_comm]
    right_inv := fun c => by
      ext jdx
      simp only [MultilinearMap.coe_mk]
      have hprod : ∀ idx : Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x)),
          (∏ r : Fin k, inner ℝ (e (idx r)) (e (jdx r))) = if idx = jdx then 1 else 0 := by
        intro idx
        by_cases h : idx = jdx
        · subst h
          rw [if_pos rfl]
          refine Finset.prod_eq_one fun r _ => ?_
          exact (orthonormal_iff_ite.mp e.orthonormal _ _).trans (if_pos rfl)
        · rw [if_neg h]
          obtain ⟨r, hr⟩ : ∃ r, idx r ≠ jdx r := by
            by_contra hall
            push Not at hall
            exact h (funext hall)
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          exact (orthonormal_iff_ite.mp e.orthonormal _ _).trans (if_neg hr)
      simp [hprod] }

private lemma q12 (T : TensorField d k M) (x : M) :
    tensorNorm T x = ‖q24 k x (T x)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [tensorNorm, q24, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

private lemma q13 (T : TensorField d k M) (x : M) :
    0 ≤ tensorNorm T x := by
  rw [q12]
  exact norm_nonneg _

private lemma q14 (S T : TensorField d k M) (x : M) :
    tensorNorm (S + T) x ≤ tensorNorm S x + tensorNorm T x := by
  simp only [q12, Pi.add_apply, map_add]
  exact norm_add_le _ _

private lemma q15 (S T : TensorField d k M) (x : M) :
    tensorNorm (S - T) x = tensorNorm (T - S) x := by
  simp only [q12, Pi.sub_apply, map_sub]
  exact norm_sub_rev _ _

private lemma q16 (S T U : TensorField d k M) (x : M) :
    tensorNorm (S - U) x ≤ tensorNorm (S - T) x + tensorNorm (T - U) x := by
  simp only [q12, Pi.sub_apply, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private lemma q11 (S : ℕ → TensorField d k M) (x : M)
    (hsum : Summable (fun m => tensorNorm (S (m + 1) - S m) x)) :
    ∃ L : MultilinearMap ℝ (fun _ : Fin k => TangentSpace (I d) x) ℝ,
      Tendsto (fun m => ‖q24 k x (S m x - L)‖) atTop (𝓝 0) ∧
      ∀ w : Fin k → TangentSpace (I d) x, Tendsto (fun m => S m x w) atTop (𝓝 (L w)) := by
  let u : ℕ → EuclideanSpace ℝ (Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x))) :=
    fun m => q24 k x (S m x)
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_summable_dist ?_
    refine hsum.congr fun m => ?_
    rw [dist_eq_norm, ← map_sub, ← Pi.sub_apply, ← q12,
      q15]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨(q24 k x).symm c, ?_, ?_⟩
  · have hnorm : Tendsto (fun m => ‖u m - c‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hc
    refine hnorm.congr fun m => ?_
    simp [u]
  · intro w
    let _ : FiniteDimensional ℝ (TangentSpace (I d) x) :=
      inferInstanceAs (FiniteDimensional ℝ (E d))
    let e := stdOrthonormalBasis ℝ (TangentSpace (I d) x)
    have hval : ∀ m, S m x w =
        ∑ idx : Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x)),
          u m idx * ∏ r : Fin k, inner ℝ (e (idx r)) (w r) := by
      intro m
      have h1 : (q24 k x).symm (u m) w = S m x w := by
        simp [u]
      rw [← h1]
      rfl
    have hlim : (q24 k x).symm c w =
        ∑ idx : Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x)),
          c idx * ∏ r : Fin k, inner ℝ (e (idx r)) (w r) := rfl
    simp_rw [hval, hlim]
    refine tendsto_finsetSum _ fun idx _ => ?_
    have hcoord : Tendsto (fun m => u m idx) atTop (𝓝 (c idx)) :=
      ((EuclideanSpace.proj idx).continuous.tendsto c).comp hc
    exact hcoord.mul_const _

end Fiberwise

section ChartGeometry

private lemma q3
   
   
    (φ : atlas (E d) M) {x : M} (hx : x ∈ φ.1.source) (i : Fin d) :
    coordBasis φ x i =
      (((tangentBundleCore (I d) M).localTriv φ).linearEquivAt ℝ x hx).symm
        (EuclideanSpace.single i (1 : ℝ)) :=
  (((tangentBundleCore (I d) M).localTriv φ).linearEquivAt_symm_apply x hx
    (EuclideanSpace.single i (1 : ℝ))).symm


private lemma q1
    (φ : atlas (E d) M) {x : M} (hx : x ∈ φ.1.source) :
    0 < (metricMatrix φ x).det ∧
    ∀ T : TensorField d k M,
      (tensorNorm T x) ^ 2 =
        ∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
          T x (fun r => coordBasis φ x (idx r)) *
          T x (fun r => coordBasis φ x (jdx r)) *
          ∏ r : Fin k, (metricMatrix φ x)⁻¹ (idx r) (jdx r) := by
  let _ : FiniteDimensional ℝ (TangentSpace (I d) x) :=
    inferInstanceAs (FiniteDimensional ℝ (E d))
  let e0 := stdOrthonormalBasis ℝ (TangentSpace (I d) x)
  have hdim : Module.finrank ℝ (TangentSpace (I d) x) = d := q23 x
  let e : OrthonormalBasis (Fin d) ℝ (TangentSpace (I d) x) := e0.reindex (finCongr hdim)
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a i => inner ℝ (e a) (coordBasis φ x i)
  have hC_mulVec_inj : Function.Injective C.mulVec := by
    intro v₁ v₂ hv
    have hdiff : C.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hvec : (∑ i : Fin d, (v₁ - v₂) i • coordBasis φ x i) = 0 := by
      rw [← e.sum_repr' (∑ i : Fin d, (v₁ - v₂) i • coordBasis φ x i)]
      refine Finset.sum_eq_zero fun a _ => ?_
      have ha : C.mulVec (v₁ - v₂) a = 0 := congrFun hdiff a
      have hinner : inner ℝ (e a) (∑ i : Fin d, (v₁ - v₂) i • coordBasis φ x i) = 0 := by
        rw [inner_sum]
        simpa [C, Matrix.mulVec, dotProduct, inner_smul_right, mul_comm] using ha
      rw [hinner, zero_smul]
    have hsum : (∑ i : Fin d, (v₁ - v₂) i • EuclideanSpace.single i (1 : ℝ)) = 0 := by
      let L : TangentSpace (I d) x ≃ₗ[ℝ] E d :=
        ((tangentBundleCore (I d) M).localTriv φ).linearEquivAt ℝ x hx
      have h1 : ∀ i, L (coordBasis φ x i) = EuclideanSpace.single i (1 : ℝ) := fun i => by
        rw [q3 φ hx]
        exact L.apply_symm_apply _
      calc ∑ i : Fin d, (v₁ - v₂) i • EuclideanSpace.single i (1 : ℝ)
          = ∑ i : Fin d, (v₁ - v₂) i • L (coordBasis φ x i) := by simp_rw [h1]
        _ = L (∑ i : Fin d, (v₁ - v₂) i • coordBasis φ x i) := by simp [map_sum, map_smul]
        _ = L 0 := by rw [hvec]
        _ = 0 := map_zero L
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hsum) i
    simp [Finset.sum_apply, Pi.single_apply, sub_eq_zero] at hi
    exact hi
  have hC_det_ne : C.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hC_mulVec_inj (hv0.trans (Matrix.mulVec_zero C).symm))
  have hG_eq : metricMatrix φ x = Cᵀ * C := by
    ext i j
    simp only [metricMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, C]
    conv_lhs => rw [← e.sum_repr' (coordBasis φ x i), ← e.sum_repr' (coordBasis φ x j)]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 a]
      simp [mul_comm]
    · intro b _ hba
      rw [inner_smul_left, inner_smul_right,
        (orthonormal_iff_ite.mp e.orthonormal a b).trans (if_neg (Ne.symm hba))]
      simp
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hG_det_pos : 0 < (metricMatrix φ x).det := by
    rw [hG_eq, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr hC_det_ne
  refine ⟨hG_det_pos, fun T => ?_⟩
  have hCGCT : C * (metricMatrix φ x)⁻¹ * Cᵀ = 1 := by
    have hC_unit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det_ne
    have hCT_unit : IsUnit Cᵀ.det := by rw [Matrix.det_transpose]; exact hC_unit
    rw [hG_eq, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hC_unit,
      Matrix.one_mul, Matrix.nonsing_inv_mul Cᵀ hCT_unit]
  have hnorm_sq : (tensorNorm T x) ^ 2 =
      ∑ α : Fin k → Fin d, (T x (fun r => e (α r))) ^ 2 := by
    have hnn : 0 ≤ ∑ idx : Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x)),
        (T x (fun r => e0 (idx r))) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [tensorNorm, Real.sq_sqrt hnn]
    let eqv : (Fin k → Fin (Module.finrank ℝ (TangentSpace (I d) x))) ≃ (Fin k → Fin d) :=
      Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr hdim)
    refine (Fintype.sum_equiv eqv _ _ fun idx => ?_)
    congr 1
    congr 1
    funext r
    simp [eqv, e]
  rw [hnorm_sq]
  have hT_coord : ∀ idx : Fin k → Fin d,
      T x (fun r => coordBasis φ x (idx r)) =
        ∑ α : Fin k → Fin d, (∏ r : Fin k, C (α r) (idx r)) * T x (fun r => e (α r)) := by
    intro idx
    have hv : (fun r => coordBasis φ x (idx r)) =
        fun r => ∑ a : Fin d, C a (idx r) • e a := by
      funext r
      exact (e.sum_repr' (coordBasis φ x (idx r))).symm
    rw [hv, (T x).map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [(T x).map_smul_univ]
    simp [smul_eq_mul]
  simp_rw [hT_coord]
  have hstep1 :
      (∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
        (∑ α : Fin k → Fin d, (∏ r, C (α r) (idx r)) * T x (fun r => e (α r))) *
        (∑ β : Fin k → Fin d, (∏ r, C (β r) (jdx r)) * T x (fun r => e (β r))) *
        ∏ r : Fin k, (metricMatrix φ x)⁻¹ (idx r) (jdx r)) =
      ∑ α : Fin k → Fin d, ∑ β : Fin k → Fin d,
        T x (fun r => e (α r)) * T x (fun r => e (β r)) *
        ∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
          ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r) := by
    let F : (Fin k → Fin d) → (Fin k → Fin d) → (Fin k → Fin d) → (Fin k → Fin d) → ℝ :=
      fun idx jdx α β =>
        T x (fun r => e (α r)) * T x (fun r => e (β r)) *
          ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r)
    have hL :
        (∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
          (∑ α : Fin k → Fin d, (∏ r, C (α r) (idx r)) * T x (fun r => e (α r))) *
          (∑ β : Fin k → Fin d, (∏ r, C (β r) (jdx r)) * T x (fun r => e (β r))) *
          ∏ r : Fin k, (metricMatrix φ x)⁻¹ (idx r) (jdx r)) =
        ∑ idx, ∑ jdx, ∑ α, ∑ β, F idx jdx α β := by
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun jdx _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hprod : (∏ r : Fin k, C (α r) (idx r)) * (∏ r : Fin k, C (β r) (jdx r)) *
          (∏ r : Fin k, (metricMatrix φ x)⁻¹ (idx r) (jdx r)) =
          ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => by ring
      dsimp only [F]
      rw [← hprod]
      ring
    have hR :
        (∑ α : Fin k → Fin d, ∑ β : Fin k → Fin d,
          T x (fun r => e (α r)) * T x (fun r => e (β r)) *
          ∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
            ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r)) =
        ∑ α, ∑ β, ∑ idx, ∑ jdx, F idx jdx α β := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      simp_rw [Finset.mul_sum]
      rfl
    rw [hL, hR]
    calc ∑ idx, ∑ jdx, ∑ α, ∑ β, F idx jdx α β
        = ∑ idx, ∑ α, ∑ jdx, ∑ β, F idx jdx α β :=
          Finset.sum_congr rfl fun idx _ => Finset.sum_comm
      _ = ∑ α, ∑ idx, ∑ jdx, ∑ β, F idx jdx α β := Finset.sum_comm
      _ = ∑ α, ∑ idx, ∑ β, ∑ jdx, F idx jdx α β :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun idx _ => Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ idx, ∑ jdx, F idx jdx α β :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
  rw [hstep1]
  have hinner_sum : ∀ α β : Fin k → Fin d,
      (∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
        ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r)) =
      if α = β then 1 else 0 := by
    intro α β
    have hpair :
        (∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
          ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r)) =
        ∏ r : Fin k, ∑ i : Fin d, ∑ j : Fin d,
          C (α r) i * (metricMatrix φ x)⁻¹ i j * C (β r) j := by
      have h1 : ∀ idx : Fin k → Fin d,
          (∑ jdx : Fin k → Fin d,
            ∏ r : Fin k, C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) (jdx r) * C (β r) (jdx r)) =
          ∏ r : Fin k, ∑ j : Fin d,
            C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) j * C (β r) j := by
        intro idx
        exact (Fintype.prod_sum fun r j =>
          C (α r) (idx r) * (metricMatrix φ x)⁻¹ (idx r) j * C (β r) j).symm
      simp_rw [h1]
      exact (Fintype.prod_sum fun r i => ∑ j : Fin d,
        C (α r) i * (metricMatrix φ x)⁻¹ i j * C (β r) j).symm
    rw [hpair]
    have hentry : ∀ r : Fin k,
        (∑ i : Fin d, ∑ j : Fin d, C (α r) i * (metricMatrix φ x)⁻¹ i j * C (β r) j) =
        if α r = β r then 1 else 0 := by
      intro r
      have hmat : (C * (metricMatrix φ x)⁻¹ * Cᵀ) (α r) (β r) =
          (1 : Matrix (Fin d) (Fin d) ℝ) (α r) (β r) := by rw [hCGCT]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Finset.sum_mul] at hmat
      rw [Finset.sum_comm] at hmat
      exact hmat
    simp_rw [hentry]
    by_cases h : α = β
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
  simp_rw [hinner_sum]
  symm
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [sq]

end ChartGeometry

section ContinuityAndMeasure

private lemma q9
   
   
   
    (φ : atlas (E d) M) (i : Fin d) :
    ContinuousOn
      (fun x : M => TotalSpace.mk' (E d) x (coordBasis φ x i))
      φ.1.source := by
  let tr := (tangentBundleCore (I d) M).localTriv φ
  have hcont : ContinuousOn (fun x : M => tr.toOpenPartialHomeomorph.symm
      (x, EuclideanSpace.single i (1 : ℝ))) φ.1.source := by
    refine tr.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk continuousOn_const) ?_
    intro x hx
    change (x, EuclideanSpace.single i (1 : ℝ)) ∈ tr.target
    rw [tr.target_eq]
    exact ⟨hx, trivial⟩
  refine hcont.congr fun x hx => ?_
  exact tr.mk_symm hx (EuclideanSpace.single i (1 : ℝ))


private lemma q4
    (φ : atlas (E d) M) (i j : Fin d) :
    ContinuousOn (fun x : M => metricMatrix φ x i j) φ.1.source :=
  (q9 φ i).inner_bundle (q9 φ j)

private lemma q5
    (φ : atlas (E d) M) (i j : Fin d) :
    ContinuousOn (fun y => metricMatrix φ (φ.1.symm y) i j) φ.1.target :=
  (q4 φ i j).comp φ.1.continuousOn_symm
    (OpenPartialHomeomorph.mapsTo_symm φ.1)

private lemma q6 {α : Type*} [TopologicalSpace α] {s : Set α}
    (A : α → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j : Fin d, ContinuousOn (fun y => A y i j) s) :
    ContinuousOn (fun y => (A y).det) s := by
  have hdet : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A y (σ i) i := by
    funext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul ?_
  exact continuousOn_finsetProd _ fun i _ => hA (σ i) i

private lemma q7
    (φ : atlas (E d) M) :
    ContinuousOn (fun y => (metricMatrix φ (φ.1.symm y)).det) φ.1.target :=
  q6 (fun y => metricMatrix φ (φ.1.symm y))
    (fun i j => q5 φ i j)

private lemma q8
    (φ : atlas (E d) M) (i j : Fin d) :
    ContinuousOn (fun y => (metricMatrix φ (φ.1.symm y))⁻¹ i j) φ.1.target := by
  have hdet_ne : ∀ y ∈ φ.1.target, (metricMatrix φ (φ.1.symm y)).det ≠ 0 := fun y hy =>
    (q1 (k := 0) φ (φ.1.map_target hy)).1.ne'
  have hinv_eq : ∀ y ∈ φ.1.target,
      (metricMatrix φ (φ.1.symm y))⁻¹ i j =
        ((metricMatrix φ (φ.1.symm y)).det)⁻¹ *
          (metricMatrix φ (φ.1.symm y)).adjugate i j := by
    intro y _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ContinuousOn.congr ?_ hinv_eq
  have hadj : ContinuousOn (fun y => (metricMatrix φ (φ.1.symm y)).adjugate i j) φ.1.target := by
    simp only [Matrix.adjugate_apply]
    refine q6 (fun y => (metricMatrix φ (φ.1.symm y)).updateRow j (Pi.single i 1))
      fun a b => ?_
    by_cases h : a = j
    · subst h
      simp only [Matrix.updateRow_self]
      exact continuousOn_const
    · simp only [Matrix.updateRow_ne h]
      exact q5 φ a b
  exact ((q7 φ).inv₀ hdet_ne).mul hadj

private lemma q2 {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} {s : Set α} {t : Set β}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have hsub : s ∩ f ⁻¹' t = Subtype.val '' ((s.domRestrict f) ⁻¹' t) := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
      exact ⟨hy, hfy⟩
  rw [hsub]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

private lemma q22
   
    {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ)
    (φ : atlas (E d) M) {S : Set M} (hS : S ⊆ φ.1.source) :
    μ S = 0 ↔ volume (φ.1 '' S) = 0 := by
  let ρ : E d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.sqrt (metricMatrix φ (φ.1.symm y)).det)
  have hρ_cont : ContinuousOn ρ φ.1.target :=
    (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).comp_continuousOn
      (q7 φ)
  have hρ_pos : ∀ y ∈ φ.1.target, 0 < ρ y := fun y hy =>
    ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr
      (q1 (k := 0) φ (φ.1.map_target hy)).1)
  have hmeas_iff : ∀ A : Set M, MeasurableSet A → A ⊆ φ.1.source →
      (μ A = 0 ↔ volume (φ.1 '' A) = 0) := by
    intro A hA hAsub
    rw [hμ φ A hA hAsub]
    have himg_sub : φ.1 '' A ⊆ φ.1.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact φ.1.map_source (hAsub hx)
    have himg_meas : MeasurableSet (φ.1 '' A) := by
      have hpre : φ.1 '' A = φ.1.target ∩ φ.1.symm ⁻¹' A := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨φ.1.map_source (hAsub hx), ?_⟩
          simp only [mem_preimage]
          rwa [φ.1.left_inv (hAsub hx)]
        · rintro ⟨hy, hyA⟩
          exact ⟨φ.1.symm y, hyA, φ.1.right_inv hy⟩
      rw [hpre]
      exact q2 φ.1.continuousOn_symm
        φ.1.open_target.measurableSet hA
    have hρ_aem : AEMeasurable ρ (volume.restrict (φ.1 '' A)) :=
      (hρ_cont.mono himg_sub).aemeasurable himg_meas
    rw [lintegral_eq_zero_iff' hρ_aem]
    constructor
    · intro hzero
      have hsub : φ.1 '' A ⊆ {y | ρ y ≠ 0} := fun y hy => (hρ_pos y (himg_sub hy)).ne'
      have hnull : (volume.restrict (φ.1 '' A)) {y | ρ y ≠ 0} = 0 := by
        simpa [EventuallyEq, ae_iff] using hzero
      rw [Measure.restrict_apply' himg_meas, inter_eq_right.mpr hsub] at hnull
      exact hnull
    · intro hvol
      rw [Measure.restrict_eq_zero.mpr hvol]
      simp [EventuallyEq]
  constructor
  · intro hμS
    let A := toMeasurable μ S ∩ φ.1.source
    have hA_meas : MeasurableSet A := (measurableSet_toMeasurable μ S).inter φ.1.open_source.measurableSet
    have hA_sub : A ⊆ φ.1.source := inter_subset_right
    have hμA : μ A = 0 := by
      refine measure_mono_null inter_subset_left ?_
      rwa [measure_toMeasurable]
    have hvolA : volume (φ.1 '' A) = 0 := (hmeas_iff A hA_meas hA_sub).mp hμA
    refine measure_mono_null (image_mono ?_) hvolA
    exact subset_inter (subset_toMeasurable μ S) hS
  · intro hvolS
    let B := toMeasurable volume (φ.1 '' S) ∩ φ.1.target
    have hB_meas : MeasurableSet B :=
      (measurableSet_toMeasurable volume (φ.1 '' S)).inter φ.1.open_target.measurableSet
    have hB_sub : B ⊆ φ.1.target := inter_subset_right
    have hvolB : volume B = 0 := by
      refine measure_mono_null inter_subset_left ?_
      rwa [measure_toMeasurable]
    let A := φ.1.source ∩ φ.1 ⁻¹' B
    have hA_meas : MeasurableSet A :=
      q2 φ.1.continuousOn
        φ.1.open_source.measurableSet hB_meas
    have hA_sub : A ⊆ φ.1.source := inter_subset_left
    have himgA : φ.1 '' A = B := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩; exact hxB
      · intro hy
        refine ⟨φ.1.symm y, ⟨φ.1.map_target (hB_sub hy), ?_⟩, φ.1.right_inv (hB_sub hy)⟩
        simp only [mem_preimage]
        rwa [φ.1.right_inv (hB_sub hy)]
    have hμA : μ A = 0 := (hmeas_iff A hA_meas hA_sub).mpr (by rw [himgA]; exact hvolB)
    refine measure_mono_null ?_ hμA
    intro x hx
    exact ⟨hS hx, ⟨subset_toMeasurable volume (φ.1 '' S) ⟨x, hx, rfl⟩, φ.1.map_source (hS hx)⟩⟩

private lemma q21
   
    {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ)
    {T : TensorField d k M} (hT : IsMeasurableTensor T) :
    AEMeasurable (tensorNorm T) μ := by
  have hchart : ∀ φ : atlas (E d) M,
      AEMeasurable (tensorNorm T) (μ.restrict φ.1.source) := by
    intro φ
    let ν := volume.restrict φ.1.target
    have hcomp : ∀ idx : Fin k → Fin d, AEMeasurable (tensorCoordComponent φ T idx) ν :=
      fun idx => (hT φ idx).aemeasurable
    have hinv : ∀ a b : Fin d,
        AEMeasurable (fun y => (metricMatrix φ (φ.1.symm y))⁻¹ a b) ν :=
      fun a b => (q8 φ a b).aemeasurable
        φ.1.open_target.measurableSet
    have hsum_aem : AEMeasurable
        (fun y => Real.sqrt (∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
          tensorCoordComponent φ T idx y * tensorCoordComponent φ T jdx y *
          ∏ r : Fin k, (metricMatrix φ (φ.1.symm y))⁻¹ (idx r) (jdx r))) ν := by
      refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
      refine Finset.aemeasurable_fun_sum _ fun idx _ => Finset.aemeasurable_fun_sum _ fun jdx _ => ?_
      exact ((hcomp idx).mul (hcomp jdx)).mul
        (Finset.aemeasurable_fun_prod _ fun r _ => hinv (idx r) (jdx r))
    have hnorm_target : AEMeasurable (fun y => tensorNorm T (φ.1.symm y)) ν := by
      refine hsum_aem.congr ?_
      filter_upwards [ae_restrict_mem φ.1.open_target.measurableSet] with y hy
      have hsq := (q1 (k := k) φ (φ.1.map_target hy)).2 T
      have h1 : Real.sqrt ((tensorNorm T (φ.1.symm y)) ^ 2) = tensorNorm T (φ.1.symm y) :=
        Real.sqrt_sq (q13 T (φ.1.symm y))
      simp only [tensorCoordComponent]
      rw [← hsq, h1]
    obtain ⟨g, hg_meas, hg_ae⟩ := hnorm_target
    refine ⟨φ.1.source.indicator (g ∘ φ.1), ?_, ?_⟩
    · intro B hB
      classical
      have hpre : φ.1.source.indicator (g ∘ φ.1) ⁻¹' B =
          (φ.1.source ∩ φ.1 ⁻¹' (g ⁻¹' B)) ∪ (if (0 : ℝ) ∈ B then (φ.1.source)ᶜ else ∅) := by
        ext x
        by_cases hx : x ∈ φ.1.source
        · simp [indicator, hx]
        · simp [indicator, hx]
      rw [hpre]
      refine (q2 φ.1.continuousOn
        φ.1.open_source.measurableSet (hg_meas hB)).union ?_
      split_ifs
      · exact φ.1.open_source.measurableSet.compl
      · exact MeasurableSet.empty
    · change ∀ᵐ x ∂(μ.restrict φ.1.source), tensorNorm T x = φ.1.source.indicator (g ∘ φ.1) x
      rw [ae_restrict_iff' φ.1.open_source.measurableSet]
      have hdiff_sub : {x | x ∈ φ.1.source ∧ tensorNorm T x ≠ φ.1.source.indicator (g ∘ φ.1) x} ⊆
          φ.1.source := fun x hx => hx.1
      change μ {x | ¬ (x ∈ φ.1.source → tensorNorm T x = φ.1.source.indicator (g ∘ φ.1) x)} = 0
      simp only [Classical.not_imp]
      rw [q22 hμ φ hdiff_sub]
      have hsub_null : φ.1 '' {x | x ∈ φ.1.source ∧
          tensorNorm T x ≠ φ.1.source.indicator (g ∘ φ.1) x} ⊆
          φ.1.target ∩ {y | tensorNorm T (φ.1.symm y) ≠ g y} := by
        rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
        refine ⟨φ.1.map_source hx, ?_⟩
        simp only [mem_ofPred_eq]
        rw [φ.1.left_inv hx]
        simpa [indicator_of_mem hx] using hne
      refine measure_mono_null hsub_null ?_
      have hg_null : ν {y | tensorNorm T (φ.1.symm y) ≠ g y} = 0 := hg_ae
      rwa [Measure.restrict_apply' φ.1.open_target.measurableSet, inter_comm] at hg_null
  obtain ⟨s, hs_count, hs_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun φ : atlas (E d) M => φ.1.source)
      (fun φ => φ.1.open_source)
  have huniv : (⋃ φ ∈ s, φ.1.source) = Set.univ := by
    rw [hs_eq]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨achart (E d) x, mem_chart_source _ x⟩
  have : Countable s := hs_count.to_subtype
  have hfull : (⋃ φ : s, φ.1.1.source) = Set.univ := by
    simpa [iUnion_subtype] using huniv
  rw [← Measure.restrict_univ (μ := μ), ← hfull, aemeasurable_iUnion_iff]
  intro φ
  exact hchart φ.1

private lemma q10
   
    {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ)
    {S : ℕ → TensorField d k M} (hS : ∀ m, IsMeasurableTensor (S m))
    {T_lim : TensorField d k M} {N : Set M} (hN : μ N = 0)
    (hconv : ∀ x ∉ N, ∀ w : Fin k → TangentSpace (I d) x,
      Tendsto (fun m => S m x w) atTop (𝓝 (T_lim x w))) :
    IsMeasurableTensor T_lim := by
  intro φ idx
  let ν := volume.restrict φ.1.target
  have hS_aem : ∀ m, AEMeasurable (tensorCoordComponent φ (S m) idx) ν :=
    fun m => (hS m φ idx).aemeasurable
  have hnull_img : volume (φ.1 '' (N ∩ φ.1.source)) = 0 := by
    rw [← q22 hμ φ inter_subset_right]
    exact measure_mono_null inter_subset_left hN
  have hae : ∀ᵐ y ∂ν, Tendsto (fun m => tensorCoordComponent φ (S m) idx y) atTop
      (𝓝 (tensorCoordComponent φ T_lim idx y)) := by
    have hnotmem : ∀ᵐ y ∂ν, y ∉ φ.1 '' (N ∩ φ.1.source) := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      rw [Measure.restrict_apply' φ.1.open_target.measurableSet]
      exact measure_mono_null inter_subset_left hnull_img
    filter_upwards [ae_restrict_mem φ.1.open_target.measurableSet, hnotmem] with y hy hyN
    have hx_notN : φ.1.symm y ∉ N := fun hxN =>
      hyN ⟨φ.1.symm y, ⟨hxN, φ.1.map_target hy⟩, φ.1.right_inv hy⟩
    exact hconv (φ.1.symm y) hx_notN (fun r => coordBasis φ (φ.1.symm y) (idx r))
  exact (aemeasurable_of_tendsto_metrizable_ae' hS_aem hae).nullMeasurable

end ContinuityAndMeasure

section Completeness

private lemma q17
   
   
    {S T : TensorField d k M}
    (hS : IsMeasurableTensor S) (hT : IsMeasurableTensor T) :
    IsMeasurableTensor (S - T) := by
  intro φ idx
  have heq : tensorCoordComponent φ (S - T) idx =
      fun y => tensorCoordComponent φ S idx y - tensorCoordComponent φ T idx y := by
    funext y
    simp [tensorCoordComponent]
  rw [heq]
  exact ((hS φ idx).aemeasurable.sub (hT φ idx).aemeasurable).nullMeasurable

private lemma q18
   
   
   
    (μ : Measure M) (p : ℝ) (S T : TensorField d k M) :
    tensorLpENorm μ p (S - T) = tensorLpENorm μ p (T - S) := by
  simp only [tensorLpENorm, q15]

private lemma q20
   
   
   
    {μ : Measure M} {p : ℝ} {T : ℕ → TensorField d k M}
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      tensorLpENorm μ p (T m - T n) < ε) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ m : ℕ, tensorLpENorm μ p (T (sub (m + 1)) - T (sub m)) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  have hN : ∀ m : ℕ, ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      tensorLpENorm μ p (T a - T b) < (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    refine hcauchy ((1 / 2 : ℝ≥0∞) ^ m) ?_
    exact ENNReal.pow_pos (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top) m
  choose N hN using hN
  let sub : ℕ → ℕ := Nat.rec (N 0) (fun m prev => max (prev + 1) (N (m + 1)))
  have hmono : StrictMono sub := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hge : ∀ m, N m ≤ sub m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  refine ⟨sub, hmono, fun m => ?_⟩
  have h1 : N m ≤ sub (m + 1) := (hge m).trans (hmono (Nat.lt_succ_self m)).le
  exact (hN m (sub (m + 1)) (sub m) h1 (hge m)).le


private lemma q19
    {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ) {p : ℝ} (hp : 1 ≤ p)
    {S T : TensorField d k M} (hS : IsMeasurableTensor S) (hT : IsMeasurableTensor T) :
    tensorLpENorm μ p (S + T) ≤ tensorLpENorm μ p S + tensorLpENorm μ p T := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1 : tensorLpENorm μ p (S + T) ≤
      (∫⁻ x, (ENNReal.ofReal (tensorNorm S x) + ENNReal.ofReal (tensorNorm T x)) ^ p ∂μ) ^
        (1 / p) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp_pos.le)
      (by positivity)
    rw [← ENNReal.ofReal_add (q13 S x) (q13 T x)]
    exact ENNReal.ofReal_le_ofReal (q14 S T x)
  have hf : AEMeasurable (fun x => ENNReal.ofReal (tensorNorm S x)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (q21 hμ hS)
  have hg : AEMeasurable (fun x => ENNReal.ofReal (tensorNorm T x)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (q21 hμ hT)
  exact h1.trans (ENNReal.lintegral_Lp_add_le hf hg hp)

private theorem q25
    {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ)
    (T : ℕ → TensorField d k M)
    (hT : ∀ n, MemTensorLp μ p (T n))
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      tensorLpENorm μ p (T m - T n) < ε) :
    ∃ T_lim : TensorField d k M,
      MemTensorLp μ p T_lim ∧
      Tendsto (fun n => tensorLpENorm μ p (T n - T_lim)) atTop (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨sub, hmono, hfast⟩ := q20 hcauchy
  let S : ℕ → TensorField d k M := fun m => T (sub m)
  have hS_meas : ∀ m, IsMeasurableTensor (S m) := fun m => (hT (sub m)).1
  let g : ℕ → M → ℝ≥0∞ := fun m x => ENNReal.ofReal (tensorNorm (S (m + 1) - S m) x)
  have hg_aem : ∀ m, AEMeasurable (g m) μ := fun m =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (q21 hμ (q17 (hS_meas (m + 1)) (hS_meas m)))
  let G_part : ℕ → M → ℝ≥0∞ := fun K x => ∑ m ∈ Finset.range K, g m x
  have hG_part_aem : ∀ K, AEMeasurable (G_part K) μ := fun K =>
    Finset.aemeasurable_fun_sum _ fun m _ => hg_aem m
  have hG_part_bound : ∀ K, (∫⁻ x, (G_part K x) ^ p ∂μ) ^ (1 / p) ≤ 2 := by
    intro K
    have hrec : ∀ K, (∫⁻ x, (G_part K x) ^ p ∂μ) ^ (1 / p) ≤
        ∑ m ∈ Finset.range K, (∫⁻ x, (g m x) ^ p ∂μ) ^ (1 / p) := by
      intro K
      induction K with
      | zero =>
        simp [G_part, ENNReal.zero_rpow_of_pos hp_pos, hp_pos]
      | succ K ih =>
        have heq : G_part (K + 1) = G_part K + g K := by
          ext x; simp [G_part, Finset.sum_range_succ]
        rw [heq, Finset.sum_range_succ]
        exact (ENNReal.lintegral_Lp_add_le (hG_part_aem K) (hg_aem K) hp).trans
          (add_le_add ih le_rfl)
    refine (hrec K).trans ?_
    have hsum_le : ∑ m ∈ Finset.range K, (∫⁻ x, (g m x) ^ p ∂μ) ^ (1 / p) ≤
        ∑ m ∈ Finset.range K, (1 / 2 : ℝ≥0∞) ^ m :=
      Finset.sum_le_sum fun m _ => hfast m
    refine hsum_le.trans ?_
    have hgeo : ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m = 2 := by
      simp only [one_div]
      exact ENNReal.tsum_geometric_two
    exact (ENNReal.sum_le_tsum (Finset.range K)).trans_eq hgeo
  let G : M → ℝ≥0∞ := fun x => ∑' m, g m x
  have hG_eq_iSup : ∀ x, G x = ⨆ K, G_part K x := fun x => ENNReal.tsum_eq_iSup_nat
  have hG_mono : Monotone (fun K x => (G_part K x) ^ p) := by
    intro K₁ K₂ hK x
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hK)
  have hG_pow_iSup : (fun x => (G x) ^ p) = fun x => ⨆ K, (G_part K x) ^ p := by
    funext x
    rw [hG_eq_iSup x]
    exact ((ENNReal.strictMono_rpow_of_pos hp_pos).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hp_pos.ne').2).map_iSup (fun K => G_part K x)
  have hG_int_le : (∫⁻ x, (G x) ^ p ∂μ) ≤ 2 ^ p := by
    rw [hG_pow_iSup, lintegral_iSup' (fun K => (hG_part_aem K).pow_const p)
      (Filter.Eventually.of_forall fun x => fun a b hab => hG_mono hab x)]
    refine iSup_le fun K => ?_
    have hK := hG_part_bound K
    have hpow := ENNReal.rpow_le_rpow hK hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  have hG_lt_top : ∀ᵐ x ∂μ, G x < (∞ : ℝ≥0∞) := by
    have hpow_lt : ∀ᵐ x ∂μ, (G x) ^ p < (∞ : ℝ≥0∞) :=
      ae_lt_top' ((AEMeasurable.tsum hg_aem).pow_const p)
        (lt_of_le_of_lt hG_int_le (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)).ne
    filter_upwards [hpow_lt] with x hx
    by_contra htop
    push Not at htop
    have hGtop : G x = (∞ : ℝ≥0∞) := top_unique htop
    rw [hGtop, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact lt_irrefl (∞ : ℝ≥0∞) hx
  let N : Set M := {x | G x = (∞ : ℝ≥0∞)}
  have hN : μ N = 0 := by
    have hne : ∀ᵐ x ∂μ, G x ≠ (∞ : ℝ≥0∞) := hG_lt_top.mono fun _ hx => hx.ne
    simpa [N, ae_iff] using hne
  have hex_lim : ∀ x ∉ N, ∃ L : MultilinearMap ℝ (fun _ : Fin k => TangentSpace (I d) x) ℝ,
      Tendsto (fun m => ‖q24 k x (S m x - L)‖) atTop (𝓝 0) ∧
      ∀ w : Fin k → TangentSpace (I d) x, Tendsto (fun m => S m x w) atTop (𝓝 (L w)) := by
    intro x hx
    apply q11 S x
    have hne_top : ∑' m, ENNReal.ofReal (tensorNorm (S (m + 1) - S m) x) ≠ (∞ : ℝ≥0∞) := hx
    exact ENNReal.summable_toReal hne_top |>.congr fun m =>
      ENNReal.toReal_ofReal (q13 _ x)
  classical
  let T_lim : TensorField d k M := fun x =>
    if hx : x ∉ N then Classical.choose (hex_lim x hx) else 0
  have hT_lim_spec : ∀ x ∉ N,
      Tendsto (fun m => tensorNorm (S m - T_lim) x) atTop (𝓝 0) ∧
      ∀ w : Fin k → TangentSpace (I d) x, Tendsto (fun m => S m x w) atTop (𝓝 (T_lim x w)) := by
    intro x hx
    have hspec := Classical.choose_spec (hex_lim x hx)
    have hEq : T_lim x = Classical.choose (hex_lim x hx) := dif_pos hx
    refine ⟨hspec.1.congr fun m => ?_, fun w => by simpa [hEq] using hspec.2 w⟩
    rw [q12, Pi.sub_apply, hEq]
  have hT_lim_meas : IsMeasurableTensor T_lim :=
    q10 hμ hS_meas hN (fun x hx => (hT_lim_spec x hx).2)
  have hbound_of_cauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N₀ : ℕ, ∀ a, N₀ ≤ a →
      tensorLpENorm μ p (T a - T_lim) ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy ε hε
    refine ⟨N₀, fun a ha => ?_⟩
    have hae_lim : ∀ᵐ x ∂μ,
        Tendsto (fun j => ENNReal.ofReal (tensorNorm (T a - S j) x) ^ p) atTop
          (𝓝 (ENNReal.ofReal (tensorNorm (T a - T_lim) x) ^ p)) := by
      have hnotN : ∀ᵐ x ∂μ, x ∉ N := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hN
      filter_upwards [hnotN] with x hx
      have hnorm_conv : Tendsto (fun j => tensorNorm (T a - S j) x) atTop
          (𝓝 (tensorNorm (T a - T_lim) x)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hT_lim_spec x hx).1 δ hδ
        refine ⟨J, fun j hj => ?_⟩
        rw [Real.dist_eq]
        have h1 : tensorNorm (T a - S j) x - tensorNorm (T a - T_lim) x ≤
            tensorNorm (S j - T_lim) x := by
          have := q16 (T a) T_lim (S j) x
          rw [q15 T_lim (S j) x] at this
          linarith
        have h2 : tensorNorm (T a - T_lim) x - tensorNorm (T a - S j) x ≤
            tensorNorm (S j - T_lim) x := by
          have := q16 (T a) (S j) T_lim x
          linarith
        have h3 : |tensorNorm (T a - S j) x - tensorNorm (T a - T_lim) x| ≤
            tensorNorm (S j - T_lim) x := abs_le.mpr ⟨by linarith, h1⟩
        have h4 : tensorNorm (S j - T_lim) x < δ := by
          have hJ' := hJ j hj
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (q13 _ x)] at hJ'
          exact hJ'
        exact lt_of_le_of_lt h3 h4
      exact ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).tendsto _).comp
        hnorm_conv
    have hlim_eq : ∫⁻ x, ENNReal.ofReal (tensorNorm (T a - T_lim) x) ^ p ∂μ =
        ∫⁻ x, atTop.liminf (fun j => ENNReal.ofReal (tensorNorm (T a - S j) x) ^ p) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_lim] with x hx
      exact hx.liminf_eq.symm
    have hfatou : ∫⁻ x, ENNReal.ofReal (tensorNorm (T a - T_lim) x) ^ p ∂μ ≤
        atTop.liminf (fun j => ∫⁻ x, ENNReal.ofReal (tensorNorm (T a - S j) x) ^ p ∂μ) := by
      rw [hlim_eq]
      refine lintegral_liminf_le' fun j => ?_
      exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (q21 hμ (q17 (hT a).1 (hS_meas j)))).pow_const p
    have hliminf_le :
        atTop.liminf (fun j => ∫⁻ x, ENNReal.ofReal (tensorNorm (T a - S j) x) ^ p ∂μ) ≤
          ε ^ p := by
      refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨j, hj1, hj2⟩ := (hb.and (eventually_ge_atTop N₀)).exists
      refine hj1.trans ?_
      have hsub_ge : N₀ ≤ sub j := hj2.trans (hmono.id_le j)
      have hlt := (hN₀ a (sub j) ha hsub_ge).le
      have hpow := ENNReal.rpow_le_rpow hlt hp_pos.le
      rwa [tensorLpENorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
        ENNReal.rpow_one] at hpow
    have hpow_le : ∫⁻ x, ENNReal.ofReal (tensorNorm (T a - T_lim) x) ^ p ∂μ ≤ ε ^ p :=
      hfatou.trans hliminf_le
    calc tensorLpENorm μ p (T a - T_lim)
        = (∫⁻ x, ENNReal.ofReal (tensorNorm (T a - T_lim) x) ^ p ∂μ) ^ (1 / p) := rfl
      _ ≤ (ε ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hT_lim_fin : tensorLpENorm μ p T_lim ≠ (∞ : ℝ≥0∞) := by
    obtain ⟨N₀, hN₀⟩ := hbound_of_cauchy 1 zero_lt_one
    have h1 : tensorLpENorm μ p (T N₀ - T_lim) ≤ 1 := hN₀ N₀ le_rfl
    have heq : T_lim = T N₀ + (T_lim - T N₀) := by ext x w; simp
    have hle : tensorLpENorm μ p T_lim ≤
        tensorLpENorm μ p (T N₀) + tensorLpENorm μ p (T N₀ - T_lim) := by
      conv_lhs => rw [heq]
      rw [← q18 μ p T_lim (T N₀)]
      exact q19 hμ hp (hT N₀).1 (q17 hT_lim_meas (hT N₀).1)
    have hlt : tensorLpENorm μ p T_lim < (∞ : ℝ≥0∞) :=
      lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr (hT N₀).2, lt_of_le_of_lt h1 ENNReal.one_lt_top⟩)
    exact hlt.ne
  refine ⟨T_lim, ⟨hT_lim_meas, hT_lim_fin⟩, ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  exact hbound_of_cauchy ε hε

end Completeness

end MO259420

theorem OMA.solution : type_of% @OMA.S_mo_259420.main := by
  intro d k p hp M _ _ _ _ _ _ _ _ _ μ hμ T hT hcauchy
  exact MO259420.q25 hp hμ T hT hcauchy
