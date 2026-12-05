import OMAStatements.S_mo_254843

open OMA.S_mo_254843
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory

private noncomputable def smallestSingularValue {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ⨅ i : Fin n, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

private def X (n m : ℕ) (r : ℝ) : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {A | ‖A‖ ≤ 1 ∧ smallestSingularValue A < r}

private lemma norm_sq_transpose_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)‖ ^ 2 = u.ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ u.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.conjTranspose_eq_transpose_of_trivial]
  change ∑ j : Fin m, |∑ i : Fin n, A i j * u.ofLp i| ^ 2 =
    ∑ i : Fin n, u.ofLp i * ∑ k : Fin n, (∑ j : Fin m, A i j * A k j) * u.ofLp k
  simp_rw [sq_abs, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma exists_unit_of_smallestSingularValue_lt {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin m) ℝ) {r : ℝ} (hr : smallestSingularValue A < r) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)‖ < r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hH := Matrix.isHermitian_mul_conjTranspose_self A
  have hex : ∃ i : Fin n, Real.sqrt (hH.eigenvalues i) < r := by
    by_contra! hle
    exact hr.not_ge (le_ciInf hle)
  obtain ⟨i, hi⟩ := hex
  refine ⟨hH.eigenvectorBasis i, hH.eigenvectorBasis.orthonormal.1 i, ?_⟩
  have hsq : ‖WithLp.toLp 2 (Aᵀ *ᵥ (hH.eigenvectorBasis i).ofLp)‖ ^ 2 = hH.eigenvalues i := by
    rw [norm_sq_transpose_mulVec, hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    have hun : (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis i).ofLp = 1 := by
      have h1 := hH.eigenvectorBasis.orthonormal.1 i
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h2
      simpa [dotProduct, sq] using h2
    rw [hun, mul_one]
  have hnorm : ‖WithLp.toLp 2 (Aᵀ *ᵥ (hH.eigenvectorBasis i).ofLp)‖ = Real.sqrt (hH.eigenvalues i) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  exact hi

private lemma smallestSingularValue_lt_of_exists_unit {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin m) ℝ) {r : ℝ}
    (hu : ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)‖ < r) :
    smallestSingularValue A < r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu1, hur⟩ := hu
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hur
  let hH := Matrix.isHermitian_mul_conjTranspose_self A
  by_contra! hle
  have heig : ∀ i : Fin n, r ^ 2 ≤ hH.eigenvalues i := fun i => by
    have hsi : r ≤ Real.sqrt (hH.eigenvalues i) :=
      hle.trans (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i)
    have hnn := Matrix.eigenvalues_self_mul_conjTranspose_nonneg A i
    calc r ^ 2 ≤ Real.sqrt (hH.eigenvalues i) ^ 2 := pow_le_pow_left₀ hrpos.le hsi 2
      _ = hH.eigenvalues i := Real.sq_sqrt hnn
  let b := hH.eigenvectorBasis
  have hparseval : ∑ i : Fin n, ‖inner ℝ (b i) u‖ ^ 2 = 1 := by
    simpa [hu1] using b.sum_sq_norm_inner_right u
  have hinner : u.ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ u.ofLp) = ∑ i : Fin n, ‖inner ℝ (b i) u‖ ^ 2 * hH.eigenvalues i := by
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toEuclideanLin (A * Aᴴ)).toContinuousLinearMap
    have hdot : u.ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ u.ofLp) = inner ℝ u (T u) := by
      rw [PiLp.inner_apply]
      simp only [dotProduct, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      change u.ofLp i * ((A * Aᴴ) *ᵥ u.ofLp) i = ((A * Aᴴ) *ᵥ u.ofLp) i * u.ofLp i
      ring
    rw [hdot]
    have hrep : u = ∑ i : Fin n, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
    have hact : ∀ i : Fin n, T (b i) = hH.eigenvalues i • b i := fun i => by
      ext j
      have hmv := congrFun (hH.mulVec_eigenvectorBasis i) j
      simpa [T, b] using hmv
    have hAu : T u = ∑ i : Fin n, (inner ℝ (b i) u * hH.eigenvalues i) • b i := by
      calc T u = T (∑ i : Fin n, inner ℝ (b i) u • b i) := by rw [← hrep]
        _ = ∑ i : Fin n, inner ℝ (b i) u • T (b i) := by rw [map_sum]; simp_rw [map_smul]
        _ = ∑ i : Fin n, (inner ℝ (b i) u * hH.eigenvalues i) • b i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hact i, smul_smul]
    rw [hAu, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm u (b i), Real.norm_eq_abs, sq_abs]
    ring
  have hlower : r ^ 2 ≤ ‖WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)‖ ^ 2 := by
    rw [norm_sq_transpose_mulVec, hinner]
    calc r ^ 2 = (∑ i : Fin n, ‖inner ℝ (b i) u‖ ^ 2) * r ^ 2 := by rw [hparseval, one_mul]
      _ = ∑ i : Fin n, ‖inner ℝ (b i) u‖ ^ 2 * r ^ 2 := by rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin n, ‖inner ℝ (b i) u‖ ^ 2 * hH.eigenvalues i := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (heig i) (sq_nonneg _)
  exact (pow_lt_pow_left₀ hur (norm_nonneg _) two_ne_zero).not_ge hlower

private lemma norm_transpose_mulVec_le {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ‖A‖ ≤ 1) (u : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)‖ ≤ ‖u‖ := by
  have hAt : ‖Aᵀ‖ ≤ 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose A).le.trans hA
  calc ‖WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)‖ ≤ ‖Aᵀ‖ * ‖u‖ := Aᵀ.l2_opNorm_mulVec u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hAt (norm_nonneg u)
    _ = ‖u‖ := one_mul _

private lemma abs_entry_le_of_l2OpNorm_le {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ‖A‖ ≤ 1) (i : Fin n) (j : Fin m) : |A i j| ≤ 1 := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
  have hx1 : ‖x‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg x])
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Pi.single_apply]
  have hmul : ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
    calc ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖A‖ * ‖x‖ :=
          A.l2_opNorm_mulVec x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg x)
      _ = 1 := by rw [hx1, mul_one]
  have hentry : |A i j| = ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n)) i‖ := by
    simp [x]
  rw [hentry]
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n)) i).trans hmul

private lemma l2OpNorm_le_one_of_frobenius_le_one {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hF : ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2 ≤ 1) : ‖A‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hact : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap A) x =
      WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
  rw [hact, EuclideanSpace.norm_sq_eq]
  have hnorm_row : ∀ i : Fin n,
      ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 =
        (∑ j : Fin m, A i j * x.ofLp j) ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    change ((A *ᵥ x.ofLp) i) ^ 2 = _
    rw [Matrix.mulVec, dotProduct]
  simp_rw [hnorm_row]
  have hrow : ∀ i : Fin n, (∑ j : Fin m, A i j * x.ofLp j) ^ 2 ≤
      (∑ j : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j => A i j) (fun j => x.ofLp j)
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  calc ∑ i : Fin n, (∑ j : Fin m, A i j * x.ofLp j) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul ..).symm
    _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    _ = ‖x‖ ^ 2 := one_mul _

private lemma householder_orthogonal {n : ℕ} (hn : 1 ≤ n) (u₀ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ ∀ j : Fin n, Q ⟨0, hn⟩ j = u₀ j := by
  let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  by_cases h : u₀.ofLp = e₀
  · refine ⟨1, by simp, by simp, fun j => ?_⟩
    have hj := congrFun h j
    simp [Matrix.one_apply, e₀, Pi.single_apply, eq_comm] at hj ⊢
    exact hj
  · let v : Fin n → ℝ := u₀.ofLp - e₀
    have hvne : v ≠ 0 := sub_ne_zero.mpr h
    let s : ℝ := v ⬝ᵥ v
    have hspos : 0 < s := by
      have hsq : s = ∑ i : Fin n, (v i) ^ 2 := by simp [s, dotProduct, sq]
      rw [hsq]
      refine Finset.sum_pos' (fun i _ => sq_nonneg _) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => (if i = j then 1 else 0) - (2 / s) * v i * v j
    have hQsymm : Qᵀ = Q := by
      ext i j
      simp only [Q, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
      ring
    have hQQ : Q * Qᵀ = 1 := by
      rw [hQsymm]
      ext i k
      dsimp only [Q]
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hsum : ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - 2 / s * v i * v j) *
          ((if j = k then (1 : ℝ) else 0) - 2 / s * v j * v k) =
          (if i = k then 1 else 0) - 4 / s * v i * v k +
            (4 / s ^ 2) * v i * v k * (∑ j : Fin n, v j * v j) := by
        simp_rw [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
        have hdot : ∑ x : Fin n, 2 / s * v i * v x * (2 / s * v x * v k) =
            4 / s ^ 2 * v i * v k * ∑ j : Fin n, v j * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hdot]
        by_cases hik : i = k
        · subst hik; simp; ring
        · simp [hik]; ring
      rw [hsum]
      have hsdef : ∑ j : Fin n, v j * v j = s := rfl
      rw [hsdef]
      field_simp [hspos.ne']
      ring
    have hu_sq : ∑ i : Fin n, u₀.ofLp i * u₀.ofLp i = 1 := by
      have h2 := congrArg (· ^ 2) hu₀
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h2
      simpa [Real.norm_eq_abs, sq_abs, sq] using h2
    have hs_eq : s = -2 * v ⟨0, hn⟩ := by
      have h0 : v ⟨0, hn⟩ = u₀.ofLp ⟨0, hn⟩ - 1 := by simp [v, e₀]
      calc s = ∑ i : Fin n, (u₀.ofLp i - e₀ i) * (u₀.ofLp i - e₀ i) := rfl
        _ = ∑ i : Fin n, (u₀.ofLp i * u₀.ofLp i - 2 * (u₀.ofLp i * e₀ i) + e₀ i * e₀ i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, u₀.ofLp i * u₀.ofLp i) - 2 * (∑ i : Fin n, u₀.ofLp i * e₀ i) +
            ∑ i : Fin n, e₀ i * e₀ i := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = 1 - 2 * u₀.ofLp ⟨0, hn⟩ + 1 := by
          simp [hu_sq, e₀, Pi.single_apply]
        _ = -2 * (u₀.ofLp ⟨0, hn⟩ - 1) := by ring
        _ = -2 * v ⟨0, hn⟩ := by rw [h0]
    refine ⟨Q, hQQ, ?_, fun j => ?_⟩
    · rwa [hQsymm] at hQQ ⊢
    · simp only [Q, Matrix.of_apply]
      have hcoeff : 2 / s * v ⟨0, hn⟩ = -1 := by
        rw [hs_eq]
        have hv0 : v ⟨0, hn⟩ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hs_eq
          exact hspos.ne' hs_eq
        field_simp [hv0]
      have hmul_eq : 2 / s * v ⟨0, hn⟩ * v j = -v j := by
        calc 2 / s * v ⟨0, hn⟩ * v j = (-1) * v j := by rw [hcoeff]
          _ = -v j := by ring
      rw [hmul_eq]
      have he0 : e₀ j = if (⟨0, hn⟩ : Fin n) = j then 1 else 0 := by
        simp [e₀, Pi.single_apply, eq_comm]
      rw [← he0]
      simp [v]

private noncomputable def matCurryEquiv (n m : ℕ) : (Fin n → Fin m → ℝ) ≃ᵐ (Fin n × Fin m → ℝ) :=
  ({ toFun := fun A p => A p.1 p.2
     invFun := fun v i j => v (i, j)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
     continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j) } :
    (Fin n → Fin m → ℝ) ≃ₜ (Fin n × Fin m → ℝ)).toMeasurableEquiv

private lemma volume_preserving_matCurryEquiv (n m : ℕ) :
    MeasurePreserving (matCurryEquiv n m) := by
  refine ⟨(matCurryEquiv n m).measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre : (matCurryEquiv n m) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext A; simp [matCurryEquiv]
  rw [hpre, MeasureTheory.volume_pi_pi]
  simp_rw [MeasureTheory.volume_pi_pi]
  exact Fintype.prod_prod_type (fun p => volume (s p)) |>.symm

private lemma volume_preserving_mul_left_orthogonal {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQQ : Q * Qᵀ = 1) (hQtQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun (A : Fin n → Fin m → ℝ) i j => (Q * Matrix.of A) i j) := by
  let Llin : EuclideanSpace ℝ (Fin n × Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
    { toFun := fun x => WithLp.toLp 2 (fun p => ∑ k : Fin n, Q p.1 k * x.ofLp (k, p.2))
      map_add' := fun x y => by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext p; simp [Finset.mul_sum, mul_left_comm] }
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n × Fin m), ‖Llin x‖ = ‖x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ p : Fin n × Fin m, ‖∑ k : Fin n, Q p.1 k * x.ofLp (k, p.2)‖ ^ 2 =
      ∑ p : Fin n × Fin m, ‖x.ofLp p‖ ^ 2
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ i : Fin n, ∑ k' : Fin n, Q i k * x.ofLp (k, j) * (Q i k' * x.ofLp (k', j))
        = ∑ k : Fin n, ∑ k' : Fin n, (∑ i : Fin n, Qᵀ k i * Q i k') * x.ofLp (k, j) * x.ofLp (k', j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
      _ = ∑ k : Fin n, ∑ k' : Fin n, (if k = k' then (1 : ℝ) else 0) * x.ofLp (k, j) * x.ofLp (k', j) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
          have hkk := congrFun (congrFun hQtQ k) k'
          simp only [Matrix.mul_apply, Matrix.one_apply] at hkk
          rw [hkk]
      _ = ∑ k : Fin n, x.ofLp (k, j) * x.ofLp (k, j) := by
          refine Finset.sum_congr rfl fun k _ => by simp
  let Liso : EuclideanSpace ℝ (Fin n × Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
    LinearIsometryEquiv.ofSurjective ⟨Llin, hnorm⟩ (by
      intro y
      refine ⟨WithLp.toLp 2 (fun p => ∑ k : Fin n, Qᵀ p.1 k * y.ofLp (k, p.2)), ?_⟩
      ext p
      change ∑ k : Fin n, Q p.1 k * (∑ k' : Fin n, Qᵀ k k' * y.ofLp (k', p.2)) = y.ofLp p
      calc ∑ k : Fin n, Q p.1 k * ∑ k' : Fin n, Qᵀ k k' * y.ofLp (k', p.2)
          = ∑ k' : Fin n, (∑ k : Fin n, Q p.1 k * Qᵀ k k') * y.ofLp (k', p.2) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k' : Fin n, (if p.1 = k' then (1 : ℝ) else 0) * y.ofLp (k', p.2) := by
            refine Finset.sum_congr rfl fun k' _ => ?_
            have hpk : ∑ k : Fin n, Q p.1 k * Qᵀ k k' = if p.1 = k' then 1 else 0 := by
              have h0 := congrFun (congrFun hQQ p.1) k'
              simpa only [Matrix.mul_apply, Matrix.one_apply] using h0
            rw [hpk]
        _ = y.ofLp p := by simp)
  have hcomp : (fun (A : Fin n → Fin m → ℝ) i j => (Q * Matrix.of A) i j) =
      (matCurryEquiv n m).symm ∘ WithLp.ofLp ∘ Liso ∘ WithLp.toLp 2 ∘ (matCurryEquiv n m) := by
    ext A i j
    simp [matCurryEquiv, Liso, Llin, Matrix.mul_apply]
  rw [hcomp]
  exact (volume_preserving_matCurryEquiv n m).symm.comp
    ((PiLp.volume_preserving_ofLp (Fin n × Fin m)).comp
      (Liso.measurePreserving.comp
        ((PiLp.volume_preserving_toLp (Fin n × Fin m)).comp
          (volume_preserving_matCurryEquiv n m))))

private lemma volume_strip_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : ‖u₀‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    volume {A : Fin n → Fin m → ℝ |
        ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u₀.ofLp)‖ < R} ≤
      ENNReal.ofReal (2 ^ ((n - 1) * m) * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) * R ^ m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨Q, hQQ, hQtQ, hQrow⟩ := householder_orthogonal hn u₀ hu₀
  let f : (Fin n → Fin m → ℝ) → (Fin n → Fin m → ℝ) := fun A i j => (Q * Matrix.of A) i j
  have hf : MeasurePreserving f := volume_preserving_mul_left_orthogonal Q hQQ hQtQ
  let T : Set (Fin n → Fin m → ℝ) :=
    {B | ‖WithLp.toLp 2 (B ⟨0, hn⟩)‖ < R ∧ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → ∀ j : Fin m, |B i j| ≤ 1}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {B : Fin n → Fin m → ℝ | ‖WithLp.toLp 2 (B ⟨0, hn⟩)‖ < R} := by
      have hcont : Continuous (fun B : Fin n → Fin m → ℝ => ‖WithLp.toLp 2 (B ⟨0, hn⟩)‖) :=
        continuous_norm.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp (continuous_apply (⟨0, hn⟩ : Fin n)))
      exact (isOpen_lt hcont continuous_const).measurableSet
    have h2 : MeasurableSet {B : Fin n → Fin m → ℝ | ∀ i : Fin n, i ≠ ⟨0, hn⟩ → ∀ j : Fin m, |B i j| ≤ 1} := by
      have hset : {B : Fin n → Fin m → ℝ | ∀ i : Fin n, i ≠ ⟨0, hn⟩ → ∀ j : Fin m, |B i j| ≤ 1} =
          ⋂ i : Fin n, ⋂ (_ : i ≠ ⟨0, hn⟩), ⋂ j : Fin m, {B : Fin n → Fin m → ℝ | |B i j| ≤ 1} := by
        ext B; simp
      rw [hset]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j => ?_
      have hcont_ij : Continuous (fun B : Fin n → Fin m → ℝ => |B i j|) :=
        continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))
      exact measurableSet_le hcont_ij.measurable measurable_const
    exact h1.inter h2
  have hsub : {A : Fin n → Fin m → ℝ |
      ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u₀.ofLp)‖ < R} ⊆ f ⁻¹' T := by
    intro A ⟨hAnorm, hAu⟩
    refine ⟨?_, fun i _ j => ?_⟩
    · have hrow0 : (f A) ⟨0, hn⟩ = (Matrix.of A)ᵀ *ᵥ u₀.ofLp := by
        ext j
        simp only [f, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hQrow k]
        ring
      rw [hrow0]
      exact hAu
    · have hBnorm : ‖Matrix.of (f A)‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        have hact : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap (Matrix.of (f A))) x =
            WithLp.toLp 2 ((Q * Matrix.of A) *ᵥ x.ofLp) := rfl
        rw [hact, ← Matrix.mulVec_mulVec]
        have hQnorm : ‖WithLp.toLp 2 (Q *ᵥ (Matrix.of A *ᵥ x.ofLp))‖ =
            ‖WithLp.toLp 2 (Matrix.of A *ᵥ x.ofLp)‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          change ∑ i : Fin n, ‖∑ k : Fin n, Q i k * (Matrix.of A *ᵥ x.ofLp) k‖ ^ 2 =
            ∑ k : Fin n, ‖(Matrix.of A *ᵥ x.ofLp) k‖ ^ 2
          simp_rw [Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          calc ∑ k : Fin n, ∑ i : Fin n, ∑ k' : Fin n,
                Q i k * (Matrix.of A *ᵥ x.ofLp) k * (Q i k' * (Matrix.of A *ᵥ x.ofLp) k')
              = ∑ k : Fin n, ∑ k' : Fin n,
                  (∑ i : Fin n, Qᵀ k i * Q i k') *
                    (Matrix.of A *ᵥ x.ofLp) k * (Matrix.of A *ᵥ x.ofLp) k' := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k' _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
            _ = ∑ k : Fin n, (Matrix.of A *ᵥ x.ofLp) k * (Matrix.of A *ᵥ x.ofLp) k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hterm : ∀ k', ∑ i : Fin n, Qᵀ k i * Q i k' = if k = k' then (1 : ℝ) else 0 := fun k' => by
                  have hkk := congrFun (congrFun hQtQ k) k'
                  simpa [Matrix.mul_apply, Matrix.one_apply] using hkk
                simp_rw [hterm]
                simp
        rw [hQnorm]
        calc ‖WithLp.toLp 2 (Matrix.of A *ᵥ x.ofLp)‖ ≤ ‖Matrix.of A‖ * ‖x‖ := (Matrix.of A).l2_opNorm_mulVec x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hAnorm (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      exact abs_entry_le_of_l2OpNorm_le hBnorm i j
  have hm_pre : volume (f ⁻¹' T) = volume T := hf.measure_preimage hT_meas.nullMeasurableSet
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Fin m → ℝ) (fun i => i = ⟨0, hn⟩)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.funUnique {i : Fin n // i = ⟨0, hn⟩} (Fin m → ℝ))
      (MeasurableEquiv.refl ({i : Fin n // i ≠ ⟨0, hn⟩} → Fin m → ℝ)))
  have he1 : MeasurePreserving (MeasurableEquiv.funUnique {i : Fin n // i = ⟨0, hn⟩} (Fin m → ℝ))
      (@volume ({i : Fin n // i = ⟨0, hn⟩} → Fin m → ℝ)
        (@MeasureSpace.pi {i : Fin n // i = ⟨0, hn⟩}
          (Subtype.fintype fun i : Fin n => i = ⟨0, hn⟩)
          (fun _ => Fin m → ℝ) (fun _ => MeasureSpace.pi)))
      volume := by
    convert volume_preserving_funUnique {i : Fin n // i = ⟨0, hn⟩} (Fin m → ℝ)
  have he : MeasurePreserving e :=
    MeasurePreserving.trans
      (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => Fin m → ℝ) (fun i => i = ⟨0, hn⟩))
      (MeasurePreserving.prod he1 (MeasurePreserving.id volume))
  let S₁ : Set (Fin m → ℝ) := WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
  let S₂ : Set ({i : Fin n // i ≠ ⟨0, hn⟩} → Fin m → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_ball.preimage (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable
  have hS₂_meas : MeasurableSet S₂ :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hTe : e ⁻¹' (S₁ ×ˢ S₂) = T := by
    ext B
    simp only [Set.mem_preimage, Set.mem_prod, S₁, S₂, T, Set.mem_ofPred_eq, Metric.mem_ball,
      dist_zero_right, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, ← abs_le]
    have he1 : (e B).1 = B ⟨0, hn⟩ := rfl
    have he2 : (e B).2 = fun i : {i : Fin n // i ≠ ⟨0, hn⟩} => B i.1 := rfl
    rw [he1, he2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi j => h2 ⟨i, hi⟩ j⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i j => h2 i.1 i.2 j⟩
  calc volume {A : Fin n → Fin m → ℝ |
        ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u₀.ofLp)‖ < R}
      ≤ volume (f ⁻¹' T) := measure_mono hsub
    _ = volume T := hm_pre
    _ = volume (e ⁻¹' (S₁ ×ˢ S₂)) := by rw [hTe]
    _ = volume (S₁ ×ˢ S₂) := he.measure_preimage (hS₁_meas.prod hS₂_meas).nullMeasurableSet
    _ = volume S₁ * volume S₂ := by rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R) * volume S₂ := by
        rw [(PiLp.volume_preserving_toLp (Fin m)).measure_preimage measurableSet_ball.nullMeasurableSet]
    _ = ((ENNReal.ofReal R) ^ m * ENNReal.ofReal (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) *
          (2 : ENNReal) ^ ((n - 1) * m) := by
        rw [EuclideanSpace.volume_ball (Fin m) 0 R, Fintype.card_fin]
        congr 1
        have hS2 : volume S₂ = (2 : ENNReal) ^ ((n - 1) * m) := by
          simp only [S₂, MeasureTheory.volume_pi_pi, Real.volume_Icc]
          have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by norm_num
          simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hcard : Fintype.card {i : Fin n // i ≠ ⟨0, hn⟩} = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          rw [hcard, ← pow_mul, mul_comm m (n - 1)]
        exact hS2
    _ = ENNReal.ofReal (2 ^ ((n - 1) * m) * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) * R ^ m) := by
        have hgam : 0 ≤ Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) := by positivity
        rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2)]
        rw [← ENNReal.ofReal_mul (pow_nonneg hR _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

private lemma upper_bound (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∃ C : ℝ, ∀ r ∈ Set.Ioo 0 1,
      (volume (Matrix.of ⁻¹' X n m r)).toReal ≤ C * r ^ (m - n + 1) := by
  have hm : 1 ≤ m := hn.trans hnm
  let cm : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
  let C : ℝ := (n : ℝ) * (4 * Real.sqrt n) ^ (n - 1) *
    (2 ^ ((n - 1) * m) * cm * (Real.sqrt n + 1) ^ m)
  refine ⟨C, fun r ⟨hr0, hr1⟩ => ?_⟩
  let N : ℕ := Nat.ceil (2 * Real.sqrt n / r) + 1
  have hNpos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hNge : 2 * Real.sqrt n / r ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hsqrt_ge : 1 ≤ Real.sqrt n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt this
  have hdiv_ge : 2 ≤ 2 * Real.sqrt n / r := by
    have h1 : 2 ≤ 2 * Real.sqrt n := by linarith
    have h2 : 2 * Real.sqrt n ≤ 2 * Real.sqrt n / r := le_div_self (by positivity) hr0 hr1.le
    exact h1.trans h2
  have hNle : (N : ℝ) ≤ 4 * Real.sqrt n / r := by
    have hceil : (Nat.ceil (2 * Real.sqrt n / r) : ℝ) < 2 * Real.sqrt n / r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hNcast : (N : ℝ) = (Nat.ceil (2 * Real.sqrt n / r) : ℝ) + 1 := by push_cast [N]; rfl
    have h4 : 4 * Real.sqrt n / r = 2 * Real.sqrt n / r + 2 * Real.sqrt n / r := by ring
    linarith
  let Idx := Σ k : Fin n, ({j : Fin n // j ≠ k} → Fin N)
  let w : Idx → (Fin n → ℝ) := fun ⟨k, g⟩ j =>
    if hj : j = k then 1 else -1 + (2 * ((g ⟨j, hj⟩ : ℕ) : ℝ) + 1) / (N : ℝ)
  have hw_norm : ∀ p : Idx, 1 ≤ ‖WithLp.toLp 2 (w p)‖ := fun ⟨k, g⟩ => by
    have hk : |w ⟨k, g⟩ k| ≤ ‖WithLp.toLp 2 (w ⟨k, g⟩)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (w ⟨k, g⟩) : EuclideanSpace ℝ (Fin n)) k
    simpa [w] using hk
  let u₀ : Idx → EuclideanSpace ℝ (Fin n) := fun p =>
    (‖WithLp.toLp 2 (w p)‖)⁻¹ • WithLp.toLp 2 (w p)
  have hu₀_norm : ∀ p : Idx, ‖u₀ p‖ = 1 := fun p => by
    have hp : 0 < ‖WithLp.toLp 2 (w p)‖ := lt_of_lt_of_le zero_lt_one (hw_norm p)
    simp [u₀, norm_smul, inv_mul_cancel₀ hp.ne']
  let R : ℝ := (Real.sqrt n + 1) * r
  have hRpos : 0 ≤ R := by positivity
  have hcover : Matrix.of ⁻¹' X n m r ⊆ ⋃ p : Idx, {A : Fin n → Fin m → ℝ |
      ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (u₀ p).ofLp)‖ < R} := by
    intro A ⟨hAnorm, hAsmin⟩
    obtain ⟨u, hu1, hur⟩ := exists_unit_of_smallestSingularValue_lt hn (Matrix.of A) hAsmin
    obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |u.ofLp i|)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have huk_sq : 1 ≤ (n : ℝ) * (u.ofLp k) ^ 2 := by
      have h1 : ∑ i : Fin n, (u.ofLp i) ^ 2 = 1 := by
        have h2 := congrArg (· ^ 2) hu1
        rw [EuclideanSpace.norm_sq_eq, one_pow] at h2
        simpa [Real.norm_eq_abs, sq_abs] using h2
      calc 1 = ∑ i : Fin n, (u.ofLp i) ^ 2 := h1.symm
        _ ≤ ∑ _i : Fin n, (u.ofLp k) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs (u.ofLp i), ← sq_abs (u.ofLp k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hkmax i (Finset.mem_univ i)) 2
        _ = (n : ℝ) * (u.ofLp k) ^ 2 := by simp
    have huk_abs : 1 / Real.sqrt n ≤ |u.ofLp k| := by
      rw [div_le_iff₀ (by positivity)]
      calc 1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((n : ℝ) * (u.ofLp k) ^ 2) := Real.sqrt_le_sqrt huk_sq
        _ = Real.sqrt n * Real.sqrt ((u.ofLp k) ^ 2) := Real.sqrt_mul (by positivity) _
        _ = |u.ofLp k| * Real.sqrt n := by rw [Real.sqrt_sq_eq_abs, mul_comm]
    have huk_ne : u.ofLp k ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at huk_abs
      have : (0 : ℝ) < 1 / Real.sqrt n := by positivity
      linarith
    have huk_inv : |(u.ofLp k)⁻¹| ≤ Real.sqrt n := by
      rw [abs_inv]
      exact inv_le_of_inv_le₀ (by positivity) (by simpa [one_div] using huk_abs)
    let v : Fin n → ℝ := fun j => (u.ofLp k)⁻¹ * u.ofLp j
    have hv_le : ∀ j : Fin n, |v j| ≤ 1 := fun j => by
      simp only [v, abs_mul, abs_inv]
      rw [inv_mul_le_one₀ (abs_pos.mpr huk_ne)]
      exact hkmax j (Finset.mem_univ j)
    let g : {j : Fin n // j ≠ k} → Fin N := fun ⟨j, _⟩ =>
      ⟨min (N - 1) (Nat.floor ((N : ℝ) * ((v j + 1) / 2))),
        Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNpos zero_lt_one)⟩
    refine Set.mem_iUnion.mpr ⟨⟨k, g⟩, hAnorm, ?_⟩
    have hdiff_coord : ∀ j : Fin n, |v j - w ⟨k, g⟩ j| ≤ 1 / (N : ℝ) := fun j => by
      by_cases hj : j = k
      · subst hj
        simp [w, v, inv_mul_cancel₀ huk_ne]
      · simp only [w, dif_neg hj]
        let t : ℝ := (v j + 1) / 2
        have hv_abs := abs_le.mp (hv_le j)
        have ht0 : 0 ≤ t := by dsimp [t]; linarith [hv_abs.1]
        have ht1 : t ≤ 1 := by dsimp [t]; linarith [hv_abs.2]
        let q : ℕ := Nat.floor ((N : ℝ) * t)
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        have hdiff_t : |t - (2 * ((g ⟨j, hj⟩ : ℕ) : ℝ) + 1) / (2 * (N : ℝ))| ≤ 1 / (2 * (N : ℝ)) := by
          by_cases hq : q ≤ N - 1
          · have hg_eq : (g ⟨j, hj⟩ : ℕ) = q := by
              dsimp [g, t, q]; exact min_eq_right hq
            rw [hg_eq]
            have h1 : (q : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by positivity)
            have h2 : (N : ℝ) * t < (q : ℝ) + 1 := Nat.lt_floor_add_one _
            rw [abs_le]
            constructor <;> field_simp [hNposR.ne'] <;> linarith
          · have hqN : N ≤ q := by omega
            have hq_le : (q : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by positivity)
            have hNt_le : (N : ℝ) * t ≤ (N : ℝ) := by nlinarith
            have hq_geR : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqN
            have ht_eq : t = 1 := by nlinarith
            have hg_eq : (g ⟨j, hj⟩ : ℕ) = N - 1 := by
              dsimp [g, t, q] at hqN ⊢
              exact min_eq_left (Nat.le_trans (Nat.sub_le N 1) hqN)
            rw [hg_eq, ht_eq]
            have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub hNpos, Nat.cast_one]
            rw [hNm1, abs_le]
            constructor <;> field_simp [hNposR.ne'] <;> linarith
        have hvw : v j - (-1 + (2 * ((g ⟨j, hj⟩ : ℕ) : ℝ) + 1) / (N : ℝ)) =
            2 * (t - (2 * ((g ⟨j, hj⟩ : ℕ) : ℝ) + 1) / (2 * (N : ℝ))) := by
          simp only [t]
          field_simp [hNposR.ne']
          ring
        rw [hvw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |t - (2 * ((g ⟨j, hj⟩ : ℕ) : ℝ) + 1) / (2 * (N : ℝ))|
            ≤ 2 * (1 / (2 * (N : ℝ))) := by linarith
          _ = 1 / (N : ℝ) := by field_simp [hNposR.ne']
    have hdiff_l2 : ‖WithLp.toLp 2 (w ⟨k, g⟩ - v)‖ ≤ r / 2 := by
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hsq : ‖WithLp.toLp 2 (w ⟨k, g⟩ - v)‖ ^ 2 ≤ (n : ℝ) * (1 / (N : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm_sq : ∀ j : Fin n,
            ‖(WithLp.toLp 2 (w ⟨k, g⟩ - v) : EuclideanSpace ℝ (Fin n)) j‖ ^ 2 =
              |v j - w ⟨k, g⟩ j| ^ 2 := fun j => by
          rw [PiLp.toLp_apply, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        simp_rw [hterm_sq]
        calc ∑ j : Fin n, |v j - w ⟨k, g⟩ j| ^ 2
            ≤ ∑ _j : Fin n, (1 / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord j) 2
          _ = (n : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
      have hrt : ‖WithLp.toLp 2 (w ⟨k, g⟩ - v)‖ ≤ Real.sqrt n / (N : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        calc Real.sqrt (‖WithLp.toLp 2 (w ⟨k, g⟩ - v)‖ ^ 2)
            ≤ Real.sqrt ((n : ℝ) * (1 / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt n * Real.sqrt ((1 / (N : ℝ)) ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt n / (N : ℝ) := by
            rw [Real.sqrt_sq (by positivity), mul_one_div]
      calc ‖WithLp.toLp 2 (w ⟨k, g⟩ - v)‖ ≤ Real.sqrt n / (N : ℝ) := hrt
        _ ≤ Real.sqrt n / (2 * Real.sqrt n / r) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hNge
        _ = r / 2 := by
          have hsn : Real.sqrt n ≠ 0 := (by positivity : 0 < Real.sqrt n).ne'
          field_simp [hsn, hr0.ne']
    have hAv : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v)‖ < Real.sqrt n * r := by
      have hlin : (Matrix.of A)ᵀ *ᵥ v = (u.ofLp k)⁻¹ • ((Matrix.of A)ᵀ *ᵥ u.ofLp) := by
        change (Matrix.of A)ᵀ *ᵥ ((u.ofLp k)⁻¹ • u.ofLp) = _
        exact Matrix.mulVec_smul _ _ _
      rw [hlin, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      calc |(u.ofLp k)⁻¹| * ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.ofLp)‖
          ≤ Real.sqrt n * ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.ofLp)‖ :=
            mul_le_mul_of_nonneg_right huk_inv (norm_nonneg _)
        _ < Real.sqrt n * r := mul_lt_mul_of_pos_left hur (by positivity)
    have hAw : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ w ⟨k, g⟩)‖ < R := by
      have hsplit : WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ w ⟨k, g⟩) =
          WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v) +
            WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (w ⟨k, g⟩ - v)) := by
        rw [← WithLp.toLp_add, ← Matrix.mulVec_add]
        congr 2
        ext j
        simp
      rw [hsplit]
      calc ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v) + WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (w ⟨k, g⟩ - v))‖
          ≤ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v)‖ +
              ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (w ⟨k, g⟩ - v))‖ := norm_add_le _ _
        _ ≤ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v)‖ + ‖WithLp.toLp 2 (w ⟨k, g⟩ - v)‖ := by
            gcongr
            exact norm_transpose_mulVec_le hAnorm (WithLp.toLp 2 (w ⟨k, g⟩ - v))
        _ < Real.sqrt n * r + r / 2 := add_lt_add_of_lt_of_le hAv hdiff_l2
        _ ≤ (Real.sqrt n + 1) * r := by linarith
    have hw_pos : 1 ≤ ‖WithLp.toLp 2 (w ⟨k, g⟩)‖ := hw_norm ⟨k, g⟩
    have hAu0 : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (u₀ ⟨k, g⟩).ofLp)‖ ≤
        ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ w ⟨k, g⟩)‖ := by
      have hu_lin : (Matrix.of A)ᵀ *ᵥ (u₀ ⟨k, g⟩).ofLp =
          (‖WithLp.toLp 2 (w ⟨k, g⟩)‖)⁻¹ • ((Matrix.of A)ᵀ *ᵥ w ⟨k, g⟩) := by
        change (Matrix.of A)ᵀ *ᵥ ((‖WithLp.toLp 2 (w ⟨k, g⟩)‖)⁻¹ • w ⟨k, g⟩) = _
        exact Matrix.mulVec_smul _ _ _
      rw [hu_lin, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hw_pos))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hw_pos)
    exact lt_of_le_of_lt hAu0 hAw
  have hvol_le : volume (Matrix.of ⁻¹' X n m r) ≤
      ∑ _p : Idx, ENNReal.ofReal (2 ^ ((n - 1) * m) * cm * R ^ m) := by
    calc volume (Matrix.of ⁻¹' X n m r)
        ≤ volume (⋃ p : Idx, {A : Fin n → Fin m → ℝ |
            ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (u₀ p).ofLp)‖ < R}) :=
          measure_mono hcover
      _ ≤ ∑' p : Idx, volume {A : Fin n → Fin m → ℝ |
            ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (u₀ p).ofLp)‖ < R} :=
          measure_iUnion_le _
      _ = ∑ p : Idx, volume {A : Fin n → Fin m → ℝ |
            ‖Matrix.of A‖ ≤ 1 ∧ ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ (u₀ p).ofLp)‖ < R} :=
          tsum_fintype _
      _ ≤ ∑ _p : Idx, ENNReal.ofReal (2 ^ ((n - 1) * m) * cm * R ^ m) := by
          refine Finset.sum_le_sum fun p _ => volume_strip_le hn hm (u₀ p) (hu₀_norm p) hRpos
  have hcard : Fintype.card Idx = n * N ^ (n - 1) := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin]
    have hsub : ∀ k : Fin n, Fintype.card {j : Fin n // j ≠ k} = n - 1 := fun k => by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp_rw [Finset.prod_const, Finset.card_univ, hsub]
    simp [Finset.sum_const, smul_eq_mul]
  have hsum_eq : ∑ _p : Idx, ENNReal.ofReal (2 ^ ((n - 1) * m) * cm * R ^ m) =
      ENNReal.ofReal ((Fintype.card Idx : ℝ) * (2 ^ ((n - 1) * m) * cm * R ^ m)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum_eq, hcard] at hvol_le
  have htoReal : (volume (Matrix.of ⁻¹' X n m r)).toReal ≤
      ((n * N ^ (n - 1) : ℕ) : ℝ) * (2 ^ ((n - 1) * m) * cm * R ^ m) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le
  have hN_pow : (N : ℝ) ^ (n - 1) ≤ (4 * Real.sqrt n / r) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) hNle _
  have hcm_nn : 0 ≤ cm := by positivity
  calc (volume (Matrix.of ⁻¹' X n m r)).toReal
      ≤ (n : ℝ) * (N : ℝ) ^ (n - 1) * (2 ^ ((n - 1) * m) * cm * R ^ m) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using htoReal
    _ ≤ (n : ℝ) * (4 * Real.sqrt n / r) ^ (n - 1) * (2 ^ ((n - 1) * m) * cm * R ^ m) := by
        gcongr
    _ = C * r ^ (m - n + 1) := by
        have hm_eq : m = (n - 1) + (m - n + 1) := by omega
        simp only [C, R]
        rw [div_pow, mul_pow, mul_pow, show r ^ m = r ^ (n - 1) * r ^ (m - n + 1) by rw [← pow_add, ← hm_eq]]
        have hrne : r ≠ 0 := hr0.ne'
        field_simp [hrne]

private lemma lower_bound (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∃ c > 0, ∀ r ∈ Set.Ioo 0 1,
      c * r ^ (m - n + 1) ≤ (volume (Matrix.of ⁻¹' X n m r)).toReal := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let d : ℕ := m - k
  have hd_pos : 1 ≤ d := by omega
  have hkm : k + d = m := by omega
  have hexp : m - (k + 1) + 1 = d := by omega
  rw [hexp]
  let colEquiv : Fin k ⊕ Fin d ≃ Fin m := finSumFinEquiv.trans (Fin.castOrderIso hkm).toEquiv
  let eSplit : (Fin (k + 1) → Fin m → ℝ) ≃ᵐ ((Fin k → Fin m → ℝ) × (Fin k → ℝ)) × (Fin d → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Fin m → ℝ) (Fin.last k)).trans <|
    (MeasurableEquiv.prodComm).trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin k → Fin m → ℝ))
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) colEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)))).trans
    (MeasurableEquiv.prodAssoc).symm
  have heSplit : MeasurePreserving eSplit := by
    have he1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => Fin m → ℝ) (Fin.last k)) :=
      volume_preserving_piFinSuccAbove (fun _ => Fin m → ℝ) (Fin.last k)
    have he2 : MeasurePreserving (MeasurableEquiv.prodComm : (Fin m → ℝ) × (Fin k → Fin m → ℝ) ≃ᵐ _) := by
      change MeasurePreserving (Prod.swap : (Fin m → ℝ) × (Fin k → Fin m → ℝ) → _)
      simpa only [← Measure.volume_eq_prod] using
        (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
          (ν := (volume : Measure (Fin k → Fin m → ℝ))))
    have he3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin k → Fin m → ℝ))
        ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) colEquiv).symm.trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)))) := by
      refine MeasurePreserving.prod (MeasurePreserving.id volume) ?_
      exact (volume_measurePreserving_piCongrLeft (fun _ => ℝ) colEquiv).symm.trans
        (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))
    have he4 : MeasurePreserving (MeasurableEquiv.prodAssoc :
        ((Fin k → Fin m → ℝ) × (Fin k → ℝ)) × (Fin d → ℝ) ≃ᵐ _).symm :=
      volume_preserving_prodAssoc.symm
    exact he4.comp (he3.comp (he2.comp he1))
  let α : ℝ := 1 / (2 * Real.sqrt (k + 1 : ℕ))
  let ε₁ : ℝ := 1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ))
  let ε₂ : ℝ := 1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt m)
  let ε₃ : ℝ := 1 / (16 * ((k + 1 : ℕ) : ℝ))
  have hm_pos : 0 < (m : ℝ) := by
    have : 1 ≤ m := by omega
    positivity
  have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hα : 0 < α := by positivity
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hε₃ : 0 < ε₃ := by positivity
  let U₁ : Set (Fin k → Fin m → ℝ) := Set.univ.pi fun i : Fin k => Set.univ.pi fun j : Fin m =>
    match colEquiv.symm j with
    | Sum.inl j' => Set.Ioo ((if i = j' then α else 0) - ε₁) ((if i = j' then α else 0) + ε₁)
    | Sum.inr _ => Set.Ioo (-ε₂) ε₂
  let U₂ : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Ioo (-ε₃) ε₃
  let U : Set ((Fin k → Fin m → ℝ) × (Fin k → ℝ)) := U₁ ×ˢ U₂
  have hU_open : IsOpen U := by
    refine IsOpen.prod ?_ ?_
    · refine isOpen_set_pi Set.finite_univ fun i _ => isOpen_set_pi Set.finite_univ fun j _ => ?_
      cases colEquiv.symm j <;> exact isOpen_Ioo
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hU_vol_pos : 0 < volume U := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_pos ?_ ?_
    · simp only [U₁, MeasureTheory.volume_pi_pi]
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j _
      cases colEquiv.symm j with
      | inl j' =>
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      | inr _ =>
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    · simp only [U₂, MeasureTheory.volume_pi_pi, Real.volume_Ioo]
      rw [Finset.prod_ne_zero_iff]
      intro _ _
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hU_vol_lt_top : volume U < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_lt_top ?_ ?_
    · simp only [U₁, MeasureTheory.volume_pi_pi]
      refine ENNReal.prod_lt_top fun i _ => ENNReal.prod_lt_top fun j _ => ?_
      cases colEquiv.symm j <;> simp [Real.volume_Ioo]
    · simp only [U₂, MeasureTheory.volume_pi_pi, Real.volume_Ioo]
      exact ENNReal.prod_lt_top fun _ _ => by simp
  let Bmat : (Fin k → Fin m → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
    fun R_rest => Matrix.of fun i j' => R_rest i (colEquiv (Sum.inl j'))
  have hBmat_cont : Continuous Bmat := by
    dsimp only [Bmat]
    exact continuous_matrix fun i j' => (continuous_apply (colEquiv (Sum.inl j'))).comp (continuous_apply i)
  have hU₁_inl : ∀ {R_rest : Fin k → Fin m → ℝ}, R_rest ∈ U₁ → ∀ i j' : Fin k,
      |R_rest i (colEquiv (Sum.inl j')) - (if i = j' then α else 0)| < ε₁ := by
    intro R_rest hR₁ i j'
    have hmem := hR₁ i (Set.mem_univ i) (colEquiv (Sum.inl j')) (Set.mem_univ _)
    simp only [Equiv.symm_apply_apply] at hmem
    exact abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hU₁_inr : ∀ {R_rest : Fin k → Fin m → ℝ}, R_rest ∈ U₁ → ∀ (i : Fin k) (j'' : Fin d),
      |R_rest i (colEquiv (Sum.inr j''))| < ε₂ := by
    intro R_rest hR₁ i j''
    have hmem := hR₁ i (Set.mem_univ i) (colEquiv (Sum.inr j'')) (Set.mem_univ _)
    simp only [Equiv.symm_apply_apply] at hmem
    exact abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hB_lower : ∀ {R_rest : Fin k → Fin m → ℝ}, R_rest ∈ U₁ → ∀ (y : Fin k → ℝ) (i₀ : Fin k),
      (∀ j : Fin k, |y j| ≤ |y i₀|) →
        3 / (8 * Real.sqrt (k + 1 : ℕ)) * |y i₀| ≤ |((Bmat R_rest)ᵀ *ᵥ y) i₀| := by
    intro R_rest hR₁ y i₀ hi₀
    have hsplit : ((Bmat R_rest)ᵀ *ᵥ y) i₀ = α * y i₀ +
        ∑ j : Fin k, (R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j := by
      rw [Matrix.mulVec, dotProduct]
      change ∑ j : Fin k, R_rest j (colEquiv (Sum.inl i₀)) * y j = _
      have hdiag : ∑ j : Fin k, (if j = i₀ then α else 0) * y j = α * y i₀ := by
        simp [ite_mul, zero_mul]
      rw [← hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have herr : |∑ j : Fin k, (R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j| ≤
        (k : ℝ) * ε₁ * |y i₀| := by
      calc |∑ j : Fin k, (R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j|
          ≤ ∑ j : Fin k, |(R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin k, |R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)| * |y j| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ _j : Fin k, ε₁ * |y i₀| := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul (hU₁_inl hR₁ j i₀).le (hi₀ j) (abs_nonneg _) hε₁.le
        _ = (k : ℝ) * ε₁ * |y i₀| := by simp [mul_assoc]
    have hkε₁ : (k : ℝ) * ε₁ ≤ 1 / (8 * Real.sqrt (k + 1 : ℕ)) := by
      simp only [ε₁]
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      calc (k : ℝ) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ)))
          ≤ ((k + 1 : ℕ) : ℝ) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ))) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 1 / (8 * Real.sqrt (k + 1 : ℕ)) := by
            have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
            have hsqne : Real.sqrt (k + 1 : ℕ) ≠ 0 := (by positivity : 0 < Real.sqrt (k + 1 : ℕ)).ne'
            field_simp [hk1ne, hsqne]
    have htri : |α * y i₀| - |∑ j : Fin k, (R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j| ≤
        |((Bmat R_rest)ᵀ *ᵥ y) i₀| := by
      rw [hsplit]
      have h1 := abs_sub_abs_le_abs_sub (α * y i₀)
        (- ∑ j : Fin k, (R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j)
      rw [abs_neg, sub_neg_eq_add] at h1
      exact h1
    have hα_abs : |α * y i₀| = (4 / (8 * Real.sqrt (k + 1 : ℕ))) * |y i₀| := by
      rw [abs_mul, abs_of_pos hα]
      simp only [α]
      have hsqne : Real.sqrt (k + 1 : ℕ) ≠ 0 := (by positivity : 0 < Real.sqrt (k + 1 : ℕ)).ne'
      field_simp [hsqne]
      ring
    have herr2 : |∑ j : Fin k, (R_rest j (colEquiv (Sum.inl i₀)) - (if j = i₀ then α else 0)) * y j| ≤
        1 / (8 * Real.sqrt (k + 1 : ℕ)) * |y i₀| :=
      herr.trans (mul_le_mul_of_nonneg_right hkε₁ (abs_nonneg _))
    have hdiff : 4 / (8 * Real.sqrt (k + 1 : ℕ)) * |y i₀| - 1 / (8 * Real.sqrt (k + 1 : ℕ)) * |y i₀| =
        3 / (8 * Real.sqrt (k + 1 : ℕ)) * |y i₀| := by ring
    linarith
  have hB_det_ne : ∀ {R_rest : Fin k → Fin m → ℝ}, R_rest ∈ U₁ → (Bmat R_rest)ᵀ.det ≠ 0 := by
    intro R_rest hR₁ hdet0
    obtain ⟨y, hyne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyne
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin k => |y j|)
      ⟨i, Finset.mem_univ i⟩
    have hyi₀ : 0 < |y i₀| := lt_of_lt_of_le (abs_pos.mpr hi) (hi₀ i (Finset.mem_univ i))
    have hlow := hB_lower hR₁ y i₀ (fun j => hi₀ j (Finset.mem_univ j))
    have h0 : |((Bmat R_rest)ᵀ *ᵥ y) i₀| = 0 := by simp [hy0]
    rw [h0] at hlow
    have hpos : 0 < 3 / (8 * Real.sqrt (k + 1 : ℕ)) * |y i₀| := by positivity
    linarith
  let cVec : ((Fin k → Fin m → ℝ) × (Fin k → ℝ)) → (Fin k → ℝ) :=
    fun p => (Bmat p.1)ᵀ⁻¹ *ᵥ p.2
  have hcVec_cont : ContinuousOn cVec U := by
    have hinv_cont : ContinuousOn (fun R_rest : Fin k → Fin m → ℝ => (Bmat R_rest)ᵀ⁻¹) U₁ := by
      have h_eq : Set.EqOn (fun R_rest : Fin k → Fin m → ℝ => (Bmat R_rest)ᵀ⁻¹)
          (fun R_rest => (Bmat R_rest)ᵀ.det⁻¹ • (Bmat R_rest)ᵀ.adjugate) U₁ := fun R_rest _ => by
        dsimp only
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      refine ContinuousOn.congr ?_ h_eq
      intro R_rest hR₁
      have hdet_ne : (Bmat R_rest)ᵀ.det ≠ 0 := hB_det_ne hR₁
      have hBt : Continuous (fun X : Fin k → Fin m → ℝ => (Bmat X)ᵀ) := hBmat_cont.matrix_transpose
      exact ((hBt.matrix_det.continuousAt.inv₀ hdet_ne).smul hBt.matrix_adjugate.continuousAt).continuousWithinAt
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).comp_continuousOn
      ((hinv_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
        continuous_snd.continuousOn)
  let yStar : ((Fin k → Fin m → ℝ) × (Fin k → ℝ)) → (Fin d → ℝ) :=
    fun p j'' => ∑ i : Fin k, cVec p i * p.1 i (colEquiv (Sum.inr j''))
  have hyStar_cont : ContinuousOn yStar U := by
    rw [continuousOn_pi]
    intro j''
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp_continuousOn hcVec_cont).mul
      (((continuous_apply (colEquiv (Sum.inr j''))).comp ((continuous_apply i).comp continuous_fst)).continuousOn)
  let denom : ℝ := 4 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ))
  have hdenom : 0 < denom := by positivity
  let cVal : ℝ := (volume U).toReal * (2 / denom) ^ d
  have hcVal_pos : 0 < cVal := by
    have hUreal : 0 < (volume U).toReal :=
      ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt_top.ne
    positivity
  refine ⟨cVal, hcVal_pos, fun r ⟨hr0, hr1⟩ => ?_⟩
  let δ : ℝ := r / denom
  have hδ : 0 < δ := by positivity
  let Good : Set (((Fin k → Fin m → ℝ) × (Fin k → ℝ)) × (Fin d → ℝ)) :=
    {q | q.1 ∈ U ∧ ∀ j'' : Fin d, |q.2 j'' - yStar q.1 j''| < δ}
  have hGood_open : IsOpen Good := by
    have hsub_open : IsOpen (U ×ˢ Set.univ : Set (((Fin k → Fin m → ℝ) × (Fin k → ℝ)) × (Fin d → ℝ))) :=
      hU_open.prod isOpen_univ
    have hcont_diff : ContinuousOn (fun q : (((Fin k → Fin m → ℝ) × (Fin k → ℝ)) × (Fin d → ℝ)) =>
        fun j'' => |q.2 j'' - yStar q.1 j''|) (U ×ˢ Set.univ) := by
      rw [continuousOn_pi]
      intro j''
      refine continuous_abs.comp_continuousOn ?_
      exact ((continuous_apply j'').comp continuous_snd).continuousOn.sub
        (((continuous_apply j'').comp_continuousOn hyStar_cont).comp
          continuous_fst.continuousOn (fun q hq => hq.1))
    have hpre : Good = (U ×ˢ Set.univ) ∩
        (fun q : (((Fin k → Fin m → ℝ) × (Fin k → ℝ)) × (Fin d → ℝ)) =>
          fun j'' => |q.2 j'' - yStar q.1 j''|) ⁻¹' (Set.univ.pi fun _ => Set.Iio δ) := by
      ext q
      simp [Good]
    rw [hpre]
    exact hcont_diff.isOpen_inter_preimage hsub_open (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio)
  have hGood_sub : eSplit ⁻¹' Good ⊆ Matrix.of ⁻¹' X (k + 1) m r := by
    intro A hA
    obtain ⟨⟨hR₁, hv_head⟩, hv_tail⟩ := hA
    let q := eSplit A
    have hq_fst1 : q.1.1 = fun i => A i.castSucc := by
      ext i j
      simp [q, eSplit, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm,
        MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr]
      rfl
    have hq_fst2 : q.1.2 = fun j' => A (Fin.last k) (colEquiv (Sum.inl j')) := by
      ext j'
      simp [q, eSplit, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm,
        MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr,
        MeasurableEquiv.coe_sumPiEquivProdPi]
      rfl
    have hq_snd : q.2 = fun j'' => A (Fin.last k) (colEquiv (Sum.inr j'')) := by
      ext j''
      simp [q, eSplit, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm,
        MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr,
        MeasurableEquiv.coe_sumPiEquivProdPi]
      rfl
    have hBc : (Bmat q.1.1)ᵀ *ᵥ cVec q.1 = q.1.2 := by
      have hisUnit : IsUnit (Bmat q.1.1)ᵀ.det := Ne.isUnit (hB_det_ne hR₁)
      dsimp only [cVec]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hisUnit, Matrix.one_mulVec]
    have hc_bound : ∀ i : Fin k, |cVec q.1 i| ≤ 1 / (6 * Real.sqrt (k + 1 : ℕ)) := fun i => by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin k => |cVec q.1 j|)
        ⟨i, Finset.mem_univ i⟩
      have hlow := hB_lower hR₁ (cVec q.1) i₀ (fun j => hi₀ j (Finset.mem_univ j))
      have hhead_lt : |((Bmat q.1.1)ᵀ *ᵥ cVec q.1) i₀| < ε₃ := by
        rw [hBc]
        have hm2 := hv_head i₀ (Set.mem_univ i₀)
        exact abs_lt.mpr ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
      have hle_i₀ : 3 / (8 * Real.sqrt (k + 1 : ℕ)) * |cVec q.1 i₀| < ε₃ :=
        lt_of_le_of_lt hlow hhead_lt
      have hi₀_bound : |cVec q.1 i₀| ≤ 1 / (6 * Real.sqrt (k + 1 : ℕ)) := by
        have hsqne : Real.sqrt (k + 1 : ℕ) ≠ 0 := (by positivity : 0 < Real.sqrt (k + 1 : ℕ)).ne'
        have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
        have hsq_sq : Real.sqrt (k + 1 : ℕ) * Real.sqrt (k + 1 : ℕ) = ((k + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt hk1_pos.le
        have hmul : |cVec q.1 i₀| < ε₃ * (8 * Real.sqrt (k + 1 : ℕ) / 3) := by
          calc |cVec q.1 i₀| = (3 / (8 * Real.sqrt (k + 1 : ℕ)) * |cVec q.1 i₀|) *
                (8 * Real.sqrt (k + 1 : ℕ) / 3) := by field_simp [hsqne]
            _ < ε₃ * (8 * Real.sqrt (k + 1 : ℕ) / 3) :=
                mul_lt_mul_of_pos_right hle_i₀ (by positivity)
        have hrhs : ε₃ * (8 * Real.sqrt (k + 1 : ℕ) / 3) = 1 / (6 * Real.sqrt (k + 1 : ℕ)) := by
          simp only [ε₃]
          rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
          calc (1 * (8 * Real.sqrt (k + 1 : ℕ))) * (6 * Real.sqrt (k + 1 : ℕ))
              = 48 * (Real.sqrt (k + 1 : ℕ) * Real.sqrt (k + 1 : ℕ)) := by ring
            _ = 48 * ((k + 1 : ℕ) : ℝ) := by rw [hsq_sq]
            _ = 1 * (16 * ((k + 1 : ℕ) : ℝ) * 3) := by ring
        linarith
      exact (hi₀ i (Finset.mem_univ i)).trans hi₀_bound
    have hyStar_bound : ∀ j'' : Fin d, |yStar q.1 j''| ≤ 1 / (48 * Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)) := fun j'' => by
      calc |yStar q.1 j''|
          = |∑ i : Fin k, cVec q.1 i * q.1.1 i (colEquiv (Sum.inr j''))| := rfl
        _ ≤ ∑ i : Fin k, |cVec q.1 i * q.1.1 i (colEquiv (Sum.inr j''))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin k, |cVec q.1 i| * |q.1.1 i (colEquiv (Sum.inr j''))| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ _i : Fin k, (1 / (6 * Real.sqrt (k + 1 : ℕ))) * ε₂ := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul (hc_bound i) (hU₁_inr hR₁ i j'').le (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * ((1 / (6 * Real.sqrt (k + 1 : ℕ))) * ε₂) := by simp
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((1 / (6 * Real.sqrt (k + 1 : ℕ))) * ε₂) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
        _ = 1 / (48 * Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)) := by
            simp only [ε₂]
            have hsqne : Real.sqrt (k + 1 : ℕ) ≠ 0 := (by positivity : 0 < Real.sqrt (k + 1 : ℕ)).ne'
            have hmsqne : Real.sqrt (m : ℝ) ≠ 0 := (by positivity : 0 < Real.sqrt (m : ℝ)).ne'
            have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
            field_simp [hsqne, hmsqne, hk1ne]
            ring
    have hv_tail_bound : ∀ j'' : Fin d, |q.2 j''| ≤ 1 / (3 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ))) := fun j'' => by
      have hdiff := hv_tail j''
      have htri : |q.2 j''| ≤ |yStar q.1 j''| + |q.2 j'' - yStar q.1 j''| := by
        calc |q.2 j''| = |yStar q.1 j'' + (q.2 j'' - yStar q.1 j'')| := by ring_nf
          _ ≤ |yStar q.1 j''| + |q.2 j'' - yStar q.1 j''| := abs_add_le _ _
      have hsqrt_prod : Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ)) = Real.sqrt m * Real.sqrt (k + 1 : ℕ) :=
        Real.sqrt_mul hm_pos.le _
      have hδ_le : δ ≤ 1 / (4 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
        simp only [δ, denom]
        exact div_le_div_of_nonneg_right hr1.le (by positivity)
      calc |q.2 j''| ≤ |yStar q.1 j''| + δ := htri.trans (by linarith)
        _ ≤ 1 / (48 * Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)) +
              1 / (4 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ))) := add_le_add (hyStar_bound j'') hδ_le
        _ ≤ 1 / (3 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
            rw [hsqrt_prod]
            have hmkn : 0 < Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ) := by positivity
            have h13 : (1 : ℝ) / 48 + 1 / 4 ≤ 1 / 3 := by norm_num
            calc 1 / (48 * Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)) +
                    1 / (4 * (Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)))
                = (1 / 48 + 1 / 4) / (Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)) := by ring
              _ ≤ (1 / 3) / (Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ)) :=
                  div_le_div_of_nonneg_right h13 hmkn.le
              _ = 1 / (3 * (Real.sqrt (m : ℝ) * Real.sqrt (k + 1 : ℕ))) := by ring
    have hFrob : ∑ i : Fin (k + 1), ∑ j : Fin m, (A i j) ^ 2 ≤ 1 := by
      rw [Fin.sum_univ_castSucc]
      have hrest_sq : ∑ i : Fin k, ∑ j : Fin m, (A i.castSucc j) ^ 2 ≤ 27 / 64 := by
        have hcol_split : ∀ i : Fin k, ∑ j : Fin m, (A i.castSucc j) ^ 2 =
            (∑ j' : Fin k, (A i.castSucc (colEquiv (Sum.inl j'))) ^ 2) +
              (∑ j'' : Fin d, (A i.castSucc (colEquiv (Sum.inr j''))) ^ 2) := fun i => by
          rw [← Fintype.sum_equiv colEquiv _ (fun j => (A i.castSucc j) ^ 2) (fun _ => rfl),
            Fintype.sum_sum_type]
        simp_rw [hcol_split, Finset.sum_add_distrib]
        have hsq_inl : ∀ i j' : Fin k, (q.1.1 i (colEquiv (Sum.inl j'))) ^ 2 ≤
            (if i = j' then (5 / (8 * Real.sqrt (k + 1 : ℕ))) ^ 2 else ε₁ ^ 2) := fun i j' => by
          have hbd := hU₁_inl hR₁ i j'
          by_cases hij : i = j'
          · subst hij
            simp only [↓reduceIte]
            have habs : |q.1.1 i (colEquiv (Sum.inl i))| ≤ 5 / (8 * Real.sqrt (k + 1 : ℕ)) := by
              have htri : |q.1.1 i (colEquiv (Sum.inl i))| ≤ α + ε₁ := by
                have hbd' : |q.1.1 i (colEquiv (Sum.inl i)) - α| < ε₁ := by
                  simpa only [↓reduceIte] using hbd
                have htri_raw := abs_sub_abs_le_abs_sub (q.1.1 i (colEquiv (Sum.inl i))) α
                rw [abs_of_pos hα] at htri_raw
                linarith
              have hsum : α + ε₁ ≤ 5 / (8 * Real.sqrt (k + 1 : ℕ)) := by
                simp only [α, ε₁]
                have hk1ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                have hsqne : Real.sqrt (k + 1 : ℕ) ≠ 0 := (by positivity : 0 < Real.sqrt (k + 1 : ℕ)).ne'
                calc 1 / (2 * Real.sqrt (k + 1 : ℕ)) +
                        1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ))
                    ≤ 1 / (2 * Real.sqrt (k + 1 : ℕ)) + 1 / (8 * 1 * Real.sqrt (k + 1 : ℕ)) := by gcongr
                  _ = 5 / (8 * Real.sqrt (k + 1 : ℕ)) := by field_simp [hsqne]; ring
              exact htri.trans hsum
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          · simp only [hij, ↓reduceIte]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hij] using hbd.le) 2
        have hsum_inl : ∑ i : Fin k, ∑ j' : Fin k, (A i.castSucc (colEquiv (Sum.inl j'))) ^ 2 ≤
            25 / 64 + 1 / 64 := by
          calc ∑ i : Fin k, ∑ j' : Fin k, (A i.castSucc (colEquiv (Sum.inl j'))) ^ 2
              = ∑ i : Fin k, ∑ j' : Fin k, (q.1.1 i (colEquiv (Sum.inl j'))) ^ 2 := by
                simp_rw [hq_fst1]
            _ ≤ ∑ i : Fin k, ∑ j' : Fin k,
                  (if i = j' then (5 / (8 * Real.sqrt (k + 1 : ℕ))) ^ 2 else ε₁ ^ 2) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j' _ => hsq_inl i j'
            _ ≤ ∑ i : Fin k, ∑ j' : Fin k,
                  ((if i = j' then (5 / (8 * Real.sqrt (k + 1 : ℕ))) ^ 2 else 0) + ε₁ ^ 2) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j' _ => ?_
                split_ifs <;> linarith [sq_nonneg ε₁]
            _ = (k : ℝ) * (5 / (8 * Real.sqrt (k + 1 : ℕ))) ^ 2 + (k : ℝ) * ((k : ℝ) * ε₁ ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ 25 / 64 + 1 / 64 := by
                have hdiag_le : (k : ℝ) * (5 / (8 * Real.sqrt (k + 1 : ℕ))) ^ 2 ≤ 25 / 64 := by
                  rw [div_pow, mul_pow, Real.sq_sqrt hk1_pos.le]
                  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                  calc (k : ℝ) * (5 ^ 2 / (8 ^ 2 * ((k + 1 : ℕ) : ℝ)))
                      ≤ ((k + 1 : ℕ) : ℝ) * (5 ^ 2 / (8 ^ 2 * ((k + 1 : ℕ) : ℝ))) :=
                        mul_le_mul_of_nonneg_right hk_le (by positivity)
                    _ = 25 / 64 := by field_simp [hk1_pos.ne']; ring
                have hoff_le : (k : ℝ) * ((k : ℝ) * ε₁ ^ 2) ≤ 1 / 64 := by
                  simp only [ε₁]
                  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                  have hk1ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                  calc (k : ℝ) * ((k : ℝ) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ))) ^ 2)
                      ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
                          (1 / (8 * ((k + 1 : ℕ) : ℝ) * 1)) ^ 2) := by gcongr; exact Real.one_le_sqrt.mpr hk1ge
                    _ = 1 / 64 := by field_simp [hk1_pos.ne']; ring
                linarith
        have hsum_inr : ∑ i : Fin k, ∑ j'' : Fin d, (A i.castSucc (colEquiv (Sum.inr j''))) ^ 2 ≤
            1 / 64 := by
          calc ∑ i : Fin k, ∑ j'' : Fin d, (A i.castSucc (colEquiv (Sum.inr j''))) ^ 2
              = ∑ i : Fin k, ∑ j'' : Fin d, (q.1.1 i (colEquiv (Sum.inr j''))) ^ 2 := by
                simp_rw [hq_fst1]
            _ ≤ ∑ _i : Fin k, ∑ _j'' : Fin d, ε₂ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j'' _ => ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hU₁_inr hR₁ i j'').le 2
            _ = (k : ℝ) * ((d : ℝ) * ε₂ ^ 2) := by simp
            _ ≤ 1 / 64 := by
                simp only [ε₂]
                have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                have hd_le : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
                calc (k : ℝ) * ((d : ℝ) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt m)) ^ 2)
                    ≤ ((k + 1 : ℕ) : ℝ) * ((m : ℝ) *
                        (1 / (8 * ((k + 1 : ℕ) : ℝ) * Real.sqrt m)) ^ 2) := by gcongr
                  _ = 1 / (64 * ((k + 1 : ℕ) : ℝ)) := by
                      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
                      field_simp [hk1_pos.ne', hm_pos.ne']; ring
                  _ ≤ 1 / 64 := by
                      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      have hlast_sq : ∑ j : Fin m, (A (Fin.last k) j) ^ 2 ≤ 1 / 256 + 1 / 9 := by
        rw [← Fintype.sum_equiv colEquiv _ (fun j => (A (Fin.last k) j) ^ 2) (fun _ => rfl),
          Fintype.sum_sum_type]
        have h1 : ∑ j' : Fin k, (A (Fin.last k) (colEquiv (Sum.inl j'))) ^ 2 ≤ 1 / 256 := by
          calc ∑ j' : Fin k, (A (Fin.last k) (colEquiv (Sum.inl j'))) ^ 2
              = ∑ j' : Fin k, (q.1.2 j') ^ 2 := by simp_rw [hq_fst2]
            _ ≤ ∑ _j' : Fin k, ε₃ ^ 2 := by
                refine Finset.sum_le_sum fun j' _ => ?_
                rw [← sq_abs]
                have hm2 := hv_head j' (Set.mem_univ j')
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ⟨by linarith [hm2.1], by linarith [hm2.2]⟩).le 2
            _ = (k : ℝ) * ε₃ ^ 2 := by simp
            _ ≤ 1 / 256 := by
                simp only [ε₃]
                have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                have hk1ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                calc (k : ℝ) * (1 / (16 * ((k + 1 : ℕ) : ℝ))) ^ 2
                    ≤ ((k + 1 : ℕ) : ℝ) * (1 / (16 * ((k + 1 : ℕ) : ℝ))) ^ 2 := by gcongr
                  _ = 1 / (256 * ((k + 1 : ℕ) : ℝ)) := by field_simp [hk1_pos.ne']; ring
                  _ ≤ 1 / 256 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have h2 : ∑ j'' : Fin d, (A (Fin.last k) (colEquiv (Sum.inr j''))) ^ 2 ≤ 1 / 9 := by
          calc ∑ j'' : Fin d, (A (Fin.last k) (colEquiv (Sum.inr j''))) ^ 2
              = ∑ j'' : Fin d, (q.2 j'') ^ 2 := by simp_rw [hq_snd]
            _ ≤ ∑ _j'' : Fin d, (1 / (3 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ)))) ^ 2 := by
                refine Finset.sum_le_sum fun j'' _ => ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hv_tail_bound j'') 2
            _ = (d : ℝ) * (1 / (3 * Real.sqrt ((m : ℝ) * ((k + 1 : ℕ) : ℝ)))) ^ 2 := by simp
            _ ≤ 1 / 9 := by
                rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
                have hd_le : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
                have hk1ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                calc (d : ℝ) * (1 / (3 ^ 2 * ((m : ℝ) * ((k + 1 : ℕ) : ℝ))))
                    ≤ (m : ℝ) * (1 / (3 ^ 2 * ((m : ℝ) * 1))) := by gcongr
                  _ = 1 / 9 := by field_simp [hm_pos.ne']; ring
        linarith
      linarith
    have hAnorm : ‖Matrix.of A‖ ≤ 1 := l2OpNorm_le_one_of_frobenius_le_one hFrob
    let u_tilde : Fin (k + 1) → ℝ := Fin.snoc (-cVec q.1) 1
    have hu_tilde_ge : 1 ≤ ‖WithLp.toLp 2 u_tilde‖ := by
      have hk_last : |u_tilde (Fin.last k)| ≤ ‖WithLp.toLp 2 u_tilde‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 u_tilde : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
      simpa [u_tilde, Fin.snoc_last] using hk_last
    have hu_tilde_pos : 0 < ‖WithLp.toLp 2 u_tilde‖ := lt_of_lt_of_le zero_lt_one hu_tilde_ge
    let u : EuclideanSpace ℝ (Fin (k + 1)) := (‖WithLp.toLp 2 u_tilde‖)⁻¹ • WithLp.toLp 2 u_tilde
    have hu1 : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hu_tilde_pos.ne']
    have hAtu_tilde : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u_tilde)‖ < r := by
      have hsq_lt : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u_tilde)‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ j : Fin m, ‖((Matrix.of A)ᵀ *ᵥ u_tilde) j‖ ^ 2 < r ^ 2
        simp_rw [Real.norm_eq_abs, sq_abs]
        rw [← Fintype.sum_equiv colEquiv _ (fun j => (((Matrix.of A)ᵀ *ᵥ u_tilde) j) ^ 2) (fun _ => rfl),
          Fintype.sum_sum_type]
        have hmv_eq : ∀ j : Fin m, ((Matrix.of A)ᵀ *ᵥ u_tilde) j =
            (∑ i : Fin k, (-cVec q.1 i) * A i.castSucc j) + A (Fin.last k) j := fun j => by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
          simp only [Matrix.transpose_apply, Matrix.of_apply, u_tilde, Fin.snoc_castSucc,
            Fin.snoc_last, Pi.neg_apply, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hzero : ∑ j' : Fin k, (((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inl j'))) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          have hj0 : ((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inl j')) = 0 := by
            rw [hmv_eq]
            have hbc_j : (∑ i : Fin k, A i.castSucc (colEquiv (Sum.inl j')) * cVec q.1 i) =
                A (Fin.last k) (colEquiv (Sum.inl j')) := by
              have h0 := congrFun hBc j'
              rw [Matrix.mulVec, dotProduct] at h0
              simp only [Matrix.transpose_apply, Bmat, Matrix.of_apply, hq_fst1, hq_fst2] at h0
              exact h0
            simp only [neg_mul, Finset.sum_neg_distrib]
            have hsum_comm : ∑ i : Fin k, cVec q.1 i * A i.castSucc (colEquiv (Sum.inl j')) =
                A (Fin.last k) (colEquiv (Sum.inl j')) := by
              rw [← hbc_j]
              refine Finset.sum_congr rfl fun i _ => mul_comm _ _
            linarith
          simp [hj0]
        have htail_lt : ∑ j'' : Fin d, (((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inr j''))) ^ 2 < r ^ 2 := by
          have hterm_lt : ∀ j'' : Fin d,
              |((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inr j''))| < δ := fun j'' => by
            have heq : ((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inr j'')) =
                q.2 j'' - yStar q.1 j'' := by
              rw [hmv_eq]
              simp only [yStar, hq_fst1, hq_snd, neg_mul, Finset.sum_neg_distrib]
              ring
            rw [heq]
            exact hv_tail j''
          have hsum_d : ∑ j'' : Fin d, (((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inr j''))) ^ 2 <
              (d : ℝ) * δ ^ 2 := by
            have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
            calc ∑ j'' : Fin d, (((Matrix.of A)ᵀ *ᵥ u_tilde) (colEquiv (Sum.inr j''))) ^ 2
                < ∑ _j'' : Fin d, δ ^ 2 := by
                  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j'' _ => ?_
                  rw [← sq_abs]
                  exact pow_lt_pow_left₀ (hterm_lt j'') (abs_nonneg _) two_ne_zero
              _ = (d : ℝ) * δ ^ 2 := by simp
          have hd_bound : (d : ℝ) * δ ^ 2 < r ^ 2 := by
            simp only [δ, denom, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) * ((k + 1 : ℕ) : ℝ))]
            have hd_le : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
            have hk1ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            calc (d : ℝ) * (r ^ 2 / (4 ^ 2 * ((m : ℝ) * ((k + 1 : ℕ) : ℝ))))
                ≤ (m : ℝ) * (r ^ 2 / (4 ^ 2 * ((m : ℝ) * 1))) := by gcongr
              _ = r ^ 2 / 16 := by field_simp [hm_pos.ne']; ring
              _ < r ^ 2 := by linarith [sq_pos_of_pos hr0]
          exact hsum_d.trans hd_bound
        linarith
      exact (sq_lt_sq₀ (norm_nonneg _) hr0.le).mp hsq_lt
    have hAtu : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.ofLp)‖ < r := by
      have hlin : (Matrix.of A)ᵀ *ᵥ u.ofLp =
          (‖WithLp.toLp 2 u_tilde‖)⁻¹ • ((Matrix.of A)ᵀ *ᵥ u_tilde) := by
        change (Matrix.of A)ᵀ *ᵥ ((‖WithLp.toLp 2 u_tilde‖)⁻¹ • u_tilde) = _
        exact Matrix.mulVec_smul _ _ _
      rw [hlin, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_tilde_pos)]
      calc (‖WithLp.toLp 2 u_tilde‖)⁻¹ * ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u_tilde)‖
          ≤ 1 * ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u_tilde)‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hu_tilde_ge) (norm_nonneg _)
        _ = ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u_tilde)‖ := one_mul _
        _ < r := hAtu_tilde
    exact ⟨hAnorm, smallestSingularValue_lt_of_exists_unit (Nat.succ_pos k) (Matrix.of A) ⟨u, hu1, hAtu⟩⟩
  have hGood_vol : volume Good = volume U * ENNReal.ofReal ((2 * δ) ^ d) := by
    classical
    rw [Measure.volume_eq_prod, Measure.prod_apply hGood_open.measurableSet]
    have hsl : ∀ q1 : ((Fin k → Fin m → ℝ) × (Fin k → ℝ)),
        volume (Prod.mk q1 ⁻¹' Good) = U.indicator (fun _ => ENNReal.ofReal ((2 * δ) ^ d)) q1 := fun q1 => by
      by_cases hq1 : q1 ∈ U
      · rw [Set.indicator_of_mem hq1]
        have hbox : Prod.mk q1 ⁻¹' Good =
            Set.univ.pi fun j'' : Fin d => Set.Ioo (yStar q1 j'' - δ) (yStar q1 j'' + δ) := by
          ext v
          simp only [Set.mem_preimage, Good, Set.mem_ofPred_eq, hq1, true_and, Set.mem_pi,
            Set.mem_univ, forall_true_left, Set.mem_Ioo, abs_lt, sub_lt_iff_lt_add,
            lt_sub_iff_add_lt]
          constructor <;> intro h j'' <;> exact ⟨by linarith [(h j'').1], by linarith [(h j'').2]⟩
        rw [hbox, MeasureTheory.volume_pi_pi]
        simp_rw [Real.volume_Ioo]
        have h2δ : ∀ j'' : Fin d, ENNReal.ofReal (yStar q1 j'' + δ - (yStar q1 j'' - δ)) = ENNReal.ofReal (2 * δ) :=
          fun _ => by congr 1; ring
        simp_rw [h2δ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (ENNReal.ofReal_pow (by positivity) d).symm
      · rw [Set.indicator_of_notMem hq1]
        have hempty : Prod.mk q1 ⁻¹' Good = ∅ := by
          ext v; simp [Good, hq1]
        rw [hempty, measure_empty]
    simp_rw [hsl]
    rw [lintegral_indicator hU_open.measurableSet, setLIntegral_const, mul_comm]
  have hvol_ge : volume Good ≤ volume (Matrix.of ⁻¹' X (k + 1) m r) := by
    calc volume Good = volume (eSplit ⁻¹' Good) :=
          (heSplit.measure_preimage hGood_open.measurableSet.nullMeasurableSet).symm
      _ ≤ volume (Matrix.of ⁻¹' X (k + 1) m r) := measure_mono hGood_sub
  have hvol_fin : volume (Matrix.of ⁻¹' X (k + 1) m r) ≠ ⊤ := by
    have hbox : Matrix.of ⁻¹' X (k + 1) m r ⊆
        Set.univ.pi fun _ : Fin (k + 1) => Set.univ.pi fun _ : Fin m => Set.Icc (-1 : ℝ) 1 := by
      intro A ⟨hAnorm, _⟩ i _ j _
      exact abs_le.mp (abs_entry_le_of_l2OpNorm_le hAnorm i j)
    have hbox_lt : volume (Set.univ.pi fun _ : Fin (k + 1) =>
        Set.univ.pi fun _ : Fin m => Set.Icc (-1 : ℝ) 1) < ⊤ := by
      rw [MeasureTheory.volume_pi_pi]
      refine ENNReal.prod_lt_top fun _ _ => ?_
      rw [MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt (measure_mono hbox) hbox_lt).ne
  have hreal_ge : (volume Good).toReal ≤ (volume (Matrix.of ⁻¹' X (k + 1) m r)).toReal :=
    ENNReal.toReal_mono hvol_fin hvol_ge
  have hGood_real : (volume Good).toReal = cVal * r ^ d := by
    rw [hGood_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num) hδ.le) d)]
    dsimp only [cVal, δ]
    rw [show 2 * (r / denom) = (2 / denom) * r by ring, mul_pow, mul_assoc]
  linarith

private noncomputable def toRowsEquiv (n m : ℕ) : (Fin n → Fin m → ℝ) ≃ᵐ Rows n m :=
  ({ toFun := fun A i => WithLp.toLp 2 (A i)
     invFun := fun B i => (B i).ofLp
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_pi fun i =>
       (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp (continuous_apply i)
     continuous_invFun := continuous_pi fun i =>
       (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).comp (continuous_apply i) } :
    (Fin n → Fin m → ℝ) ≃ₜ Rows n m).toMeasurableEquiv

private lemma volume_preserving_toRowsEquiv (n m : ℕ) :
    MeasurePreserving (toRowsEquiv n m) := by
  refine ⟨(toRowsEquiv n m).measurable, ?_⟩
  refine Eq.symm (Measure.pi_eq
    (μ := fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin m)))) fun s hs => ?_)
  rw [Measure.map_apply (toRowsEquiv n m).measurable (MeasurableSet.univ_pi hs)]
  have hpre : toRowsEquiv n m ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => WithLp.toLp 2 ⁻¹' s i := by
    ext A; simp [toRowsEquiv]
  rw [hpre, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (PiLp.volume_preserving_toLp (Fin m)).measure_preimage (hs i).nullMeasurableSet

private lemma volume_X_ne_top (n m : ℕ) (r : ℝ) :
    volume (Matrix.of ⁻¹' X n m r) ≠ ⊤ := by
  have hbox : Matrix.of ⁻¹' X n m r ⊆
      Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin m => Set.Icc (-1 : ℝ) 1 := by
    intro A ⟨hAnorm, _⟩ i _ j _
    exact abs_le.mp (abs_entry_le_of_l2OpNorm_le hAnorm i j)
  have hbox_lt : volume (Set.univ.pi fun _ : Fin n =>
      Set.univ.pi fun _ : Fin m => Set.Icc (-1 : ℝ) 1) < ⊤ := by
    rw [MeasureTheory.volume_pi_pi]
    refine ENNReal.prod_lt_top fun _ _ => ?_
    rw [MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  exact (lt_of_le_of_lt (measure_mono hbox) hbox_lt).ne

private lemma volume_region_eq_volume_X {n m : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    volume (region n m r) = volume (Matrix.of ⁻¹' X n m r) := by
  have he := volume_preserving_toRowsEquiv n m
  have hcomb : ∀ (A : Fin n → Fin m → ℝ) (u : E n),
      combine (toRowsEquiv n m A) u = WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.ofLp) := fun A u => by
    ext j
    change (∑ i : Fin n, u i • WithLp.toLp 2 (A i)).ofLp j = ((Matrix.of A)ᵀ *ᵥ u.ofLp) j
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hpre : toRowsEquiv n m ⁻¹' region n m r = Matrix.of ⁻¹' X n m r := by
    ext A
    simp only [Set.mem_preimage, region, Set.mem_ofPred_eq, X, hcomb]
    refine and_congr ?_ ?_
    · have hnorm_t : ‖(Matrix.of A)ᵀ‖ = ‖Matrix.of A‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (Matrix.of A)
      rw [← hnorm_t, Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff zero_le_one]
      simp_rw [one_mul]
      rfl
    · constructor
      · rintro ⟨u, hu⟩
        have hu0 : u ≠ 0 := by
          intro h0
          rw [h0] at hu
          simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero,
            mul_zero, lt_self_iff_false] at hu
        have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let v : E n := (‖u‖⁻¹ : ℝ) • u
        have hv1 : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm),
            inv_mul_cancel₀ hunorm.ne']
        have hvr : ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v.ofLp)‖ < r := by
          have hvec : WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ v.ofLp) =
              (‖u‖⁻¹ : ℝ) • WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.ofLp) := by
            ext j
            change ((Matrix.of A)ᵀ *ᵥ ((‖u‖⁻¹ : ℝ) • u.ofLp)) j =
              ‖u‖⁻¹ * ((Matrix.of A)ᵀ *ᵥ u.ofLp) j
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm),
            inv_mul_lt_iff₀ hunorm, mul_comm]
          exact hu
        exact smallestSingularValue_lt_of_exists_unit hn (Matrix.of A) ⟨v, hv1, hvr⟩
      · intro hssv
        obtain ⟨u, hu1, hur⟩ := exists_unit_of_smallestSingularValue_lt hn (Matrix.of A) hssv
        exact ⟨u, by rwa [hu1, mul_one]⟩
  have hX_meas : MeasurableSet (Matrix.of ⁻¹' X n m r) := by
    have h1 : MeasurableSet {A : Fin n → Fin m → ℝ | ‖Matrix.of A‖ ≤ 1} := by
      let ofLin : (Fin n → Fin m → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
        { toFun := Matrix.of
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hcont : Continuous (fun A : Fin n → Fin m → ℝ => ‖Matrix.of A‖) :=
        continuous_norm.comp ofLin.continuous_of_finiteDimensional
      exact measurableSet_le hcont.measurable measurable_const
    have h2 : MeasurableSet {A : Fin n → Fin m → ℝ | smallestSingularValue (Matrix.of A) < r} := by
      have heq : {A : Fin n → Fin m → ℝ | smallestSingularValue (Matrix.of A) < r} =
          ⋃ u : {u : E n // ‖u‖ = 1},
            {A : Fin n → Fin m → ℝ | ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.1.ofLp)‖ < r} := by
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
        exact ⟨fun h => let ⟨u, hu1, hur⟩ := exists_unit_of_smallestSingularValue_lt hn (Matrix.of A) h
            ⟨u, hu1, hur⟩,
          fun ⟨u, hu1, hur⟩ => smallestSingularValue_lt_of_exists_unit hn (Matrix.of A) ⟨u, hu1, hur⟩⟩
      rw [heq]
      refine (isOpen_iUnion fun u => ?_).measurableSet
      have hcont_u : Continuous (fun A : Fin n → Fin m → ℝ =>
          ‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u.1.ofLp)‖) := by
        refine continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp ?_)
        refine continuous_pi fun j => ?_
        change Continuous (fun A : Fin n → Fin m → ℝ => ∑ i : Fin n, A i j * u.1.ofLp i)
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        have hAi : Continuous (fun A : Fin n → Fin m → ℝ => A i) := continuous_apply i
        exact ((continuous_apply j).comp hAi).mul continuous_const
      exact isOpen_lt hcont_u continuous_const
    exact h1.inter h2
  have hreg_eq : region n m r = (toRowsEquiv n m).symm ⁻¹' (Matrix.of ⁻¹' X n m r) := by
    rw [← hpre]
    ext B
    simp
  rw [hreg_eq]
  exact he.symm.measure_preimage hX_meas.nullMeasurableSet

theorem OMA.solution : type_of% @OMA.S_mo_254843.main := by
  intro n m hn_pos hnm
  have hn : 1 ≤ n := hn_pos
  let d0 : ℕ := m - n + 1
  have hd0 : (d0 : ℝ) = (m : ℝ) - (n : ℝ) + 1 := by
    dsimp only [d0]
    rw [Nat.cast_add, Nat.cast_sub hnm, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := upper_bound n m hn hnm
    refine ⟨max C 1, 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), zero_lt_one,
      fun r hr0 hr1 => ?_⟩
    rw [volume_region_eq_volume_X hn r, ← ENNReal.ofReal_toReal (volume_X_ne_top n m r)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hd0, Real.rpow_natCast]
    exact (hC r ⟨hr0, hr1⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr0.le _))
  · intro d' ⟨C', ε, hC', hε, hle⟩
    by_contra! hlt
    obtain ⟨c, hcpos, hlow⟩ := lower_bound n m hn hnm
    let diff : ℝ := d' - (d0 : ℝ)
    have hdiff : 0 < diff := sub_pos.mpr (by rwa [hd0])
    let thresh : ℝ := (c / (2 * C')) ^ (1 / diff)
    have hthresh : 0 < thresh := Real.rpow_pos_of_pos (by positivity) _
    let r : ℝ := min (1 / 2) (min (ε / 2) (thresh / 2))
    have hr_pos : 0 < r := by positivity
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hrε : r < ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have hr_th : r < thresh :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    have hr_diff : r ^ diff < c / (2 * C') := by
      have hpow : r ^ diff < thresh ^ diff := Real.rpow_lt_rpow hr_pos.le hr_th hdiff
      have hth_eq : thresh ^ diff = c / (2 * C') := by
        simp only [thresh]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
      rwa [hth_eq] at hpow
    have hvol_low : c * r ^ d0 ≤ (volume (Matrix.of ⁻¹' X n m r)).toReal := hlow r ⟨hr_pos, hr1⟩
    have hvol_le_enn : ENNReal.ofReal (c * r ^ d0) ≤ ENNReal.ofReal (C' * r ^ d') := by
      calc ENNReal.ofReal (c * r ^ d0)
          ≤ ENNReal.ofReal (volume (Matrix.of ⁻¹' X n m r)).toReal :=
            ENNReal.ofReal_le_ofReal hvol_low
        _ = volume (Matrix.of ⁻¹' X n m r) := ENNReal.ofReal_toReal (volume_X_ne_top n m r)
        _ = volume (region n m r) := (volume_region_eq_volume_X hn r).symm
        _ ≤ ENNReal.ofReal (C' * r ^ d') := hle r hr_pos hrε
    have hvol_le : c * r ^ d0 ≤ C' * r ^ d' :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le_enn
    have hrd'_eq : r ^ d' = r ^ (d0 : ℝ) * r ^ diff := by
      rw [← Real.rpow_add hr_pos]
      congr 1
      simp [diff]
    have hcontra : c * r ^ d0 < c * r ^ d0 := by
      calc c * r ^ d0 ≤ C' * r ^ d' := hvol_le
        _ = C' * (r ^ d0 * r ^ diff) := by rw [hrd'_eq, Real.rpow_natCast]
        _ = (C' * r ^ diff) * r ^ d0 := by ring
        _ < (C' * (c / (2 * C'))) * r ^ d0 := by
            refine mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos _)
            exact mul_lt_mul_of_pos_left hr_diff hC'
        _ = (c / 2) * r ^ d0 := by field_simp [hC'.ne']
        _ < c * r ^ d0 := by
            have : 0 < c * r ^ d0 := mul_pos hcpos (pow_pos hr_pos _)
            linarith
    exact lt_irrefl _ hcontra
