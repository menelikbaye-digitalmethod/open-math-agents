import OMAStatements.S_mo_348514

open Filter Topology Set Module
open scoped InnerProductSpace ComplexConjugate

namespace OMA.S_mo_348514

variable {𝕜 H K E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private def distances (A : H →L[𝕜] K) (k : ℕ) : Set ℝ :=
  {r | ∃ B : H →L[𝕜] K, RankAtMost B k ∧ ‖A - B‖ = r}

private theorem rank_zero (k : ℕ) : RankAtMost (0 : H →L[𝕜] K) k := by
  have h : (0 : H →L[𝕜] K).range = ⊥ := LinearMap.range_zero
  unfold RankAtMost
  rw [h, finrank_bot]
  exact ⟨inferInstance, Nat.zero_le _⟩

private theorem RankAtMost.sub {A B : H →L[𝕜] K} {i j : ℕ}
    (hA : RankAtMost A i) (hB : RankAtMost B j) : RankAtMost (A - B) (i + j) := by
  let := hA.1
  let := hB.1
  have h : (A - B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x, rfl⟩
    exact sub_mem (Submodule.mem_sup_left (A.mem_range_self x))
      (Submodule.mem_sup_right (B.mem_range_self x))
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add hA.2 hB.2))⟩

private theorem rank_comp_left {A : H →L[𝕜] K} {k : ℕ}
    (hA : RankAtMost A k) (B : E →L[𝕜] H) : RankAtMost (A.comp B) k := by
  let := hA.1
  have h : (A.comp B).range ≤ A.range := by
    rintro _ ⟨x, rfl⟩
    exact A.mem_range_self (B x)
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans hA.2⟩

private theorem rank_comp_right (A : H →L[𝕜] K) {B : E →L[𝕜] H} {k : ℕ}
    (hB : RankAtMost B k) : RankAtMost (A.comp B) k := by
  let := hB.1
  have h : (A.comp B).range = B.range.map (A : H →ₗ[𝕜] K) := LinearMap.range_comp _ _
  change FiniteDimensional 𝕜 (A.comp B).range ∧ finrank 𝕜 (A.comp B).range ≤ k
  rw [h]
  exact ⟨inferInstance, (Submodule.finrank_map_le _ _).trans hB.2⟩

private theorem distances_nonempty (A : H →L[𝕜] K) (k : ℕ) : (distances A k).Nonempty :=
  ⟨‖A - 0‖, 0, rank_zero k, rfl⟩

private theorem distances_bddBelow (A : H →L[𝕜] K) (k : ℕ) : BddBelow (distances A k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨B, _, rfl⟩
  exact norm_nonneg _

private theorem singular_nonneg (A : H →L[𝕜] K) (k : ℕ) : 0 ≤ singular A k :=
  le_csInf (distances_nonempty A k) (by rintro _ ⟨B, _, rfl⟩; exact norm_nonneg _)

private theorem singular_le_dist {A B : H →L[𝕜] K} {k : ℕ}
    (hB : RankAtMost B k) : singular A k ≤ ‖A - B‖ :=
  csInf_le (distances_bddBelow A k) ⟨B, hB, rfl⟩

private theorem le_singular {A : H →L[𝕜] K} {k : ℕ} {r : ℝ}
    (h : ∀ B : H →L[𝕜] K, RankAtMost B k → r ≤ ‖A - B‖) : r ≤ singular A k :=
  le_csInf (distances_nonempty A k) (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

private theorem exists_approx (A : H →L[𝕜] K) (k : ℕ) {r : ℝ} (h : singular A k < r) :
    ∃ B : H →L[𝕜] K, RankAtMost B k ∧ ‖A - B‖ < r := by
  by_contra! hn
  exact (not_lt_of_ge (le_singular hn)) h

private theorem singular_antitone (A : H →L[𝕜] K) : Antitone (singular A) := by
  intro i j hij
  exact le_singular fun B hB ↦ singular_le_dist ⟨hB.1, hB.2.trans hij⟩

private theorem singular_le_norm (A : H →L[𝕜] K) (k : ℕ) : singular A k ≤ ‖A‖ := by
  simpa using (singular_le_dist (A := A) (rank_zero k))

private theorem singular_zero_index (A : H →L[𝕜] K) : singular A 0 = ‖A‖ := by
  refine le_antisymm (singular_le_norm _ _) (le_singular fun B hB ↦ ?_)
  let := hB.1
  have hb : B.range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hB.2)
  have hz : B = 0 := by
    ext x
    have hx := B.mem_range_self x
    rwa [hb, Submodule.mem_bot] at hx
  simp [hz]

private theorem singular_neg (A : H →L[𝕜] K) (k : ℕ) : singular (-A) k = singular A k := by
  have h (T : H →L[𝕜] K) : singular (-T) k ≤ singular T k := by
    refine le_singular fun B hB ↦ ?_
    have hb : (-B).range = B.range := by
      ext y
      change (∃ x, -B x = y) ↔ ∃ x, B x = y
      constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨-x, by simpa using hx⟩
    have hneg : RankAtMost (-B) k := by
      change FiniteDimensional 𝕜 (-B).range ∧ finrank 𝕜 (-B).range ≤ k
      rwa [hb]
    have heq : -T - (-B) = -(T - B) := by abel
    simpa only [heq, norm_neg] using (singular_le_dist (A := -T) hneg)
  exact le_antisymm (h A) (by simpa using h (-A))

private theorem singular_le_add_norm (A B : H →L[𝕜] K) (k : ℕ) :
    singular A k ≤ singular B k + ‖A - B‖ := by
  rw [← sub_le_iff_le_add]
  refine le_singular fun R hR ↦ ?_
  have h := singular_le_dist (A := A) hR
  have ht : A - R = (A - B) + (B - R) := by abel
  rw [ht] at h
  linarith [norm_add_le (A - B) (B - R)]

private theorem singular_sub_le (A B : H →L[𝕜] K) (i j : ℕ) :
    singular (A - B) (i + j) ≤ singular A i + singular B j := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨X, hX, hx⟩ := exists_approx A i (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨Y, hY, hy⟩ := exists_approx B j (lt_add_of_pos_right _ (half_pos hε))
  have h := singular_le_dist (A := A - B) (hX.sub hY)
  have hid : A - B - (X - Y) = (A - X) - (B - Y) := by abel
  rw [hid] at h
  linarith [norm_sub_le (A - X) (B - Y)]

private theorem singular_comp_le (A : H →L[𝕜] K) (B : E →L[𝕜] H) (hB : ‖B‖ ≤ 1)
    (k : ℕ) : singular (A.comp B) k ≤ singular A k := by
  refine le_singular fun R hR ↦ (singular_le_dist (A := A.comp B) (rank_comp_left hR B)).trans ?_
  rw [← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (A - R)])

private theorem singular_restrict_le (A : H →L[𝕜] K) (V : Submodule 𝕜 H) (k : ℕ) :
    singular (A.comp V.subtypeL) k ≤ singular A k :=
  singular_comp_le _ _ V.norm_subtypeL_le _

private theorem rank_of_finite_domain [FiniteDimensional 𝕜 E] (A : E →L[𝕜] K) :
    RankAtMost A (finrank 𝕜 E) := by
  change FiniteDimensional 𝕜 (A : E →ₗ[𝕜] K).range ∧ _
  exact ⟨inferInstance, (A : E →ₗ[𝕜] K).finrank_range_le⟩

private theorem rank_projection (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    RankAtMost V.starProjection (finrank 𝕜 V) := by
  change FiniteDimensional 𝕜 V.starProjection.range ∧ finrank 𝕜 V.starProjection.range ≤ _
  rw [V.range_starProjection]
  exact ⟨inferInstance, le_rfl⟩

/-- A compact operator is uniformly approximated by restriction to a finite-dimensional domain. -/
private theorem exists_finite_domain_approx [CompleteSpace H] [CompleteSpace K]
    (A : H →L[𝕜] K) (hA : IsCompactOperator A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule 𝕜 H) (hV : FiniteDimensional 𝕜 V),
      let := hV
      ‖A - A.comp V.starProjection‖ < ε := by
  obtain ⟨C, hC, hAC⟩ := hA.image_closedBall_subset_compact 1
  obtain ⟨s, -, hs, hCs⟩ := hC.finite_cover_balls (half_pos hε)
  let U := Submodule.span 𝕜 s
  let : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 hs
  let R := U.starProjection.comp A
  have hR : ‖A - R‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hxC : A x ∈ C := hAC ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hCs hxC)
    change ‖A x - U.starProjection (A x)‖ ≤ ε / 2
    rw [U.starProjection_minimal]
    have hy' : y ∈ U := Submodule.subset_span hy
    have hbd : BddBelow (range (fun z : U ↦ ‖A x - (z : K)‖)) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    exact (ciInf_le hbd (⟨y, hy'⟩ : U)).trans hxy.le
  let V := R.adjoint.range
  have hV : FiniteDimensional 𝕜 V := by
    have he : R.adjoint = A.adjoint.comp U.starProjection := by
      dsimp [R]
      rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection U).adjoint_eq]
    have hr : V = (A.adjoint.comp U.starProjection).range :=
      congrArg (fun f : K →L[𝕜] H ↦ f.range) he
    exact hr.symm ▸ (rank_comp_right A.adjoint (rank_projection U)).1
  let := hV
  refine ⟨V, hV, ?_⟩
  have hker : Vᗮ = R.ker := by
    dsimp [V]
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
  have hP : A - A.comp V.starProjection = (A - R).comp Vᗮ.starProjection := by
    ext x
    have hw : R (Vᗮ.starProjection x) = 0 :=
      LinearMap.mem_ker.mp (hker ▸ Vᗮ.starProjection_apply_mem x)
    have hx := V.starProjection_add_starProjection_orthogonal x
    change A x - A (V.starProjection x) = A (Vᗮ.starProjection x) - R (Vᗮ.starProjection x)
    rw [hw, sub_zero, sub_eq_iff_eq_add, ← map_add, add_comm (Vᗮ.starProjection x), hx]
  change ‖A - A.comp V.starProjection‖ < ε
  rw [hP]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    nlinarith [Vᗮ.starProjection_norm_le, norm_nonneg (A - R)])).trans_lt (half_lt_self hε)

private theorem singular_le_restrict_add (A : H →L[𝕜] K) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] (k : ℕ) :
    singular A k ≤ singular (A.comp V.subtypeL) k + ‖A - A.comp V.starProjection‖ := by
  refine (singular_le_add_norm A (A.comp V.starProjection) k).trans (add_le_add_left ?_ _)
  have h : A.comp V.starProjection = (A.comp V.subtypeL).comp V.orthogonalProjectionOnto := by
    ext x
    rfl
  rw [h]
  exact singular_comp_le _ _ V.orthogonalProjectionOnto_norm_le _

private theorem tendsto_restrict_of_strong [FiniteDimensional 𝕜 E]
    {A : ℕ → E →L[𝕜] K} {Z : E →L[𝕜] K}
    (h : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x))) : Tendsto A atTop (𝓝 Z) := by
  let b := stdOrthonormalBasis 𝕜 E
  have hb (T : E →L[𝕜] K) : ‖T‖ ≤ ∑ i, ‖T (b i)‖ := by
    refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
    calc
      ‖T x‖ = ‖∑ i, inner 𝕜 (b i) x • T (b i)‖ := by
        have hb := congrArg (fun y ↦ ‖T y‖) (b.sum_repr' x).symm
        simpa only [map_sum, map_smul] using hb
      _ ≤ ∑ i, ‖inner 𝕜 (b i) x • T (b i)‖ := norm_sum_le _ _
      _ ≤ (∑ i, ‖T (b i)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, mul_comm ‖T (b i)‖]
        exact mul_le_mul_of_nonneg_right (by simpa using norm_inner_le_norm (b i) x)
          (norm_nonneg _)
  have hsum : Tendsto (fun n ↦ ∑ i, ‖(A n - Z) (b i)‖) atTop (𝓝 0) := by
    have hi (i : Fin (finrank 𝕜 E)) : Tendsto (fun n ↦ ‖(A n - Z) (b i)‖) atTop (𝓝 0) := by
      simpa using ((h (b i)).sub (tendsto_const_nhds (x := Z (b i)))).norm
    simpa using (tendsto_finsetSum Finset.univ fun i _ ↦ hi i)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hb (A n - Z)) hsum

private theorem eventually_singular_lower [CompleteSpace H] [CompleteSpace K]
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hZ : IsCompactOperator Z)
    (hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x)))
    (k : ℕ) {r : ℝ} (hr : r < singular Z k) : ∀ᶠ n in atTop, r < singular (A n) k := by
  obtain ⟨V, hV, hclose⟩ := exists_finite_domain_approx Z hZ (sub_pos.mpr hr)
  let := hV
  have hVlower := singular_le_restrict_add Z V k
  have hr' : r < singular (Z.comp V.subtypeL) k := by linarith
  have hconv : Tendsto (fun n ↦ (A n).comp V.subtypeL) atTop (𝓝 (Z.comp V.subtypeL)) :=
    tendsto_restrict_of_strong fun x ↦ hA x
  have hdist := (Metric.tendsto_nhds.mp hconv) _ (sub_pos.mpr hr')
  filter_upwards [hdist] with n hn
  have h := singular_le_add_norm (Z.comp V.subtypeL) ((A n).comp V.subtypeL) k
  rw [dist_eq_norm, norm_sub_rev] at hn
  exact (show r < singular ((A n).comp V.subtypeL) k by linarith).trans_le
    (singular_restrict_le _ _ _)

private abbrev frameSpan {ι : Type*} (u : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (range u)

private theorem frame_mem {ι : Type*} (u : ι → E) (i : ι) : u i ∈ frameSpan (𝕜 := 𝕜) u :=
  Submodule.subset_span (mem_range_self i)

private noncomputable def frameBasis {ι : Type*} [Fintype ι] {u : ι → E}
    (hu : Orthonormal 𝕜 u) : OrthonormalBasis ι 𝕜 (frameSpan (𝕜 := 𝕜) u) :=
  (Basis.span hu.linearIndependent).toOrthonormalBasis (by
    have he : (⇑(Basis.span hu.linearIndependent) : ι → frameSpan (𝕜 := 𝕜) u) =
        fun i ↦ ⟨u i, frame_mem u i⟩ := funext (Basis.span_apply hu.linearIndependent)
    rw [he]
    exact orthonormal_span hu)

private theorem frameBasis_apply {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u)
    (i : ι) : (frameBasis hu i : E) = u i := by
  simp only [frameBasis, Basis.coe_toOrthonormalBasis, Basis.coe_span_apply]

private theorem frame_finrank {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u) :
    finrank 𝕜 (frameSpan (𝕜 := 𝕜) u) = Fintype.card ι :=
  finrank_eq_card_basis (frameBasis hu).toBasis

private theorem inner_frame_zero {ι : Type*} {u : ι → E} {x y : E}
    (hx : x ∈ frameSpan (𝕜 := 𝕜) u) (hy : ∀ i, inner 𝕜 y (u i) = 0) : inner 𝕜 y x = 0 := by
  have h : frameSpan (𝕜 := 𝕜) u ≤ (innerSL 𝕜 y).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hy i)
  exact LinearMap.mem_ker.mp (h hx)

section FiniteSpectral

variable [CompleteSpace E] [CompleteSpace K]

private noncomputable def gram (A : E →L[𝕜] K) : E →L[𝕜] E := A.adjoint.comp A

private theorem gram_symmetric (A : E →L[𝕜] K) : (gram A : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  change inner 𝕜 (A.adjoint (A x)) y = inner 𝕜 x (A.adjoint (A y))
  rw [A.adjoint_inner_left, A.adjoint_inner_right]

variable [FiniteDimensional 𝕜 E]

private noncomputable def gramBasis (A : E →L[𝕜] K) : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E :=
  (gram_symmetric A).eigenvectorBasis rfl

private noncomputable def gramVal (A : E →L[𝕜] K) : Fin (finrank 𝕜 E) → ℝ :=
  (gram_symmetric A).eigenvalues rfl

private theorem gramVal_nonneg (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    0 ≤ gramVal A i := by
  apply eigenvalue_nonneg_of_nonneg ((gram_symmetric A).hasEigenvalue_eigenvalues rfl i)
  intro x
  change 0 ≤ RCLike.re (inner 𝕜 x ((A.adjoint.comp A) x))
  rw [← A.apply_norm_sq_eq_inner_adjoint_right]
  positivity

private theorem gramVal_antitone (A : E →L[𝕜] K) : Antitone (gramVal A) :=
  (gram_symmetric A).eigenvalues_antitone rfl

private theorem gram_basis_apply (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    gram A (gramBasis A i) = (gramVal A i : 𝕜) • gramBasis A i :=
  (gram_symmetric A).apply_eigenvectorBasis rfl i

private theorem norm_sq_eq_gram_sum (A : E →L[𝕜] K) (x : E) :
    ‖A x‖ ^ 2 = ∑ i, gramVal A i * ‖inner 𝕜 (gramBasis A i) x‖ ^ 2 := by
  rw [A.apply_norm_sq_eq_inner_adjoint_right]
  change RCLike.re (inner 𝕜 x (gram A x)) = _
  rw [← (gramBasis A).sum_inner_mul_inner x (gram A x), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := (gram_symmetric A) (gramBasis A i) x
  change inner 𝕜 (gram A (gramBasis A i)) x = inner 𝕜 (gramBasis A i) (gram A x) at hsym
  rw [← hsym, gram_basis_apply, inner_smul_left, RCLike.conj_ofReal, mul_left_comm,
    RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm x (gramBasis A i),
    pow_two]

private theorem norm_sq_gramBasis (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    ‖A (gramBasis A i)‖ ^ 2 = gramVal A i := by
  rw [A.apply_norm_sq_eq_inner_adjoint_right]
  change RCLike.re (inner 𝕜 (gramBasis A i) (gram A (gramBasis A i))) = _
  rw [gram_basis_apply, inner_smul_right, (gramBasis A).inner_eq_one, mul_one, RCLike.ofReal_re]

private theorem singular_sq_eq_gramVal (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    singular A i ^ 2 = gramVal A i := by
  classical
  let b := gramBasis A
  let mu := gramVal A i
  have hmu : 0 ≤ mu := gramVal_nonneg A i
  suffices he : singular A i = Real.sqrt mu by rw [he, Real.sq_sqrt hmu]
  apply le_antisymm
  · let u : Fin i.val → E := fun j ↦ b (Fin.castLE (Nat.le_of_lt i.isLt) j)
    have hu : Orthonormal 𝕜 u := b.orthonormal.comp _ (Fin.castLE_injective _)
    let V : Submodule 𝕜 E := frameSpan u
    let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
    have hrank : RankAtMost V.starProjection i := by
      have hr := rank_projection V
      rwa [frame_finrank hu, Fintype.card_fin] at hr
    refine (singular_le_dist (rank_comp_right A hrank)).trans ?_
    have hsub : A - A.comp V.starProjection = A.comp Vᗮ.starProjection := by
      ext x
      change A x - A (V.starProjection x) = A (Vᗮ.starProjection x)
      rw [← map_sub]
      congr 1
      have h := V.starProjection_add_starProjection_orthogonal x
      rw [sub_eq_iff_eq_add, add_comm]
      exact h.symm
    rw [hsub]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    have hn := Vᗮ.norm_starProjection_apply_le x
    rw [hx] at hn
    let y := Vᗮ.starProjection x
    change ‖A y‖ ≤ Real.sqrt mu
    have hy : y ∈ Vᗮ := Vᗮ.starProjection_apply_mem x
    have hbound : ‖A y‖ ^ 2 ≤ mu := by
      calc
        ‖A y‖ ^ 2 = ∑ j, gramVal A j * ‖inner 𝕜 (b j) y‖ ^ 2 := norm_sq_eq_gram_sum A y
        _ ≤ ∑ j, mu * ‖inner 𝕜 (b j) y‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j.val < i.val
          · have hm : b j ∈ V := frame_mem u ⟨j.val, hj⟩
            rw [Submodule.inner_right_of_mem_orthogonal hm hy]
            simp
          · exact mul_le_mul_of_nonneg_right (gramVal_antitone A (show i ≤ j by omega)) (sq_nonneg _)
        _ = mu * ‖y‖ ^ 2 := by rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]
        _ ≤ mu := by
          have hn' : ‖y‖ ≤ 1 := hn
          nlinarith [mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg y]) hmu]
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hmu]) (Real.sqrt_nonneg _)
  · refine le_singular fun R hR ↦ ?_
    let u : Fin (i.val + 1) → E := fun j ↦ b (Fin.castLE i.isLt j)
    have hu : Orthonormal 𝕜 u := b.orthonormal.comp _ (Fin.castLE_injective _)
    let V : Submodule 𝕜 E := frameSpan u
    let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
    let S := R.comp V.subtypeL
    have hS := rank_comp_left hR V.subtypeL
    have hdim : finrank 𝕜 V = i.val + 1 := by rw [frame_finrank hu, Fintype.card_fin]
    have hker : (S : V →ₗ[𝕜] K).ker ≠ ⊥ := by
      intro hz
      have hd := (S : V →ₗ[𝕜] K).finrank_range_add_finrank_ker
      rw [hz, finrank_bot, add_zero, hdim] at hd
      have hle := hS.2
      change finrank 𝕜 (S : V →ₗ[𝕜] K).range ≤ i.val at hle
      omega
    obtain ⟨x, hx, hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hRx : R (x : E) = 0 := LinearMap.mem_ker.mp hx
    have hxpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (by simpa using hxn)
    have hbound : mu * ‖(x : E)‖ ^ 2 ≤ ‖A (x : E)‖ ^ 2 := by
      calc
        mu * ‖(x : E)‖ ^ 2 = ∑ j, mu * ‖inner 𝕜 (b j) (x : E)‖ ^ 2 := by
          rw [← b.sum_sq_norm_inner_right (x : E), Finset.mul_sum]
        _ ≤ ∑ j, gramVal A j * ‖inner 𝕜 (b j) (x : E)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j ≤ i
          · exact mul_le_mul_of_nonneg_right (gramVal_antitone A hj) (sq_nonneg _)
          · have hz : inner 𝕜 (b j) (x : E) = 0 := inner_frame_zero x.property fun k ↦
              b.inner_eq_zero (by intro he; have := congrArg Fin.val he; simp at this; omega)
            simp [hz]
        _ = ‖A (x : E)‖ ^ 2 := (norm_sq_eq_gram_sum A (x : E)).symm
    have hlower : Real.sqrt mu * ‖(x : E)‖ ≤ ‖A (x : E)‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rwa [mul_pow, Real.sq_sqrt hmu]
    have hupp := (A - R).le_opNorm (x : E)
    change ‖A (x : E) - R (x : E)‖ ≤ _ at hupp
    rw [hRx, sub_zero] at hupp
    exact le_of_mul_le_mul_right (hlower.trans hupp) hxpos

private theorem sum_norm_sq_basis {m : ℕ} (A : E →L[𝕜] K) (b : OrthonormalBasis (Fin m) 𝕜 E) :
    ∑ i, ‖A (b i)‖ ^ 2 = ∑ k ∈ Finset.range m, singular A k ^ 2 := by
  have hm : finrank 𝕜 E = m := by simpa using finrank_eq_card_basis b.toBasis
  subst m
  simp_rw [norm_sq_eq_gram_sum]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun k ↦ singular A k ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_left, (gramBasis A).norm_eq_one, one_pow,
    mul_one, singular_sq_eq_gramVal]

end FiniteSpectral

private theorem sum_norm_sq_frame_le [CompleteSpace K] {m : ℕ} (A : H →L[𝕜] K)
    {u : Fin m → H} (hu : Orthonormal 𝕜 u) :
    ∑ i, ‖A (u i)‖ ^ 2 ≤ ∑ k ∈ Finset.range m, singular A k ^ 2 := by
  let V := frameSpan (𝕜 := 𝕜) u
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let B := A.comp V.subtypeL
  calc
    ∑ i, ‖A (u i)‖ ^ 2 = ∑ i, ‖B (frameBasis hu i)‖ ^ 2 := by
      simp [B, frameBasis_apply hu]
    _ = ∑ k ∈ Finset.range m, singular B k ^ 2 := sum_norm_sq_basis B (frameBasis hu)
    _ ≤ ∑ k ∈ Finset.range m, singular A k ^ 2 := Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (singular_nonneg _ _) (singular_restrict_le _ _ _) _

private theorem tendsto_rpow_of_nonneg {f : ℕ → ℝ} {x p : ℝ} (hp : 0 < p)
    (hf0 : ∀ n, 0 ≤ f n) (hx : 0 ≤ x) (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n ^ p) atTop (𝓝 (x ^ p)) := by
  have hr (r : ℝ) (hr0 : 0 ≤ r) : (r ^ p⁻¹) ^ p = r := Real.rpow_inv_rpow hr0 hp.ne'
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r h
    by_cases hr0 : 0 ≤ r
    · have hroot := Real.rpow_nonneg hr0 p⁻¹
      have hlt : r ^ p⁻¹ < x := (Real.rpow_lt_rpow_iff hroot hx hp).mp (by rwa [hr r hr0])
      filter_upwards [(tendsto_order.1 hf).1 _ hlt] with n hn
      simpa only [hr r hr0] using Real.rpow_lt_rpow hroot hn hp
    · exact Eventually.of_forall fun n ↦ (lt_of_not_ge hr0).trans_le (Real.rpow_nonneg (hf0 n) p)
  · intro r h
    have hr0 : 0 ≤ r := (Real.rpow_nonneg hx p).trans h.le
    have hroot := Real.rpow_nonneg hr0 p⁻¹
    have hlt : x < r ^ p⁻¹ := (Real.rpow_lt_rpow_iff hx hroot hp).mp (by rwa [hr r hr0])
    filter_upwards [(tendsto_order.1 hf).2 _ hlt] with n hn
    simpa only [hr r hr0] using Real.rpow_lt_rpow (hf0 n) hn hp

private theorem tendsto_coordinate_of_tsum {a : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (ha : ∀ n i, 0 ≤ a n i) (has : ∀ n, Summable (a n)) (hzs : Summable z)
    (hlower : ∀ i r, r < z i → ∀ᶠ n in atTop, r < a n i)
    (htotal : Tendsto (fun n ↦ ∑' i, a n i) atTop (𝓝 (∑' i, z i))) (i : ℕ) :
    Tendsto (fun n ↦ a n i) atTop (𝓝 (z i)) := by
  classical
  refine tendsto_order.2 ⟨hlower i, ?_⟩
  intro r hr
  let d := (r - z i) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have he := (tendsto_order.1 hzs.hasSum.tendsto_sum_nat).1 _ (sub_lt_self _ hd)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let m := max N (i + 1)
  have hm₁ : i ∈ Finset.range m := Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hm₂ := hN m (le_max_left _ _)
  let S := (Finset.range m).erase i
  let t := d / ((S.card : ℝ) + 1)
  have ht : 0 < t := div_pos hd (by positivity)
  have ht' : (S.card : ℝ) * t ≤ d := by
    dsimp [t]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (S.card : ℝ) + 1)).2 (by nlinarith)
  have hS : ∀ᶠ n in atTop, ∀ j ∈ S, z j - t < a n j :=
    S.eventually_all.2 fun j _ ↦ hlower j _ (sub_lt_self _ ht)
  have htot := (tendsto_order.1 htotal).2 _ (lt_add_of_pos_right _ hd)
  filter_upwards [hS, htot] with n hn hnt
  have hsum : (∑ j ∈ S, z j) - (S.card : ℝ) * t ≤ ∑ j ∈ S, a n j := by
    calc
      _ = ∑ j ∈ S, (z j - t) := by simp [Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ (hn j hj).le
  have hpart := (has n).sum_le_tsum (Finset.range m) (fun j _ ↦ ha n j)
  have hzsplit : (∑ j ∈ S, z j) + z i = ∑ j ∈ Finset.range m, z j :=
    Finset.sum_erase_add _ _ hm₁
  have hasplit : (∑ j ∈ S, a n j) + a n i = ∑ j ∈ Finset.range m, a n j :=
    Finset.sum_erase_add _ _ hm₁
  rw [← hzsplit] at hm₂
  rw [← hasplit] at hpart
  linarith [show 3 * d = r - z i by dsimp [d]; ring]

private noncomputable def weight (p : ℝ) (A : H →L[𝕜] K) (i : ℕ) : ℝ := singular A i ^ p

private theorem weight_nonneg (p : ℝ) (A : H →L[𝕜] K) (i : ℕ) : 0 ≤ weight p A i :=
  Real.rpow_nonneg (singular_nonneg _ _) _

private theorem tendsto_tsum_of_schatten_tendsto {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K}
    (h : Tendsto (fun n ↦ schattenNorm p (A n)) atTop (𝓝 (schattenNorm p Z))) :
    Tendsto (fun n ↦ ∑' i, weight p (A n) i) atTop (𝓝 (∑' i, weight p Z i)) := by
  have he (T : H →L[𝕜] K) : schattenNorm p T ^ p = ∑' i, weight p T i := by
    change ((∑' i, weight p T i) ^ (1 / p)) ^ p = _
    rw [one_div, Real.rpow_inv_rpow (tsum_nonneg (weight_nonneg _ _)) hp.ne']
  have hnonneg (T : H →L[𝕜] K) : 0 ≤ schattenNorm p T :=
    Real.rpow_nonneg (tsum_nonneg (weight_nonneg _ _)) _
  simpa only [he] using tendsto_rpow_of_nonneg hp (fun n ↦ hnonneg (A n)) (hnonneg Z) h

private theorem tendsto_weights [CompleteSpace H] [CompleteSpace K] {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hA : ∀ n, InSchatten p (A n))
    (hZ : InSchatten p Z) (hstrong : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x)))
    (htotal : Tendsto (fun n ↦ ∑' i, weight p (A n) i) atTop (𝓝 (∑' i, weight p Z i))) :
    ∀ i, Tendsto (fun n ↦ weight p (A n) i) atTop (𝓝 (weight p Z i)) := by
  apply tendsto_coordinate_of_tsum (fun n ↦ weight_nonneg p (A n)) (fun n ↦ (hA n).2) hZ.2 _ htotal
  intro i r hr
  by_cases hn : r < 0
  · exact Eventually.of_forall fun n ↦ hn.trans_le (weight_nonneg _ _ _)
  have hr0 : 0 ≤ r := le_of_not_gt hn
  have hr' : r ^ p⁻¹ < singular Z i := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hr0 _) (singular_nonneg _ _) hp,
      Real.rpow_inv_rpow hr0 hp.ne']
    exact hr
  filter_upwards [eventually_singular_lower hZ.1 hstrong i hr'] with n hlt
  have ht := Real.rpow_lt_rpow (Real.rpow_nonneg hr0 _) hlt hp
  rwa [Real.rpow_inv_rpow hr0 hp.ne'] at ht

private theorem tendsto_singular_of_weight {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} {i : ℕ}
    (h : Tendsto (fun n ↦ weight p (A n) i) atTop (𝓝 (weight p Z i))) :
    Tendsto (fun n ↦ singular (A n) i) atTop (𝓝 (singular Z i)) := by
  have he (T : H →L[𝕜] K) : weight p T i ^ p⁻¹ = singular T i :=
    Real.rpow_rpow_inv (singular_nonneg _ _) hp.ne'
  simpa only [he] using tendsto_rpow_of_nonneg (inv_pos.mpr hp)
    (fun n ↦ weight_nonneg p (A n) i) (weight_nonneg p Z i) h

private noncomputable def energyDeficit {m : ℕ} (u : Fin m → H) (A : H →L[𝕜] K) : ℝ :=
  (∑ j ∈ Finset.range (m + 1), singular A j ^ 2) - ∑ i, ‖A (u i)‖ ^ 2

private theorem norm_orthogonal_part_le [CompleteSpace H] [CompleteSpace K] {m : ℕ}
    {u : Fin m → H} (hu : Orthonormal 𝕜 u) (A : H →L[𝕜] K) {d : ℝ} (hd : 0 ≤ d)
    (hdef : energyDeficit u A ≤ d ^ 2) :
    let V := frameSpan (𝕜 := 𝕜) u
    ‖A.comp Vᗮ.starProjection‖ ≤ d := by
  dsimp only
  let V := frameSpan (𝕜 := 𝕜) u
  have hg : ‖A.comp Vᗮ.subtypeL‖ ≤ d := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
    intro x hx
    have huv : Orthonormal 𝕜 (Matrix.vecCons (x : H) u) :=
      orthonormal_vecCons_iff.2 ⟨hx, fun i ↦ Submodule.inner_left_of_mem_orthogonal (frame_mem u i) x.2, hu⟩
    have h := sum_norm_sq_frame_le A huv
    rw [Fin.sum_univ_succ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at h
    change ‖A (x : H)‖ ≤ d
    apply le_of_sq_le_sq _ hd
    unfold energyDeficit at hdef
    linarith
  have he : A.comp Vᗮ.starProjection = (A.comp Vᗮ.subtypeL).comp Vᗮ.orthogonalProjectionOnto := by
    ext x
    rfl
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left Vᗮ.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans
    (by simpa using hg)

/-- Saturating the finite sum of leading squared singular values controls the complementary domain. -/
private theorem exists_small_deficit [CompleteSpace H] [CompleteSpace K] {p : ℝ} (hp : 0 < p)
    (Z : H →L[𝕜] K) (hZ : InSchatten p Z) {d : ℝ} (hd : 0 < d) :
    ∃ (r : ℕ) (u : Fin r → H), Orthonormal 𝕜 u ∧ energyDeficit u Z < d ^ 2 := by
  have hzero : Tendsto (singular Z) atTop (𝓝 0) := by
    have hw : Tendsto (weight p Z) atTop (𝓝 0) := hZ.2.tendsto_atTop_zero
    have he (i : ℕ) : weight p Z i ^ p⁻¹ = singular Z i :=
      Real.rpow_rpow_inv (singular_nonneg _ _) hp.ne'
    simpa only [he, Real.zero_rpow (inv_ne_zero hp.ne')] using
      tendsto_rpow_of_nonneg (inv_pos.mpr hp) (weight_nonneg p Z) le_rfl hw
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hzero).2 (d / 2) (half_pos hd)).exists
  let c : ℝ := 2 * ‖Z‖
  let q : ℝ := (m : ℝ) * c + 1
  have hq : 0 < q := by dsimp [q, c]; positivity
  let η := min (d / 2) (d ^ 2 / (4 * q))
  have hη : 0 < η := lt_min (half_pos hd) (div_pos (by positivity) (by positivity))
  have hη₁ : η ≤ d / 2 := min_le_left _ _
  have hη₂ : q * η ≤ d ^ 2 / 4 := by
    have h := min_le_right (d / 2) (d ^ 2 / (4 * q))
    have h' := (le_div_iff₀ (show 0 < 4 * q by positivity)).1 h
    change η * (4 * q) ≤ d ^ 2 at h'
    linarith [show η * (4 * q) = 4 * (q * η) by ring]
  obtain ⟨V, hV, happrox⟩ := exists_finite_domain_approx Z hZ.1 hη
  let := hV
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let T := Z.comp V.subtypeL
  let r := min m (finrank 𝕜 V)
  let u : Fin r → H := fun i ↦ (gramBasis T (Fin.castLE (min_le_right _ _) i) : V)
  have hu : Orthonormal 𝕜 u := by
    have h := (gramBasis T).orthonormal.comp (Fin.castLE (min_le_right m (finrank 𝕜 V)))
      (Fin.castLE_injective _)
    exact V.subtypeₗᵢ.orthonormal_comp_iff.mpr h
  refine ⟨r, u, hu, ?_⟩
  have hr : singular Z r < d / 2 := by
    rcases le_total m (finrank 𝕜 V) with h | h
    · simpa [r, min_eq_left h] using hm
    · have hr' : r = finrank 𝕜 V := min_eq_right h
      rw [hr']
      have h0 : singular T (finrank 𝕜 V) = 0 := by
        refine le_antisymm ?_ (singular_nonneg _ _)
        simpa using (singular_le_dist (A := T) (rank_of_finite_domain T))
      have h := singular_le_restrict_add Z V (finrank 𝕜 V)
      change singular Z (finrank 𝕜 V) ≤ singular T (finrank 𝕜 V) + _ at h
      rw [h0, zero_add] at h
      exact h.trans_lt (happrox.trans_le hη₁)
  have hu_norm (i : Fin r) : ‖Z (u i)‖ ^ 2 = singular T i.val ^ 2 := by
    let j : Fin (finrank 𝕜 V) := Fin.castLE (min_le_right m (finrank 𝕜 V)) i
    change ‖T (gramBasis T j)‖ ^ 2 = singular T j.val ^ 2
    rw [norm_sq_gramBasis, singular_sq_eq_gramVal]
  have hgap (i : Fin r) : singular Z i.val ^ 2 - singular T i.val ^ 2 ≤ c * η := by
    have hs := singular_restrict_le Z V i.val
    change singular T i.val ≤ singular Z i.val at hs
    have h := singular_le_restrict_add Z V i.val
    change singular Z i.val ≤ singular T i.val + _ at h
    have h₁ : singular Z i.val - singular T i.val ≤ η := by linarith
    have h₂ : singular Z i.val + singular T i.val ≤ c := by
      dsimp [c]
      linarith [singular_le_norm Z i.val]
    calc
      _ = (singular Z i.val - singular T i.val) * (singular Z i.val + singular T i.val) := by ring
      _ ≤ c * η := by
        rw [mul_comm]
        exact mul_le_mul h₂ h₁ (sub_nonneg.2 hs) (by dsimp [c]; positivity)
  have hsum : (∑ i : Fin r, (singular Z i.val ^ 2 - singular T i.val ^ 2)) ≤ d ^ 2 / 4 := by
    calc
      _ ≤ ∑ _ : Fin r, c * η := Finset.sum_le_sum fun i _ ↦ hgap i
      _ = (r : ℝ) * c * η := by simp; ring
      _ ≤ q * η := by
        have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (min_le_left m (finrank 𝕜 V))
        exact mul_le_mul_of_nonneg_right (by dsimp [q]; nlinarith [show 0 ≤ c by dsimp [c]; positivity]) hη.le
      _ ≤ _ := hη₂
  rw [Finset.sum_sub_distrib] at hsum
  unfold energyDeficit
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun j ↦ singular Z j ^ 2)]
  simp_rw [hu_norm]
  have hr' : singular Z r ^ 2 ≤ d ^ 2 / 4 := by
    nlinarith [singular_nonneg Z r]
  linarith [sq_pos_of_pos hd]

private theorem tendsto_opNorm_sub_of_singular [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 0 < p) {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hZ : InSchatten p Z)
    (hstrong : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x)))
    (hs : ∀ i, Tendsto (fun n ↦ singular (A n) i) atTop (𝓝 (singular Z i))) :
    Tendsto (fun n ↦ ‖A n - Z‖) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun r hr ↦ Eventually.of_forall fun n ↦ hr.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨r, u, hu, hdef⟩ := exists_small_deficit hp Z hZ hd
  let V := frameSpan (𝕜 := 𝕜) u
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  have hlimit : Tendsto (fun n ↦ energyDeficit u (A n)) atTop (𝓝 (energyDeficit u Z)) := by
    unfold energyDeficit
    exact (tendsto_finsetSum _ fun j _ ↦ (hs j).pow 2).sub
      (tendsto_finsetSum _ fun i _ ↦ (hstrong (u i)).norm.pow 2)
  have he := (tendsto_order.1 hlimit).2 _ hdef
  have hrstr : Tendsto (fun n ↦ (A n).comp V.subtypeL) atTop (𝓝 (Z.comp V.subtypeL)) :=
    tendsto_restrict_of_strong fun x ↦ hstrong x
  have hsmall := (Metric.tendsto_nhds.mp hrstr) d hd
  have hZc := norm_orthogonal_part_le hu Z hd.le hdef.le
  filter_upwards [he, hsmall] with n hn hn'
  have hAc := norm_orthogonal_part_le hu (A n) hd.le hn.le
  have hVsmall : ‖(A n - Z).comp V.starProjection‖ ≤ d := by
    have hh : (A n - Z).comp V.starProjection =
        ((A n).comp V.subtypeL - Z.comp V.subtypeL).comp V.orthogonalProjectionOnto := by
      ext x
      rfl
    rw [dist_eq_norm] at hn'
    rw [hh]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left V.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans
        (by simpa using hn'.le))
  have heq : A n - Z = (A n - Z).comp V.starProjection +
      ((A n).comp Vᗮ.starProjection - Z.comp Vᗮ.starProjection) := by
    ext x
    have hx := V.starProjection_add_starProjection_orthogonal x
    change A n x - Z x =
      (A n (V.starProjection x) - Z (V.starProjection x)) +
        (A n (Vᗮ.starProjection x) - Z (Vᗮ.starProjection x))
    rw [show A n x = A n (V.starProjection x) + A n (Vᗮ.starProjection x) by rw [← map_add, hx],
      show Z x = Z (V.starProjection x) + Z (Vᗮ.starProjection x) by rw [← map_add, hx]]
    abel
  calc
    ‖A n - Z‖ ≤ ‖(A n - Z).comp V.starProjection‖ +
        (‖(A n).comp Vᗮ.starProjection‖ + ‖Z.comp Vᗮ.starProjection‖) := by
      conv_lhs => rw [heq]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ d + (d + d) := add_le_add hVsmall (add_le_add hAc hZc)
    _ < ε := by dsimp [d]; linarith

private theorem weight_sub_le_even {p : ℝ} (hp : 0 < p) (A B : H →L[𝕜] K) (i : ℕ) :
    weight p (A - B) (2 * i) ≤ (2 : ℝ) ^ p * (weight p A i + weight p B i) := by
  have hab : singular (A - B) (2 * i) ≤ singular A i + singular B i := by
    rw [two_mul]
    exact singular_sub_le A B i i
  let m := max (singular A i) (singular B i)
  have hma : singular A i ≤ m := le_max_left _ _
  have hmb : singular B i ≤ m := le_max_right _ _
  have hm0 : 0 ≤ m := (singular_nonneg _ _).trans hma
  have hmax : m ^ p ≤ weight p A i + weight p B i := by
    rcases le_total (singular A i) (singular B i) with h | h
    · change (max _ _) ^ p ≤ _
      rw [max_eq_right h]
      exact le_add_of_nonneg_left (weight_nonneg p A i)
    · change (max _ _) ^ p ≤ _
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (weight_nonneg p B i)
  calc
    _ ≤ (2 * m) ^ p := Real.rpow_le_rpow (singular_nonneg _ _) (by linarith) hp.le
    _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow (by norm_num) hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

private theorem weight_sub_le_odd {p : ℝ} (hp : 0 < p) (A B : H →L[𝕜] K) (i : ℕ) :
    weight p (A - B) (2 * i + 1) ≤ (2 : ℝ) ^ p * (weight p A i + weight p B i) :=
  (Real.rpow_le_rpow (singular_nonneg _ _) (singular_antitone _ (Nat.le_succ _)) hp.le).trans
    (weight_sub_le_even hp A B i)

private noncomputable def tailWeight (p : ℝ) (A : H →L[𝕜] K) (m : ℕ) : ℝ :=
  ∑' k, weight p A (k + m)

private theorem summable_tailWeight {p : ℝ} {A : H →L[𝕜] K} (hA : InSchatten p A) (m : ℕ) :
    Summable (fun k ↦ weight p A (k + m)) :=
  (summable_nat_add_iff m).2 hA.2

set_option maxHeartbeats 600000 in
private theorem even_odd_tail_bound {p : ℝ} (hp : 0 < p) {A B : H →L[𝕜] K}
    (hA : InSchatten p A) (hB : InSchatten p B) (m : ℕ) :
    Summable (fun k ↦ weight p (A - B) (k + 2 * m)) ∧
      tailWeight p (A - B) (2 * m) ≤ 2 * (2 : ℝ) ^ p * (tailWeight p A m + tailWeight p B m) := by
  let f := fun k ↦ weight p (A - B) (k + 2 * m)
  let g := fun k ↦ (2 : ℝ) ^ p * (weight p A (k + m) + weight p B (k + m))
  have hg : Summable g := ((summable_tailWeight hA m).add (summable_tailWeight hB m)).mul_left _
  have he (k : ℕ) : f (2 * k) ≤ g k := by
    change weight p (A - B) (2 * k + 2 * m) ≤ g k
    rw [← Nat.mul_add]
    exact weight_sub_le_even hp A B (k + m)
  have ho (k : ℕ) : f (2 * k + 1) ≤ g k := by
    change weight p (A - B) (2 * k + 1 + 2 * m) ≤ g k
    rw [show 2 * k + 1 + 2 * m = 2 * (k + m) + 1 by omega]
    exact weight_sub_le_odd hp A B (k + m)
  have hes : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hg.of_nonneg_of_le (fun k ↦ weight_nonneg p (A - B) (2 * k + 2 * m)) he
  have hos : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hg.of_nonneg_of_le (fun k ↦ weight_nonneg p (A - B) (2 * k + 1 + 2 * m)) ho
  refine ⟨Summable.even_add_odd (f := f) hes hos, ?_⟩
  change ∑' k, f k ≤ _
  rw [(HasSum.even_add_odd (f := f) hes.hasSum hos.hasSum).tsum_eq]
  have hsum := add_le_add (hes.tsum_le_tsum he hg) (hos.tsum_le_tsum ho hg)
  have hg' : ∑' k, g k = (2 : ℝ) ^ p * (tailWeight p A m + tailWeight p B m) := by
    dsimp [g, tailWeight]
    rw [tsum_mul_left, (summable_tailWeight hA m).tsum_add (summable_tailWeight hB m)]
  rw [hg'] at hsum
  linarith

private theorem InSchatten.sub {p : ℝ} (hp : 0 < p) {A B : H →L[𝕜] K}
    (hA : InSchatten p A) (hB : InSchatten p B) : InSchatten p (A - B) := by
  refine ⟨hA.1.sub hB.1, ?_⟩
  simpa only [weight, Nat.mul_zero, Nat.add_zero] using (even_odd_tail_bound hp hA hB 0).1

private theorem tsum_split {p : ℝ} {A : H →L[𝕜] K} (hA : InSchatten p A) (m : ℕ) :
    (∑ i ∈ Finset.range m, weight p A i) + tailWeight p A m = ∑' i, weight p A i :=
  (show Summable (weight p A) from hA.2).sum_add_tsum_nat_add m

private theorem tendsto_tail_of_tsum {p : ℝ} {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K}
    (hA : ∀ n, InSchatten p (A n)) (hZ : InSchatten p Z)
    (htotal : Tendsto (fun n ↦ ∑' i, weight p (A n) i) atTop (𝓝 (∑' i, weight p Z i)))
    (hcoord : ∀ i, Tendsto (fun n ↦ weight p (A n) i) atTop (𝓝 (weight p Z i))) (m : ℕ) :
    Tendsto (fun n ↦ tailWeight p (A n) m) atTop (𝓝 (tailWeight p Z m)) := by
  have he (T : H →L[𝕜] K) (hT : InSchatten p T) :
      (∑' i, weight p T i) - (∑ i ∈ Finset.range m, weight p T i) = tailWeight p T m := by
    linarith only [tsum_split hT m]
  simpa only [he _ hZ, fun n ↦ he (A n) (hA n)] using
    htotal.sub (tendsto_finsetSum (Finset.range m) fun i _ ↦ hcoord i)

private theorem tendsto_schatten_sub_of_opNorm {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hA : ∀ n, InSchatten p (A n))
    (hZ : InSchatten p Z)
    (htotal : Tendsto (fun n ↦ ∑' i, weight p (A n) i) atTop (𝓝 (∑' i, weight p Z i)))
    (hcoord : ∀ i, Tendsto (fun n ↦ weight p (A n) i) atTop (𝓝 (weight p Z i)))
    (hop : Tendsto (fun n ↦ ‖A n - Z‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ schattenNorm p (A n - Z)) atTop (𝓝 0) := by
  have hzero (i : ℕ) : Tendsto (fun n ↦ weight p (A n - Z) i) atTop (𝓝 0) := by
    have hs := squeeze_zero (fun n ↦ singular_nonneg (A n - Z) i)
      (fun n ↦ singular_le_norm (A n - Z) i) hop
    simpa only [weight, Real.zero_rpow hp.ne'] using
      tendsto_rpow_of_nonneg hp (fun n ↦ singular_nonneg (A n - Z) i) le_rfl hs
  have hsum : Tendsto (fun n ↦ ∑' i, weight p (A n - Z) i) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun r hr ↦ Eventually.of_forall fun n ↦ hr.trans_le (tsum_nonneg (weight_nonneg _ _)), ?_⟩
    intro ε hε
    let C := 2 * (2 : ℝ) ^ p
    have hC : 0 < C := by dsimp [C]; positivity
    let δ := ε / (4 * C)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hz0 : Tendsto (fun m ↦ tailWeight p Z m) atTop (𝓝 0) := by
      have hzsum := (show Summable (weight p Z) from hZ.2).hasSum.tendsto_sum_nat
      have he (m : ℕ) : (∑' i, weight p Z i) - (∑ i ∈ Finset.range m, weight p Z i) = tailWeight p Z m :=
        by linarith only [tsum_split hZ m]
      simpa only [he, sub_self] using (tendsto_const_nhds (x := ∑' i, weight p Z i)).sub hzsum
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hz0).2 δ hδ).exists
    have hsmall := (tendsto_order.1 (tendsto_tail_of_tsum hA hZ htotal hcoord m)).2 δ hm
    have hfin : Tendsto (fun n ↦ ∑ i ∈ Finset.range (2 * m), weight p (A n - Z) i)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (2 * m)) (fun i _ ↦ hzero i)
    have he := (tendsto_order.1 hfin).2 (ε / 2) (half_pos hε)
    filter_upwards [hsmall, he] with n hn hpref
    have ht := (even_odd_tail_bound hp (hA n) hZ m).2
    change tailWeight p (A n - Z) (2 * m) ≤ C * (tailWeight p (A n) m + tailWeight p Z m) at ht
    have hmul : C * (tailWeight p (A n) m + tailWeight p Z m) < C * (δ + δ) :=
      mul_lt_mul_of_pos_left (add_lt_add hn hm) hC
    have hEq : C * (δ + δ) = ε / 2 := by
      dsimp [δ]
      field_simp
      <;> ring
    rw [hEq] at hmul
    rw [← tsum_split ((hA n).sub hp hZ) (2 * m)]
    linarith
  have hpow : 0 < 1 / p := one_div_pos.mpr hp
  simpa only [schattenNorm, weight, Real.zero_rpow hpow.ne'] using
    tendsto_rpow_of_nonneg hpow (fun n ↦ tsum_nonneg (weight_nonneg p (A n - Z))) le_rfl hsum

private theorem norm_le_schatten {p : ℝ} (hp : 0 < p) {A : H →L[𝕜] K}
    (hA : InSchatten p A) : ‖A‖ ≤ schattenNorm p A := by
  have h := (show Summable (weight p A) from hA.2).le_tsum 0 (fun i _ ↦ weight_nonneg p A i)
  change singular A 0 ^ p ≤ ∑' i, weight p A i at h
  rw [singular_zero_index] at h
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg A) p) h (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (norm_nonneg A) hp.ne'] at h'
  simpa only [schattenNorm, weight, one_div] using h'

private theorem exists_sign_sequence {p : ℝ} (hp : 0 < p) {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K}
    (hA : ∀ n, InSchatten p (A n)) (hZ : InSchatten p Z) (hne : Z ≠ 0) :
    ∃ B : ℕ → H →L[𝕜] K, (∀ n, InSchatten p (B n)) ∧
      (∀ n k, singular (B n) k = singular (A n) k) ∧
      (∀ n, InSchatten p (B n - Z)) ∧
      ¬ Tendsto (fun n ↦ schattenNorm p (B n - Z)) atTop (𝓝 0) := by
  let B := fun n ↦ if ‖Z‖ ≤ ‖A n - Z‖ then A n else -A n
  have hsing (n k : ℕ) : singular (B n) k = singular (A n) k := by
    dsimp only [B]
    split_ifs
    · rfl
    · exact singular_neg _ _
  have hb (n : ℕ) : InSchatten p (B n) := by
    refine ⟨?_, ?_⟩
    · dsimp only [B]
      split_ifs
      · exact (hA n).1
      · exact (hA n).1.neg
    · simp_rw [hsing n]
      exact (hA n).2
  have hdiff (n : ℕ) : InSchatten p (B n - Z) := (hb n).sub hp hZ
  have hlarge (n : ℕ) : ‖Z‖ ≤ ‖B n - Z‖ := by
    dsimp only [B]
    split_ifs with h
    · exact h
    · have hadd := norm_add_le (A n - Z) (-A n - Z)
      have hsum : A n - Z + (-A n - Z) = -(Z + Z) := by abel
      rw [hsum, norm_neg, ← two_smul 𝕜 Z, norm_smul] at hadd
      rw [RCLike.norm_two] at hadd
      linarith [lt_of_not_ge h]
  refine ⟨B, hb, hsing, hdiff, ?_⟩
  intro hlim
  have hpos : 0 < ‖Z‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 _ hpos).exists
  exact (not_lt_of_ge ((hlarge n).trans (norm_le_schatten hp (hdiff n)))) hn

end OMA.S_mo_348514

open OMA.S_mo_348514 in
theorem OMA.solution : type_of% @OMA.S_mo_348514.main := by
  intro 𝕜 H K _ _ _ _ _ _ _ _ _ p hp A Z hA hZ hNorm
  constructor
  · intro hstrong
    have htotal := tendsto_tsum_of_schatten_tendsto hp hNorm
    have hweights := tendsto_weights hp hA hZ hstrong htotal
    have hsing : ∀ i, Tendsto (fun n ↦ singular (A n) i) atTop (𝓝 (singular Z i)) :=
      fun i ↦ tendsto_singular_of_weight hp (hweights i)
    have hop := tendsto_opNorm_sub_of_singular hp hZ hstrong hsing
    exact ⟨fun n ↦ (hA n).sub hp hZ, tendsto_schatten_sub_of_opNorm hp hA hZ htotal hweights hop⟩
  · constructor
    · intro hz B _ hspec
      subst Z
      have hn (n : ℕ) : schattenNorm p (B n) = schattenNorm p (A n) := by
        unfold schattenNorm
        simp_rw [hspec n]
      have hs0 (k : ℕ) : singular (0 : H →L[𝕜] K) k = 0 :=
        le_antisymm (by simpa using singular_le_norm (0 : H →L[𝕜] K) k) (singular_nonneg _ _)
      have h0 : schattenNorm p (0 : H →L[𝕜] K) = 0 := by
        unfold schattenNorm
        simp only [hs0, Real.zero_rpow hp.ne', tsum_zero, Real.zero_rpow (one_div_pos.mpr hp).ne']
      simpa only [sub_zero, hn, h0] using hNorm
    · intro h
      by_contra hz
      obtain ⟨B, hB, hspec, _, hbad⟩ := exists_sign_sequence hp hA hZ hz
      exact hbad (h B hB hspec)
