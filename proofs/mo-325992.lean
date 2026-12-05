import OMAStatements.S_mo_325992

/-!
# Expectation of W X (Xᵀ W X)⁻¹ for a standard Wishart matrix W ~ W_p(n, I_p)

We prove `OMA.S_mo_325992.main`:
1. Construct an orthogonal matrix `Q : Matrix (Fin p) (Fin p) ℝ` and invertible
   `R : Matrix (Fin m) (Fin m) ℝ` such that `Qᵀ * X = block(R, 0)` (QR reduction via
   `stdOrthonormalBasis` on the column space `S` of `X` and `Sᗮ`).
2. Use orthogonal invariance of `stdGaussian` (`stdGaussian_map`, `map_pi_eq_stdGaussian`)
   to show `Z ↦ Z * Qᵀ` preserves `wishartDataMeasure n p`, reducing to independent
   standard Gaussian blocks `Z₁ : n × m` and `Z₂ : n × (p - m)`.
3. For each column `j` of `M(Z₁) = Z₁ (Z₁ᵀ Z₁)⁻¹`, prove the pointwise bound
   `|M(Z₁) i j| ≤ ‖proj_{V_{-j}ᗮ}(col_j Z₁)‖⁻¹`, where `dim(V_{-j}ᗮ) ≥ n - (m - 1) ≥ 3 ≥ 2`.
4. Bound `(√(a² + b²))⁻¹ ≤ (√|a|)⁻¹ * (√|b|)⁻¹` by AM-GM to establish both a.s.
   invertibility of `Z₁ᵀ Z₁` and integrability of every entry of `M(Z₁)`.
5. By independence of `Z₁` and `Z₂` and `E[Z₂] = 0`, `E[Z₂ᵀ M(Z₁)] = 0`, yielding
   `E[W X (Xᵀ W X)⁻¹] = Q * block(I_m, 0) * (Rᵀ)⁻¹ = X (Xᵀ X)⁻¹`.
-/

namespace OMA.Mo325992

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace ENNReal NNReal
open OMA.S_mo_325992

private noncomputable abbrev γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

private noncomputable abbrev γVec (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => γ)

private instance instIsProbWishart (n p : ℕ) : IsProbabilityMeasure (wishartDataMeasure n p) := by
  unfold wishartDataMeasure
  infer_instance

private lemma finrank_submodule_le_n {p : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    Module.finrank ℝ K ≤ p := by
  simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le K

/-! ### Section 1: Matrix algebra and QR decomposition -/

private lemma mul_transpose_eq_one {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hdet : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ, Matrix.det_one]
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  calc Q * Qᵀ = Q * (Qᵀ * (Q * Q⁻¹)) := by rw [Matrix.mul_nonsing_inv Q hu, Matrix.mul_one]
    _ = Q * ((Qᵀ * Q) * Q⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Q * Q⁻¹ := by rw [hQ, Matrix.one_mul]
    _ = 1 := Matrix.mul_nonsing_inv Q hu

private lemma mul_inv_rev_of_isUnit {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAB : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
  calc (A * B)⁻¹ = (A * B)⁻¹ * ((A * B) * (B⁻¹ * A⁻¹)) := by
        rw [Matrix.mul_assoc A B (B⁻¹ * A⁻¹), ← Matrix.mul_assoc B B⁻¹ A⁻¹,
          Matrix.mul_nonsing_inv B hB, Matrix.one_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = ((A * B)⁻¹ * (A * B)) * (B⁻¹ * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * A⁻¹ := by rw [Matrix.nonsing_inv_mul (A * B) hAB, Matrix.one_mul]

private lemma isUnit_det_of_injective_mulVec {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : Function.Injective R.mulVec) : IsUnit R.det := by
  have hlin : Function.Injective R.toLin' := by
    intro x y hxy; exact hR hxy
  have hbij : Function.Bijective R.toLin' :=
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective R.toLin' hbij
  let S : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hRS : R * S = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
    have hS : S.toLin' v = e.symm v := by
      simp [S, Matrix.toLin'_toMatrix']
    rw [hS]
    exact e.apply_symm_apply v
  have hdet : R.det * S.det = 1 := by rw [← Matrix.det_mul, hRS, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

private lemma isUnit_gram_of_injective {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) : IsUnit (Aᵀ * A).det := by
  apply isUnit_det_of_injective_mulVec
  intro x y hxy
  have h0 : (Aᵀ * A).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot : (A.mulVec (x - y)) ⬝ᵥ (A.mulVec (x - y)) = 0 := by
    calc A.mulVec (x - y) ⬝ᵥ A.mulVec (x - y)
        = (A.mulVec (x - y) ᵥ* A) ⬝ᵥ (x - y) := Matrix.dotProduct_mulVec _ _ _
      _ = (Aᵀ.mulVec (A.mulVec (x - y))) ⬝ᵥ (x - y) := by rw [Matrix.mulVec_transpose]
      _ = ((Aᵀ * A).mulVec (x - y)) ⬝ᵥ (x - y) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, zero_dotProduct]
  have hAv : A.mulVec (x - y) = 0 := by
    ext i
    have hsum : ∑ k : Fin n, A.mulVec (x - y) k ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    have hsq : A.mulVec (x - y) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hxy0 : x - y = 0 := hA (by rw [hAv, Matrix.mulVec_zero])
  exact sub_eq_zero.mp hxy0

private def splitEquiv {p m : ℕ} (hm : m ≤ p) : Fin m ⊕ Fin (p - m) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))

private lemma orthonormalBasis_split {p : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    ∃ (b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))),
      (∀ i : Fin (Module.finrank ℝ K),
        b (splitEquiv (finrank_submodule_le_n K) (Sum.inl i)) ∈ K) ∧
      (∀ j : Fin (p - Module.finrank ℝ K),
        b (splitEquiv (finrank_submodule_le_n K) (Sum.inr j)) ∈ Kᗮ) := by
  let d := Module.finrank ℝ K
  have hd : d ≤ p := finrank_submodule_le_n K
  have horth : Module.finrank ℝ Kᗮ = p - d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  let b1 : OrthonormalBasis (Fin d) ℝ K := stdOrthonormalBasis ℝ K
  let b2 : OrthonormalBasis (Fin (p - d)) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr horth)
  let e : Fin d ⊕ Fin (p - d) ≃ Fin p := splitEquiv hd
  let v : Fin p → EuclideanSpace ℝ (Fin p) := fun k =>
    match e.symm k with
    | Sum.inl i => (b1 i : EuclideanSpace ℝ (Fin p))
    | Sum.inr j => (b2 j : EuclideanSpace ℝ (Fin p))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k l
    cases hk : e.symm k with
    | inl i =>
      cases hl : e.symm l with
      | inl i' =>
        have hkl : k = l ↔ i = i' := by
          constructor
          · intro h; subst h; rw [hk] at hl; exact Sum.inl.inj hl
          · intro h; subst h; exact e.symm.injective (hk.trans hl.symm)
        simp only [v, hk, hl, hkl]
        simpa using orthonormal_iff_ite.mp b1.orthonormal i i'
      | inr j' =>
        have hne : k ≠ l := by
          intro h; subst h; rw [hk] at hl; cases hl
        simp only [v, hk, hl, if_neg hne]
        exact (Submodule.mem_orthogonal K (b2 j' : EuclideanSpace ℝ (Fin p))).mp (b2 j').2
          (b1 i) (b1 i).2
    | inr j =>
      cases hl : e.symm l with
      | inl i' =>
        have hne : k ≠ l := by
          intro h; subst h; rw [hk] at hl; cases hl
        simp only [v, hk, hl, if_neg hne]
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal K (b2 j : EuclideanSpace ℝ (Fin p))).mp (b2 j).2
          (b1 i') (b1 i').2
      | inr j' =>
        have hkl : k = l ↔ j = j' := by
          constructor
          · intro h; subst h; rw [hk] at hl; exact Sum.inr.inj hl
          · intro h; subst h; exact e.symm.injective (hk.trans hl.symm)
        simp only [v, hk, hl, hkl]
        simpa using orthonormal_iff_ite.mp b2.orthonormal j j'
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hK : K ≤ Submodule.span ℝ (Set.range v) := by
      intro x hx
      have h1 : (⟨x, hx⟩ : K) ∈ Submodule.span ℝ (Set.range b1) := by
        rw [← b1.coe_toBasis, b1.toBasis.span_eq]; trivial
      have hmap := Submodule.mem_map_of_mem (f := K.subtype) h1
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨e (Sum.inl i), by simp [v]⟩
    have hKo : Kᗮ ≤ Submodule.span ℝ (Set.range v) := by
      intro x hx
      have h2 : (⟨x, hx⟩ : Kᗮ) ∈ Submodule.span ℝ (Set.range b2) := by
        rw [← b2.coe_toBasis, b2.toBasis.span_eq]; trivial
      have hmap := Submodule.mem_map_of_mem (f := Kᗮ.subtype) h2
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e (Sum.inr j), by simp [v]⟩
    have hsup : K ⊔ Kᗮ = ⊤ := (Submodule.isCompl_orthogonal K).sup_eq_top
    rw [← hsup]
    exact sup_le hK hKo
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    OrthonormalBasis.mk hv_ortho hv_span
  refine ⟨b, fun i => ?_, fun j => ?_⟩
  · have : b (e (Sum.inl i)) = (b1 i : EuclideanSpace ℝ (Fin p)) := by
      simp [b, v]
    rw [this]; exact (b1 i).2
  · have : b (e (Sum.inr j)) = (b2 j : EuclideanSpace ℝ (Fin p)) := by
      simp [b, v]
    rw [this]; exact (b2 j).2

private lemma qr_decomp {p m : ℕ} (hm : m ≤ p) (X : Matrix (Fin p) (Fin m) ℝ)
    (hX : Function.Injective X.mulVec) :
    ∃ (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ IsUnit R.det ∧
      ∀ (k : Fin p) (j : Fin m),
        (Qᵀ * X) k j = match (splitEquiv hm).symm k with
          | Sum.inl a => R a j
          | Sum.inr _ => 0 := by
  let cols : Fin m → EuclideanSpace ℝ (Fin p) := fun j => WithLp.toLp 2 (X.col j)
  have hli : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmv : X.mulVec c = 0 := by
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin p) => x.ofLp i) hc
      simpa [Matrix.mulVec, dotProduct, cols, mul_comm] using hi
    have hc0 : c = 0 := hX (by rw [hmv, Matrix.mulVec_zero])
    intro j; exact congrFun hc0 j
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (Set.range cols)
  have hdimK : Module.finrank ℝ K = m := by
    simpa [K, Fintype.card_fin] using finrank_span_eq_card hli
  rcases orthonormalBasis_split K with ⟨b0, hb1, hb2⟩
  let eK : Fin (Module.finrank ℝ K) ⊕ Fin (p - Module.finrank ℝ K) ≃ Fin p :=
    splitEquiv (finrank_submodule_le_n K)
  let eM : Fin m ⊕ Fin (p - m) ≃ Fin p := splitEquiv hm
  let perm : Fin p ≃ Fin p :=
    eM.symm.trans ((Equiv.sumCongr (finCongr hdimK.symm) (finCongr (by omega))).trans eK)
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) := b0.reindex perm.symm
  have hb_inr : ∀ r : Fin (p - m), b (eM (Sum.inr r)) ∈ Kᗮ := by
    intro r
    have hperm : perm (eM (Sum.inr r)) = eK (Sum.inr (finCongr (by omega) r)) := by
      simp [perm]
    rw [show b (eM (Sum.inr r)) = b0 (perm (eM (Sum.inr r))) by
      simp [b, OrthonormalBasis.reindex_apply]]
    rw [hperm]
    exact hb2 _
  let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun i k => (b k).ofLp i)
  have hQ1 : Qᵀ * Q = 1 := by
    ext k l
    have hinner : (Qᵀ * Q) k l = ⟪b k, b l⟫ := by
      rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [Q, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal k l, Matrix.one_apply]
  have hQ2 : Q * Qᵀ = 1 := mul_transpose_eq_one hQ1
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun a j => (Qᵀ * X) (eM (Sum.inl a)) j)
  have hQX : ∀ (k : Fin p) (j : Fin m),
      (Qᵀ * X) k j = match eM.symm k with
        | Sum.inl a => R a j
        | Sum.inr _ => 0 := by
    intro k j
    cases hk : eM.symm k with
    | inl a =>
      have hk' : k = eM (Sum.inl a) := by simpa [hk] using (eM.apply_symm_apply k).symm
      rw [hk']; rfl
    | inr r =>
      have hk' : k = eM (Sum.inr r) := by simpa [hk] using (eM.apply_symm_apply k).symm
      rw [hk']
      have hinner : (Qᵀ * X) (eM (Sum.inr r)) j = ⟪cols j, b (eM (Sum.inr r))⟫ := by
        rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [Q, cols, dotProduct]
      rw [hinner]
      exact (Submodule.mem_orthogonal K (b (eM (Sum.inr r)))).mp (hb_inr r)
        (cols j) (Submodule.subset_span ⟨j, rfl⟩)
  have hR_unit : IsUnit R.det := by
    apply isUnit_det_of_injective_mulVec
    intro x y hxy
    have hQX_mv : (Qᵀ * X).mulVec x = (Qᵀ * X).mulVec y := by
      ext k
      simp only [Matrix.mulVec, dotProduct, hQX]
      cases eM.symm k with
      | inl a => exact congrFun hxy a
      | inr _ => simp
    have hX_mv : X.mulVec x = X.mulVec y := by
      have := congrArg Q.mulVec hQX_mv
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ2] using this
    exact hX hX_mv
  exact ⟨Q, R, hQ1, hQ2, hR_unit, hQX⟩

private def blockMat {p m : ℕ} (hm : m ≤ p)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin (p - m)) (Fin m) ℝ) :
    Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of (fun k j => match (splitEquiv hm).symm k with
    | Sum.inl a => A a j
    | Sum.inr r => B r j)

private def splitZ1 {n p m : ℕ} (hm : m ≤ p) (Z : Fin n → Fin p → ℝ) : Fin n → Fin m → ℝ :=
  fun i a => Z i (splitEquiv hm (Sum.inl a))

private def splitZ2 {n p m : ℕ} (hm : m ≤ p) (Z : Fin n → Fin p → ℝ) :
    Fin n → Fin (p - m) → ℝ :=
  fun i r => Z i (splitEquiv hm (Sum.inr r))

private noncomputable def pseudoInv {n m : ℕ} (Z₁ : Fin n → Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of Z₁ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹

private lemma block_wishart_identities {n p m : ℕ} (hm : m ≤ p)
    (X : Matrix (Fin p) (Fin m) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) (hR : IsUnit R.det)
    (hQX : ∀ k j, (Qᵀ * X) k j = blockMat hm R 0 k j) :
    (X * (Xᵀ * X)⁻¹ = Q * blockMat hm 1 0 * (Rᵀ)⁻¹) ∧
    (∀ Z : Fin n → Fin p → ℝ,
      let ZQ : Fin n → Fin p → ℝ := fun i => Q.mulVec (Z i)
      let Z₁ := splitZ1 hm Z
      let Z₂ := splitZ2 hm Z
      Xᵀ * wishartMatrix ZQ * X = Rᵀ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁) * R ∧
      (IsUnit (Xᵀ * wishartMatrix ZQ * X).det ↔
        IsUnit ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det) ∧
      (IsUnit ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det →
        wishartMatrix ZQ * X * (Xᵀ * wishartMatrix ZQ * X)⁻¹ =
          Q * blockMat hm 1 ((Matrix.of Z₂)ᵀ * pseudoInv Z₁) * (Rᵀ)⁻¹)) := by
  have hY : Qᵀ * X = blockMat hm R 0 := Matrix.ext hQX
  have hXeq : X = Q * blockMat hm R 0 := by
    calc X = (Q * Qᵀ) * X := by rw [hQ2, Matrix.one_mul]
      _ = Q * (Qᵀ * X) := Matrix.mul_assoc _ _ _
      _ = Q * blockMat hm R 0 := by rw [hY]
  have hRt : IsUnit Rᵀ.det := by rwa [Matrix.det_transpose]
  have hblock_mul : ∀ (A : Matrix (Fin n) (Fin p) ℝ) (U : Matrix (Fin m) (Fin m) ℝ),
      A * blockMat hm U 0 = Matrix.of (splitZ1 hm (fun i k => A i k)) * U := by
    intro A U
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (splitEquiv hm)]
    simp [Fintype.sum_sum_type, blockMat, splitZ1]
  have hXTX : Xᵀ * X = Rᵀ * R := by
    rw [hXeq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ1,
      Matrix.one_mul]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (splitEquiv hm)]
    simp [Fintype.sum_sum_type, blockMat]
  have hRHS : X * (Xᵀ * X)⁻¹ = Q * blockMat hm 1 0 * (Rᵀ)⁻¹ := by
    rw [hXTX, mul_inv_rev_of_isUnit hRt hR, hXeq]
    have hBR : blockMat hm R 0 * R⁻¹ = blockMat hm 1 0 := by
      ext k j
      rw [Matrix.mul_apply]
      cases hk : (splitEquiv hm).symm k with
      | inl a =>
        have h1 : ∀ l, blockMat hm R 0 k l = R a l := fun l => by simp [blockMat, hk]
        have h2 : blockMat hm 1 0 k j = (1 : Matrix (Fin m) (Fin m) ℝ) a j := by simp [blockMat, hk]
        simp_rw [h1]
        rw [h2, ← Matrix.mul_apply, Matrix.mul_nonsing_inv R hR]
      | inr r =>
        simp [blockMat, hk]
    calc Q * blockMat hm R 0 * (R⁻¹ * (Rᵀ)⁻¹)
        = Q * (blockMat hm R 0 * R⁻¹) * (Rᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q * blockMat hm 1 0 * (Rᵀ)⁻¹ := by rw [hBR]
  refine ⟨hRHS, fun Z => ?_⟩
  let ZQ : Fin n → Fin p → ℝ := fun i => Q.mulVec (Z i)
  let Z₁ := splitZ1 hm Z
  let Z₂ := splitZ2 hm Z
  have hofZQ : Matrix.of ZQ = Matrix.of Z * Qᵀ := by
    ext i k
    simp [ZQ, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have hW : wishartMatrix ZQ = Q * ((Matrix.of Z)ᵀ * Matrix.of Z) * Qᵀ := by
    simp only [wishartMatrix, hofZQ, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hZY : Matrix.of Z * blockMat hm R 0 = Matrix.of Z₁ * R :=
    hblock_mul (Matrix.of Z) R
  have hgram : Xᵀ * wishartMatrix ZQ * X = Rᵀ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁) * R := by
    calc Xᵀ * wishartMatrix ZQ * X
        = (blockMat hm R 0)ᵀ * Qᵀ * (Q * ((Matrix.of Z)ᵀ * Matrix.of Z) * Qᵀ) *
            (Q * blockMat hm R 0) := by rw [hXeq, hW, Matrix.transpose_mul]
      _ = (blockMat hm R 0)ᵀ * (Qᵀ * Q) * ((Matrix.of Z)ᵀ * Matrix.of Z) * (Qᵀ * Q) *
            blockMat hm R 0 := by simp only [Matrix.mul_assoc]
      _ = (Matrix.of Z * blockMat hm R 0)ᵀ * (Matrix.of Z * blockMat hm R 0) := by
          rw [hQ1, Matrix.mul_one, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = Rᵀ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁) * R := by
          rw [hZY, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hiff : IsUnit (Xᵀ * wishartMatrix ZQ * X).det ↔
      IsUnit ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul]
    simp [isUnit_iff_ne_zero, isUnit_iff_ne_zero.mp hR]
  refine ⟨hgram, hiff, fun hG => ?_⟩
  have hinv_gram : (Xᵀ * wishartMatrix ZQ * X)⁻¹ =
      R⁻¹ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹ * (Rᵀ)⁻¹ := by
    rw [hgram, mul_inv_rev_of_isUnit (by rw [Matrix.det_mul]; exact hRt.mul hG) hR,
      mul_inv_rev_of_isUnit hRt hG, Matrix.mul_assoc]
  have hZM : (Matrix.of Z)ᵀ * pseudoInv Z₁ = blockMat hm 1 ((Matrix.of Z₂)ᵀ * pseudoInv Z₁) := by
    ext k j
    cases hk : (splitEquiv hm).symm k with
    | inl a =>
      have hk' : k = splitEquiv hm (Sum.inl a) := by
        simpa [hk] using ((splitEquiv hm).apply_symm_apply k).symm
      have hrow : ((Matrix.of Z)ᵀ * pseudoInv Z₁) k j =
          ((Matrix.of Z₁)ᵀ * pseudoInv Z₁) a j := by
        simp [Matrix.mul_apply, Z₁, splitZ1, hk']
      have h1 : (Matrix.of Z₁)ᵀ * pseudoInv Z₁ = 1 := by
        unfold pseudoInv
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG]
      rw [hrow, h1]
      simp [blockMat, hk]
    | inr r =>
      have hk' : k = splitEquiv hm (Sum.inr r) := by
        simpa [hk] using ((splitEquiv hm).apply_symm_apply k).symm
      simp [Matrix.mul_apply, blockMat, hk', Z₂, splitZ2]
  calc wishartMatrix ZQ * X * (Xᵀ * wishartMatrix ZQ * X)⁻¹
      = (Q * ((Matrix.of Z)ᵀ * Matrix.of Z) * Qᵀ) * (Q * blockMat hm R 0) *
          (R⁻¹ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹ * (Rᵀ)⁻¹) := by
        rw [hinv_gram, hW, hXeq]
    _ = Q * (Matrix.of Z)ᵀ * (Matrix.of Z * (Qᵀ * Q) * blockMat hm R 0) *
          (R⁻¹ * ((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹ * (Rᵀ)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.of Z)ᵀ * (Matrix.of Z₁ * (R * R⁻¹)) *
          (((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹ * (Rᵀ)⁻¹) := by
        rw [hQ1, Matrix.mul_one, hZY]; simp only [Matrix.mul_assoc]
    _ = Q * ((Matrix.of Z)ᵀ * pseudoInv Z₁) * (Rᵀ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one]; simp only [pseudoInv, Matrix.mul_assoc]
    _ = Q * blockMat hm 1 ((Matrix.of Z₂)ᵀ * pseudoInv Z₁) * (Rᵀ)⁻¹ := by rw [hZM]

/-! ### Section 2: Measure-preserving transformations on `wishartDataMeasure` -/

private lemma mp_curry (n p : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin p) ℝ)
      (Measure.pi (fun _ : Fin n × Fin p => γ)) (wishartDataMeasure n p) := by
  have hsymm : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin p) ℝ).symm
      (wishartDataMeasure n p) (Measure.pi (fun _ : Fin n × Fin p => γ)) := by
    refine ⟨(MeasurableEquiv.curry (Fin n) (Fin p) ℝ).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin n) (Fin p) ℝ).symm.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry (Fin n) (Fin p) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n => Set.univ.pi (fun j : Fin p => s (i, j))) := by
      ext Z
      simp [Set.mem_pi, MeasurableEquiv.curry]
    rw [hpre, wishartDataMeasure, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact hsymm.symm

private def transposeEquiv (n p : ℕ) : (Fin n → Fin p → ℝ) ≃ᵐ (Fin p → Fin n → ℝ) :=
  (MeasurableEquiv.curry (Fin n) (Fin p) ℝ).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin p × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin p))).trans
      (MeasurableEquiv.curry (Fin p) (Fin n) ℝ))

private lemma transposeEquiv_apply {n p : ℕ} (Z : Fin n → Fin p → ℝ) (j : Fin p) (i : Fin n) :
    transposeEquiv n p Z j i = Z i j := rfl

private lemma mp_transpose (n p : ℕ) :
    MeasurePreserving (transposeEquiv n p) (wishartDataMeasure n p) (wishartDataMeasure p n) := by
  have h1 := (mp_curry n p).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin p × Fin n => γ)
    (Equiv.prodComm (Fin n) (Fin p))
  have h3 := mp_curry p n
  exact h3.comp (h2.comp h1)

private noncomputable def orthLinearIsometryEquiv {p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 (Q.mulVec x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul]
      invFun := fun x => WithLp.toLp 2 (Qᵀ.mulVec x.ofLp)
      left_inv := fun x => by ext i; simp [Matrix.mulVec_mulVec, hQ1]
      right_inv := fun x => by ext i; simp [Matrix.mulVec_mulVec, hQ2] }
    (fun x => by
      have hsq : ‖WithLp.toLp 2 (Q.mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hdot : (Q.mulVec x.ofLp) ⬝ᵥ (Q.mulVec x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
          calc Q.mulVec x.ofLp ⬝ᵥ Q.mulVec x.ofLp
              = (Q.mulVec x.ofLp ᵥ* Q) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
            _ = (Qᵀ.mulVec (Q.mulVec x.ofLp)) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_transpose]
            _ = ((Qᵀ * Q).mulVec x.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_mulVec]
            _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hQ1, Matrix.one_mulVec]
        simpa [dotProduct, sq] using hdot
      exact le_of_eq (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq))
    (fun x => by
      have hsq : ‖WithLp.toLp 2 (Qᵀ.mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hdot : (Qᵀ.mulVec x.ofLp) ⬝ᵥ (Qᵀ.mulVec x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
          calc Qᵀ.mulVec x.ofLp ⬝ᵥ Qᵀ.mulVec x.ofLp
              = (Qᵀ.mulVec x.ofLp ᵥ* Qᵀ) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
            _ = (Q.mulVec (Qᵀ.mulVec x.ofLp)) ⬝ᵥ x.ofLp := by rw [Matrix.vecMul_transpose]
            _ = ((Q * Qᵀ).mulVec x.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_mulVec]
            _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hQ2, Matrix.one_mulVec]
        simpa [dotProduct, sq] using hdot
      exact le_of_eq (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq))

private lemma map_mulVec_orth_γVec {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    (γVec p).map (fun v : Fin p → ℝ => Q.mulVec v) = γVec p := by
  let L := orthLinearIsometryEquiv Q hQ1 hQ2
  have h1 : (γVec p).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin p)) :=
    map_pi_eq_stdGaussian
  have h2 : ((γVec p).map (WithLp.toLp 2)).map (⇑L) = stdGaussian (EuclideanSpace ℝ (Fin p)) := by
    rw [h1, stdGaussian_map L]
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) := by
    fun_prop
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) := by
    fun_prop
  have h3 : (γVec p).map (⇑L ∘ WithLp.toLp 2) = (γVec p).map (WithLp.toLp 2) := by
    rw [← Measure.map_map L.continuous.measurable htoLp_meas, h2, h1]
  have h4 := congrArg (Measure.map (WithLp.ofLp (p := 2))) h3
  rw [Measure.map_map hofLp_meas (L.continuous.measurable.comp htoLp_meas),
    Measure.map_map hofLp_meas htoLp_meas] at h4
  have hcomp_eq : WithLp.ofLp (p := 2) ∘ (⇑L ∘ WithLp.toLp 2) = fun v : Fin p → ℝ => Q.mulVec v := by
    funext v; rfl
  have hid_eq : WithLp.ofLp (p := 2) ∘ (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) = id := by
    funext v; rfl
  rw [hcomp_eq, hid_eq, Measure.map_id] at h4
  exact h4

private def rightMulEquiv {n p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    (Fin n → Fin p → ℝ) ≃ᵐ (Fin n → Fin p → ℝ) where
  toFun := fun Z i => Q.mulVec (Z i)
  invFun := fun Z i => Qᵀ.mulVec (Z i)
  left_inv := fun Z => by funext i; simp [Matrix.mulVec_mulVec, hQ1]
  right_inv := fun Z => by funext i; simp [Matrix.mulVec_mulVec, hQ2]
  measurable_toFun := measurable_pi_lambda _ (fun i =>
    measurable_pi_lambda _ (fun k => by
      change Measurable (fun Z : Fin n → Fin p → ℝ => ∑ l : Fin p, Q k l * Z i l)
      exact Finset.measurable_sum _ (fun l _ =>
        measurable_const.mul ((measurable_pi_apply l).comp (measurable_pi_apply i)))))
  measurable_invFun := measurable_pi_lambda _ (fun i =>
    measurable_pi_lambda _ (fun k => by
      change Measurable (fun Z : Fin n → Fin p → ℝ => ∑ l : Fin p, Qᵀ k l * Z i l)
      exact Finset.measurable_sum _ (fun l _ =>
        measurable_const.mul ((measurable_pi_apply l).comp (measurable_pi_apply i)))))

private lemma mp_rightMulOrth {n p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    MeasurePreserving (rightMulEquiv (n := n) Q hQ1 hQ2)
      (wishartDataMeasure n p) (wishartDataMeasure n p) := by
  refine ⟨(rightMulEquiv Q hQ1 hQ2).measurable, ?_⟩
  have hmap : Measure.map (fun Z : Fin n → Fin p → ℝ => fun i => Q.mulVec (Z i))
      (wishartDataMeasure n p) =
      Measure.pi (fun _ : Fin n => (γVec p).map (fun v => Q.mulVec v)) := by
    have : ∀ _ : Fin n, SigmaFinite ((γVec p).map (fun v => Q.mulVec v)) := fun _ => by
      rw [map_mulVec_orth_γVec Q hQ1 hQ2]; infer_instance
    exact Measure.pi_map_pi (fun _ => (measurable_pi_lambda _ (fun k => by
      simp only [Matrix.mulVec, dotProduct]; fun_prop)).aemeasurable)
  rw [show ⇑(rightMulEquiv (n := n) Q hQ1 hQ2) = fun Z i => Q.mulVec (Z i) from rfl, hmap]
  simp_rw [map_mulVec_orth_γVec Q hQ1 hQ2]
  rfl

private def splitColsEquiv {n p m : ℕ} (hm : m ≤ p) :
    (Fin n → Fin p → ℝ) ≃ᵐ (Fin n → Fin m → ℝ) × (Fin n → Fin (p - m) → ℝ) :=
  (transposeEquiv n p).trans
    (((MeasurableEquiv.piCongrLeft (fun _ : Fin p => Fin n → ℝ) (splitEquiv hm)).symm).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (p - m) => Fin n → ℝ)).trans
        (MeasurableEquiv.prodCongr (transposeEquiv m n) (transposeEquiv (p - m) n))))

private lemma splitColsEquiv_apply {n p m : ℕ} (hm : m ≤ p) (Z : Fin n → Fin p → ℝ) :
    splitColsEquiv hm Z = (splitZ1 hm Z, splitZ2 hm Z) := by
  apply Prod.ext <;> funext i a <;> rfl

private lemma mp_splitCols {n p m : ℕ} (hm : m ≤ p) :
    MeasurePreserving (splitColsEquiv (n := n) hm)
      (wishartDataMeasure n p)
      ((wishartDataMeasure n m).prod (wishartDataMeasure n (p - m))) := by
  have h1 := mp_transpose n p
  have h2 := (measurePreserving_piCongrLeft (fun _ : Fin p => γVec n) (splitEquiv hm)).symm
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (p - m) => γVec n)
  have h4 := (mp_transpose m n).prod (mp_transpose (p - m) n)
  exact h4.comp (h3.comp (h2.comp h1))

private def splitColJEquiv {n m : ℕ} (j : Fin m) :
    (Fin n → Fin m → ℝ) ≃ᵐ (Fin n → ℝ) × ({k : Fin m // k ≠ j} → Fin n → ℝ) :=
  (transposeEquiv n m).trans
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Fin n → ℝ) (fun k => k = j)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique (fun _ : {k : Fin m // k = j} => Fin n → ℝ))
        (MeasurableEquiv.refl _)))

private lemma splitColJEquiv_apply_fst {n m : ℕ} (j : Fin m) (Z₁ : Fin n → Fin m → ℝ) :
    (splitColJEquiv j Z₁).1 = (Matrix.of Z₁).col j := rfl

private lemma splitColJEquiv_apply_snd {n m : ℕ} (j : Fin m) (Z₁ : Fin n → Fin m → ℝ)
    (k : {k : Fin m // k ≠ j}) :
    (splitColJEquiv j Z₁).2 k = (Matrix.of Z₁).col k.1 := rfl

private lemma mp_splitColJ {n m : ℕ} (j : Fin m) :
    MeasurePreserving (splitColJEquiv (n := n) j)
      (wishartDataMeasure n m)
      ((γVec n).prod (Measure.pi (fun _ : {k : Fin m // k ≠ j} => γVec n))) := by
  have h1 := mp_transpose n m
  have h2 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => γVec n) (fun k => k = j)
  have h3 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {k : Fin m // k = j} => Fin n → ℝ))
      (@Measure.pi {k : Fin m // k = j} (fun _ => Fin n → ℝ) (Subtype.fintype _) _
        (fun _ => γVec n))
      (γVec n) := by
    convert measurePreserving_piUnique (fun _ : {k : Fin m // k = j} => γVec n)
  exact (h3.prod (MeasurePreserving.id _)).comp (h2.comp h1)

/-! ### Section 3: 1D and 2D Gaussian inverse-square-root integrability (AM-GM) -/

private lemma γ_singleton_zero : γ ({0} : Set ℝ) = 0 := by
  have hac : γ ≪ volume := by
    rw [γ, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous _ _
  exact hac Real.volume_singleton

private lemma gaussianPDFReal_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    rw [NNReal.coe_one, mul_one]
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    simpa using Real.sqrt_le_sqrt h2pi
  have hinv : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ (x - 0) ^ 2 := sq_nonneg _
    have hpos : (0 : ℝ) < 2 * (1 : ℝ≥0) := by norm_num
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  calc (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0)))
      ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_inv_sqrt_abs_γ :
    Integrable (fun x : ℝ => (Real.sqrt |x|)⁻¹) γ := by
  rw [γ, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  have htoReal : ∀ x : ℝ, (gaussianPDF 0 1 x).toReal = gaussianPDFReal 0 1 x := fun x =>
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)
  simp_rw [htoReal]
  let g : ℝ → ℝ := fun x => (Real.sqrt |x|)⁻¹ * gaussianPDFReal 0 1 x
  change Integrable g volume
  have hmeas : AEStronglyMeasurable g volume := by
    unfold g; fun_prop
  have hpos_int : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
  have hIoc_pos : IntegrableOn g (Set.Ioc 0 1) volume := by
    refine hpos_int.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxpos : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (gaussianPDFReal_nonneg _ _ _))]
    have hpow : (Real.sqrt |x|)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_of_pos hxpos, Real.sqrt_eq_rpow, ← Real.rpow_neg hxpos.le]
    rw [hpow]
    calc x ^ (-(1 / 2 : ℝ)) * gaussianPDFReal 0 1 x
        ≤ x ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (gaussianPDFReal_le_one x) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-(1 / 2 : ℝ)) := mul_one _
  have hIco_neg : IntegrableOn g (Set.Ico (-1) 0) volume := by
    have hcomp : IntegrableOn (fun x : ℝ => g (-x)) (Set.Ioc 0 1) volume := by
      refine hIoc_pos.congr_fun (fun x _ => ?_) measurableSet_Ioc
      simp only [g, abs_neg, gaussianPDFReal]
      ring_nf
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ico (-1 : ℝ) 0 = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := g) (s := Set.Ico (-1 : ℝ) 0)).mp
    rw [hpre] at h1
    exact h1 hcomp
  have hIcc : IntegrableOn g (Set.Icc (-1) 1) volume := by
    have hunion : Set.Icc (-1 : ℝ) 1 = (Set.Ico (-1) 0 ∪ {0}) ∪ Set.Ioc 0 1 := by
      ext x; simp
    have h0 : IntegrableOn g {0} volume := by
      rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
      exact integrable_zero_measure
    rw [hunion]
    exact (hIco_neg.union h0).union hIoc_pos
  have hcompl : IntegrableOn g (Set.Icc (-1) 1)ᶜ volume := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hge1 : 1 ≤ |x| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hsqrt_ge : 1 ≤ Real.sqrt |x| := by simpa using Real.sqrt_le_sqrt hge1
    have hinv_le : (Real.sqrt |x|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (gaussianPDFReal_nonneg _ _ _))]
    calc (Real.sqrt |x|)⁻¹ * gaussianPDFReal 0 1 x
        ≤ 1 * gaussianPDFReal 0 1 x :=
          mul_le_mul_of_nonneg_right hinv_le (gaussianPDFReal_nonneg _ _ _)
      _ = gaussianPDFReal 0 1 x := one_mul _
  have huniv : IntegrableOn g Set.univ volume := by
    rw [← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
    exact hIcc.union hcompl
  exact integrableOn_univ.mp huniv

private noncomputable def C2 : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹) ∂(γ.prod γ)

private lemma C2_lt_top : C2 < ⊤ := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂(γ.prod γ), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(γ.prod γ), p.1 ≠ 0 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
      rw [hset, Measure.prod_prod, γ_singleton_zero, zero_mul]
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(γ.prod γ), p.2 ≠ 0 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
      rw [hset, Measure.prod_prod, γ_singleton_zero, mul_zero]
    exact h1.and h2
  have hle : C2 ≤ ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal ((Real.sqrt |p.1|)⁻¹) * ENNReal.ofReal ((Real.sqrt |p.2|)⁻¹) ∂(γ.prod γ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with p hp
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < Real.sqrt |p.1| * Real.sqrt |p.2| :=
      mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr hp.1)) (Real.sqrt_pos.mpr (abs_pos.mpr hp.2))
    have hamgm : |p.1| * |p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have hsq : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
      have h1 : |p.1| ^ 2 = p.1 ^ 2 := sq_abs p.1
      have h2 : |p.2| ^ 2 = p.2 ^ 2 := sq_abs p.2
      nlinarith
    have hsqrt : Real.sqrt |p.1| * Real.sqrt |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← Real.sqrt_mul (abs_nonneg p.1)]
      exact Real.sqrt_le_sqrt hamgm
    rw [← mul_inv]
    exact inv_anti₀ hpos hsqrt
  have hprod : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal ((Real.sqrt |p.1|)⁻¹) * ENNReal.ofReal ((Real.sqrt |p.2|)⁻¹) ∂(γ.prod γ) =
      (∫⁻ a : ℝ, ENNReal.ofReal ((Real.sqrt |a|)⁻¹) ∂γ) *
      (∫⁻ b : ℝ, ENNReal.ofReal ((Real.sqrt |b|)⁻¹) ∂γ) :=
    lintegral_prod_mul
      (f := fun a : ℝ => ENNReal.ofReal ((Real.sqrt |a|)⁻¹))
      (g := fun b : ℝ => ENNReal.ofReal ((Real.sqrt |b|)⁻¹))
      (by fun_prop) (by fun_prop)
  have hfin : ∫⁻ a : ℝ, ENNReal.ofReal ((Real.sqrt |a|)⁻¹) ∂γ < ⊤ := by
    have h := integrable_inv_sqrt_abs_γ.2
    refine lt_of_le_of_lt (lintegral_mono (fun a => ?_)) h
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact lt_of_le_of_lt (hle.trans_eq hprod) (ENNReal.mul_lt_top hfin hfin)

private lemma proj_measure_and_lintegral {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hdim : 2 ≤ Module.finrank ℝ Vᗮ) :
    (γVec n) {x : Fin n → ℝ | Vᗮ.starProjection (WithLp.toLp 2 x) = 0} = 0 ∧
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (‖Vᗮ.starProjection (WithLp.toLp 2 x)‖⁻¹) ∂(γVec n) ≤ C2 := by
  rcases orthonormalBasis_split Vᗮ with ⟨b, hb1, _⟩
  have hn : 2 ≤ n := by
    have := Submodule.finrank_le Vᗮ
    rw [finrank_euclideanSpace_fin] at this
    omega
  let eV : Fin (Module.finrank ℝ Vᗮ) ⊕ Fin (n - Module.finrank ℝ Vᗮ) ≃ Fin n :=
    splitEquiv (finrank_submodule_le_n Vᗮ)
  let k0 : Fin n := eV (Sum.inl ⟨0, by omega⟩)
  let k1 : Fin n := eV (Sum.inl ⟨1, by omega⟩)
  have hk01 : k0 ≠ k1 := by
    intro h
    have := eV.injective h
    simp [Fin.ext_iff] at this
  have hb0 : b k0 ∈ Vᗮ := hb1 ⟨0, by omega⟩
  have hb1' : b k1 ∈ Vᗮ := hb1 ⟨1, by omega⟩
  let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun y => ∑ k : Fin n, y k • b k
  have hφ_meas : Measurable φ := by unfold φ; fun_prop
  have hstd : (γVec n).map (WithLp.toLp 2) = (γVec n).map φ := by
    rw [map_pi_eq_stdGaussian, stdGaussian_eq_map_pi_orthonormalBasis b]
  have hproj_ge : ∀ y : Fin n → ℝ,
      Real.sqrt (y k0 ^ 2 + y k1 ^ 2) ≤ ‖Vᗮ.starProjection (φ y)‖ := by
    intro y
    let w := Vᗮ.starProjection (φ y)
    have hinner : ∀ k : Fin n, b k ∈ Vᗮ → ⟪b k, w⟫ = y k := by
      intro k hk
      have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := Vᗮ) (φ y)
      have horth_k : ⟪b k, Vᗮᗮ.starProjection (φ y)⟫ = 0 :=
        (Submodule.mem_orthogonal Vᗮ _).mp (Submodule.starProjection_apply_mem Vᗮᗮ (φ y)) (b k) hk
      have h1 : ⟪b k, φ y⟫ = ⟪b k, w⟫ := by
        calc ⟪b k, φ y⟫ = ⟪b k, w + Vᗮᗮ.starProjection (φ y)⟫ := by rw [hdecomp]
          _ = ⟪b k, w⟫ + ⟪b k, Vᗮᗮ.starProjection (φ y)⟫ := inner_add_right _ _ _
          _ = ⟪b k, w⟫ := by rw [horth_k, add_zero]
      have h2 : ⟪b k, φ y⟫ = y k := by
        simp only [φ, inner_sum, real_inner_smul_right]
        rw [Finset.sum_eq_single k]
        · rw [orthonormal_iff_ite.mp b.orthonormal k k, if_pos rfl, mul_one]
        · intro j _ hjk
          rw [orthonormal_iff_ite.mp b.orthonormal k j, if_neg hjk.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      exact h1.symm.trans h2
    have hparseval : ‖w‖ ^ 2 = ∑ k : Fin n, ⟪b k, w⟫ ^ 2 := (b.sum_sq_inner_right w).symm
    have htwo : ⟪b k0, w⟫ ^ 2 + ⟪b k1, w⟫ ^ 2 ≤ ∑ k : Fin n, ⟪b k, w⟫ ^ 2 := by
      have hpair : ({k0, k1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      calc ⟪b k0, w⟫ ^ 2 + ⟪b k1, w⟫ ^ 2
          = ∑ k ∈ ({k0, k1} : Finset (Fin n)), ⟪b k, w⟫ ^ 2 := by
            rw [Finset.sum_pair hk01]
        _ ≤ ∑ k : Fin n, ⟪b k, w⟫ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => sq_nonneg _)
    rw [hinner k0 hb0, hinner k1 hb1', ← hparseval] at htwo
    exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg w, htwo⟩
  -- Push forward `(γVec n)` to `(y k0, y k1) : ℝ × ℝ` has law `γ.prod γ`
  have hmp_pair : MeasurePreserving (fun y : Fin n → ℝ => (y k0, y k1)) (γVec n) (γ.prod γ) := by
    let p : Fin n → Prop := fun k => k = k0 ∨ k = k1
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => γ) p
    let e2 : {k : Fin n // p k} ≃ Fin 2 :=
      { toFun := fun k => if k.1 = k0 then 0 else 1
        invFun := fun i => if i = 0 then ⟨k0, Or.inl rfl⟩ else ⟨k1, Or.inr rfl⟩
        left_inv := fun ⟨k, hk⟩ => by
          rcases hk with rfl | rfl
          · simp
          · simp [hk01.symm]
        right_inv := fun i => by fin_cases i <;> simp [hk01.symm] }
    have h2 : MeasurePreserving
        (fun f : {k : Fin n // p k} → ℝ => (f ⟨k0, Or.inl rfl⟩, f ⟨k1, Or.inr rfl⟩))
        (Measure.pi (fun _ : {k : Fin n // p k} => γ)) (γ.prod γ) := by
      have hc := (measurePreserving_piCongrLeft (fun _ : {k : Fin n // p k} => γ) e2.symm).symm
      have hf2 := measurePreserving_finTwoArrow γ
      have hcomp := hf2.comp hc
      have heq : (fun f : {k : Fin n // p k} → ℝ => (f ⟨k0, Or.inl rfl⟩, f ⟨k1, Or.inr rfl⟩)) =
          ⇑(MeasurableEquiv.finTwoArrow) ∘
            ⇑(MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // p k} => ℝ) e2.symm).symm := by
        funext f
        apply Prod.ext <;> rfl
      rwa [heq]
    have hfst : MeasurePreserving Prod.fst
        ((Measure.pi (fun _ : {k : Fin n // p k} => γ)).prod
          (Measure.pi (fun _ : {k : Fin n // ¬ p k} => γ)))
        (Measure.pi (fun _ : {k : Fin n // p k} => γ)) :=
      measurePreserving_fst
    have hfull := h2.comp (hfst.comp h1)
    exact hfull
  constructor
  · have hmeas_set : MeasurableSet {u : EuclideanSpace ℝ (Fin n) | Vᗮ.starProjection u = 0} :=
      isClosed_eq (ContinuousLinearMap.continuous _) continuous_const |>.measurableSet
    have hpre : (WithLp.toLp 2) ⁻¹' {u : EuclideanSpace ℝ (Fin n) | Vᗮ.starProjection u = 0} =
        {x : Fin n → ℝ | Vᗮ.starProjection (WithLp.toLp 2 x) = 0} := rfl
    rw [← hpre, ← Measure.map_apply (by fun_prop) hmeas_set, hstd,
      Measure.map_apply hφ_meas hmeas_set]
    have hsub : φ ⁻¹' {u | Vᗮ.starProjection u = 0} ⊆
        (fun y : Fin n → ℝ => (y k0, y k1)) ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) := by
      intro y hy
      have hy' : Vᗮ.starProjection (φ y) = 0 := hy
      have h0 : ‖Vᗮ.starProjection (φ y)‖ = 0 := by rw [hy', norm_zero]
      have hge := hproj_ge y
      rw [h0] at hge
      have hsq0 : y k0 ^ 2 + y k1 ^ 2 ≤ 0 := by
        have := Real.sqrt_eq_zero (add_nonneg (sq_nonneg (y k0)) (sq_nonneg (y k1))) |>.mp
          (le_antisymm hge (Real.sqrt_nonneg _))
        linarith
      have hy0 : y k0 = 0 := by nlinarith [sq_nonneg (y k1)]
      exact ⟨hy0, trivial⟩
    refine measure_mono_null hsub ?_
    rw [hmp_pair.measure_preimage (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, γ_singleton_zero, zero_mul]
  · have hmeas_f : Measurable (fun u : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (‖Vᗮ.starProjection u‖⁻¹)) := by
      have : Continuous (fun u : EuclideanSpace ℝ (Fin n) => ‖Vᗮ.starProjection u‖) :=
        continuous_norm.comp (ContinuousLinearMap.continuous _)
      exact ENNReal.measurable_ofReal.comp (this.measurable.inv)
    have hLHS : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (‖Vᗮ.starProjection (WithLp.toLp 2 x)‖⁻¹) ∂(γVec n) =
        ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (‖Vᗮ.starProjection (φ y)‖⁻¹) ∂(γVec n) := by
      rw [← lintegral_map hmeas_f (by fun_prop), hstd, lintegral_map hmeas_f hφ_meas]
    rw [hLHS]
    have hae : ∀ᵐ y : Fin n → ℝ ∂(γVec n), y k0 ≠ 0 ∨ y k1 ≠ 0 := by
      rw [ae_iff]
      have hsub : {y : Fin n → ℝ | ¬ (y k0 ≠ 0 ∨ y k1 ≠ 0)} ⊆
          (fun y : Fin n → ℝ => (y k0, y k1)) ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) := by
        intro y hy; push Not at hy; exact ⟨hy.1, trivial⟩
      refine measure_mono_null hsub ?_
      rw [hmp_pair.measure_preimage (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, γ_singleton_zero, zero_mul]
    calc ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (‖Vᗮ.starProjection (φ y)‖⁻¹) ∂(γVec n)
        ≤ ∫⁻ y : Fin n → ℝ, ENNReal.ofReal ((Real.sqrt (y k0 ^ 2 + y k1 ^ 2))⁻¹) ∂(γVec n) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with y hy
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : 0 < Real.sqrt (y k0 ^ 2 + y k1 ^ 2) := by
            refine Real.sqrt_pos.mpr ?_
            rcases hy with h | h
            · linarith [sq_pos_of_ne_zero h, sq_nonneg (y k1)]
            · linarith [sq_pos_of_ne_zero h, sq_nonneg (y k0)]
          exact inv_anti₀ hpos (hproj_ge y)
      _ = C2 := by
          unfold C2
          rw [← hmp_pair.lintegral_comp (by fun_prop)]

/-! ### Section 4: Pointwise projection bound, a.s. invertibility, and integrability of `pseudoInv` -/

private def otherColsSpan {n m : ℕ} (j : Fin m) (Z₁ : Fin n → Fin m → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (fun k : {k : Fin m // k ≠ j} =>
    WithLp.toLp 2 ((Matrix.of Z₁).col k.1)))

private lemma finrank_otherColsSpan_orth {n m : ℕ} (hnm : m + 2 ≤ n) (j : Fin m)
    (Z₁ : Fin n → Fin m → ℝ) :
    2 ≤ Module.finrank ℝ (otherColsSpan j Z₁)ᗮ := by
  have hle : Module.finrank ℝ (otherColsSpan j Z₁) ≤ m - 1 := by
    have h1 : Module.finrank ℝ (otherColsSpan j Z₁) ≤
        (Set.range (fun k : {k : Fin m // k ≠ j} =>
          WithLp.toLp 2 ((Matrix.of Z₁).col k.1))).toFinset.card :=
      finrank_span_le_card _
    have hcard : Fintype.card {k : Fin m // k ≠ j} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have h2 : (Set.range (fun k : {k : Fin m // k ≠ j} =>
        WithLp.toLp 2 ((Matrix.of Z₁).col k.1))).toFinset.card ≤ m - 1 := by
      have hto : (Set.range (fun k : {k : Fin m // k ≠ j} =>
          WithLp.toLp 2 ((Matrix.of Z₁).col k.1))).toFinset =
          Finset.univ.image (fun k : {k : Fin m // k ≠ j} =>
            WithLp.toLp 2 ((Matrix.of Z₁).col k.1)) := by ext z; simp
      rw [hto]
      exact Finset.card_image_le.trans_eq (Finset.card_univ.trans hcard)
    exact h1.trans h2
  have hsum := Submodule.finrank_add_finrank_orthogonal (otherColsSpan j Z₁)
  rw [finrank_euclideanSpace_fin] at hsum
  omega

private lemma pseudoInv_entry_le {n m : ℕ} (Z₁ : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    |pseudoInv Z₁ i j| ≤
      ‖(otherColsSpan j Z₁)ᗮ.starProjection (WithLp.toLp 2 ((Matrix.of Z₁).col j))‖⁻¹ := by
  by_cases hG : IsUnit ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det
  · let M := pseudoInv Z₁
    let V := otherColsSpan j Z₁
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.col j)
    let cj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Matrix.of Z₁).col j)
    let w : EuclideanSpace ℝ (Fin n) := Vᗮ.starProjection cj
    let v' : EuclideanSpace ℝ (Fin n) := V.starProjection cj
    have hZM : (Matrix.of Z₁)ᵀ * M = 1 := by
      dsimp only [M, pseudoInv]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG]
    have hu_orth : u ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      refine Submodule.span_induction (p := fun x _ => ⟪x, u⟫ = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨k, hkj⟩, rfl⟩
        have hdot : ⟪WithLp.toLp 2 ((Matrix.of Z₁).col k), u⟫ = ((Matrix.of Z₁)ᵀ * M) k j := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
          simp [u, Matrix.col, dotProduct, mul_comm]
        rw [hdot, hZM, Matrix.one_apply_ne hkj]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    have hinner_cj : ⟪cj, u⟫ = 1 := by
      have hdot : ⟪cj, u⟫ = ((Matrix.of Z₁)ᵀ * M) j j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
        simp [cj, u, Matrix.col, dotProduct, mul_comm]
      rw [hdot, hZM, Matrix.one_apply_eq]
    -- Write `u = v + c • cj` for some `v ∈ V` and `c : ℝ`
    let ginv := ((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹
    let v : EuclideanSpace ℝ (Fin n) :=
      ∑ k ∈ Finset.univ.erase j, ginv k j • WithLp.toLp 2 ((Matrix.of Z₁).col k)
    have hv_mem : v ∈ V := by
      refine Submodule.sum_mem V (fun k hk => ?_)
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      exact Submodule.smul_mem V _ (Submodule.subset_span ⟨⟨k, hkj⟩, rfl⟩)
    have hu_eq : u = v + ginv j j • cj := by
      ext r
      have hsum : (v + ginv j j • cj).ofLp r = ∑ k : Fin m, Z₁ r k * ginv k j := by
        have hv_r : v.ofLp r = ∑ k ∈ Finset.univ.erase j, ginv k j * Z₁ r k := by
          dsimp only [v]
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp [Matrix.col, smul_eq_mul]
        have hcj_r : (ginv j j • cj).ofLp r = ginv j j * Z₁ r j := by
          simp [cj, Matrix.col, smul_eq_mul]
        rw [PiLp.add_apply, hv_r, hcj_r, add_comm]
        have herase := Finset.add_sum_erase Finset.univ (fun k : Fin m => ginv k j * Z₁ r k)
          (Finset.mem_univ j)
        rw [herase]
        refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      change (Matrix.of Z₁ * ginv) r j = _
      rw [Matrix.mul_apply, hsum]
      rfl
    have hdecomp : v' + w = cj := Submodule.starProjection_add_starProjection_orthogonal cj
    have hsub_zero : v + ginv j j • v' = 0 := by
      have hmemV : v + ginv j j • v' ∈ V :=
        Submodule.add_mem V hv_mem (Submodule.smul_mem V _ (Submodule.starProjection_apply_mem V cj))
      have hmemVo : v + ginv j j • v' ∈ Vᗮ := by
        have heq : v + ginv j j • v' = u - ginv j j • w := by
          rw [hu_eq, ← hdecomp, smul_add]; abel
        rw [heq]
        exact Submodule.sub_mem Vᗮ hu_orth
          (Submodule.smul_mem Vᗮ _ (Submodule.starProjection_apply_mem Vᗮ cj))
      have h0 : ⟪v + ginv j j • v', v + ginv j j • v'⟫ = 0 :=
        (Submodule.mem_orthogonal V _).mp hmemVo _ hmemV
      exact inner_self_eq_zero.mp h0
    have hu_smul : u = ginv j j • w := by
      rw [hu_eq, ← hdecomp, smul_add, ← add_assoc, hsub_zero, zero_add]
    have hinner_wu : ⟪w, u⟫ = 1 := by
      have h0 : ⟪v', u⟫ = 0 :=
        (Submodule.mem_orthogonal V _).mp hu_orth _ (Submodule.starProjection_apply_mem V cj)
      calc ⟪w, u⟫ = ⟪v', u⟫ + ⟪w, u⟫ := by rw [h0, zero_add]
        _ = ⟪v' + w, u⟫ := (inner_add_left _ _ _).symm
        _ = ⟪cj, u⟫ := by rw [hdecomp]
        _ = 1 := hinner_cj
    have hcw : ginv j j * ‖w‖ ^ 2 = 1 := by
      have h1 : ⟪w, ginv j j • w⟫ = 1 := by rwa [← hu_smul]
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have hw_pos : 0 < ‖w‖ := by
      refine lt_of_le_of_ne (norm_nonneg w) (fun h0 => ?_)
      rw [← h0] at hcw
      norm_num at hcw
    have hc_pos : 0 < ginv j j := by nlinarith [sq_pos_of_pos hw_pos]
    have hu_norm : ‖u‖ = ‖w‖⁻¹ := by
      rw [hu_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have : ginv j j * ‖w‖ * ‖w‖ = 1 := by linarith [sq ‖w‖]
      field_simp [hw_pos.ne']
      linarith
    have hentry : |M i j| ≤ ‖u‖ := by
      have hle : |u.ofLp i| ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
        exact Finset.single_le_sum (fun r _ => sq_nonneg (u.ofLp r)) (Finset.mem_univ i)
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hle
    exact hentry.trans_eq hu_norm
  · have hdet0 : ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hG
    have hM0 : pseudoInv Z₁ = 0 := by
      simp [pseudoInv, Matrix.inv_def, hdet0]
    rw [hM0]
    simp [inv_nonneg.mpr (norm_nonneg _)]

private lemma measurable_pseudoInv_entry {n m : ℕ} (i : Fin n) (j : Fin m) :
    Measurable (fun Z₁ : Fin n → Fin m → ℝ => pseudoInv Z₁ i j) := by
  have hZ : ∀ a b, Measurable (fun Z₁ : Fin n → Fin m → ℝ => Z₁ a b) := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hG : ∀ a b, Measurable (fun Z₁ : Fin n → Fin m → ℝ =>
      ((Matrix.of Z₁)ᵀ * Matrix.of Z₁) a b) := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ (fun r _ => (hZ r a).mul (hZ r b))
  have hdet : Measurable (fun Z₁ : Fin n → Fin m → ℝ =>
      ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ (fun σ _ => ?_)
    exact measurable_const.mul (Finset.measurable_prod _ (fun a _ => hG (σ a) a))
  have hadj : ∀ a b, Measurable (fun Z₁ : Fin n → Fin m → ℝ =>
      ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).adjugate a b) := fun a b => by
    simp only [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply,
      Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ (fun σ _ => measurable_const.mul
      (Finset.measurable_prod _ (fun r _ => ?_)))
    by_cases hr : σ r = b
    · simp only [hr, ↓reduceIte]; exact measurable_const
    · simp only [hr, ↓reduceIte]; exact hG (σ r) r
  have hinv : ∀ a b, Measurable (fun Z₁ : Fin n → Fin m → ℝ =>
      (((Matrix.of Z₁)ᵀ * Matrix.of Z₁)⁻¹) a b) := fun a b => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact hdet.inv.mul (hadj a b)
  simp only [pseudoInv, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.measurable_sum _ (fun k _ => (hZ i k).mul (hinv k j))

private lemma det_gram_zero_of_not_injective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (h : ¬ IsUnit (Aᵀ * A).det) : ¬ Function.Injective A.mulVec := fun hinj =>
  h (isUnit_gram_of_injective hinj)

private lemma ae_isUnit_gram_aux {n : ℕ} :
    ∀ (m : ℕ), m + 2 ≤ n →
      ∀ᵐ Z₁ ∂(wishartDataMeasure n m), IsUnit ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det
  | 0, _ => by
    refine ae_of_all _ (fun Z₁ => ?_)
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  | m + 1, hnm => by
    have ih : ∀ᵐ Y ∂(wishartDataMeasure n m), IsUnit ((Matrix.of Y)ᵀ * Matrix.of Y).det :=
      ae_isUnit_gram_aux m (by omega)
    let j : Fin (m + 1) := Fin.last m
    let eCast : Fin m ≃ {k : Fin (m + 1) // k ≠ j} :=
      { toFun := fun a => ⟨a.castSucc, Fin.castSucc_ne_last a⟩
        invFun := fun ⟨k, hk⟩ => ⟨k.val, by
          have := k.isLt
          have hne : k.val ≠ m := fun h => hk (Fin.ext h)
          omega⟩
        left_inv := fun a => by ext; rfl
        right_inv := fun ⟨k, hk⟩ => by ext; rfl }
    let eSplit : (Fin n → Fin (m + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → Fin m → ℝ) :=
      (splitColJEquiv j).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
          ((MeasurableEquiv.piCongrLeft (fun _ : {k : Fin (m + 1) // k ≠ j} => Fin n → ℝ)
              eCast).symm.trans (transposeEquiv m n)))
    have hmp : MeasurePreserving eSplit (wishartDataMeasure n (m + 1))
        ((γVec n).prod (wishartDataMeasure n m)) := by
      have h1 := mp_splitColJ (n := n) j
      have h2 := (measurePreserving_piCongrLeft
        (fun _ : {k : Fin (m + 1) // k ≠ j} => γVec n) eCast).symm
      have h3 := mp_transpose m n
      exact ((MeasurePreserving.id _).prod (h3.comp h2)).comp h1
    let bad : Set ((Fin n → ℝ) × (Fin n → Fin m → ℝ)) :=
      {p | ((Matrix.of (eSplit.symm p))ᵀ * Matrix.of (eSplit.symm p)).det = 0}
    have hmeas_bad : MeasurableSet bad := by
      have hdet_meas : Measurable (fun Z₁ : Fin n → Fin (m + 1) → ℝ =>
          ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det) := by
        have hZ : ∀ a b, Measurable (fun Z₁ : Fin n → Fin (m + 1) → ℝ => Z₁ a b) := fun a b =>
          (measurable_pi_apply b).comp (measurable_pi_apply a)
        have hG : ∀ a b, Measurable (fun Z₁ : Fin n → Fin (m + 1) → ℝ =>
            ((Matrix.of Z₁)ᵀ * Matrix.of Z₁) a b) := fun a b => by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          exact Finset.measurable_sum _ (fun r _ => (hZ r a).mul (hZ r b))
        simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        exact Finset.measurable_sum _ (fun σ _ =>
          measurable_const.mul (Finset.measurable_prod _ (fun a _ => hG (σ a) a)))
      exact (measurableSet_singleton 0).preimage (hdet_meas.comp eSplit.symm.measurable)
    have hzero : ((γVec n).prod (wishartDataMeasure n m)) bad = 0 := by
      rw [Measure.prod_apply_symm hmeas_bad]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas_bad) |>.mpr ?_
      filter_upwards [ih] with Y hY
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range (fun a : Fin m => WithLp.toLp 2 ((Matrix.of Y).col a)))
      have hdimV : 2 ≤ Module.finrank ℝ Vᗮ := by
        have h1 : Module.finrank ℝ V ≤
            (Set.range (fun a : Fin m => WithLp.toLp 2 ((Matrix.of Y).col a))).toFinset.card :=
          finrank_span_le_card _
        have h2 : (Set.range (fun a : Fin m =>
            WithLp.toLp 2 ((Matrix.of Y).col a))).toFinset.card ≤ m := by
          have hto : (Set.range (fun a : Fin m =>
              WithLp.toLp 2 ((Matrix.of Y).col a))).toFinset =
              Finset.univ.image (fun a : Fin m => WithLp.toLp 2 ((Matrix.of Y).col a)) := by
            ext z; simp
          rw [hto]
          exact Finset.card_image_le.trans_eq (by simp)
        have hsum := Submodule.finrank_add_finrank_orthogonal V
        rw [finrank_euclideanSpace_fin] at hsum
        omega
      have hsub : (Prod.mk · Y) ⁻¹' bad ⊆
          {x : Fin n → ℝ | Vᗮ.starProjection (WithLp.toLp 2 x) = 0} := by
        intro x hx
        change ((Matrix.of (eSplit.symm (x, Y)))ᵀ * Matrix.of (eSplit.symm (x, Y))).det = 0 at hx
        have hnotinj : ¬ Function.Injective (Matrix.of (eSplit.symm (x, Y))).mulVec :=
          det_gram_zero_of_not_injective _ (by simp [isUnit_iff_ne_zero, hx])
        have hcol_last : (Matrix.of (eSplit.symm (x, Y))).col j = x := by
          have h1 := congrArg Prod.fst (eSplit.apply_symm_apply (x, Y))
          exact h1
        have hcol_cast : ∀ a : Fin m,
            (Matrix.of (eSplit.symm (x, Y))).col a.castSucc = (Matrix.of Y).col a := by
          intro a
          have h1 := congrArg (fun p => (p.2 · a)) (eSplit.apply_symm_apply (x, Y))
          funext i
          exact congrFun h1 i
        -- Since `mulVec` is not injective, there exists `v ≠ 0` with `Z₁.mulVec v = 0`
        have hex : ∃ v : Fin (m + 1) → ℝ, v ≠ 0 ∧ (Matrix.of (eSplit.symm (x, Y))).mulVec v = 0 := by
          by_contra hall
          push Not at hall
          apply hnotinj
          intro v1 v2 hv
          have hsub0 : (Matrix.of (eSplit.symm (x, Y))).mulVec (v1 - v2) = 0 := by
            rw [Matrix.mulVec_sub, hv, sub_self]
          by_contra hne
          exact hall (v1 - v2) (sub_ne_zero.mpr hne) hsub0
        rcases hex with ⟨v, hv_ne, hv0⟩
        have hlast_ne : v j ≠ 0 := by
          intro hlj
          let v' : Fin m → ℝ := fun a => v a.castSucc
          have hYv' : (Matrix.of Y).mulVec v' = 0 := by
            ext i
            have hi := congrFun hv0 i
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
            have hterm : ∀ a : Fin m,
                Matrix.of (eSplit.symm (x, Y)) i a.castSucc * v a.castSucc = Y i a * v' a := by
              intro a
              have := congrFun (hcol_cast a) i
              simpa [Matrix.col, v'] using congrArg (· * v a.castSucc) this
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
            have h0 : Matrix.of (eSplit.symm (x, Y)) i (Fin.last m) * v (Fin.last m) = 0 := by
              change _ * v j = 0; rw [hlj, mul_zero]
            rw [h0, add_zero, Pi.zero_apply] at hi
            rw [Pi.zero_apply, ← hi]
            exact Finset.sum_congr rfl (fun a _ => (hterm a).symm)
          have hv'0 : v' = 0 := by
            have hG : ((Matrix.of Y)ᵀ * Matrix.of Y).mulVec v' = 0 := by
              rw [← Matrix.mulVec_mulVec, hYv', Matrix.mulVec_zero]
            have := congrArg (((Matrix.of Y)ᵀ * Matrix.of Y)⁻¹).mulVec hG
            simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hY] using this
          apply hv_ne
          ext k
          refine Fin.lastCases ?_ (fun a => congrFun hv'0 a) k
          exact hlj
        -- Express `toLp 2 x ∈ V`
        have hxV : WithLp.toLp 2 x ∈ V := by
          have hsum_eq : WithLp.toLp 2 x =
              ∑ a : Fin m, (-(v a.castSucc / v j)) • WithLp.toLp 2 ((Matrix.of Y).col a) := by
            ext i
            have hi := congrFun hv0 i
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
            have hlast : Matrix.of (eSplit.symm (x, Y)) i (Fin.last m) = x i :=
              congrFun hcol_last i
            have hcast : ∀ a : Fin m, Matrix.of (eSplit.symm (x, Y)) i a.castSucc = Y i a :=
              fun a => congrFun (hcol_cast a) i
            simp only [hlast, hcast, Pi.zero_apply] at hi
            change x i = (∑ a : Fin m, (-(v a.castSucc / v j)) • WithLp.toLp 2 ((Matrix.of Y).col a)).ofLp i
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            simp only [PiLp.smul_apply, smul_eq_mul, Matrix.col]
            have hmul : x i * v j = -(∑ a : Fin m, Y i a * v a.castSucc) := by
              change x i * v (Fin.last m) = _; linarith
            calc x i = (x i * v j) / v j := by field_simp [hlast_ne]
              _ = (-(∑ a : Fin m, Y i a * v a.castSucc)) / v j := by rw [hmul]
              _ = ∑ a : Fin m, -(v a.castSucc / v j) * Y i a := by
                  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  ring
          rw [hsum_eq]
          exact Submodule.sum_mem V (fun a _ =>
            Submodule.smul_mem V _ (Submodule.subset_span ⟨a, rfl⟩))
        have h0 : ⟪Vᗮ.starProjection (WithLp.toLp 2 x), Vᗮ.starProjection (WithLp.toLp 2 x)⟫ = 0 := by
          have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := V) (WithLp.toLp 2 x)
          have hsub_mem : Vᗮ.starProjection (WithLp.toLp 2 x) ∈ V := by
            have heq : Vᗮ.starProjection (WithLp.toLp 2 x) =
                WithLp.toLp 2 x - V.starProjection (WithLp.toLp 2 x) :=
              eq_sub_of_add_eq' hdecomp
            rw [heq]
            exact Submodule.sub_mem V hxV (Submodule.starProjection_apply_mem V _)
          exact (Submodule.mem_orthogonal V _).mp (Submodule.starProjection_apply_mem Vᗮ _) _ hsub_mem
        exact inner_self_eq_zero.mp h0
      exact measure_mono_null hsub (proj_measure_and_lintegral V hdimV).1
    rw [ae_iff]
    have hpre : {Z₁ : Fin n → Fin (m + 1) → ℝ |
        ¬ IsUnit ((Matrix.of Z₁)ᵀ * Matrix.of Z₁).det} = eSplit ⁻¹' bad := by
      ext Z₁
      simp [bad, isUnit_iff_ne_zero]
    rw [hpre, hmp.measure_preimage hmeas_bad.nullMeasurableSet, hzero]

private lemma integrable_pseudoInv_entry {n m : ℕ} (hnm : m + 2 ≤ n) (i : Fin n) (j : Fin m) :
    Integrable (fun Z₁ : Fin n → Fin m → ℝ => pseudoInv Z₁ i j) (wishartDataMeasure n m) := by
  refine ⟨(measurable_pseudoInv_entry i j).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let νj : Measure ({k : Fin m // k ≠ j} → Fin n → ℝ) :=
    Measure.pi (fun _ : {k : Fin m // k ≠ j} => γVec n)
  have : IsProbabilityMeasure νj := inferInstance
  have hmp := mp_splitColJ (n := n) j
  let g : (Fin n → ℝ) × ({k : Fin m // k ≠ j} → Fin n → ℝ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal |pseudoInv ((splitColJEquiv j).symm p) i j|
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_pseudoInv_entry i j).comp
      (splitColJEquiv j).symm.measurable).abs
  have h1 : ∫⁻ Z₁ : Fin n → Fin m → ℝ, ‖pseudoInv Z₁ i j‖ₑ ∂(wishartDataMeasure n m) =
      ∫⁻ p, g p ∂((γVec n).prod νj) := by
    have heq : ∀ Z₁, ‖pseudoInv Z₁ i j‖ₑ = g (splitColJEquiv j Z₁) := fun Z₁ => by
      simp [g, Real.enorm_eq_ofReal_abs]
    simp_rw [heq]
    exact hmp.lintegral_comp hg_meas
  rw [h1, lintegral_prod_symm _ hg_meas.aemeasurable]
  have hbound : ∀ y : {k : Fin m // k ≠ j} → Fin n → ℝ,
      ∫⁻ x : Fin n → ℝ, g (x, y) ∂(γVec n) ≤ C2 := by
    intro y
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range (fun k : {k : Fin m // k ≠ j} => WithLp.toLp 2 (y k)))
    have hdimV : 2 ≤ Module.finrank ℝ Vᗮ := by
      have h1 : Module.finrank ℝ V ≤
          (Set.range (fun k : {k : Fin m // k ≠ j} => WithLp.toLp 2 (y k))).toFinset.card :=
        finrank_span_le_card _
      have hcard : Fintype.card {k : Fin m // k ≠ j} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      have h2 : (Set.range (fun k : {k : Fin m // k ≠ j} =>
          WithLp.toLp 2 (y k))).toFinset.card ≤ m - 1 := by
        have hto : (Set.range (fun k : {k : Fin m // k ≠ j} =>
            WithLp.toLp 2 (y k))).toFinset =
            Finset.univ.image (fun k : {k : Fin m // k ≠ j} => WithLp.toLp 2 (y k)) := by
          ext z; simp
        rw [hto]
        exact Finset.card_image_le.trans_eq (Finset.card_univ.trans hcard)
      have hsum := Submodule.finrank_add_finrank_orthogonal V
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    have hmono : ∀ x : Fin n → ℝ,
        g (x, y) ≤ ENNReal.ofReal (‖Vᗮ.starProjection (WithLp.toLp 2 x)‖⁻¹) := by
      intro x
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := pseudoInv_entry_le ((splitColJEquiv j).symm (x, y)) i j
      have hfst : (Matrix.of ((splitColJEquiv j).symm (x, y))).col j = x := by
        rw [← splitColJEquiv_apply_fst]
        exact congrArg Prod.fst ((splitColJEquiv j).apply_symm_apply (x, y))
      have hsnd : otherColsSpan j ((splitColJEquiv j).symm (x, y)) = V := by
        have hcol : ∀ k : {k : Fin m // k ≠ j},
            (Matrix.of ((splitColJEquiv j).symm (x, y))).col k.1 = y k := fun k => by
          rw [← splitColJEquiv_apply_snd]
          exact congrArg (fun p => p.2 k) ((splitColJEquiv j).apply_symm_apply (x, y))
        simp only [otherColsSpan, V, hcol]
      rwa [hfst, hsnd] at hle
    exact (lintegral_mono hmono).trans (proj_measure_and_lintegral V hdimV).2
  calc ∫⁻ y, ∫⁻ x, g (x, y) ∂(γVec n) ∂νj
      ≤ ∫⁻ _, C2 ∂νj := lintegral_mono hbound
    _ = C2 := by simp
    _ < ⊤ := C2_lt_top

/-! ### Section 5: Expectation of `Z₂ᵀ * pseudoInv Z₁` and final theorem -/

private lemma integrable_and_integral_coord {n q : ℕ} (i : Fin n) (r : Fin q) :
    Integrable (fun Z₂ : Fin n → Fin q → ℝ => Z₂ i r) (wishartDataMeasure n q) ∧
    ∫ Z₂ : Fin n → Fin q → ℝ, Z₂ i r ∂(wishartDataMeasure n q) = 0 := by
  have hmp_row : MeasurePreserving (fun Z₂ : Fin n → Fin q → ℝ => Z₂ i)
      (wishartDataMeasure n q) (γVec q) :=
    measurePreserving_eval (fun _ : Fin n => γVec q) i
  have hmp_col : MeasurePreserving (fun v : Fin q → ℝ => v r) (γVec q) γ :=
    measurePreserving_eval (fun _ : Fin q => γ) r
  have hmp : MeasurePreserving (fun Z₂ : Fin n → Fin q → ℝ => Z₂ i r)
      (wishartDataMeasure n q) γ := hmp_col.comp hmp_row
  have hint_id : Integrable (fun x : ℝ => x) γ := IsGaussian.integrable_id
  constructor
  · change Integrable (id ∘ fun Z₂ : Fin n → Fin q → ℝ => Z₂ i r) (wishartDataMeasure n q)
    rw [← integrable_map_measure measurable_id.aestronglyMeasurable hmp.measurable.aemeasurable,
      hmp.map_eq]
    exact hint_id
  · calc ∫ Z₂ : Fin n → Fin q → ℝ, Z₂ i r ∂(wishartDataMeasure n q)
        = ∫ x : ℝ, x ∂(Measure.map (fun Z₂ : Fin n → Fin q → ℝ => Z₂ i r)
            (wishartDataMeasure n q)) :=
          (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂γ := by rw [hmp.map_eq]
      _ = 0 := integral_id_gaussianReal

private lemma integrable_and_integral_Z2tM {n p m : ℕ} (hm : m ≤ p) (hnm : m + 2 ≤ n)
    (r : Fin (p - m)) (j : Fin m) :
    Integrable
      (fun Z : Fin n → Fin p → ℝ =>
        ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) r j)
      (wishartDataMeasure n p) ∧
    ∫ Z : Fin n → Fin p → ℝ,
        ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) r j
          ∂(wishartDataMeasure n p) = 0 := by
  let μ₁ := wishartDataMeasure n m
  let μ₂ := wishartDataMeasure n (p - m)
  let hmp := mp_splitCols (n := n) hm
  let F : (Fin n → Fin m → ℝ) × (Fin n → Fin (p - m) → ℝ) → ℝ :=
    fun p => ((Matrix.of p.2)ᵀ * pseudoInv p.1) r j
  have hcomp : (fun Z : Fin n → Fin p → ℝ =>
      ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) r j) =
      F ∘ splitColsEquiv hm := by
    funext Z
    simp [F, splitColsEquiv_apply]
  have hF_term : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Fin m → ℝ) × (Fin n → Fin (p - m) → ℝ) =>
        pseudoInv p.1 i j * p.2 i r) (μ₁.prod μ₂) ∧
      ∫ p : (Fin n → Fin m → ℝ) × (Fin n → Fin (p - m) → ℝ),
        pseudoInv p.1 i j * p.2 i r ∂(μ₁.prod μ₂) = 0 := by
    intro i
    have hM := integrable_pseudoInv_entry hnm i j
    have hZ2 := integrable_and_integral_coord (n := n) (q := p - m) i r
    refine ⟨hM.mul_prod hZ2.1, ?_⟩
    exact (integral_prod_mul (μ := μ₁) (ν := μ₂)
      (f := fun Z₁ : Fin n → Fin m → ℝ => pseudoInv Z₁ i j)
      (g := fun Z₂ : Fin n → Fin (p - m) → ℝ => Z₂ i r)).trans (by rw [hZ2.2, mul_zero])
  have hF_eq : F = fun p => ∑ i : Fin n, pseudoInv p.1 i j * p.2 i r := by
    funext p
    simp [F, Matrix.mul_apply, mul_comm]
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    rw [hF_eq]
    exact integrable_finsetSum _ (fun i _ => (hF_term i).1)
  have hF_zero : ∫ p, F p ∂(μ₁.prod μ₂) = 0 := by
    rw [hF_eq, integral_finsetSum _ (fun i _ => (hF_term i).1)]
    exact Finset.sum_eq_zero (fun i _ => (hF_term i).2)
  rw [hcomp]
  refine ⟨(hmp.integrable_comp_emb (splitColsEquiv hm).measurableEmbedding).mpr hF_int, ?_⟩
  change ∫ Z, F (splitColsEquiv hm Z) ∂(wishartDataMeasure n p) = 0
  rw [hmp.integral_comp', hF_zero]

private lemma integrable_and_integral_block {n p m : ℕ} (hm : m ≤ p) (hnm : m + 2 ≤ n)
    (k : Fin p) (j : Fin m) :
    Integrable
      (fun Z : Fin n → Fin p → ℝ =>
        blockMat hm 1 ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) k j)
      (wishartDataMeasure n p) ∧
    ∫ Z : Fin n → Fin p → ℝ,
        blockMat hm 1 ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) k j
          ∂(wishartDataMeasure n p) =
      blockMat hm 1 0 k j := by
  cases hk : (splitEquiv hm).symm k with
  | inl a =>
    have hconst : (fun Z : Fin n → Fin p → ℝ =>
        blockMat hm 1 ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) k j) =
        fun _ => (1 : Matrix (Fin m) (Fin m) ℝ) a j := by
      funext Z; simp [blockMat, hk]
    rw [hconst]
    refine ⟨integrable_const _, ?_⟩
    simp [blockMat, hk]
  | inr r =>
    have heq : (fun Z : Fin n → Fin p → ℝ =>
        blockMat hm 1 ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) k j) =
        fun Z => ((Matrix.of (splitZ2 hm Z))ᵀ * pseudoInv (splitZ1 hm Z)) r j := by
      funext Z; simp [blockMat, hk]
    rw [heq]
    have h0 := integrable_and_integral_Z2tM hm hnm r j
    refine ⟨h0.1, ?_⟩
    simp [h0.2, blockMat, hk]

end OMA.Mo325992

open MeasureTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_325992.main := by
  intro n p m hm1 hmp hpn X hX
  have hm : m ≤ p := hmp.le
  have hnm : m + 2 ≤ n := by omega
  rcases OMA.Mo325992.qr_decomp hm X hX with ⟨Q, R, hQ1, hQ2, hR, hQX⟩
  have hQX_block : ∀ k j, (Qᵀ * X) k j = OMA.Mo325992.blockMat hm R 0 k j := hQX
  rcases OMA.Mo325992.block_wishart_identities (n := n) hm X Q R hQ1 hQ2 hR hQX_block with
    ⟨hRHS, hblk⟩
  have hmpQ := OMA.Mo325992.mp_rightMulOrth (n := n) Q hQ1 hQ2
  have hae_Z1 : ∀ᵐ Z : Fin n → Fin p → ℝ ∂(OMA.S_mo_325992.wishartDataMeasure n p),
      IsUnit ((Matrix.of (OMA.Mo325992.splitZ1 hm Z))ᵀ *
        Matrix.of (OMA.Mo325992.splitZ1 hm Z)).det := by
    have h1 : ∀ᵐ p : (Fin n → Fin m → ℝ) × (Fin n → Fin (p - m) → ℝ)
        ∂((OMA.S_mo_325992.wishartDataMeasure n m).prod
          (OMA.S_mo_325992.wishartDataMeasure n (p - m))),
        IsUnit ((Matrix.of p.1)ᵀ * Matrix.of p.1).det :=
      measurePreserving_fst.quasiMeasurePreserving.ae (OMA.Mo325992.ae_isUnit_gram_aux m hnm)
    have h2 := (OMA.Mo325992.mp_splitCols (n := n) hm).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with Z hZ
    simpa [OMA.Mo325992.splitColsEquiv_apply] using hZ
  have hae_ZQ : ∀ᵐ Z : Fin n → Fin p → ℝ ∂(OMA.S_mo_325992.wishartDataMeasure n p),
      IsUnit (Xᵀ * OMA.S_mo_325992.wishartMatrix (OMA.Mo325992.rightMulEquiv Q hQ1 hQ2 Z) * X).det := by
    filter_upwards [hae_Z1] with Z hZ
    exact (hblk Z).2.1.mpr hZ
  have hae_Z : ∀ᵐ Z : Fin n → Fin p → ℝ ∂(OMA.S_mo_325992.wishartDataMeasure n p),
      IsUnit (Xᵀ * OMA.S_mo_325992.wishartMatrix Z * X).det := by
    have hinv := hmpQ.symm.quasiMeasurePreserving.ae hae_ZQ
    filter_upwards [hinv] with Z hZ
    simpa using hZ
  have hmain_entry : ∀ (i : Fin p) (j : Fin m),
      Integrable
        (fun Z : Fin n → Fin p → ℝ =>
          (OMA.S_mo_325992.wishartMatrix Z * X *
            (Xᵀ * OMA.S_mo_325992.wishartMatrix Z * X)⁻¹) i j)
        (OMA.S_mo_325992.wishartDataMeasure n p) ∧
      ∫ Z : Fin n → Fin p → ℝ,
        (OMA.S_mo_325992.wishartMatrix Z * X *
          (Xᵀ * OMA.S_mo_325992.wishartMatrix Z * X)⁻¹) i j
          ∂(OMA.S_mo_325992.wishartDataMeasure n p) =
        (X * (Xᵀ * X)⁻¹) i j := by
    intro i j
    let f : (Fin n → Fin p → ℝ) → ℝ := fun Z =>
      (OMA.S_mo_325992.wishartMatrix Z * X *
        (Xᵀ * OMA.S_mo_325992.wishartMatrix Z * X)⁻¹) i j
    let g : (Fin n → Fin p → ℝ) → ℝ := fun Z =>
      (Q * OMA.Mo325992.blockMat hm 1
        ((Matrix.of (OMA.Mo325992.splitZ2 hm Z))ᵀ *
          OMA.Mo325992.pseudoInv (OMA.Mo325992.splitZ1 hm Z)) * (Rᵀ)⁻¹) i j
    have hae_eq : (fun Z => f (OMA.Mo325992.rightMulEquiv Q hQ1 hQ2 Z)) =ᵐ[
        OMA.S_mo_325992.wishartDataMeasure n p] g := by
      filter_upwards [hae_Z1] with Z hZ
      exact congrArg (fun M => M i j) ((hblk Z).2.2 hZ)
    have hg_expand : g = fun Z =>
        ∑ k : Fin p, ∑ l : Fin m,
          (Q i k * ((Rᵀ)⁻¹ l j)) *
            OMA.Mo325992.blockMat hm 1
              ((Matrix.of (OMA.Mo325992.splitZ2 hm Z))ᵀ *
                OMA.Mo325992.pseudoInv (OMA.Mo325992.splitZ1 hm Z)) k l := by
      funext Z
      simp only [g, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      ring
    have hg_int : Integrable g (OMA.S_mo_325992.wishartDataMeasure n p) := by
      rw [hg_expand]
      refine integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => ?_))
      exact (OMA.Mo325992.integrable_and_integral_block hm hnm k l).1.const_mul _
    have hg_val : ∫ Z, g Z ∂(OMA.S_mo_325992.wishartDataMeasure n p) = (X * (Xᵀ * X)⁻¹) i j := by
      rw [hg_expand, integral_finsetSum _ (fun k _ =>
        integrable_finsetSum _ (fun l _ =>
          (OMA.Mo325992.integrable_and_integral_block hm hnm k l).1.const_mul _))]
      have hinner : ∀ k : Fin p,
          ∫ Z, (∑ l : Fin m, (Q i k * (Rᵀ)⁻¹ l j) *
            OMA.Mo325992.blockMat hm 1
              ((Matrix.of (OMA.Mo325992.splitZ2 hm Z))ᵀ *
                OMA.Mo325992.pseudoInv (OMA.Mo325992.splitZ1 hm Z)) k l)
            ∂(OMA.S_mo_325992.wishartDataMeasure n p) =
          ∑ l : Fin m, (Q i k * (Rᵀ)⁻¹ l j) * OMA.Mo325992.blockMat hm 1 0 k l := by
        intro k
        rw [integral_finsetSum _ (fun l _ =>
          (OMA.Mo325992.integrable_and_integral_block hm hnm k l).1.const_mul _)]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [integral_const_mul, (OMA.Mo325992.integrable_and_integral_block hm hnm k l).2]
      simp_rw [hinner]
      rw [hRHS]
      have hcalc : (Q * OMA.Mo325992.blockMat hm 1 0 * (Rᵀ)⁻¹) i j =
          ∑ k : Fin p, ∑ l : Fin m,
            (Q i k * (Rᵀ)⁻¹ l j) * OMA.Mo325992.blockMat hm 1 0 k l := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
      exact hcalc.symm
    have hfQ_int : Integrable (f ∘ OMA.Mo325992.rightMulEquiv Q hQ1 hQ2)
        (OMA.S_mo_325992.wishartDataMeasure n p) :=
      hg_int.congr hae_eq.symm
    have hf_int : Integrable f (OMA.S_mo_325992.wishartDataMeasure n p) :=
      (hmpQ.integrable_comp_emb (OMA.Mo325992.rightMulEquiv Q hQ1 hQ2).measurableEmbedding).mp
        hfQ_int
    have hf_val : ∫ Z, f Z ∂(OMA.S_mo_325992.wishartDataMeasure n p) = (X * (Xᵀ * X)⁻¹) i j := by
      rw [← hmpQ.integral_comp' (g := f), integral_congr_ae hae_eq, hg_val]
    exact ⟨hf_int, hf_val⟩
  exact ⟨hae_Z, fun i j => (hmain_entry i j).1, fun i j => (hmain_entry i j).2⟩
