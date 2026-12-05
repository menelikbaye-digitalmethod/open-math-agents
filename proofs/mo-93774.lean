import OMAStatements.S_mo_93774

namespace OMA.P_mo_93774

open scoped Matrix RealInnerProductSpace

/-- Simultaneous orthogonal diagonalization of two commuting symmetric linear operators on a
finite-dimensional real inner product space. -/
private lemma sim_orth_diag :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ (f g : E →ₗ[ℝ] E), f.IsSymmetric → g.IsSymmetric → f ∘ₗ g = g ∘ₗ f →
      ∃ (b : OrthonormalBasis (Fin d) ℝ E) (α β : Fin d → ℝ),
        ∀ i : Fin d, f (b i) = α i • b i ∧ g (b i) = β i • b i := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hd f g hf _ _
    exact ⟨hf.eigenvectorBasis hd, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro E _ _ _ hd f g hf hg hcomm
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let μ : ℝ := hf.eigenvalues hd i0
    let W : Submodule ℝ E := Module.End.eigenspace f μ
    have hW_mem0 : hf.eigenvectorBasis hd i0 ∈ W :=
      (hf.hasEigenvector_eigenvectorBasis hd i0).1
    have hW_ne0 : hf.eigenvectorBasis hd i0 ≠ 0 :=
      (hf.eigenvectorBasis hd).orthonormal.ne_zero i0
    have hW_pos : 0 < Module.finrank ℝ W := by
      have hnt : Nontrivial W := ⟨⟨⟨hf.eigenvectorBasis hd i0, hW_mem0⟩, 0,
        fun h => hW_ne0 (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    have hg_invW : ∀ x ∈ W, g x ∈ W := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      calc f (g x) = (f ∘ₗ g) x := rfl
        _ = (g ∘ₗ f) x := by rw [hcomm]
        _ = g (f x) := rfl
        _ = g (μ • x) := by rw [hx]
        _ = μ • g x := map_smul g μ x
    let gW : W →ₗ[ℝ] W := g.restrict hg_invW
    have hgW : gW.IsSymmetric := fun x y => hg x.1 y.1
    let vW : W := hgW.eigenvectorBasis rfl ⟨0, hW_pos⟩
    let ν : ℝ := hgW.eigenvalues rfl ⟨0, hW_pos⟩
    let v : E := vW.1
    have hv_norm : ‖v‖ = 1 := by
      change ‖vW‖ = 1
      exact (hgW.eigenvectorBasis rfl).orthonormal.1 ⟨0, hW_pos⟩
    have hv_ne : v ≠ 0 := fun h => by rw [h, norm_zero] at hv_norm; norm_num at hv_norm
    have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp vW.2
    have hgv : g v = ν • v := by
      have h1 := hgW.apply_eigenvectorBasis rfl ⟨0, hW_pos⟩
      exact congrArg Subtype.val h1
    let U : Submodule ℝ E := (Submodule.span ℝ ({v} : Set E))ᗮ
    have hf_invU : ∀ x ∈ U, f x ∈ U := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [inner_smul_left, ← hf v x, hfv, inner_smul_left]
      have hxv : ⟪v, x⟫ = 0 := hx v (Submodule.mem_span_singleton_self v)
      simp [hxv]
    have hg_invU : ∀ x ∈ U, g x ∈ U := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [inner_smul_left, ← hg v x, hgv, inner_smul_left]
      have hxv : ⟪v, x⟫ = 0 := hx v (Submodule.mem_span_singleton_self v)
      simp [hxv]
    let fU : U →ₗ[ℝ] U := f.restrict hf_invU
    let gU : U →ₗ[ℝ] U := g.restrict hg_invU
    have hfU : fU.IsSymmetric := fun x y => hf x.1 y.1
    have hgU : gU.IsSymmetric := fun x y => hg x.1 y.1
    have hcommU : fU ∘ₗ gU = gU ∘ₗ fU := by
      ext x
      exact congrArg (fun T : E →ₗ[ℝ] E => T x.1) hcomm
    have hdimU : Module.finrank ℝ U = m := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v} : Set E))
      have hspan : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
        finrank_span_singleton hv_ne
      change Module.finrank ℝ (Submodule.span ℝ ({v} : Set E))ᗮ = m
      omega
    rcases ih hdimU fU gU hfU hgU hcommU with ⟨bU, αU, βU, hbU⟩
    let vec : Fin (m + 1) → E := Fin.cons v (fun i => (bU i : E))
    have hon : Orthonormal ℝ vec := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [vec, Fin.cons_zero, ↓reduceIte, real_inner_self_eq_norm_sq, hv_norm, one_pow]
        · simp only [vec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (bU j').2 v (Submodule.mem_span_singleton_self v)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [vec, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [real_inner_comm]
          exact (bU i').2 v (Submodule.mem_span_singleton_self v)
        · simp only [vec, Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp bU.orthonormal i' j'
    let B : Module.Basis (Fin (m + 1)) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by rw [Fintype.card_fin, hd])
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      B.toOrthonormalBasis (by
        have hcoe : (B : Fin (m + 1) → E) = vec :=
          coe_basisOfLinearIndependentOfCardEqFinrank _ _
        rw [hcoe]; exact hon)
    refine ⟨b, Fin.cons μ αU, Fin.cons ν βU, ?_⟩
    intro i
    have hbi : b i = vec i := by
      simp only [b, Module.Basis.coe_toOrthonormalBasis, B,
        coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hbi]
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact ⟨hfv, hgv⟩
    · simp only [vec, Fin.cons_succ]
      exact ⟨congrArg Subtype.val (hbU i').1, congrArg Subtype.val (hbU i').2⟩

private lemma real_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Mᴴ = Mᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma real_orth_tQ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  have h : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  rwa [real_conjTranspose] at h

private lemma real_orth_Qt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 := by
  have h : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  rwa [real_conjTranspose] at h

private lemma map_ofReal_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Two commuting real symmetric matrices can be simultaneously orthogonally diagonalized. -/
private lemma sim_orth_diag_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A * B = B * A) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      Qᵀ * A * Q = Matrix.diagonal α ∧
      Qᵀ * B * Q = Matrix.diagonal β := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A
  let g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin B
  have hf : f.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (by rw [Matrix.IsHermitian, real_conjTranspose]; exact hA)
  have hg : g.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (by rw [Matrix.IsHermitian, real_conjTranspose]; exact hB)
  have hcomm : f ∘ₗ g = g ∘ₗ f := by
    ext x i
    change (A *ᵥ (B *ᵥ x.ofLp)) i = (B *ᵥ (A *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rcases sim_orth_diag n hd f g hf hg hcomm with ⟨b, α, β, hb⟩
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  have hQ_apply : ∀ i j : Fin n, Q i j = (b j).ofLp i := by
    intro i j
    simp [Q, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hAQ : A * Q = Q * Matrix.diagonal α := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hQ_apply]
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) (hb j).1
    simpa [f, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using h1
  have hBQ : B * Q = Q * Matrix.diagonal β := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hQ_apply]
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) (hb j).2
    simpa [g, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using h1
  have hQTQ : Qᵀ * Q = 1 := real_orth_tQ hQ_orth
  refine ⟨Q, α, β, hQ_orth, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hBQ, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]

private lemma main_proof :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      ∃ K : Matrix (Fin n) (Fin n) ℝ,
        K ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (K.map Complex.ofReal * U).IsSymm := by
  intro n U hU
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let S : Matrix (Fin n) (Fin n) ℂ := Uᵀ * U
  have hS_symm : Sᵀ = S := by
    simp [S, Matrix.transpose_mul]
  have hUT_conj : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hUHT_UT : (Uᴴ)ᵀ * Uᵀ = 1 := by
    have h := congrArg Matrix.transpose hU2
    simpa [Matrix.transpose_mul] using h
  have hSHS : Sᴴ * S = 1 := by
    calc Sᴴ * S = (Uᴴ * (Uᵀ)ᴴ) * (Uᵀ * U) := by simp [S, Matrix.conjTranspose_mul]
      _ = Uᴴ * ((Uᴴ)ᵀ * Uᵀ) * U := by rw [hUT_conj]; simp [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hUHT_UT, Matrix.mul_one]
      _ = 1 := hU1
  let A : Matrix (Fin n) (Fin n) ℝ := S.map Complex.re
  let B : Matrix (Fin n) (Fin n) ℝ := S.map Complex.im
  have hA_symm : A.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.map_apply]
    exact congrArg Complex.re (congrFun (congrFun hS_symm i) j)
  have hB_symm : B.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, B, Matrix.map_apply]
    exact congrArg Complex.im (congrFun (congrFun hS_symm i) j)
  have hAB_comm : A * B = B * A := by
    ext i j
    have hEntry := congrArg Complex.im (congrFun (congrFun hSHS i) j)
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1] at hEntry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul] at hEntry
    have hEq : ∀ k : Fin n,
        (S k i).re * (S k j).im + -((S k i).im * (S k j).re) =
        A i k * B k j - B i k * A k j := by
      intro k
      have hSk : S k i = S i k := congrFun (congrFun hS_symm i) k
      simp only [A, B, Matrix.map_apply, hSk]
      ring
    simp_rw [hEq, Finset.sum_sub_distrib] at hEntry
    simp only [Matrix.mul_apply]
    linarith
  rcases sim_orth_diag_matrix A B hA_symm hB_symm hAB_comm with ⟨Q, α, β, hQ_orth, hQAQ, hQBQ⟩
  let QC : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
  have hQ_tQ : Qᵀ * Q = 1 := real_orth_tQ hQ_orth
  have hQ_Qt : Q * Qᵀ = 1 := real_orth_Qt hQ_orth
  have hQC_H : QCᴴ = QCᵀ := by
    ext i j; simp [QC, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hQCT_H : (QCᵀ)ᴴ = QC := by
    ext i j; simp [QC, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hQC_tQ : QCᵀ * QC = 1 := by
    have h := congrArg (Matrix.map · Complex.ofReal) hQ_tQ
    rw [map_ofReal_mul, Matrix.transpose_map, map_ofReal_one] at h
    exact h
  have hQC_Qt : QC * QCᵀ = 1 := by
    have h := congrArg (Matrix.map · Complex.ofReal) hQ_Qt
    rw [map_ofReal_mul, Matrix.transpose_map, map_ofReal_one] at h
    exact h
  let lam : Fin n → ℂ := fun j => (α j : ℂ) + Complex.I * (β j : ℂ)
  have hQSQ : QCᵀ * S * QC = Matrix.diagonal lam := by
    ext i j
    have hS_decomp : S = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
      ext u v
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, A, B]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hA_map : QCᵀ * A.map Complex.ofReal * QC = (Matrix.diagonal α).map Complex.ofReal := by
      have h := congrArg (Matrix.map · Complex.ofReal) hQAQ
      rw [map_ofReal_mul, map_ofReal_mul, Matrix.transpose_map] at h
      exact h
    have hB_map : QCᵀ * B.map Complex.ofReal * QC = (Matrix.diagonal β).map Complex.ofReal := by
      have h := congrArg (Matrix.map · Complex.ofReal) hQBQ
      rw [map_ofReal_mul, map_ofReal_mul, Matrix.transpose_map] at h
      exact h
    have hmul : QCᵀ * S * QC = (Matrix.diagonal α).map Complex.ofReal +
        Complex.I • (Matrix.diagonal β).map Complex.ofReal := by
      rw [hS_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA_map, hB_map]
    rw [hmul]
    by_cases hij : i = j
    · subst hij; simp [lam]
    · simp [hij]
  have hlam_unit : ∀ j : Fin n, star (lam j) * lam j = 1 := by
    have hDHD : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
      rw [← hQSQ]
      calc (QCᵀ * S * QC)ᴴ * (QCᵀ * S * QC)
          = QCᴴ * Sᴴ * (QCᵀ)ᴴ * (QCᵀ * S * QC) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = QCᵀ * Sᴴ * (QC * QCᵀ) * S * QC := by rw [hQC_H, hQCT_H]; simp [Matrix.mul_assoc]
        _ = QCᵀ * (Sᴴ * S) * QC := by rw [hQC_Qt, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = QCᵀ * QC := by rw [hSHS, Matrix.mul_one]
        _ = 1 := hQC_tQ
    intro j
    have h := congrFun (congrFun hDHD j) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h
  have hlam_norm : ∀ j : Fin n, ‖lam j‖ = 1 := by
    intro j
    have h1 := hlam_unit j
    have h2 : (‖lam j‖ : ℂ) ^ 2 = star (lam j) * lam j := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [h1] at h2
    have h3 : ‖lam j‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg (lam j)]
  let d : Fin n → ℂ := fun j => Complex.exp (((Complex.arg (lam j) / 2 : ℝ) : ℂ) * Complex.I)
  have hd_sq : ∀ j : Fin n, d j * d j = lam j := by
    intro j
    simp only [d, ← Complex.exp_add]
    have harg : (((Complex.arg (lam j) / 2 : ℝ) : ℂ) * Complex.I) +
        (((Complex.arg (lam j) / 2 : ℝ) : ℂ) * Complex.I) =
        (Complex.arg (lam j) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have hpol := Complex.norm_mul_exp_arg_mul_I (lam j)
    rw [hlam_norm j, Complex.ofReal_one, one_mul] at hpol
    exact hpol
  have hd_unit : ∀ j : Fin n, star (d j) * d j = 1 := by
    intro j
    simp only [d, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hDH : Dᴴ = Matrix.diagonal (star ∘ d) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hDD : D * D = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, hd_sq]
    · simp [D, hij]
  have hDHD : Dᴴ * D = 1 := by
    rw [hDH]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [D, Complex.star_def] using hd_unit i
    · simp [D, hij]
  have hDDH : D * Dᴴ = 1 := by
    rw [hDH]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [D, Complex.star_def, mul_comm] using hd_unit i
    · simp [D, hij]
  have hDHT : (Dᴴ)ᵀ = Dᴴ := by
    rw [hDH]; simp
  let Q1C : Matrix (Fin n) (Fin n) ℂ := U * QC * Dᴴ
  have hQ1C_H : Q1Cᴴ = D * QCᵀ * Uᴴ := by
    simp [Q1C, Matrix.conjTranspose_mul, hQC_H, Matrix.mul_assoc]
  have hQ1C_HH : Q1C * Q1Cᴴ = 1 := by
    calc Q1C * Q1Cᴴ = U * QC * (Dᴴ * D) * QCᵀ * Uᴴ := by rw [hQ1C_H]; simp [Q1C, Matrix.mul_assoc]
      _ = U * (QC * QCᵀ) * Uᴴ := by rw [hDHD, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hQC_Qt, Matrix.mul_one]
      _ = 1 := hU2
  have hQ1C_TT : Q1Cᵀ * Q1C = 1 := by
    calc Q1Cᵀ * Q1C = (Dᴴ)ᵀ * QCᵀ * Uᵀ * (U * QC * Dᴴ) := by
          simp [Q1C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Dᴴ * (QCᵀ * S * QC) * Dᴴ := by rw [hDHT]; simp [S, Matrix.mul_assoc]
      _ = (Dᴴ * D) * (D * Dᴴ) := by rw [hQSQ, ← hDD]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDHD, hDDH, Matrix.mul_one]
  have hQ1C_T_eq_H : Q1Cᵀ = Q1Cᴴ := by
    calc Q1Cᵀ = Q1Cᵀ * (Q1C * Q1Cᴴ) := by rw [hQ1C_HH, Matrix.mul_one]
      _ = (Q1Cᵀ * Q1C) * Q1Cᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Q1Cᴴ := by rw [hQ1C_TT, Matrix.one_mul]
  let Q1 : Matrix (Fin n) (Fin n) ℝ := Q1C.map Complex.re
  have hQ1_map : Q1.map Complex.ofReal = Q1C := by
    ext i j
    simp only [Q1, Matrix.map_apply]
    have hconj : star (Q1C i j) = Q1C i j := by
      have h := congrFun (congrFun hQ1C_T_eq_H j) i
      simpa [Matrix.transpose_apply, Matrix.conjTranspose_apply] using h.symm
    exact Complex.conj_eq_iff_re.mp hconj
  have hQ1_orth : Q1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Q1ᴴ * Q1 = 1
    rw [real_conjTranspose]
    apply Matrix.map_injective Complex.ofReal_injective
    change (Q1ᵀ * Q1).map Complex.ofReal = (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    rw [map_ofReal_mul, Matrix.transpose_map, hQ1_map, hQ1C_TT, map_ofReal_one]
  let K : Matrix (Fin n) (Fin n) ℝ := Q * Q1ᵀ
  have hK_orth : K ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Kᴴ * K = 1
    rw [real_conjTranspose]
    have hQ1_Qt : Q1 * Q1ᵀ = 1 := real_orth_Qt hQ1_orth
    calc Kᵀ * K = Q1 * (Qᵀ * Q) * Q1ᵀ := by simp [K, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q1 * Q1ᵀ := by rw [hQ_tQ, Matrix.mul_one]
      _ = 1 := hQ1_Qt
  refine ⟨K, hK_orth, ?_⟩
  have hKC : K.map Complex.ofReal = QC * Q1Cᵀ := by
    rw [show K = Q * Q1ᵀ from rfl, map_ofReal_mul, Matrix.transpose_map, hQ1_map]
  have hKU : K.map Complex.ofReal * U = QC * D * QCᵀ := by
    calc K.map Complex.ofReal * U = QC * Q1Cᵀ * U := by rw [hKC]
      _ = QC * Q1Cᴴ * U := by rw [hQ1C_T_eq_H]
      _ = QC * D * QCᵀ * (Uᴴ * U) := by rw [hQ1C_H]; simp [Matrix.mul_assoc]
      _ = QC * D * QCᵀ := by rw [hU1, Matrix.mul_one]
  rw [Matrix.IsSymm, hKU]
  simp [D, Matrix.transpose_mul, Matrix.mul_assoc]

end OMA.P_mo_93774

theorem OMA.solution : type_of% @OMA.S_mo_93774.main := OMA.P_mo_93774.main_proof
