import OMAStatements.S_mo_133432

/-!
# Proof of mo-133432 (Differential of the characteristic polynomial)

We prove Jacobi's formula `fderiv ℂ (fun M => M.charpoly.eval t) A H = -trace (adjugate (t • 1 - A) * H)`
for every complex matrix `A : Matrix (Fin n) (Fin n) ℂ` by differentiating `Matrix.det` entrywise via
`hasFDerivAt_finsetProd` and identifying the cofactor sum with `Matrix.adjugate`. Using Lagrange
interpolation on `(0 : ℂ), ..., (n - 1 : ℂ)`, we deduce `DifferentiableAt ℂ (charpolyCoeffs n) A`
and match the polynomial differential with the evaluation differential. When `A = P * diagonal d * P⁻¹`
is regular semisimple (`IsUnit P.det`, `Function.Injective d`), `adjugate_mul_distrib` and
`adjugate_diagonal` yield the eigenvalue-basis formula and surjectivity follows by Lagrange
interpolation at the distinct eigenvalues `d i` via diagonal perturbations `P * diagonal y * P⁻¹`.
-/

namespace OMA.P133432

open OMA.S_mo_133432
open scoped Matrix.Norms.Elementwise

/-- Entry projection as a continuous `ℂ`-linear map. -/
noncomputable def entryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => (Fin n → ℂ)) i)

@[simp]
lemma entryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    entryCLM i j M = M i j := rfl

noncomputable def traceAdjugateMulCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, A.adjugate j i • entryCLM i j

@[simp]
lemma traceAdjugateMulCLM_apply {n : ℕ} (A H : Matrix (Fin n) (Fin n) ℂ) :
    traceAdjugateMulCLM A H = Matrix.trace (Matrix.adjugate A * H) := by
  simp only [traceAdjugateMulCLM, sum_apply, smul_apply,
    entryCLM_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

lemma hasFDerivAt_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    HasFDerivAt (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) (traceAdjugateMulCLM A) A := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) •
      (∑ i : Fin n, (∏ k ∈ Finset.univ.erase i, A k (σ k)) • entryCLM i (σ i))
  have hdet_deriv : HasFDerivAt (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) L A := by
    have hfun : (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) =
        fun M => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) • ∏ i : Fin n, M i (σ i) := by
      ext M
      rw [← Matrix.det_transpose, Matrix.det_apply']
      simp [smul_eq_mul]
    rw [hfun]
    refine HasFDerivAt.fun_sum fun σ _ => HasFDerivAt.const_smul ?_ (Equiv.Perm.sign σ : ℂ)
    have clm_sum_apply : ∀ (t : Finset (Fin n))
        (g : Fin n → Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ)
        (H : Matrix (Fin n) (Fin n) ℂ),
        (∑ i ∈ t, g i) H = ∑ i ∈ t, g i H := by
      intro t g H
      induction t using Finset.induction_on with
      | empty => simp [Finset.sum_empty]
      | @insert x t hx iht =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change g x H + (∑ i ∈ t, g i) H = g x H + ∑ i ∈ t, g i H
        rw [iht]
    have hprod_deriv : ∀ s : Finset (Fin n),
        HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℂ => ∏ i ∈ s, M i (σ i))
          (∑ i ∈ s, (∏ k ∈ s.erase i, A k (σ k)) • entryCLM i (σ i)) A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasFDerivAt_const (1 : ℂ) A
      | @insert a s ha ih =>
        have hfun1 : (fun M : Matrix (Fin n) (Fin n) ℂ => ∏ i ∈ insert a s, M i (σ i)) =
            (fun M => M a (σ a) * ∏ i ∈ s, M i (σ i)) := by
          ext M; exact Finset.prod_insert ha
        rw [hfun1]
        have hmul := (entryCLM a (σ a)).hasFDerivAt.mul ih
        refine hmul.congr_fderiv ?_
        ext H
        rw [Finset.sum_insert ha]
        change A a (σ a) * (∑ i ∈ s, (∏ k ∈ s.erase i, A k (σ k)) • entryCLM i (σ i)) H +
            (∏ i ∈ s, A i (σ i)) * H a (σ a) =
          ((∏ k ∈ (insert a s).erase a, A k (σ k)) • entryCLM a (σ a) +
            ∑ i ∈ s, (∏ k ∈ (insert a s).erase i, A k (σ k)) • entryCLM i (σ i)) H
        have hrhs :
            ((∏ k ∈ (insert a s).erase a, A k (σ k)) • entryCLM a (σ a) +
              ∑ i ∈ s, (∏ k ∈ (insert a s).erase i, A k (σ k)) • entryCLM i (σ i)) H =
            (∏ k ∈ (insert a s).erase a, A k (σ k)) * H a (σ a) +
              (∑ i ∈ s, (∏ k ∈ (insert a s).erase i, A k (σ k)) • entryCLM i (σ i)) H := rfl
        rw [hrhs, clm_sum_apply, clm_sum_apply]
        have h1 : (∏ i ∈ s, A i (σ i)) * H a (σ a) =
            (∏ k ∈ (insert a s).erase a, A k (σ k)) * H a (σ a) := by
          rw [Finset.erase_insert ha]
        rw [h1, Finset.mul_sum]
        have h2 : ∑ i ∈ s, A a (σ a) *
              (((∏ k ∈ s.erase i, A k (σ k)) • entryCLM i (σ i)) H) =
            ∑ i ∈ s, ((∏ k ∈ (insert a s).erase i, A k (σ k)) • entryCLM i (σ i)) H := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hterm1 : ((∏ k ∈ s.erase i, A k (σ k)) • entryCLM i (σ i)) H =
              (∏ k ∈ s.erase i, A k (σ k)) * H i (σ i) := rfl
          have hterm2 : ((∏ k ∈ (insert a s).erase i, A k (σ k)) • entryCLM i (σ i)) H =
              (∏ k ∈ (insert a s).erase i, A k (σ k)) * H i (σ i) := rfl
          rw [hterm1, hterm2, Finset.erase_insert_of_ne hia.symm,
            Finset.prod_insert (fun h => ha (Finset.erase_subset _ _ h))]
          ring
        rw [h2]
        ring
    exact hprod_deriv Finset.univ
  refine hdet_deriv.congr_fderiv ?_
  ext H
  simp only [L, sum_apply, smul_apply, entryCLM_apply,
    smul_eq_mul, traceAdjugateMulCLM_apply]
  have hH_decomp : ∀ (i : Fin n) (σ : Equiv.Perm (Fin n)),
      H i (σ i) = ∑ j : Fin n, Pi.single (M := fun _ => ℂ) j (1 : ℂ) (σ i) * H i j := by
    intro i σ
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (σ i)) hmem
  calc ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑ i : Fin n, (∏ k ∈ Finset.univ.erase i, A k (σ k)) * H i (σ i)
      = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
          H i j * ((Equiv.Perm.sign σ : ℂ) *
            (Pi.single (M := fun _ => ℂ) j (1 : ℂ) (σ i) *
              ∏ k ∈ Finset.univ.erase i, A k (σ k))) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hH_decomp i σ, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i : Fin n, ∑ j : Fin n, H i j *
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
            (Pi.single (M := fun _ => ℂ) j (1 : ℂ) (σ i) *
              ∏ k ∈ Finset.univ.erase i, A k (σ k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, H i j * A.adjugate j i := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Matrix.transpose_apply,
          Matrix.updateRow_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [Matrix.transpose_apply, Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]
    _ = Matrix.trace (Matrix.adjugate A * H) := by
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma hasFDerivAt_eval_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t)
      (-traceAdjugateMulCLM (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A)) A := by
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) =
      Matrix.det ∘ (fun M => t • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
    ext M
    simp only [Function.comp_apply, Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hfun]
  have hsub : HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℂ =>
      t • (1 : Matrix (Fin n) (Fin n) ℂ) - M)
      (-ContinuousLinearMap.id ℂ (Matrix (Fin n) (Fin n) ℂ)) A :=
    (hasFDerivAt_id A).const_sub _
  have hcomp := (hasFDerivAt_det (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A)).comp A hsub
  refine hcomp.congr_fderiv ?_
  ext H
  change traceAdjugateMulCLM (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A) (-H) =
    -(traceAdjugateMulCLM (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A) H)
  rw [traceAdjugateMulCLM_apply, traceAdjugateMulCLM_apply, Matrix.mul_neg, Matrix.trace_neg]

lemma differentiableAt_charpoly_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    DifferentiableAt ℂ (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.coeff k) A := by
  let nodes : Fin n → ℂ := fun j => (j : ℂ)
  have hnodes : Set.InjOn nodes (Finset.univ : Finset (Fin n)) := fun i _ j _ hij => by
    dsimp only [nodes] at hij
    have : (i : ℕ) = (j : ℕ) := by exact_mod_cast hij
    exact Fin.ext this
  have hcoeff_eq : (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.coeff k) =
      fun M => ∑ j : Fin n, (M.charpoly.eval (nodes j) - (nodes j) ^ n) *
        (Lagrange.basis Finset.univ nodes j).coeff k := by
    ext M
    have hdeg_lt : (M.charpoly - Polynomial.X ^ n).degree <
        ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
      rw [Finset.card_fin]
      have hne : M.charpoly ≠ 0 := Polynomial.Monic.ne_zero (Matrix.charpoly_monic M)
      have hdegM : M.charpoly.degree = n := by
        rw [Polynomial.degree_eq_natDegree hne, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hdegX : (Polynomial.X ^ n : Polynomial ℂ).degree = n := Polynomial.degree_X_pow n
      have hlc : M.charpoly.leadingCoeff = (Polynomial.X ^ n : Polynomial ℂ).leadingCoeff := by
        rw [Polynomial.Monic.leadingCoeff (Matrix.charpoly_monic M),
          (Polynomial.monic_X_pow n).leadingCoeff]
      have hsub_lt := Polynomial.degree_sub_lt_left (hdegM.trans hdegX.symm) hne hlc
      rwa [hdegM] at hsub_lt
    have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := nodes) hnodes hdeg_lt
    have hcoeff_sub : M.charpoly.coeff k = (M.charpoly - Polynomial.X ^ n).coeff k := by
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, (k.isLt).ne]
    rw [hcoeff_sub, hinterp, Lagrange.interpolate_apply]
    simp only [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul]
  rw [hcoeff_eq]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact (((hasFDerivAt_eval_charpoly A (nodes j)).differentiableAt).sub_const _).mul_const _

lemma differentiableAt_charpolyCoeffs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    DifferentiableAt ℂ (charpolyCoeffs n) A :=
  differentiableAt_pi.mpr fun k => differentiableAt_charpoly_coeff A k

lemma sum_fderiv_charpolyCoeffs_eq {n : ℕ} (A H : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    ∑ k : Fin n, fderiv ℂ (charpolyCoeffs n) A H k * t ^ (k : ℕ) =
      fderiv ℂ (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) A H := by
  have heval_eq : (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) =
      fun M => t ^ n + ∑ k : Fin n, charpolyCoeffs n M k * t ^ (k : ℕ) := by
    ext M
    rw [Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have hc : M.charpoly.coeff n = 1 := by
      have hm := Matrix.charpoly_monic M
      rw [Polynomial.Monic, Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin] at hm
      exact hm
    rw [hc, one_mul, add_comm]
    rfl
  have hderiv_rhs : HasFDerivAt
      (fun M : Matrix (Fin n) (Fin n) ℂ => t ^ n + ∑ k : Fin n, charpolyCoeffs n M k * t ^ (k : ℕ))
      (∑ k : Fin n, (t ^ (k : ℕ)) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).comp
        (fderiv ℂ (charpolyCoeffs n) A))) A := by
    refine HasFDerivAt.const_add _ (HasFDerivAt.fun_sum fun k _ => ?_)
    have hk : HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℂ => charpolyCoeffs n M k)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).comp
          (fderiv ℂ (charpolyCoeffs n) A)) A :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).hasFDerivAt.comp A
        (differentiableAt_charpolyCoeffs A).hasFDerivAt
    have hk' : HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℂ => charpolyCoeffs n M k * t ^ (k : ℕ))
        ((t ^ (k : ℕ)) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).comp
          (fderiv ℂ (charpolyCoeffs n) A))) A := by
      have hmul : (fun M : Matrix (Fin n) (Fin n) ℂ => charpolyCoeffs n M k * t ^ (k : ℕ)) =
          (fun M => (t ^ (k : ℕ)) • charpolyCoeffs n M k) := by
        ext M; simp [smul_eq_mul, mul_comm]
      rw [hmul]
      exact hk.const_smul (t ^ (k : ℕ))
    exact hk'
  have hderiv_lhs := (hasFDerivAt_eval_charpoly A t).differentiableAt.hasFDerivAt
  rw [← heval_eq] at hderiv_rhs
  have heq := hderiv_lhs.unique hderiv_rhs
  have happly := congrArg (fun L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ => L H) heq
  simpa [sum_apply, smul_apply, smul_eq_mul, mul_comm] using happly.symm

lemma adjugate_conj_diagonal {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det)
    (v : Fin n → ℂ) :
    Matrix.adjugate (P * Matrix.diagonal v * P⁻¹) =
      P * Matrix.diagonal (fun i => ∏ j ∈ Finset.univ.erase i, v j) * P⁻¹ := by
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hdetP : P.det ≠ 0 := hP.ne_zero
  have hPinv_det : (P⁻¹).det = P.det⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← Matrix.det_mul, hPP, Matrix.det_one]
  have hadjP : Matrix.adjugate P = P.det • P⁻¹ := by
    have h := Matrix.adjugate_mul P
    calc Matrix.adjugate P = Matrix.adjugate P * (P * P⁻¹) := by rw [hPP, Matrix.mul_one]
      _ = (Matrix.adjugate P * P) * P⁻¹ := by rw [Matrix.mul_assoc]
      _ = (P.det • (1 : Matrix (Fin n) (Fin n) ℂ)) * P⁻¹ := by rw [h]
      _ = P.det • P⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadjPinv : Matrix.adjugate (P⁻¹) = (P.det)⁻¹ • P := by
    have h := Matrix.mul_adjugate (P⁻¹)
    calc Matrix.adjugate (P⁻¹) = (P * P⁻¹) * Matrix.adjugate (P⁻¹) := by rw [hPP, Matrix.one_mul]
      _ = P * (P⁻¹ * Matrix.adjugate (P⁻¹)) := by rw [Matrix.mul_assoc]
      _ = P * ((P⁻¹).det • (1 : Matrix (Fin n) (Fin n) ℂ)) := by rw [h]
      _ = P.det⁻¹ • P := by rw [Matrix.mul_smul, Matrix.mul_one, hPinv_det]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal,
    hadjP, hadjPinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [mul_inv_cancel₀ hdetP, one_smul]

lemma trace_adjugate_reg_semisimple {n : ℕ} (A P H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hreg : IsRegularSemisimple A P d) (t : ℂ) :
    Matrix.trace (Matrix.adjugate (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * H) =
      ∑ i : Fin n, (P⁻¹ * H * P) i i * ∏ j ∈ Finset.univ.erase i, (t - d j) := by
  rcases hreg with ⟨hP, -, hA⟩
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have htA : t • (1 : Matrix (Fin n) (Fin n) ℂ) - A =
      P * Matrix.diagonal (fun i => t - d i) * P⁻¹ := by
    rw [hA]
    have hdiag_t : Matrix.diagonal (fun _ : Fin n => t) = t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : t • (1 : Matrix (Fin n) (Fin n) ℂ) = P * Matrix.diagonal (fun _ => t) * P⁻¹ := by
      rw [hdiag_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [htA, adjugate_conj_diagonal P hP (fun i => t - d i)]
  have hcyc : Matrix.trace ((P * Matrix.diagonal (fun i => ∏ j ∈ Finset.univ.erase i, (t - d j)) * P⁻¹) * H) =
      Matrix.trace (Matrix.diagonal (fun i => ∏ j ∈ Finset.univ.erase i, (t - d j)) * (P⁻¹ * H * P)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma degree_sum_fin_lt {n : ℕ} (c : Fin n → ℂ) :
    (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg (by omega : m ≠ (k : ℕ))]

lemma fderiv_charpolyCoeffs_surjective {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hreg : IsRegularSemisimple A P d) :
    Function.Surjective (fderiv ℂ (charpolyCoeffs n) A) := by
  intro c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, funext fun k => Fin.elim0 k⟩
  rcases hreg with ⟨hP, hd, hA⟩
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  let Q : Polynomial ℂ := ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  let y : Fin n → ℂ := fun i => -Q.eval (d i) / ∏ j ∈ Finset.univ.erase i, (d i - d j)
  let H : Matrix (Fin n) (Fin n) ℂ := P * Matrix.diagonal y * P⁻¹
  refine ⟨H, ?_⟩
  have hPHP : P⁻¹ * H * P = Matrix.diagonal y := by
    calc P⁻¹ * (P * Matrix.diagonal y * P⁻¹) * P
        = (P⁻¹ * P) * Matrix.diagonal y * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal y := by rw [hPP', Matrix.one_mul, Matrix.mul_one]
  let P₁ : Polynomial ℂ := ∑ k : Fin n, Polynomial.C (fderiv ℂ (charpolyCoeffs n) A H k) * Polynomial.X ^ (k : ℕ)
  have hdeg1 : P₁.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]; exact degree_sum_fin_lt _
  have hdegQ : Q.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]; exact degree_sum_fin_lt _
  have heval : ∀ m ∈ (Finset.univ : Finset (Fin n)), P₁.eval (d m) = Q.eval (d m) := by
    intro m _
    have h1 : P₁.eval (d m) =
        ∑ k : Fin n, fderiv ℂ (charpolyCoeffs n) A H k * (d m) ^ (k : ℕ) := by
      simp [P₁, Polynomial.eval_finsetSum]
    rw [h1, sum_fderiv_charpolyCoeffs_eq, (hasFDerivAt_eval_charpoly A (d m)).fderiv,
      neg_apply, traceAdjugateMulCLM_apply,
      trace_adjugate_reg_semisimple A P H d ⟨hP, hd, hA⟩ (d m), hPHP]
    rw [Finset.sum_eq_single m]
    · simp only [Matrix.diagonal_apply_eq, y]
      have hden : (∏ j ∈ Finset.univ.erase m, (d m - d j)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        exact sub_ne_zero.mpr (hd.ne (Finset.ne_of_mem_erase hj).symm)
      field_simp
    · intro i _ him
      simp only [Matrix.diagonal_apply_eq]
      have h0 : ∏ j ∈ Finset.univ.erase i, (d m - d j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩) (sub_self _)
      simp [h0]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  have hPQ : P₁ = Q :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ (fun i _ j _ hij => hd hij)
      hdeg1 hdegQ heval
  ext k
  have hc_eq := congrArg (fun p : Polynomial ℂ => p.coeff k) hPQ
  simpa [P₁, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hc_eq

lemma degree_reg_sum_lt {n : ℕ} (hn : 0 < n) (c d : Fin n → ℂ) :
    (-∑ i : Fin n, Polynomial.C (c i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j))).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_neg, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  suffices hzero : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j))).coeff m = 0 by
    rw [hzero, mul_zero]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hnd2 : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j))).natDegree ≤
      ∑ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j)).natDegree :=
    Polynomial.natDegree_prod_le (Finset.univ.erase i) _
  have hnd3 : ∑ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j)).natDegree ≤ n - 1 := by
    calc ∑ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j)).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 :=
          Finset.sum_le_sum (f := fun j : Fin n => (Polynomial.X - Polynomial.C (d j)).natDegree)
            fun j _ => (Polynomial.natDegree_X_sub_C (d j)).le
      _ = (Finset.univ.erase i).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

end OMA.P133432

open OMA.P133432 OMA.S_mo_133432 in
theorem OMA.solution : type_of% @OMA.S_mo_133432.main := by
  intro n A
  refine ⟨differentiableAt_charpolyCoeffs A, ?_, ?_⟩
  · intro t
    have hdt := hasFDerivAt_eval_charpoly A t
    refine ⟨hdt.differentiableAt, fun H => ?_⟩
    have hf : fderiv ℂ (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) A H =
        -Matrix.trace (Matrix.adjugate (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * H) := by
      simp [hdt.fderiv]
    refine ⟨hf, ?_⟩
    rw [sum_fderiv_charpolyCoeffs_eq, hf]
  · intro P d hreg
    refine ⟨fun H t => ?_, fun H k => ?_, fderiv_charpolyCoeffs_surjective A P d hreg⟩
    · rw [(hasFDerivAt_eval_charpoly A t).fderiv]
      simp only [neg_apply, traceAdjugateMulCLM_apply]
      rw [trace_adjugate_reg_semisimple A P H d hreg t]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Fin.elim0 k
      let L₁ : Polynomial ℂ :=
        ∑ j : Fin n, Polynomial.C (fderiv ℂ (charpolyCoeffs n) A H j) * Polynomial.X ^ (j : ℕ)
      let L₂ : Polynomial ℂ :=
        -∑ i : Fin n, Polynomial.C ((P⁻¹ * H * P) i i) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j))
      have hdeg1 : L₁.degree < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_fin]; exact degree_sum_fin_lt _
      have hdeg2 : L₂.degree < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_fin]; exact degree_reg_sum_lt hn (fun i => (P⁻¹ * H * P) i i) d
      have heval : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          L₁.eval (j : ℂ) = L₂.eval (j : ℂ) := by
        intro t _
        have h1 : L₁.eval (t : ℂ) =
            ∑ j : Fin n, fderiv ℂ (charpolyCoeffs n) A H j * (t : ℂ) ^ (j : ℕ) := by
          simp [L₁, Polynomial.eval_finsetSum]
        have h2 : L₂.eval (t : ℂ) =
            -∑ i : Fin n, (P⁻¹ * H * P) i i * ∏ j ∈ Finset.univ.erase i, ((t : ℂ) - d j) := by
          simp [L₂, Polynomial.eval_finsetSum, Polynomial.eval_prod]
        rw [h1, h2, sum_fderiv_charpolyCoeffs_eq, (hasFDerivAt_eval_charpoly A t).fderiv,
          neg_apply, traceAdjugateMulCLM_apply,
          trace_adjugate_reg_semisimple A P H d hreg t]
      have hnodes : Set.InjOn (fun j : Fin n => (j : ℂ)) (Finset.univ : Finset (Fin n)) := by
        intro i _ j _ hij
        dsimp only at hij
        exact Fin.ext (by exact_mod_cast hij)
      have hL : L₁ = L₂ :=
        Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hnodes hdeg1 hdeg2 heval
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hL
      simpa [L₁, L₂, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul, Fin.val_inj] using hc
