import OMAStatements.S_mo_94078

/-!
# Proof of MathOverflow 94078: Spectral radius and column 1-norms of `|A_{ij}|^2`

We prove all parts of `OMA.S_mo_94078.main`:
1. Column and row `1`-norms of `sqMag A` are bounded by `opNorm A ^ 2` (testing `Matrix.toEuclideanLin A`
   on standard basis vectors `e_j` and row-conjugate vectors `star (A i ·)`), and equal `1` when
   `A * Aᴴ = 1`.
2. Schur's test gives `opNorm (sqMag A) ≤ opNorm A ^ 2`, and `ℓ^1` / `ℓ^∞` eigenvector bounds
   bound every eigenvalue `μ` of `sqMag A` by the max column `1`-norm, the max row `1`-norm, and
   `opNorm A ^ 2`.
3. Sharpness (`A = c • 1`) and `2 × 2` counterexamples showing incomparability with `ρ(A) ^ 2`.
4. Submultiplicativity of `max_j colOneNorm · j` bounds `colOneNorm` of finite products.
-/

namespace OMA.P_mo_94078

open OMA.S_mo_94078

private lemma norm_ofLp_apply_le {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ‖v.ofLp i‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_sq (norm_nonneg (v.ofLp i))).symm.trans_le (Real.sqrt_le_sqrt ?_)
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖v.ofLp k‖) (Finset.mem_univ i)

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

private lemma norm_sqMag_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖(sqMag A) i j‖ = ‖A i j‖ ^ 2 := by
  simp [sqMag, Complex.norm_real]

private lemma colOneNorm_sqMag_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    colOneNorm (sqMag A) j = ∑ i : Fin n, ‖A i j‖ ^ 2 := by
  simp only [colOneNorm, norm_sqMag_entry]

private lemma rowOneNorm_sqMag_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    rowOneNorm (sqMag A) i = ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  simp only [rowOneNorm, norm_sqMag_entry]

private lemma colOneNorm_sqMag_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    colOneNorm (sqMag A) j ≤ opNorm A ^ 2 := by
  rw [colOneNorm_sqMag_eq]
  let e : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin n, ‖e.ofLp i‖ ^ 2) = 1 := by
      have hterm : ∀ i : Fin n, ‖e.ofLp i‖ ^ 2 = if i = j then (1 : ℝ) else 0 := by
        intro i
        dsimp [e]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij, if_neg hij]
      simp_rw [hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum, Real.sqrt_one]
  have hAe : ‖(Matrix.toEuclideanLin A) e‖ ^ 2 = ∑ i : Fin n, ‖A i j‖ ^ 2 := by
    rw [Matrix.toLpLin_apply, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (A.mulVec e.ofLp) i = A i j := by
      simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
    change ‖(A.mulVec e.ofLp) i‖ ^ 2 = ‖A i j‖ ^ 2
    rw [hmul]
  have hle := ((Matrix.toEuclideanLin A).toContinuousLinearMap).le_opNorm e
  rw [he, mul_one] at hle
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  change ‖(Matrix.toEuclideanLin A) e‖ ^ 2 ≤ opNorm A ^ 2 at hsq
  linarith

private lemma rowOneNorm_sqMag_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    rowOneNorm (sqMag A) i ≤ opNorm A ^ 2 := by
  rw [rowOneNorm_sqMag_eq]
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => star (A i j))
  have hv : ‖v‖ ^ 2 = ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v]
  have hAv_entry : ((Matrix.toEuclideanLin A) v).ofLp i = ((∑ j : Fin n, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, v, mul_star_eq_norm_sq, Complex.ofReal_sum]
  have hbound : ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ opNorm A * ‖v‖ := by
    have h1 : ∑ j : Fin n, ‖A i j‖ ^ 2 = ‖((Matrix.toEuclideanLin A) v).ofLp i‖ := by
      rw [hAv_entry, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have h2 : ‖((Matrix.toEuclideanLin A) v).ofLp i‖ ≤ ‖(Matrix.toEuclideanLin A) v‖ :=
      norm_ofLp_apply_le _ i
    have h3 : ‖(Matrix.toEuclideanLin A) v‖ ≤ opNorm A * ‖v‖ :=
      ((Matrix.toEuclideanLin A).toContinuousLinearMap).le_opNorm v
    linarith
  have hsq : (∑ j : Fin n, ‖A i j‖ ^ 2) ^ 2 ≤ opNorm A ^ 2 * ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hbound 2
    rw [mul_pow, hv] at hle
    exact hle
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ => sq_nonneg ‖A i j‖) with h0 | hpos
  · rw [← h0]; exact sq_nonneg _
  · nlinarith

private lemma unitary_norms {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hU : A * Matrix.conjTranspose A = 1) :
    (∀ j : Fin n, colOneNorm (sqMag A) j = 1) ∧
    (∀ i : Fin n, rowOneNorm (sqMag A) i = 1) := by
  have hU' : Matrix.conjTranspose A * A = 1 := mul_eq_one_comm.mp hU
  constructor
  · intro j
    rw [colOneNorm_sqMag_eq]
    have hj : (Matrix.conjTranspose A * A) j j = 1 := by rw [hU']; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul_eq_norm_sq] at hj
    have hre := congrArg Complex.re hj
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  · intro i
    rw [rowOneNorm_sqMag_eq]
    have hi : (A * Matrix.conjTranspose A) i i = 1 := by rw [hU]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_star_eq_norm_sq] at hi
    have hre := congrArg Complex.re hi
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre

private lemma opNorm_sqMag_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    opNorm (sqMag A) ≤ opNorm A ^ 2 := by
  change ‖(Matrix.toEuclideanLin (sqMag A)).toContinuousLinearMap‖ ≤ opNorm A ^ 2
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg (opNorm A)) fun v => ?_
  change ‖(Matrix.toEuclideanLin (sqMag A)) v‖ ≤ opNorm A ^ 2 * ‖v‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp ?_
  rw [Matrix.toLpLin_apply, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow]
  have hv2 : ‖v‖ ^ 2 = ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hrow : ∀ i : Fin n,
      ‖((sqMag A).mulVec v.ofLp) i‖ ^ 2 ≤
        (∑ j : Fin n, ‖A i j‖ ^ 2) * (∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2) := by
    intro i
    have h1 : ‖((sqMag A).mulVec v.ofLp) i‖ ≤ ∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖ := by
      calc ‖∑ j : Fin n, (sqMag A) i j * v.ofLp j‖
          ≤ ∑ j : Fin n, ‖(sqMag A) i j * v.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_sqMag_entry]
    have h2 : (∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖) ^ 2 ≤
        (∑ j : Fin n, ‖A i j‖ ^ 2) * (∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => ‖A i j‖) (fun j => ‖A i j‖ * ‖v.ofLp j‖)
      refine le_trans ?_ hcs |>.trans_eq ?_
      · exact le_of_eq (congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ => by ring))
      · congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc ∑ i : Fin n, ‖((sqMag A).mulVec v.ofLp) i‖ ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, ‖A i j‖ ^ 2) * (∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ ≤ ∑ i : Fin n, opNorm A ^ 2 * (∑ j : Fin n, ‖A i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [← rowOneNorm_sqMag_eq]
        exact rowOneNorm_sqMag_le A i
    _ = opNorm A ^ 2 * ∑ j : Fin n, (∑ i : Fin n, ‖A i j‖ ^ 2) * ‖v.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ opNorm A ^ 2 * ∑ j : Fin n, opNorm A ^ 2 * ‖v.ofLp j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← colOneNorm_sqMag_eq]
        exact colOneNorm_sqMag_le A j
    _ = (opNorm A ^ 2) ^ 2 * ‖v‖ ^ 2 := by
        rw [← Finset.mul_sum, hv2]; ring

private lemma eig_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    {v : Fin n → ℂ} (hv : v ≠ 0) (heig : (sqMag A).mulVec v = μ • v) :
    ‖μ‖ ≤ opNorm A ^ 2 ∧
    (∀ hn : 0 < n,
      letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag A)) ∧
      ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (rowOneNorm (sqMag A))) := by
  have hn : 0 < n := by
    by_contra hle
    have h0 : n = 0 := by omega
    subst h0
    apply hv
    ext i
    exact Fin.elim0 i
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hv_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    have h0 : ‖v i₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hv
    ext i
    have hi := hi₀ i (Finset.mem_univ i)
    rw [h0] at hi
    exact norm_le_zero_iff.mp hi
  have hrow_i₀ : ‖μ‖ ≤ rowOneNorm (sqMag A) i₀ := by
    have hμ : μ * v i₀ = ∑ j : Fin n, (sqMag A) i₀ j * v j := by
      have h := congrFun heig i₀
      simpa [Matrix.mulVec, dotProduct] using h.symm
    have h1 : ‖μ‖ * ‖v i₀‖ ≤ rowOneNorm (sqMag A) i₀ * ‖v i₀‖ := by
      calc ‖μ‖ * ‖v i₀‖ = ‖μ * v i₀‖ := (norm_mul _ _).symm
        _ = ‖∑ j : Fin n, (sqMag A) i₀ j * v j‖ := by rw [hμ]
        _ ≤ ∑ j : Fin n, ‖(sqMag A) i₀ j * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖(sqMag A) i₀ j‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ ≤ ∑ j : Fin n, ‖(sqMag A) i₀ j‖ * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
        _ = rowOneNorm (sqMag A) i₀ * ‖v i₀‖ := by rw [← Finset.sum_mul]; rfl
    exact le_of_mul_le_mul_right h1 hv_pos
  have hop : ‖μ‖ ≤ opNorm A ^ 2 := hrow_i₀.trans (rowOneNorm_sqMag_le A i₀)
  refine ⟨hop, fun _ => ⟨?_, ?_⟩⟩
  · have hsum_pos : 0 < ∑ i : Fin n, ‖v i‖ := by
      have hle := Finset.single_le_sum (fun i _ => norm_nonneg (v i)) (Finset.mem_univ i₀)
      linarith
    have hcol : ‖μ‖ * (∑ i : Fin n, ‖v i‖) ≤
        Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag A)) * (∑ i : Fin n, ‖v i‖) := by
      calc ‖μ‖ * (∑ i : Fin n, ‖v i‖) = ∑ i : Fin n, ‖μ‖ * ‖v i‖ := Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, ‖((sqMag A).mulVec v) i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := congrFun heig i
            rw [h, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(sqMag A) i j‖ * ‖v j‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine (norm_sum_le Finset.univ fun j => (sqMag A) i j * v j).trans_eq ?_
            exact Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ = ∑ j : Fin n, colOneNorm (sqMag A) j * ‖v j‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]; rfl
        _ ≤ ∑ j : Fin n, Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag A)) * ‖v j‖ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Finset.le_sup' (colOneNorm (sqMag A)) (Finset.mem_univ j)
        _ = Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag A)) * (∑ j : Fin n, ‖v j‖) :=
            (Finset.mul_sum _ _ _).symm
    exact le_of_mul_le_mul_right hcol hsum_pos
  · exact hrow_i₀.trans (Finset.le_sup' (rowOneNorm (sqMag A)) (Finset.mem_univ i₀))

private lemma sharpness_ex {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, opNorm A = c ∧
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ (sqMag A).mulVec v = ((c ^ 2 : ℝ) : ℂ) • v := by
  let A : Matrix (Fin n) (Fin n) ℂ := (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨A, ?_, fun _ => 1, ?_, ?_⟩
  · have hlin : ∀ v : EuclideanSpace ℂ (Fin n), (Matrix.toEuclideanLin A) v = (c : ℂ) • v := by
      intro v
      ext i
      rw [Matrix.toLpLin_apply]
      simp [A, Matrix.mulVec, dotProduct, Matrix.one_apply]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
      change ‖(Matrix.toEuclideanLin A) v‖ ≤ c * ‖v‖
      rw [hlin v, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
    · let e : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℂ))
      have he : ‖e‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : (∑ i : Fin n, ‖e.ofLp i‖ ^ 2) = 1 := by
          have hterm : ∀ i : Fin n, ‖e.ofLp i‖ ^ 2 = if i = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
            intro i
            dsimp [e]
            by_cases hij : i = ⟨0, hn⟩
            · subst hij; simp
            · simp [Pi.single_eq_of_ne hij, if_neg hij]
          simp_rw [hterm, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [hsum, Real.sqrt_one]
      have hle := ((Matrix.toEuclideanLin A).toContinuousLinearMap).le_opNorm e
      change ‖(Matrix.toEuclideanLin A) e‖ ≤ opNorm A * ‖e‖ at hle
      rw [hlin e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, he] at hle
      linarith
  · intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  · ext i
    have hsum : (∑ j : Fin n, (sqMag A) i j) = ((c ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ j : Fin n, (sqMag A) i j = if i = j then ((c ^ 2 : ℝ) : ℂ) else 0 := by
        intro j
        dsimp [sqMag, A]
        by_cases hij : i = j
        · subst hij; simp [Complex.norm_real, Real.norm_of_nonneg hc]
        · simp [hij]
      simp_rw [hterm, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    simpa [Matrix.mulVec, dotProduct] using hsum

private lemma colOneNorm_mul_le {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ} {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ j : Fin n, colOneNorm M j ≤ C)
    (hN : ∀ j : Fin n, colOneNorm N j ≤ D) (j : Fin n) :
    colOneNorm (M * N) j ≤ C * D := by
  calc colOneNorm (M * N) j
      = ∑ i : Fin n, ‖∑ k : Fin n, M i k * N k j‖ := rfl
    _ ≤ ∑ i : Fin n, ∑ k : Fin n, ‖M i k‖ * ‖N k j‖ := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ => norm_mul _ _
    _ = ∑ k : Fin n, colOneNorm M k * ‖N k j‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]; rfl
    _ ≤ ∑ k : Fin n, C * ‖N k j‖ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)
    _ = C * colOneNorm N j := (Finset.mul_sum _ _ _).symm
    _ ≤ C * D := mul_le_mul_of_nonneg_left (hN j) hC

private lemma colOneNorm_list_prod_le {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℂ × ℝ))
    (hL : ∀ p ∈ L, 0 ≤ p.2 ∧ ∀ j : Fin n, colOneNorm p.1 j ≤ p.2) (j : Fin n) :
    colOneNorm (L.map Prod.fst).prod j ≤ (L.map Prod.snd).prod := by
  induction L generalizing j with
  | nil =>
      simp only [List.map_nil, List.prod_nil, colOneNorm]
      have hterm : ∀ i : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ = if i = j then (1 : ℝ) else 0 := by
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      exact le_rfl
  | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons]
      have hp := hL p List.mem_cons_self
      have htl : ∀ q ∈ tl, 0 ≤ q.2 ∧ ∀ j, colOneNorm q.1 j ≤ q.2 :=
        fun q hq => hL q (List.mem_cons_of_mem _ hq)
      exact colOneNorm_mul_le hp.1 hp.2 (fun k => ih htl k) j

end OMA.P_mo_94078

theorem OMA.solution : type_of% @OMA.S_mo_94078.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A
    refine ⟨OMA.P_mo_94078.colOneNorm_sqMag_le A, OMA.P_mo_94078.rowOneNorm_sqMag_le A,
      fun hU => OMA.P_mo_94078.unitary_norms hU, OMA.P_mo_94078.opNorm_sqMag_le A,
      fun μ ⟨v, hv, heig⟩ => OMA.P_mo_94078.eig_bounds A μ hv heig⟩
  · intro n hn c hc
    exact OMA.P_mo_94078.sharpness_ex hn hc
  · refine ⟨!![(1 : ℂ), 1; -1, -1], ?_, ![1, 1], ?_, ?_⟩
    · intro μ ⟨v, hv, heig⟩
      have h0 := congrFun heig 0
      have h1 := congrFun heig 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
        at h0 h1
      have hsum : μ * (v 0 + v 1) = 0 := by linear_combination -h0 - h1
      have hv0 : μ ^ 2 * v 0 = 0 := by linear_combination -μ * h0 + hsum
      have hv1 : μ ^ 2 * v 1 = 0 := by linear_combination -μ * h1 - hsum
      by_contra hμ
      apply hv
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero 2 hμ)
      · exact (mul_eq_zero.mp hv1).resolve_left (pow_ne_zero 2 hμ)
    · intro h0
      have := congrFun h0 0
      simp at this
    · ext i
      fin_cases i <;>
        simp [OMA.S_mo_94078.sqMag, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · refine ⟨!![(1 : ℂ), 1; 1, 1], ⟨![1, 1], ?_, ?_⟩, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · intro μ ⟨v, hv, heig⟩
      have hbound := (OMA.P_mo_94078.eig_bounds !![(1 : ℂ), 1; 1, 1] μ hv heig).2 (by decide : 0 < 2)
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (OMA.S_mo_94078.rowOneNorm (OMA.S_mo_94078.sqMag !![(1 : ℂ), 1; 1, 1])) ≤ 2 := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        fin_cases i <;> simp [OMA.S_mo_94078.rowOneNorm, OMA.S_mo_94078.sqMag, Fin.sum_univ_two] <;> norm_num
      exact hbound.2.trans hsup
  · intro n k A j
    refine ⟨?_, fun hn => ?_⟩
    · let L := List.ofFn fun r : Fin k => (OMA.S_mo_94078.sqMag (A r), OMA.S_mo_94078.opNorm (A r) ^ 2)
      have h1 : (List.ofFn fun r : Fin k => OMA.S_mo_94078.sqMag (A r)) = L.map Prod.fst := by
        simp [L, List.map_ofFn]; rfl
      have h2 : (∏ r : Fin k, OMA.S_mo_94078.opNorm (A r) ^ 2) = (L.map Prod.snd).prod := by
        simp [L, List.map_ofFn, List.prod_ofFn]
      rw [h1, h2]
      refine OMA.P_mo_94078.colOneNorm_list_prod_le L (fun p hp => ?_) j
      rw [List.mem_ofFn] at hp
      obtain ⟨r, rfl⟩ := hp
      exact ⟨sq_nonneg _, OMA.P_mo_94078.colOneNorm_sqMag_le (A r)⟩
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let M := fun r : Fin k => Finset.univ.sup' Finset.univ_nonempty
        (OMA.S_mo_94078.colOneNorm (OMA.S_mo_94078.sqMag (A r)))
      let L := List.ofFn fun r : Fin k => (OMA.S_mo_94078.sqMag (A r), M r)
      have h1 : (List.ofFn fun r : Fin k => OMA.S_mo_94078.sqMag (A r)) = L.map Prod.fst := by
        simp [L, List.map_ofFn]; rfl
      have h2 : (∏ r : Fin k, M r) = (L.map Prod.snd).prod := by
        simp [L, List.map_ofFn, List.prod_ofFn]
      rw [h1, h2]
      refine OMA.P_mo_94078.colOneNorm_list_prod_le L (fun p hp => ?_) j
      rw [List.mem_ofFn] at hp
      obtain ⟨r, rfl⟩ := hp
      refine ⟨?_, fun c => Finset.le_sup' _ (Finset.mem_univ c)⟩
      exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.le_sup' (OMA.S_mo_94078.colOneNorm (OMA.S_mo_94078.sqMag (A r))) (Finset.mem_univ ⟨0, hn⟩))
