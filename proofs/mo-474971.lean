import OMAStatements.S_mo_474971

open OMA.S_mo_474971 Polynomial

private lemma finset_prod_coeff_le {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ m, n < m → (f i).coeff m = 0) :
    (∀ m, s.card * n < m → (∏ i ∈ s, f i).coeff m = 0) ∧
      (∏ i ∈ s, f i).coeff (s.card * n) = ∏ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact ⟨fun m hm => coeff_one.trans (if_neg hm.ne'), by simp⟩
  | @insert a s ha ih =>
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    constructor
    · intro m hm
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      rcases lt_or_ge n uv.1 with hu | hu
      · simp [ha0 uv.1 hu]
      · have hv : s.card * n < uv.2 := by nlinarith
        simp [hih.1 uv.2 hv]
    · rw [coeff_mul, Finset.sum_eq_single (n, s.card * n)]
      · rw [hih.2]
      · intro uv huv hne
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        rcases lt_trichotomy uv.1 n with hu | hu | hu
        · have hv : s.card * n < uv.2 := by nlinarith
          simp [hih.1 uv.2 hv]
        · exfalso; apply hne; ext <;> [exact hu; nlinarith]
        · simp [ha0 uv.1 hu]
      · intro hne; exfalso; apply hne
        simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_474971.main := by
  intro K _ _ p hp0 hp r hr
  let _ : Module.Finite ℚ (coeffSubalgebra p) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
      (fun _ ⟨i, hi⟩ => hi ▸ (hp i).isIntegral)
  let b := Module.finBasis ℚ (coeffSubalgebra p)
  let n := p.natDegree
  let d := Module.finrank ℚ (coeffSubalgebra p)
  let M : Matrix (Fin d) (Fin d) ℚ[X] :=
    Matrix.of fun i j => ∑ k ∈ Finset.range (n + 1),
      Polynomial.monomial k (Algebra.leftMulMatrix b (coeffInSubalgebra p k) i j)
  have hR_eq : annihilatingPoly p hp = M.det := rfl
  have hM_coeff : ∀ i j m, (n < m → (M i j).coeff m = 0) ∧
      (M i j).coeff n = Algebra.leftMulMatrix b (coeffInSubalgebra p n) i j := by
    intro i j m
    simp only [M, Matrix.of_apply, finsetSum_coeff, coeff_monomial]
    constructor
    · intro hm
      exact Finset.sum_eq_zero fun k hk =>
        if_neg (by rw [Finset.mem_range] at hk; omega)
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hk; exact if_neg hk
      · simp
  have hR_ne : annihilatingPoly p hp ≠ 0 := by
    intro h0
    have hcoeff : (M.det).coeff (d * n) = Algebra.norm ℚ (coeffInSubalgebra p n) := by
      rw [Matrix.det_apply, finsetSum_coeff]
      have hterm : ∀ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).coeff (d * n) =
            Equiv.Perm.sign σ • ∏ i : Fin d,
              Algebra.leftMulMatrix b (coeffInSubalgebra p n) (σ i) i := by
        intro σ
        change (Polynomial.lcoeff ℚ (d * n))
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, M (σ i) i) =
          (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d,
            Algebra.leftMulMatrix b (coeffInSubalgebra p n) (σ i) i
        rw [map_zsmul]
        congr 1
        have hprod := (finset_prod_coeff_le (Finset.univ : Finset (Fin d))
          (fun i => M (σ i) i) n (fun i _ m hm => (hM_coeff (σ i) i m).1 hm)).2
        simp only [Finset.card_univ, Fintype.card_fin] at hprod
        rw [lcoeff_apply, hprod]
        exact Finset.prod_congr rfl fun i _ => (hM_coeff (σ i) i n).2
      rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Matrix.det_apply]
      exact (Algebra.norm_eq_matrix_det b (coeffInSubalgebra p n)).symm
    have hcn : coeffInSubalgebra p n ≠ 0 := by
      intro hc0
      apply hp0
      rw [← leadingCoeff_eq_zero, leadingCoeff]
      have hval := congrArg Subtype.val hc0
      simp only [coeffInSubalgebra, ZeroMemClass.coe_zero] at hval
      rw [dif_pos (le_refl _)] at hval
      exact hval
    have hnorm := (Algebra.norm_ne_zero_iff (R := ℚ) (S := coeffSubalgebra p)).2 hcn
    rw [← hR_eq, h0, coeff_zero] at hcoeff
    exact hnorm hcoeff.symm
  have hR_aeval : Polynomial.aeval r (annihilatingPoly p hp) = 0 := by
    let φ : ℚ[X] →+* K := (Polynomial.aeval r).toRingHom
    have hdet : Polynomial.aeval r (annihilatingPoly p hp) = (φ.mapMatrix M).transpose.det := by
      rw [hR_eq, Matrix.det_transpose, ← RingHom.map_det]
      rfl
    rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
    let w : Fin d → K := fun i => (b i : K)
    refine ⟨w, ?_, ?_⟩
    · intro hw
      have h1 : (1 : coeffSubalgebra p) = ∑ i, b.repr 1 i • b i := (b.sum_repr 1).symm
      have h1K := congrArg Subtype.val h1
      simp only [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at h1K
      have hw0 : ∀ i, (b i : K) = 0 := congrFun hw
      simp [hw0] at h1K
    · ext j
      have hφ : ∀ q : ℚ[X], φ q = Polynomial.aeval r q := fun _ => rfl
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Pi.zero_apply, M, Matrix.of_apply, hφ, map_sum,
        aeval_monomial, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range (n + 1),
          (∑ i : Fin d, (algebraMap ℚ K (Algebra.leftMulMatrix b (coeffInSubalgebra p k) i j) *
            r ^ k) * w i) = (b j : K) * p.coeff k * r ^ k := by
        intro k hk
        have hmul : coeffInSubalgebra p k * b j =
            ∑ i : Fin d, Algebra.leftMulMatrix b (coeffInSubalgebra p k) i j • b i := by
          conv_lhs => rw [← b.sum_repr (coeffInSubalgebra p k * b j)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
          rfl
        have hmulK := congrArg Subtype.val hmul
        simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at hmulK
        change (coeffInSubalgebra p k : K) * (b j : K) =
          ∑ i : Fin d, algebraMap ℚ K (Algebra.leftMulMatrix b (coeffInSubalgebra p k) i j) *
            (b i : K) at hmulK
        have hck : (coeffInSubalgebra p k : K) = p.coeff k := by
          rw [coeffInSubalgebra, dif_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        calc
          ∑ i : Fin d, (algebraMap ℚ K (Algebra.leftMulMatrix b (coeffInSubalgebra p k) i j) *
              r ^ k) * w i
              = (∑ i : Fin d, algebraMap ℚ K (Algebra.leftMulMatrix b (coeffInSubalgebra p k) i j) *
                  (b i : K)) * r ^ k := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [w]; ring
          _ = ((coeffInSubalgebra p k : K) * (b j : K)) * r ^ k := by rw [← hmulK]
          _ = (b j : K) * p.coeff k * r ^ k := by rw [hck]; ring
      rw [Finset.sum_congr rfl hinner]
      have heval : p.eval r = ∑ k ∈ Finset.range (n + 1), p.coeff k * r ^ k :=
        p.eval_eq_sum_range r
      calc
        ∑ k ∈ Finset.range (n + 1), (b j : K) * p.coeff k * r ^ k
            = (b j : K) * ∑ k ∈ Finset.range (n + 1), p.coeff k * r ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (b j : K) * p.eval r := by rw [heval]
        _ = 0 := by rw [hr, mul_zero]
  have halg : IsAlgebraic ℚ r := ⟨annihilatingPoly p hp, hR_ne, hR_aeval⟩
  have hint := halg.isIntegral
  refine ⟨halg, hR_ne, hR_aeval, minpoly.monic hint, minpoly.irreducible hint,
    minpoly.dvd ℚ r hR_aeval, minpoly.aeval ℚ r, fun m hm_monic hm_irr _ hm_aeval => ?_⟩
  exact (eq_of_monic_of_associated (minpoly.monic hint) hm_monic
    ((minpoly.irreducible hint).associated_of_dvd hm_irr
      (minpoly.dvd ℚ r hm_aeval))).symm
