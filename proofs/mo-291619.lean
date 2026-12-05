import OMAStatements.S_mo_291619

open Matrix Polynomial Filter Topology
open scoped Matrix.Norms.Elementwise

namespace PadicMinorPower

noncomputable section

-- The exterior-power map represents all minors of a fixed size in a single matrix.
private def compound (K : Type*) [CommRing K] (d k : ℕ) :
    Matrix (Fin d) (Fin d) K →* Matrix (Set.powersetCard (Fin d) k) (Set.powersetCard (Fin d) k) K where
  toFun A := (exteriorPower.map k A.toLin').toMatrix
    ((Pi.basisFun K (Fin d)).exteriorPower k) ((Pi.basisFun K (Fin d)).exteriorPower k)
  map_one' := by
    classical
    rw [Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  map_mul' A B := by
    rw [Matrix.toLin'_mul, exteriorPower.map_comp]
    exact LinearMap.toMatrix_comp _ _ _ _ _

private theorem compound_apply {K : Type*} [CommRing K] {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (s t : Set.powersetCard (Fin d) k) :
    compound K d k A s t = (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
      (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [compound, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply, Matrix.toLin'_apply,
    Pi.basisFun_apply, Matrix.submatrix_apply]

private theorem rationalNorm {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℚ_[p]) : ∃ q : ℚ, ‖A‖ = q := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i ↦ Finset.univ.sup fun j ↦ ‖A i j‖₊)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j ↦ ‖A i j‖₊)
  rw [Matrix.norm_eq_sup_sup_nnnorm, hi, hj, coe_nnnorm]
  exact Padic.padicNormE.is_rat (A i j)

private theorem normMinor_eq {p d k : ℕ} [Fact p.Prime] (A : Matrix (Fin d) (Fin d) ℤ_[p])
    (n : ℕ) :
    OMA.S_mo_291619.minorNorm k (A ^ n) =
      ‖(compound ℚ_[p] d k (A.map (algebraMap ℤ_[p] ℚ_[p]))) ^ n‖ := by
  rw [← map_pow, ← Matrix.map_pow]
  change ‖Matrix.of _‖ = _
  rw [← Matrix.norm_map_eq (Matrix.of _) (algebraMap ℤ_[p] ℚ_[p])
    (fun a ↦ by rfl)]
  congr 1
  ext s t
  rw [compound_apply]
  exact (RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) _)

private theorem ultraSum {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    {ι : Type*} {s : Finset ι} {f : ι → G} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, h⟩ := IsUltrametricDist.isNonarchimedean_norm.finset_image_add_of_nonempty f hs
    exact h.trans (hf i hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, norm_zero]
    exact hC

section Ultrametric

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K]
  [Fintype ι] [Nonempty ι] [DecidableEq ι]

local instance : IsUltrametricDist (Matrix ι ι K) :=
  (inferInstance : IsUltrametricDist (ι → ι → K))

omit [Nonempty ι] [DecidableEq ι] in
private theorem ultraMul (A B : Matrix ι ι K) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i j
  rw [Matrix.mul_apply]
  apply ultraSum (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro a _
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
    (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)

omit [Nonempty ι] [DecidableEq ι] in
private theorem ultraMulVec (A : Matrix ι ι K) (v : ι → K) :
    ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  rw [Matrix.mulVec, dotProduct]
  apply ultraSum (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro a _
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
    (norm_le_pi_norm v a) (norm_nonneg _) (norm_nonneg _)

omit [Nonempty ι] in
private theorem boundedPowers (B : Matrix ι ι K)
    (hc : ∀ i, ‖B.charpoly.coeff i‖ ≤ 1) : ∃ C, 0 < C ∧ ∀ n : ℕ, ‖B ^ n‖ ≤ C := by
  classical
  let m := B.charpoly.natDegree
  let C : ℝ := max 1 (↑((Finset.range m).sup fun i ↦ ‖B ^ i‖₊))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Cayley–Hamilton expresses every higher power in terms of lower ones.
  have hrec : B ^ m = -∑ i ∈ Finset.range m, B.charpoly.coeff i • B ^ i := by
    have h := Matrix.aeval_self_charpoly B
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      B.charpoly_monic.coeff_natDegree, one_smul] at h
    exact eq_neg_of_add_eq_zero_right (by simpa [m, add_comm] using h)
  refine ⟨C, hC, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · exact (show ‖B ^ n‖ ≤ (↑((Finset.range m).sup fun i ↦ ‖B ^ i‖₊) : ℝ) from
        Finset.le_sup (f := fun i ↦ ‖B ^ i‖₊) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hn' : n = m + (n - m) := by omega
      conv_lhs => rw [hn', pow_add, hrec, neg_mul, Finset.sum_mul, norm_neg]
      apply ultraSum hC.le
      intro i hi
      rw [smul_mul_assoc, ← pow_add, norm_smul]
      have hib : i + (n - m) < n := by
        have := Finset.mem_range.mp hi
        omega
      exact (mul_le_mul_of_nonneg_left (ih _ hib) (norm_nonneg _)).trans
        (mul_le_of_le_one_left hC.le (hc i))

omit [Nonempty ι] in
private theorem periodicBoundedPowers [ProperSpace K] (B : Matrix ι ι K) {C : ℝ}
    (hC : 0 < C) (hb : ∀ n : ℕ, ‖B ^ n‖ ≤ C) (hl : ∀ n : ℕ, 1 ≤ ‖B ^ n‖) :
    ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, ‖B ^ (n + T)‖ = ‖B ^ n‖ := by
  let : ProperSpace (Matrix ι ι K) := (inferInstance : ProperSpace (ι → ι → K))
  obtain ⟨b, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : Matrix ι ι K) C).isSeqCompact
    (x := fun n ↦ B ^ n) (fun n ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hb n)
  -- A close pair of powers stays close after multiplying by any later power.
  have hcauchy := Metric.cauchySeq_iff.mp ht.cauchySeq
  obtain ⟨m, hm⟩ := hcauchy (1 / C) (one_div_pos.mpr hC)
  let N := φ m
  let M := φ (m + 1)
  let T := M - N
  have hnm : N < M := hφ (Nat.lt_succ_self m)
  have hdiff : ‖B ^ M - B ^ N‖ < 1 / C := by
    simpa only [Function.comp_apply, dist_eq_norm] using hm (m+1) (by omega) m le_rfl
  refine ⟨N, T, by dsimp [T]; omega, ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : N + r + T = M + r := by dsimp [T]; omega
  rw [he]
  have he' : ‖B ^ (M + r) - B ^ (N + r)‖ < 1 := by
    rw [pow_add, pow_add, ← sub_mul]
    exact (ultraMul _ _).trans_lt (by
      calc
        ‖B ^ M - B ^ N‖ * ‖B ^ r‖ ≤ ‖B ^ M - B ^ N‖ * C :=
          mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
        _ < 1 / C * C := mul_lt_mul_of_pos_right hdiff hC
        _ = 1 := one_div_mul_cancel hC.ne')
  have hd : dist (B ^ (M + r)) (B ^ (N + r)) < dist (B ^ (N + r)) 0 := by
    rw [dist_eq_norm, dist_zero_right]
    exact he'.trans_le (hl _)
  have h := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hd.ne
  rw [max_eq_right hd.le] at h
  simpa only [dist_zero_right] using h

end Ultrametric

private theorem coeff_le_of_roots {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) (h : ∀ x ∈ P.roots, ‖x‖ ≤ 1) :
    ∀ i, ‖P.coeff i‖ ≤ 1 := by
  rw [hs.eq_prod_roots_of_monic hm]
  generalize P.roots = s at *
  induction s using Multiset.induction_on with
  | empty => intro i; cases i <;> simp [Polynomial.coeff_one]
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs' := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    intro i
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    cases i with
    | zero =>
      simpa [Polynomial.mul_coeff_zero, norm_mul] using
        (mul_le_mul (hs' 0) ha (norm_nonneg _) zero_le_one :
          ‖((s.map fun a ↦ X - C a).prod).coeff 0‖ * ‖a‖ ≤ 1 * 1)
    | succ i =>
      rw [Polynomial.coeff_mul_X_sub_C, sub_eq_add_neg]
      apply (IsUltrametricDist.isNonarchimedean_norm _ _).trans
      simp only [norm_neg, norm_mul]
      exact max_le (hs' _) (mul_le_of_le_one_right (norm_nonneg _) ha |>.trans (hs' _))


open scoped Pointwise

private theorem periodicPadicPowers {p : ℕ} [Fact p.Prime] {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ_[p]) (hA : IsUnit A) :
    ∃ (N T : ℕ) (q : ℚ), 0 < T ∧ ∀ n ≥ N, ‖A ^ (n + T)‖ = (q : ℝ) * ‖A ^ n‖ := by
  classical
  let L := PadicAlgCl p
  let A₀ := A.map (algebraMap ℚ_[p] L)
  have hroots : A₀.charpoly.roots ≠ 0 := by
    intro h
    have hcard := congrArg Multiset.card h
    simp [IsAlgClosed.card_roots_eq_natDegree] at hcard
  obtain ⟨lam, hlam, hmax⟩ := Multiset.exists_max_image (norm : L → ℝ) hroots
  have hlamspec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hlam)
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    exact spectrum.not_isUnit_of_zero_mem L hlamspec (hA.map (algebraMap ℚ_[p] L).mapMatrix)
  -- Scaling by the largest eigenvalue keeps the powers in a compact ball over a finite extension.
  let K := IntermediateField.adjoin ℚ_[p] ({lam} : Set L)
  let : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  let : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let : IsUltrametricDist K := IsUltrametricDist.subtype _
  let lamK : K := ⟨lam, IntermediateField.subset_adjoin _ _ (Set.mem_singleton lam)⟩
  let B := lamK⁻¹ • A.map (algebraMap ℚ_[p] K)
  let D := lam⁻¹ • A₀
  have hBD : B.map K.subtype = D := by ext i j; rfl
  have hnorm (n : ℕ) : ‖B ^ n‖ = ‖D ^ n‖ := by
    rw [← hBD, ← Matrix.map_pow]
    exact (Matrix.norm_map_eq (B ^ n) (K.subtype : K → L) (fun _ ↦ rfl)).symm
  have hspec : spectrum L D = lam⁻¹ • spectrum L A₀ :=
    spectrum.smul_eq_smul _ _ ⟨lam, hlamspec⟩
  have hcoeff : ∀ i, ‖D.charpoly.coeff i‖ ≤ 1 := by
    apply coeff_le_of_roots D.charpoly_monic (IsAlgClosed.splits _)
    intro y hy
    have hy' := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hy)
    rw [hspec] at hy'
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy'
    change ‖lam⁻¹ * x‖ ≤ 1
    rw [norm_mul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr hlam0)).mpr (hmax _ <| Polynomial.mem_roots'.mpr
      ⟨A₀.charpoly_monic.ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx⟩)
  obtain ⟨C, hC, hb⟩ := boundedPowers D hcoeff
  have h1 : (1 : L) ∈ spectrum L D := by
    rw [hspec, Set.mem_smul_set]
    exact ⟨lam, hlamspec, inv_mul_cancel₀ hlam0⟩
  have hEig : Module.End.HasEigenvalue D.toLin' (1 : L) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by rwa [Matrix.spectrum_toLin'])
  obtain ⟨v, hv⟩ := hEig.exists_hasEigenvector
  have hl (n : ℕ) : 1 ≤ ‖D ^ n‖ := by
    have hp := hv.pow_apply n
    rw [← Matrix.toLin'_pow, Matrix.toLin'_apply, one_pow, one_smul] at hp
    have hh := ultraMulVec (D ^ n) v
    rw [hp] at hh
    exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hv.2)).mp hh
  obtain ⟨N, T, hT, hperiod⟩ := periodicBoundedPowers B hC
    (fun n ↦ (hnorm n).trans_le (hb n)) (fun n ↦ (hnorm n).symm ▸ hl n)
  have hscaled (n : ℕ) : ‖B ^ n‖ = ‖lam‖⁻¹ ^ n * ‖A ^ n‖ := by
    rw [hnorm, show D = lam⁻¹ • A₀ by rfl, _root_.smul_pow, norm_smul, norm_pow, norm_inv]
    rw [show A₀ ^ n = (A ^ n).map (algebraMap ℚ_[p] L) from
      (Matrix.map_pow _ _ _).symm,
      Matrix.norm_map_eq _ _ (PadicAlgCl.norm_extends p)]
  have hunscaled (n : ℕ) : ‖A ^ n‖ = ‖lam‖ ^ n * ‖B ^ n‖ := by
    rw [hscaled, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlam0),
      one_pow, one_mul]
  have hratio (n : ℕ) (hn : N ≤ n) : ‖A ^ (n + T)‖ = ‖lam‖ ^ T * ‖A ^ n‖ := by
    calc
      _ = ‖lam‖ ^ (n + T) * ‖B ^ (n + T)‖ := hunscaled _
      _ = ‖lam‖ ^ T * ‖A ^ n‖ := by
        rw [hperiod _ hn, pow_add, hunscaled n]
        ring
  -- Recover the multiplier as a quotient of two norms in the original field.
  obtain ⟨qN, hqN⟩ := rationalNorm (A ^ N)
  obtain ⟨qNT, hqNT⟩ := rationalNorm (A ^ (N + T))
  have hnz : ‖A ^ N‖ ≠ 0 := by
    rw [hunscaled]
    have hl' : 1 ≤ ‖B ^ N‖ := (hnorm N).symm ▸ hl N
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hlam0)) (by linarith)
  have hq : ((qNT / qN : ℚ) : ℝ) = ‖lam‖ ^ T := by
    rw [Rat.cast_div, ← hqNT, ← hqN, hratio N le_rfl, mul_div_cancel_right₀ _ hnz]
  exact ⟨N, T, qNT / qN, hT, fun n hn ↦ hq.symm ▸ hratio n hn⟩

end

end PadicMinorPower

open PadicMinorPower

theorem OMA.solution : type_of% @OMA.S_mo_291619.main := by
  classical
  intro p d hp A hA k hk
  let : Nonempty (Set.powersetCard (Fin d) k) := by
    apply Fintype.card_pos_iff.mp
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
    exact Nat.choose_pos hk
  let M := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A
  have hM : IsUnit M := by
    dsimp [M]
    rw [Matrix.isUnit_iff_isUnit_det, ← (algebraMap ℤ_[p] ℚ_[p]).map_det,
      PadicInt.algebraMap_apply, isUnit_iff_ne_zero, PadicInt.coe_ne_zero]
    exact hA
  let B := compound ℚ_[p] d k M
  have hB := hM.map (compound ℚ_[p] d k)
  obtain ⟨N, T, q, hT, hq⟩ := periodicPadicPowers B hB
  have htable (i : Fin (N + T)) : ∃ x : ℚ, OMA.S_mo_291619.minorNorm k (A ^ (i : ℕ)) = x := by
    rw [normMinor_eq]
    exact rationalNorm (B ^ (i : ℕ))
  choose initial hinit using htable
  refine ⟨N, T, initial, q, hT, hinit, ?_⟩
  intro n hn
  rw [normMinor_eq, normMinor_eq]
  exact hq n hn
