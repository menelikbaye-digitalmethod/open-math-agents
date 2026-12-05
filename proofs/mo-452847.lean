import OMAStatements.S_mo_452847
namespace MO452847
private abbrev RR := ℝ
open Polynomial IntermediateField Matrix
/-! ### Part 1: Field Automorphism σ of ℂ sending √5 ↦ -√5 and fixing ℚ -/
lemma sqrt5_not_rat : ¬ ∃ r : ℚ, (r : RR) = Real.sqrt 5 := by
  rintro ⟨r, hr⟩
  have h5 : (r : RR) ^ 2 = 5 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
  have hq : r ^ 2 = 5 := by exact_mod_cast h5
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq2 : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by
    have hq' : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 5 := by rwa [Rat.num_div_den]
    field_simp [hden] at hq'
    linarith
  have hz : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq2
  have hnum : (r.num.natAbs) ^ 2 = 5 * r.den ^ 2 := by
    zify; rw [sq_abs]; exact hz
  have h5_prime : Nat.Prime 5 := by decide
  have hd5_num : 5 ∣ r.num.natAbs := h5_prime.dvd_of_dvd_pow ⟨r.den ^ 2, hnum⟩
  rcases hd5_num with ⟨k, hk⟩
  have hk2 : 5 * k ^ 2 = r.den ^ 2 := by
    have : 25 * k ^ 2 = 5 * r.den ^ 2 := by calc
      25 * k ^ 2 = (5 * k) ^ 2 := by ring
      _ = r.num.natAbs ^ 2 := by rw [hk]
      _ = 5 * r.den ^ 2 := hnum
    omega
  have hd5_den : 5 ∣ r.den := h5_prime.dvd_of_dvd_pow ⟨k ^ 2, hk2.symm⟩
  have hd5 : 5 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd (hk ▸ dvd_mul_right 5 k) hd5_den
  rw [r.reduced] at hd5
  omega
lemma minpoly_sqrt5 (s : RR) (hs : s ^ 2 = 5) (hns : ¬ ∃ r : ℚ, (r : RR) = s) :
    minpoly ℚ (s : ℂ) = X ^ 2 - C 5 := by
  symm
  refine minpoly.unique ℚ (s : ℂ) (Polynomial.monic_X_pow_sub_C _ (by norm_num)) ?_ ?_
  · have : (s : ℂ) ^ 2 = 5 := by exact_mod_cast hs
    simp [this]
  · intro q hqm hq0
    by_contra! hlt
    have hdeg_lt : q.degree < (2 : ℕ) := by
      simpa [degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 2) (5 : ℚ)] using hlt
    have hnat : q.natDegree < 2 := by
      rcases eq_or_ne q 0 with rfl | hqne
      · simp at hqm
      · exact (natDegree_lt_iff_degree_lt hqne).mpr hdeg_lt
    interval_cases hd : q.natDegree
    · have hq1 := Polynomial.eq_one_of_monic_natDegree_zero hqm hd
      rw [hq1, map_one] at hq0
      exact one_ne_zero hq0
    · have hq1 : q = X + C (q.coeff 0) := by
        ext i
        rcases lt_trichotomy i 1 with hi | rfl | hi
        · interval_cases i; simp
        · have : q.coeff 1 = 1 := by rw [← hd]; exact hqm.leadingCoeff
          simp [this]
        · have hzero := q.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)
          rw [hzero, coeff_add, coeff_X, coeff_C]
          simp [show (1 : ℕ) ≠ i by omega, show i ≠ 0 by omega]
      rw [hq1, map_add, aeval_X, aeval_C] at hq0
      have hre := congrArg Complex.re hq0
      have hre2 : s + ((q.coeff 0 : ℚ) : RR) = 0 := by
        simpa [Complex.add_re, Complex.ofReal_re, eq_ratCast, Complex.ratCast_re] using hre
      exact hns ⟨-q.coeff 0, by push_cast; linarith⟩
lemma exists_sigma :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) /\ ∀ q : ℚ, σ q = q := by
  let α : ℂ := (Real.sqrt 5 : ℂ)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα2 : α ^ 2 = 5 := by dsimp [α]; norm_cast
  have hmin : minpoly ℚ α = X ^ 2 - C 5 := minpoly_sqrt5 (Real.sqrt 5) hsq sqrt5_not_rat
  have hmin_neg : minpoly ℚ (-α) = X ^ 2 - C 5 := by
    have h := minpoly_sqrt5 (-Real.sqrt 5) (by ring_nf; exact hsq) (by
      rintro ⟨r, hr⟩; exact sqrt5_not_rat ⟨-r, by push_cast; linarith⟩)
    simpa [α] using h
  have hint1 : IsIntegral ℚ α := ⟨X ^ 2 - C 5, monic_X_pow_sub_C _ (by norm_num), by simp [hα2]⟩
  have hint2 : IsIntegral ℚ (-α) := ⟨X ^ 2 - C 5, monic_X_pow_sub_C _ (by norm_num), by
    have : (-α) ^ 2 = 5 := by ring_nf; exact hα2
    simp [this]⟩
  let R0 := ℚ⟮α⟯
  let R1 := ℚ⟮-α⟯
  let pb0 : PowerBasis ℚ R0 := IntermediateField.adjoin.powerBasis hint1
  let pb1 : PowerBasis ℚ R1 := IntermediateField.adjoin.powerBasis hint2
  have hgen0 : pb0.gen = AdjoinSimple.gen ℚ α := IntermediateField.adjoin.powerBasis_gen hint1
  have hgen1 : pb1.gen = AdjoinSimple.gen ℚ (-α) := IntermediateField.adjoin.powerBasis_gen hint2
  have hmp0 : minpoly ℚ pb0.gen = X ^ 2 - C 5 := by
    rw [hgen0]
    have hg : minpoly ℚ (AdjoinSimple.gen ℚ α) = minpoly ℚ α := IntermediateField.minpoly_gen ℚ α
    rw [hg, hmin]
  have hmp1 : minpoly ℚ pb1.gen = X ^ 2 - C 5 := by
    rw [hgen1]
    have hg : minpoly ℚ (AdjoinSimple.gen ℚ (-α)) = minpoly ℚ (-α) := IntermediateField.minpoly_gen ℚ (-α)
    rw [hg, hmin_neg]
  have hrt1 : (aeval pb0.gen) (minpoly ℚ pb1.gen) = 0 := by
    rw [hmp1, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    ext
    change ((pb0.gen : ℂ) ^ 2) = 5
    rw [hgen0]
    exact hα2
  have hrt2 : (aeval pb1.gen) (minpoly ℚ pb0.gen) = 0 := by
    rw [hmp0, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    ext
    change ((pb1.gen : ℂ) ^ 2) = 5
    rw [hgen1]
    change (-α) ^ 2 = 5
    ring_nf
    exact hα2
  let e01 : R0 ≃ₐ[ℚ] R1 := PowerBasis.equivOfRoot pb0 pb1 hrt1 hrt2
  have heq : R1 = R0 := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
      exact neg_mem (IntermediateField.subset_adjoin _ _ rfl)
    · rw [IntermediateField.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
      have : α = -(-α) := by ring
      rw [this]; exact neg_mem (IntermediateField.subset_adjoin _ _ rfl)
  let e10 : R1 ≃ₐ[ℚ] R0 := IntermediateField.equivOfEq heq
  let τ : R0 ≃ₐ[ℚ] R0 := e01.trans e10
  have hτ_gen : (τ (AdjoinSimple.gen ℚ α) : ℂ) = -α := by
    have h1 : e01 pb0.gen = pb1.gen := PowerBasis.equivOfRoot_gen pb0 pb1 hrt1 hrt2
    have h2 : (e10 pb1.gen : ℂ) = (pb1.gen : ℂ) := rfl
    calc (τ (AdjoinSimple.gen ℚ α) : ℂ)
        = (e10 (e01 pb0.gen) : ℂ) := by rw [← hgen0]; rfl
      _ = (e10 pb1.gen : ℂ) := by rw [h1]
      _ = (pb1.gen : ℂ) := h2
      _ = -α := by rw [hgen1]; rfl
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (↥R0) ℂ
  let S := Algebra.adjoin (↥R0) (Set.range (Subtype.val : s -> ℂ))
  let ea : MvPolynomial s (↥R0) ≃ₐ[↥R0] S := hs.1.aevalEquiv
  let ePoly : MvPolynomial s (↥R0) ≃+* MvPolynomial s (↥R0) := MvPolynomial.mapEquiv s τ.toRingEquiv
  let eS : S ≃+* S := ea.symm.toRingEquiv.trans (ePoly.trans ea.toRingEquiv)
  have : Algebra.IsAlgebraic S ℂ := hs.isAlgebraic
  have : IsAlgClosure S ℂ := IsAlgClosure.mk inferInstance inferInstance
  let σ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ eS
  have heS_apply : ∀ z : S, eS z = ea (ePoly (ea.symm z)) := fun _ => rfl
  refine ⟨σ, ?_, ?_⟩
  · have hmem : α ∈ R0 := IntermediateField.subset_adjoin _ _ rfl
    let aR0 : R0 := ⟨α, hmem⟩
    let aS : S := algebraMap (↥R0) S aR0
    have heS_aS : (eS aS : ℂ) = -α := by
      have h1 : ea.symm aS = MvPolynomial.C aR0 := by apply ea.injective; simp [aS]
      rw [heS_apply, h1]
      change (ea (MvPolynomial.map τ.toRingEquiv (MvPolynomial.C aR0)) : ℂ) = -α
      rw [MvPolynomial.map_C]
      change (ea (algebraMap (↥R0) (MvPolynomial s (↥R0)) (τ aR0)) : ℂ) = -α
      rw [AlgEquiv.commutes]
      exact hτ_gen
    calc σ α = σ (algebraMap S ℂ aS) := rfl
      _ = algebraMap S ℂ (eS aS) := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ eS aS
      _ = -α := heS_aS
  · intro q
    let qR0 : R0 := algebraMap ℚ R0 q
    let qS : S := algebraMap (↥R0) S qR0
    have heS_qS : eS qS = qS := by
      have h1 : ea.symm qS = MvPolynomial.C qR0 := by apply ea.injective; simp [qS]
      rw [heS_apply, h1]
      change ea (MvPolynomial.map τ.toRingEquiv (MvPolynomial.C qR0)) = qS
      rw [MvPolynomial.map_C]
      change ea (algebraMap (↥R0) (MvPolynomial s (↥R0)) (τ qR0)) = qS
      rw [AlgEquiv.commutes]
      have hτq : τ qR0 = qR0 := AlgEquiv.commutes τ q
      rw [hτq]
    calc σ q = σ (algebraMap S ℂ qS) := rfl
      _ = algebraMap S ℂ (eS qS) := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ eS qS
      _ = q := by rw [heS_qS]; rfl
/-! ### Part 2: Elementary O(3, ℂ) Normal Form & Quaternion Parameterization -/
noncomputable def cross3 (a b : Fin 3 -> RR) : Fin 3 -> RR :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
noncomputable def skew3 (u : Fin 3 -> RR) : Matrix (Fin 3) (Fin 3) RR :=
  !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]
lemma skew3_mulVec (u x : Fin 3 -> RR) : skew3 u *ᵥ x = cross3 u x := by
  ext i; fin_cases i <;> simp [skew3, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
noncomputable def cols3 (c0 c1 c2 : Fin 3 -> RR) : Matrix (Fin 3) (Fin 3) RR :=
  Matrix.of fun i j => ![c0, c1, c2] j i
lemma cols3_mulVec_single (c0 c1 c2 : Fin 3 -> RR) :
    cols3 c0 c1 c2 *ᵥ ![1, 0, 0] = c0 ∧
    cols3 c0 c1 c2 *ᵥ ![0, 1, 0] = c1 ∧
    cols3 c0 c1 c2 *ᵥ ![0, 0, 1] = c2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; simp [cols3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
lemma cols3_orth_so3 (e0 e1 : Fin 3 -> RR) (h0 : e0 ⬝ᵥ e0 = 1) (h1 : e1 ⬝ᵥ e1 = 1) (h01 : e0 ⬝ᵥ e1 = 0) :
    let e2 := cross3 e0 e1
    (cols3 e0 e1 e2)ᵀ * cols3 e0 e1 e2 = 1 /\ (cols3 e0 e1 e2).det = 1 := by
  intro e2
  have hd0 : e0 ⬝ᵥ e2 = 0 := by
    simp only [e2, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hd1 : e1 ⬝ᵥ e2 = 0 := by
    simp only [e2, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hd2 : e2 ⬝ᵥ e2 = 1 := by
    have h0' : e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three, sq] using h0
    have h1' : e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three, sq] using h1
    have h01' : e0 0 * e1 0 + e0 1 * e1 1 + e0 2 * e1 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using h01
    have hid : e2 ⬝ᵥ e2 = (e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2) * (e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2) -
        (e0 0 * e1 0 + e0 1 * e1 1 + e0 2 * e1 2) ^ 2 := by
      simp only [e2, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hid, h0', h1', h01']; norm_num
  have hdot : ∀ i j : Fin 3, ((cols3 e0 e1 e2)ᵀ * cols3 e0 e1 e2) i j = ![e0, e1, e2] i ⬝ᵥ ![e0, e1, e2] j := fun i j => by
    simp [cols3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
  constructor
  · ext i j
    rw [hdot i j]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h01, hd0, hd1, hd2, dotProduct_comm]
  · rw [Matrix.det_fin_three]
    simp only [cols3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hid : e2 ⬝ᵥ e2 =
        e0 0 * (e1 1 * e2 2 - e2 1 * e1 2) - e1 0 * (e0 1 * e2 2 - e2 1 * e0 2) +
        e2 0 * (e0 1 * e1 2 - e1 1 * e0 2) := by
      simp only [e2, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    linarith [hd2]
lemma exists_orth_unit (e0 : Fin 3 -> RR) (_h0 : e0 ⬝ᵥ e0 = 1) :
    ∃ e1 : Fin 3 -> RR, e1 ⬝ᵥ e1 = 1 /\ e0 ⬝ᵥ e1 = 0 := by
  by_cases h : e0 1 = 0 /\ e0 2 = 0
  · refine ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h.1]
  · have hpos : 0 < e0 1 ^ 2 + e0 2 ^ 2 := by
      have : e0 1 ^ 2 >= 0 := sq_nonneg _
      have : e0 2 ^ 2 >= 0 := sq_nonneg _
      by_contra hle
      have h00 : e0 1 ^ 2 + e0 2 ^ 2 = 0 := by linarith
      have : e0 1 = 0 := by nlinarith
      have : e0 2 = 0 := by nlinarith
      exact h ⟨‹_›, ‹_›⟩
    let r := Real.sqrt (e0 1 ^ 2 + e0 2 ^ 2)
    have hr : r ^ 2 = e0 1 ^ 2 + e0 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hrne : r ≠ 0 := by intro h0'; rw [h0'] at hr; linarith
    refine ⟨![0, -e0 2 / r, e0 1 / r], ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hrne]; linarith
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
lemma dot_self_eq_zero {n : ℕ} (v : Fin n -> RR) (hv : v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hle : v i * v i <= v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  rw [hv] at hle
  have hge : 0 <= v i * v i := mul_self_nonneg (v i)
  have hsq : v i * v i = 0 := le_antisymm hle hge
  exact mul_self_eq_zero.mp hsq
lemma cross3_cross3_unit (u v : Fin 3 -> RR) (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) :
    cross3 u (cross3 u v) = -v := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have huv' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using huv
  ext t
  fin_cases t
  · simp [cross3]; linear_combination -v 0 * hu' + u 0 * huv'
  · simp [cross3]; linear_combination -v 1 * hu' + u 1 * huv'
  · simp [cross3]; linear_combination -v 2 * hu' + u 2 * huv'
lemma dot_mulVec_mulVec (A B : Matrix (Fin 3) (Fin 3) RR) (v w : Fin 3 -> RR) :
    (A *ᵥ v) ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ ((Aᵀ * B) *ᵥ w) := by
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three]; ring
lemma dot_mulVec_eq_transpose (A : Matrix (Fin 3) (Fin 3) RR) (x y : Fin 3 -> RR) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
lemma complex_ortho_parts (R₁ R₂ : Matrix (Fin 3) (Fin 3) RR)
    (hOrth : let M := R₁.map Complex.ofReal + Complex.I • R₂.map Complex.ofReal; Mᵀ * M = 1) :
    R₁ᵀ * R₁ - R₂ᵀ * R₂ = 1 /\ R₁ᵀ * R₂ + R₂ᵀ * R₁ = 0 /\ R₁ * R₁ᵀ - R₂ * R₂ᵀ = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := R₁.map Complex.ofReal + Complex.I • R₂.map Complex.ofReal
  have hM : Mᵀ * M = 1 := hOrth
  have hM_comm : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => (X i j).re) hM
    by_cases hij : i = j <;> simp [M, Matrix.mul_apply, Matrix.one_apply, hij] at h ⊢ <;> linarith
  · ext i j
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => (X i j).im) hM
    by_cases hij : i = j
    · simp [M, Matrix.mul_apply, Matrix.one_apply, hij] at h ⊢
      rw [← Finset.sum_add_distrib]; linarith
    · simp [M, Matrix.mul_apply, Matrix.one_apply, hij] at h ⊢
      rw [← Finset.sum_add_distrib]; linarith
  · ext i j
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => (X i j).re) hM_comm
    by_cases hij : i = j <;> simp [M, Matrix.mul_apply, Matrix.one_apply, hij] at h ⊢ <;> linarith
private lemma o3_columns_step (A₁ A₂ : Matrix (Fin 3) (Fin 3) RR)
    (hA_Re : A₁ᵀ * A₁ - A₂ᵀ * A₂ = 1) (hA_Im : A₁ᵀ * A₂ + A₂ᵀ * A₁ = 0)
    (hA_Re2 : A₁ * A₁ᵀ - A₂ * A₂ᵀ = 1)
    (hAd0 : A₁ᵀ *ᵥ (A₂ *ᵥ ![1, 0, 0]) = 0)
    (hDetA : (A₁.map Complex.ofReal + Complex.I • A₂.map Complex.ofReal).det = 1) :
    ∃ (c s : RR) (u : Fin 3 -> RR) (Q0 : Matrix (Fin 3) (Fin 3) RR),
      1 <= c /\ c ^ 2 - s ^ 2 = 1 /\ u ⬝ᵥ u = 1 /\ Q0ᵀ * Q0 = 1 /\ Q0.det = 1 ∧
      A₁ = c • ((1 - (1 - c⁻¹) • Matrix.vecMulVec u u) * Q0) ∧
      A₂ = s • (skew3 u * Q0) := by
  let c0 := A₁ *ᵥ ![1, 0, 0]
  let c1 := A₁ *ᵥ ![0, 1, 0]
  let c2 := A₁ *ᵥ ![0, 0, 1]
  let d0 := A₂ *ᵥ ![1, 0, 0]
  let d1 := A₂ *ᵥ ![0, 1, 0]
  let d2 := A₂ *ᵥ ![0, 0, 1]
  have hd0_dot : d0 ⬝ᵥ d0 = 0 := by
    have hge : 0 <= d0 ⬝ᵥ d0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (d0 i)
    have hle : d0 ⬝ᵥ d0 <= 0 := by
      have hid : d0 ⬝ᵥ ((A₁ * A₁ᵀ - A₂ * A₂ᵀ) *ᵥ d0) = d0 ⬝ᵥ d0 := by rw [hA_Re2, Matrix.one_mulVec]
      have hsub : d0 ⬝ᵥ ((A₁ * A₁ᵀ - A₂ * A₂ᵀ) *ᵥ d0) =
          d0 ⬝ᵥ (A₁ *ᵥ (A₁ᵀ *ᵥ d0)) - d0 ⬝ᵥ (A₂ *ᵥ (A₂ᵀ *ᵥ d0)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : d0 ⬝ᵥ (A₁ *ᵥ (A₁ᵀ *ᵥ d0)) = 0 := by rw [hAd0, Matrix.mulVec_zero, dotProduct_zero]
      have h2 : d0 ⬝ᵥ (A₂ *ᵥ (A₂ᵀ *ᵥ d0)) = (A₂ᵀ *ᵥ d0) ⬝ᵥ (A₂ᵀ *ᵥ d0) :=
        dot_mulVec_eq_transpose A₂ d0 (A₂ᵀ *ᵥ d0)
      have hnn : 0 <= (A₂ᵀ *ᵥ d0) ⬝ᵥ (A₂ᵀ *ᵥ d0) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    exact le_antisymm hle hge
  have hd0 : d0 = 0 := dot_self_eq_zero d0 hd0_dot
  have dotA11 : ∀ v w : Fin 3 -> RR, (A₁ *ᵥ v) ⬝ᵥ (A₁ *ᵥ w) - (A₂ *ᵥ v) ⬝ᵥ (A₂ *ᵥ w) = v ⬝ᵥ w := fun v w => by
    rw [dot_mulVec_mulVec, dot_mulVec_mulVec]
    have h : v ⬝ᵥ ((A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ w) = v ⬝ᵥ w := by rw [hA_Re, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, dotProduct_sub] at h; exact h
  have dotA12 : ∀ v w : Fin 3 -> RR, (A₁ *ᵥ v) ⬝ᵥ (A₂ *ᵥ w) + (A₂ *ᵥ v) ⬝ᵥ (A₁ *ᵥ w) = 0 := fun v w => by
    rw [dot_mulVec_mulVec, dot_mulVec_mulVec]
    have h : v ⬝ᵥ ((A₁ᵀ * A₂ + A₂ᵀ * A₁) *ᵥ w) = 0 := by rw [hA_Im, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add] at h; exact h
  have hc0_u : c0 ⬝ᵥ c0 = 1 := by
    have h := dotA11 ![1, 0, 0] ![1, 0, 0]
    have h0 : d0 ⬝ᵥ d0 = 0 := by rw [hd0, dotProduct_zero]
    have hs : ![1, 0, 0] ⬝ᵥ ![1, 0, 0] = (1 : RR) := by simp [dotProduct, Fin.sum_univ_three]
    linarith [h, h0, hs]
  have hc01 : c0 ⬝ᵥ c1 = 0 := by
    have h := dotA11 ![1, 0, 0] ![0, 1, 0]
    have h0 : d0 ⬝ᵥ d1 = 0 := by rw [hd0, zero_dotProduct]
    have hs : ![1, 0, 0] ⬝ᵥ ![0, 1, 0] = (0 : RR) := by simp [dotProduct, Fin.sum_univ_three]
    linarith [h, h0, hs]
  have hc02 : c0 ⬝ᵥ c2 = 0 := by
    have h := dotA11 ![1, 0, 0] ![0, 0, 1]
    have h0 : d0 ⬝ᵥ d2 = 0 := by rw [hd0, zero_dotProduct]
    have hs : ![1, 0, 0] ⬝ᵥ ![0, 0, 1] = (0 : RR) := by simp [dotProduct, Fin.sum_univ_three]
    linarith [h, h0, hs]
  have hc0d1 : c0 ⬝ᵥ d1 = 0 := by
    have h := dotA12 ![1, 0, 0] ![0, 1, 0]
    have h0 : d0 ⬝ᵥ c1 = 0 := by rw [hd0, zero_dotProduct]
    linarith [h, h0]
  have hc0d2 : c0 ⬝ᵥ d2 = 0 := by
    have h := dotA12 ![1, 0, 0] ![0, 0, 1]
    have h0 : d0 ⬝ᵥ c2 = 0 := by rw [hd0, zero_dotProduct]
    linarith [h, h0]
  have hc1_d1 : c1 ⬝ᵥ c1 - d1 ⬝ᵥ d1 = 1 := by
    have h := dotA11 ![0, 1, 0] ![0, 1, 0]
    have hs : ![0, 1, 0] ⬝ᵥ ![0, 1, 0] = (1 : RR) := by simp [dotProduct, Fin.sum_univ_three]
    linarith [h, hs]
  have hc2_d2 : c2 ⬝ᵥ c2 - d2 ⬝ᵥ d2 = 1 := by
    have h := dotA11 ![0, 0, 1] ![0, 0, 1]
    have hs : ![0, 0, 1] ⬝ᵥ ![0, 0, 1] = (1 : RR) := by simp [dotProduct, Fin.sum_univ_three]
    linarith [h, hs]
  have hc12_d12 : c1 ⬝ᵥ c2 - d1 ⬝ᵥ d2 = 0 := by
    have h := dotA11 ![0, 1, 0] ![0, 0, 1]
    have hs : ![0, 1, 0] ⬝ᵥ ![0, 0, 1] = (0 : RR) := by simp [dotProduct, Fin.sum_univ_three]
    linarith [h, hs]
  have hc1d1 : c1 ⬝ᵥ d1 = 0 := by
    have h := dotA12 ![0, 1, 0] ![0, 1, 0]
    change c1 ⬝ᵥ d1 + d1 ⬝ᵥ c1 = 0 at h
    rw [dotProduct_comm d1 c1] at h; linarith
  have hc2d2 : c2 ⬝ᵥ d2 = 0 := by
    have h := dotA12 ![0, 0, 1] ![0, 0, 1]
    change c2 ⬝ᵥ d2 + d2 ⬝ᵥ c2 = 0 at h
    rw [dotProduct_comm d2 c2] at h; linarith
  have hc1d2 : c1 ⬝ᵥ d2 + c2 ⬝ᵥ d1 = 0 := by
    have h := dotA12 ![0, 1, 0] ![0, 0, 1]
    change c1 ⬝ᵥ d2 + d1 ⬝ᵥ c2 = 0 at h
    rwa [dotProduct_comm d1 c2] at h
  have hd1_nn : 0 <= d1 ⬝ᵥ d1 := Finset.sum_nonneg fun i _ => mul_self_nonneg (d1 i)
  have hc1_ge1 : 1 <= c1 ⬝ᵥ c1 := by linarith
  let c := Real.sqrt (c1 ⬝ᵥ c1)
  have hc2_eq : c ^ 2 = c1 ⬝ᵥ c1 := Real.sq_sqrt (le_trans zero_le_one hc1_ge1)
  have hc_ge1 : 1 <= c := by
    have h0 : 0 <= c := Real.sqrt_nonneg _
    nlinarith
  have hc_ne : c ≠ 0 := by linarith
  let q1 := c⁻¹ • c1
  let q2 := cross3 c0 q1
  have hq1_u : q1 ⬝ᵥ q1 = 1 := by
    have h : (c⁻¹ • c1) ⬝ᵥ (c⁻¹ • c1) = c⁻¹ ^ 2 * (c1 ⬝ᵥ c1) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [h, ← hc2_eq]; field_simp [hc_ne]
  have hc0q1 : c0 ⬝ᵥ q1 = 0 := by simp [q1, dotProduct_smul, hc01]
  let Q0 := cols3 c0 q1 q2
  have hQ0_so3 : Q0ᵀ * Q0 = 1 /\ Q0.det = 1 := cols3_orth_so3 c0 q1 hc0_u hq1_u hc0q1
  have hQ0_comm : Q0 * Q0ᵀ = 1 := mul_eq_one_comm.mp hQ0_so3.1
  have hc0q2 : c0 ⬝ᵥ q2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 2) hQ0_so3.1
    simpa [Q0, cols3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using h
  have hq2_u : q2 ⬝ᵥ q2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 2 2) hQ0_so3.1
    simpa [Q0, cols3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using h
  have hq1q2 : q1 ⬝ᵥ q2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 1 2) hQ0_so3.1
    simpa [Q0, cols3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using h
  have expand_perp : ∀ v : Fin 3 -> RR, c0 ⬝ᵥ v = 0 -> v = (v ⬝ᵥ q1) • q1 + (v ⬝ᵥ q2) • q2 := fun v hv => by
    have hQ0v : Q0 *ᵥ (Q0ᵀ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hQ0_comm, Matrix.one_mulVec]
    have h0 : (Q0ᵀ *ᵥ v) 0 = 0 := by
      have hdot : (Q0ᵀ *ᵥ v) 0 = c0 ⬝ᵥ v := by
        simp [Q0, cols3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hdot, hv]
    have h1 : (Q0ᵀ *ᵥ v) 1 = v ⬝ᵥ q1 := by
      simp [Q0, cols3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have h2 : (Q0ᵀ *ᵥ v) 2 = v ⬝ᵥ q2 := by
      simp [Q0, cols3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hdecomp : Q0ᵀ *ᵥ v = (0 : RR) • ![1, 0, 0] + (v ⬝ᵥ q1) • ![0, 1, 0] + (v ⬝ᵥ q2) • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    have hlin : Q0 *ᵥ ((0 : RR) • ![1, 0, 0] + (v ⬝ᵥ q1) • ![0, 1, 0] + (v ⬝ᵥ q2) • ![0, 0, 1]) =
        (0 : RR) • (Q0 *ᵥ ![1, 0, 0]) + (v ⬝ᵥ q1) • (Q0 *ᵥ ![0, 1, 0]) + (v ⬝ᵥ q2) • (Q0 *ᵥ ![0, 0, 1]) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc v = Q0 *ᵥ (Q0ᵀ *ᵥ v) := hQ0v.symm
      _ = Q0 *ᵥ ((0 : RR) • ![1, 0, 0] + (v ⬝ᵥ q1) • ![0, 1, 0] + (v ⬝ᵥ q2) • ![0, 0, 1]) := by rw [hdecomp]
      _ = (0 : RR) • (Q0 *ᵥ ![1, 0, 0]) + (v ⬝ᵥ q1) • (Q0 *ᵥ ![0, 1, 0]) + (v ⬝ᵥ q2) • (Q0 *ᵥ ![0, 0, 1]) := hlin
      _ = (v ⬝ᵥ q1) • q1 + (v ⬝ᵥ q2) • q2 := by
        rw [(cols3_mulVec_single c0 q1 q2).1, (cols3_mulVec_single c0 q1 q2).2.1, (cols3_mulVec_single c0 q1 q2).2.2, zero_smul, zero_add]
  have hc1_eq : c1 = c • q1 := by simp [q1, smul_smul, hc_ne]
  have hd1q1 : d1 ⬝ᵥ q1 = 0 := by
    have h : d1 ⬝ᵥ (c⁻¹ • c1) = c⁻¹ * (c1 ⬝ᵥ d1) := by simp [dotProduct_smul, dotProduct_comm]
    rw [h, hc1d1, mul_zero]
  let s := d1 ⬝ᵥ q2
  have hd1_eq : d1 = s • q2 := by
    have h := expand_perp d1 hc0d1
    rw [hd1q1, zero_smul, zero_add] at h
    exact h
  have hcs2 : c ^ 2 - s ^ 2 = 1 := by
    have h1 : d1 ⬝ᵥ d1 = s ^ 2 := by rw [hd1_eq, dotProduct_smul, smul_dotProduct, hq2_u]; ring
    linarith [hc1_d1, hc2_eq, h1]
  let a := c2 ⬝ᵥ q1; let b := c2 ⬝ᵥ q2
  let x := d2 ⬝ᵥ q1; let y := d2 ⬝ᵥ q2
  have hc2_exp : c2 = a • q1 + b • q2 := expand_perp c2 hc02
  have hd2_exp : d2 = x • q1 + y • q2 := expand_perp d2 hc0d2
  have eq_dot : ∀ (p r p' r' : RR), (p • q1 + r • q2) ⬝ᵥ (p' • q1 + r' • q2) = p * p' + r * r' := fun p r p' r' => by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    simp only [dotProduct_smul, smul_dotProduct, hq1_u, hq2_u, hq1q2, dotProduct_comm q2 q1]
    ring
  have hc1_exp : c1 = c • q1 + (0 : RR) • q2 := by rw [zero_smul, add_zero]; exact hc1_eq
  have hd1_exp : d1 = (0 : RR) • q1 + s • q2 := by rw [zero_smul, zero_add]; exact hd1_eq
  have heq1 : c * a = s * y := by
    have h1 : c1 ⬝ᵥ c2 = c * a := by rw [hc1_exp, hc2_exp, eq_dot]; ring
    have h2 : d1 ⬝ᵥ d2 = s * y := by rw [hd1_exp, hd2_exp, eq_dot]; ring
    linarith [hc12_d12]
  have heq2 : c * x + b * s = 0 := by
    have h1 : c1 ⬝ᵥ d2 = c * x := by rw [hc1_exp, hd2_exp, eq_dot]; ring
    have h2 : c2 ⬝ᵥ d1 = b * s := by rw [hc2_exp, hd1_exp, eq_dot]; ring
    linarith [hc1d2]
  have heq3 : a * x + b * y = 0 := by
    have h := hc2d2; rw [hc2_exp, hd2_exp, eq_dot] at h; exact h
  have heq4 : a ^ 2 + b ^ 2 - (x ^ 2 + y ^ 2) = 1 := by
    have h1 : c2 ⬝ᵥ c2 = a ^ 2 + b ^ 2 := by rw [hc2_exp, eq_dot]; ring
    have h2 : d2 ⬝ᵥ d2 = x ^ 2 + y ^ 2 := by rw [hd2_exp, eq_dot]; ring
    linarith [hc2_d2]
  have hby : b * y = 0 := by
    have hby2 : (b * y) * (c ^ 2 - s ^ 2) = 0 := by
      linear_combination c ^ 2 * heq3 - (c * a) * heq2 + (b * s) * heq1
    rwa [hcs2, mul_one] at hby2
  have hy0 : y = 0 := by
    rcases mul_eq_zero.mp hby with hb0 | hy0
    · have hx0 : x = 0 := by
        have : c * x = 0 := by rw [hb0, zero_mul, add_zero] at heq2; exact heq2
        exact (mul_eq_zero.mp this).resolve_left hc_ne
      rw [hb0, hx0] at heq4
      have hneg : (c ^ 2 - s ^ 2) * y ^ 2 + c ^ 2 = 0 := by
        linear_combination -(c ^ 2) * heq4 + (c * a + s * y) * heq1
      rw [hcs2, one_mul] at hneg
      exfalso; nlinarith [hc_ge1, sq_nonneg y]
    · exact hy0
  have ha0 : a = 0 := by
    have : c * a = 0 := by rw [hy0, mul_zero] at heq1; exact heq1
    exact (mul_eq_zero.mp this).resolve_left hc_ne
  have hb2 : b ^ 2 = c ^ 2 := by
    have hx_eq : x = -(b * s) / c := by field_simp [hc_ne]; linarith [heq2]
    have h4 : b ^ 2 - (-(b * s) / c) ^ 2 = 1 := by rw [ha0, hy0, hx_eq] at heq4; linarith
    have h5 : b ^ 2 * (c ^ 2 - s ^ 2) = c ^ 2 := by field_simp [hc_ne] at h4; linarith
    rw [hcs2, mul_one] at h5
    exact h5
  let ε := b / c
  have hb_eq : b = ε * c := by dsimp [ε]; field_simp [hc_ne]
  have hx_eq : x = -(ε * s) := by
    have : c * x = -((ε * c) * s) := by rw [← hb_eq]; linarith [heq2]
    have : c * (x + ε * s) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hc_ne]
  have hc2_simple : c2 = (ε * c) • q2 := by rw [hc2_exp, ha0, zero_smul, zero_add, hb_eq]
  have hd2_simple : d2 = (-(ε * s)) • q1 := by rw [hd2_exp, hy0, zero_smul, add_zero, hx_eq]
  have hc1q1 : q1 ⬝ᵥ c1 = c := by rw [dotProduct_comm, hc1_eq, smul_dotProduct, hq1_u, smul_eq_mul, mul_one]
  have hc1q2 : q2 ⬝ᵥ c1 = 0 := by rw [dotProduct_comm, hc1_eq, smul_dotProduct, hq1q2, smul_eq_mul, mul_zero]
  have hc2q1 : q1 ⬝ᵥ c2 = 0 := by rw [dotProduct_comm, hc2_simple, smul_dotProduct, dotProduct_comm q2 q1, hq1q2, smul_eq_mul, mul_zero]
  have hc2q2 : q2 ⬝ᵥ c2 = ε * c := by rw [dotProduct_comm, hc2_simple, smul_dotProduct, hq2_u, smul_eq_mul, mul_one]
  have hd1q2 : q2 ⬝ᵥ d1 = s := by rw [dotProduct_comm]
  have hd2q1 : q1 ⬝ᵥ d2 = -(ε * s) := by rw [dotProduct_comm, hd2_simple, smul_dotProduct, hq1_u, smul_eq_mul, mul_one]
  have hd2q2 : q2 ⬝ᵥ d2 = 0 := by rw [dotProduct_comm, hd2_simple, smul_dotProduct, hq1q2, smul_eq_mul, mul_zero]
  have hdet_prod : (Q0.map Complex.ofReal)ᵀ * (A₁.map Complex.ofReal + Complex.I • A₂.map Complex.ofReal) =
      !![(1 : ℂ), 0, 0; 0, (c : ℂ), (-Complex.I * (ε : ℂ) * (s : ℂ)); 0, (Complex.I * (s : ℂ)), ((ε : ℂ) * (c : ℂ))] := by
    have hentry : ∀ i j : Fin 3,
        ((Q0.map Complex.ofReal)ᵀ * (A₁.map Complex.ofReal + Complex.I • A₂.map Complex.ofReal)) i j =
        ((![c0, q1, q2] i ⬝ᵥ ![c0, c1, c2] j : RR) : ℂ) +
        Complex.I * ((![c0, q1, q2] i ⬝ᵥ ![d0, d1, d2] j : RR) : ℂ) := fun i j => by
      fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Q0, cols3, c0, c1, c2, d0, d1, d2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    ext i j
    rw [hentry i j]
    fin_cases i <;> fin_cases j <;>
    simp [hc0_u, hc01, hc02, hc0d1, hc0d2, hd0, hc0q1, hc0q2,
      hc1q1, hc1q2, hc2q1, hc2q2, hd1q1, hd1q2, hd2q1, hd2q2,
      dotProduct_comm q1 c0, dotProduct_comm q2 c0, dotProduct_comm q1 d1] <;> ring
  have hε1 : ε = 1 := by
    have hQ0dC : ((Q0.map Complex.ofReal)ᵀ).det = 1 := by
      rw [Matrix.det_transpose]
      change ((Complex.ofRealHom.mapMatrix) Q0).det = 1
      rw [← RingHom.map_det, hQ0_so3.2, map_one]
    have hdetL : ((Q0.map Complex.ofReal)ᵀ * (A₁.map Complex.ofReal + Complex.I • A₂.map Complex.ofReal)).det = 1 := by
      rw [Matrix.det_mul, hQ0dC, hDetA, mul_one]
    rw [hdet_prod, Matrix.det_fin_three] at hdetL
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdetL
    have hεc : (ε : ℂ) = 1 := by
      have hcs_c : ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs2
      calc (ε : ℂ) = (ε : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) := by rw [hcs_c, mul_one]
        _ = (1 * ↑c * (↑ε * ↑c) - 1 * (-Complex.I * ↑ε * ↑s) * (Complex.I * ↑s) - 0 * 0 * (↑ε * ↑c) +
              0 * (-Complex.I * ↑ε * ↑s) * 0 + 0 * 0 * (Complex.I * ↑s) - 0 * ↑c * 0) := by
            linear_combination -((ε : ℂ) * (s : ℂ) ^ 2) * Complex.I_sq
        _ = 1 := hdetL
    exact Complex.ofReal_injective (by simpa using hεc)
  have hc2_fin : c2 = c • q2 := by rw [hc2_simple, hε1, one_mul]
  have hd2_fin : d2 = (-s) • q1 := by rw [hd2_simple, hε1, one_mul]
  refine ⟨c, s, c0, Q0, hc_ge1, hcs2, hc0_u, hQ0_so3.1, hQ0_so3.2, ?_, ?_⟩
  · apply Matrix.ext; intro i j
    have hbasis : ∀ k : Fin 3, (A₁ *ᵥ Pi.single k 1) = c • (((1 - (1 - c⁻¹) • Matrix.vecMulVec c0 c0) * Q0) *ᵥ Pi.single k 1) := fun k => by
      have hQ0_col := cols3_mulVec_single c0 q1 q2
      have hproj : ∀ w : Fin 3 -> RR, (1 - (1 - c⁻¹) • Matrix.vecMulVec c0 c0) *ᵥ w = w - ((1 - c⁻¹) * (c0 ⬝ᵥ w)) • c0 := fun w => by
        ext t; simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, smul_smul]
      rw [← Matrix.mulVec_mulVec]
      fin_cases k
      · change c0 = c • ((1 - (1 - c⁻¹) • Matrix.vecMulVec c0 c0) *ᵥ (Q0 *ᵥ ![1, 0, 0]))
        rw [hQ0_col.1, hproj, hc0_u, mul_one]
        ext t; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hc_ne]; ring
      · change c1 = c • ((1 - (1 - c⁻¹) • Matrix.vecMulVec c0 c0) *ᵥ (Q0 *ᵥ ![0, 1, 0]))
        rw [hQ0_col.2.1, hproj, hc0q1, mul_zero, zero_smul, sub_zero, hc1_eq]
      · change c2 = c • ((1 - (1 - c⁻¹) • Matrix.vecMulVec c0 c0) *ᵥ (Q0 *ᵥ ![0, 0, 1]))
        rw [hQ0_col.2.2, hproj, hc0q2, mul_zero, zero_smul, sub_zero, hc2_fin]
    simpa [Matrix.smul_mulVec, Matrix.mulVec_single] using congrFun (hbasis j) i
  · apply Matrix.ext; intro i j
    have hbasis : ∀ k : Fin 3, (A₂ *ᵥ Pi.single k 1) = s • ((skew3 c0 * Q0) *ᵥ Pi.single k 1) := fun k => by
      have hQ0_col := cols3_mulVec_single c0 q1 q2
      rw [← Matrix.mulVec_mulVec]
      fin_cases k
      · change d0 = s • (skew3 c0 *ᵥ (Q0 *ᵥ ![1, 0, 0]))
        rw [hd0, hQ0_col.1, skew3_mulVec]
        ext t; fin_cases t <;> simp [cross3, mul_comm]
      · change d1 = s • (skew3 c0 *ᵥ (Q0 *ᵥ ![0, 1, 0]))
        rw [hd1_eq, hQ0_col.2.1, skew3_mulVec]
      · change d2 = s • (skew3 c0 *ᵥ (Q0 *ᵥ ![0, 0, 1]))
        rw [hd2_fin, hQ0_col.2.2, skew3_mulVec]
        dsimp [q2]
        rw [cross3_cross3_unit c0 q1 hc0_u hc0q1, smul_neg, neg_smul]
    simpa [Matrix.smul_mulVec, Matrix.mulVec_single] using congrFun (hbasis j) i
theorem o3_complex_normal_form (R₁ R₂ : Matrix (Fin 3) (Fin 3) RR)
    (hOrth : let M := R₁.map Complex.ofReal + Complex.I • R₂.map Complex.ofReal
             Mᵀ * M = 1)
    (hDet : let M := R₁.map Complex.ofReal + Complex.I • R₂.map Complex.ofReal
            M.det = 1) :
    ∃ (c s : RR) (u : Fin 3 -> RR) (Q : Matrix (Fin 3) (Fin 3) RR),
      1 <= c /\ c ^ 2 - s ^ 2 = 1 /\ u ⬝ᵥ u = 1 /\ Qᵀ * Q = 1 /\ Q.det = 1 ∧
      R₁ = c • ((1 - (1 - c⁻¹) • Matrix.vecMulVec u u) * Q) ∧
      R₂ = s • (skew3 u * Q) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := R₁.map Complex.ofReal + Complex.I • R₂.map Complex.ofReal
  rcases complex_ortho_parts R₁ R₂ hOrth with ⟨hRe1, hIm1, hRe2⟩
  let K : Matrix (Fin 3) (Fin 3) RR := R₁ᵀ * R₂
  have hK_skew : Kᵀ = -K := by
    have h : (R₁ᵀ * R₂)ᵀ = R₂ᵀ * R₁ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [h]
    exact eq_neg_of_add_eq_zero_right hIm1
  have hK_diag : ∀ i : Fin 3, K i i = 0 := fun i => by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X i i) hK_skew
    simp at h; linarith
  have hK01 : K 1 0 = -K 0 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 1) hK_skew
    simp at h; linarith
  have hK02 : K 2 0 = -K 0 2 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 2) hK_skew
    simp at h; linarith
  have hK12 : K 2 1 = -K 1 2 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 1 2) hK_skew
    simp at h; linarith
  let kvec : Fin 3 -> RR := ![K 1 2, -K 0 2, K 0 1]
  have hK_kvec : K *ᵥ kvec = 0 := by
    ext i; fin_cases i <;> simp [kvec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hK_diag 0, hK_diag 1, hK_diag 2, hK01, hK02, hK12] <;> ring
  have he0 : ∃ e0 : Fin 3 -> RR, e0 ⬝ᵥ e0 = 1 /\ K *ᵥ e0 = 0 := by
    by_cases hk : kvec ⬝ᵥ kvec = 0
    · have hk0 : kvec = 0 := dot_self_eq_zero kvec hk
      have hK0 : K = 0 := by
        ext i j
        have h0 := congrFun hk0 0; have h1 := congrFun hk0 1; have h2 := congrFun hk0 2
        simp [kvec] at h0 h1 h2
        fin_cases i <;> fin_cases j <;> simp [hK_diag, hK01, hK02, hK12, h0, h1, h2]
      refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], by simp [hK0]⟩
    · have hkpos : 0 < kvec ⬝ᵥ kvec := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (kvec i)) (Ne.symm hk)
      let nr := Real.sqrt (kvec ⬝ᵥ kvec)
      have hnr2 : nr ^ 2 = kvec ⬝ᵥ kvec := Real.sq_sqrt (le_of_lt hkpos)
      have hnr0 : nr ≠ 0 := by intro h; rw [h] at hnr2; linarith
      refine ⟨nr⁻¹ • kvec, ?_, ?_⟩
      · have : (nr⁻¹ • kvec) ⬝ᵥ (nr⁻¹ • kvec) = (nr⁻¹ * nr⁻¹) * (kvec ⬝ᵥ kvec) := by
          simp [dotProduct, Fin.sum_univ_three]; ring
        rw [this, ← hnr2]; field_simp [hnr0]
      · rw [Matrix.mulVec_smul, hK_kvec, smul_zero]
  rcases he0 with ⟨e0, he0_u, hK_e0⟩
  rcases exists_orth_unit e0 he0_u with ⟨e1, he1_u, he01⟩
  let e2 := cross3 e0 e1
  let V := cols3 e0 e1 e2
  have hV_so3 : Vᵀ * V = 1 /\ V.det = 1 := cols3_orth_so3 e0 e1 he0_u he1_u he01
  have hV_comm : V * Vᵀ = 1 := mul_eq_one_comm.mp hV_so3.1
  let A₁ := R₁ * V
  let A₂ := R₂ * V
  have hA_Re : A₁ᵀ * A₁ - A₂ᵀ * A₂ = 1 := by
    have h1 : A₁ᵀ * A₁ = Vᵀ * (R₁ᵀ * R₁) * V := by simp [A₁, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : A₂ᵀ * A₂ = Vᵀ * (R₂ᵀ * R₂) * V := by simp [A₂, Matrix.transpose_mul, Matrix.mul_assoc]
    calc A₁ᵀ * A₁ - A₂ᵀ * A₂ = Vᵀ * (R₁ᵀ * R₁ - R₂ᵀ * R₂) * V := by rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
      _ = Vᵀ * 1 * V := by rw [hRe1]
      _ = 1 := by simp [hV_so3.1]
  have hA_Im : A₁ᵀ * A₂ + A₂ᵀ * A₁ = 0 := by
    have h1 : A₁ᵀ * A₂ = Vᵀ * (R₁ᵀ * R₂) * V := by simp [A₁, A₂, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : A₂ᵀ * A₁ = Vᵀ * (R₂ᵀ * R₁) * V := by simp [A₁, A₂, Matrix.transpose_mul, Matrix.mul_assoc]
    calc A₁ᵀ * A₂ + A₂ᵀ * A₁ = Vᵀ * (R₁ᵀ * R₂ + R₂ᵀ * R₁) * V := by rw [h1, h2, Matrix.mul_add, Matrix.add_mul]
      _ = Vᵀ * 0 * V := by rw [hIm1]
      _ = 0 := by simp
  have hA_Re2 : A₁ * A₁ᵀ - A₂ * A₂ᵀ = 1 := by
    have h1 : A₁ * A₁ᵀ = R₁ * (V * Vᵀ) * R₁ᵀ := by simp [A₁, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : A₂ * A₂ᵀ = R₂ * (V * Vᵀ) * R₂ᵀ := by simp [A₂, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, hV_comm, Matrix.mul_one, Matrix.mul_one, hRe2]
  have hVe0 : V *ᵥ ![1, 0, 0] = e0 := (cols3_mulVec_single e0 e1 e2).1
  have hA1T_d0 : A₁ᵀ *ᵥ (A₂ *ᵥ ![1, 0, 0]) = 0 := by
    have : A₁ᵀ *ᵥ (A₂ *ᵥ ![1, 0, 0]) = (Vᵀ *ᵥ (K *ᵥ (V *ᵥ ![1, 0, 0]))) := by
      simp [A₁, A₂, K, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [this, hVe0, hK_e0, Matrix.mulVec_zero]
  have hMV : A₁.map Complex.ofReal + Complex.I • A₂.map Complex.ofReal = M * V.map Complex.ofReal := by
    ext i j
    simp [M, A₁, A₂, Matrix.mul_apply, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    congr 1; ext k; ring
  have hDetA : (A₁.map Complex.ofReal + Complex.I • A₂.map Complex.ofReal).det = 1 := by
    rw [hMV, Matrix.det_mul, hDet]
    have hVd : (V.map Complex.ofReal).det = 1 := by
      change ((Complex.ofRealHom.mapMatrix) V).det = 1
      rw [← RingHom.map_det, hV_so3.2, map_one]
    rw [hVd, mul_one]
  rcases o3_columns_step A₁ A₂ hA_Re hA_Im hA_Re2 hA1T_d0 hDetA with
    ⟨c, s, u, Q0, hc, hcs, hu, hQ0o, hQ0d, hA1, hA2⟩
  let Q := Q0 * Vᵀ
  refine ⟨c, s, u, Q, hc, hcs, hu, ?_, ?_, ?_, ?_⟩
  · calc Qᵀ * Q = V * (Q0ᵀ * Q0) * Vᵀ := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hQ0o, Matrix.mul_one]
      _ = 1 := hV_comm
  · rw [show Q = Q0 * Vᵀ from rfl, Matrix.det_mul, Matrix.det_transpose, hQ0d, hV_so3.2, mul_one]
  · calc R₁ = R₁ * (V * Vᵀ) := by rw [hV_comm, Matrix.mul_one]
      _ = A₁ * Vᵀ := by simp [A₁, Matrix.mul_assoc]
      _ = c • ((1 - (1 - c⁻¹) • Matrix.vecMulVec u u) * Q) := by rw [hA1]; simp [Q, Matrix.mul_assoc]
  · calc R₂ = R₂ * (V * Vᵀ) := by rw [hV_comm, Matrix.mul_one]
      _ = A₂ * Vᵀ := by simp [A₂, Matrix.mul_assoc]
      _ = s • (skew3 u * Q) := by rw [hA2]; simp [Q, Matrix.mul_assoc]
/-! ### Part 3: Unit Quaternion Extraction for SO(3) -/
noncomputable def Q_hom (q : Fin 4 -> RR) : Matrix (Fin 3) (Fin 3) RR :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2);
     2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1);
     2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]
lemma Q_hom_neg (q : Fin 4 -> RR) : Q_hom (-q) = Q_hom q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q_hom] <;> ring
private lemma so3_quad_identities (Q : Matrix (Fin 3) (Fin 3) RR) (hO : Qᵀ * Q = 1) (hD : Q.det = 1) :
    let w4 := 1 + Q 0 0 + Q 1 1 + Q 2 2
    let x4 := 1 + Q 0 0 - Q 1 1 - Q 2 2
    let y4 := 1 - Q 0 0 + Q 1 1 - Q 2 2
    let z4 := 1 - Q 0 0 - Q 1 1 + Q 2 2
    let A01 := Q 2 1 - Q 1 2
    let A02 := Q 0 2 - Q 2 0
    let A03 := Q 1 0 - Q 0 1
    let A12 := Q 0 1 + Q 1 0
    let A13 := Q 2 0 + Q 0 2
    let A23 := Q 1 2 + Q 2 1
    (w4 * x4 = A01 ^ 2 /\ w4 * y4 = A02 ^ 2 /\ w4 * z4 = A03 ^ 2 ∧
     x4 * y4 = A12 ^ 2 /\ x4 * z4 = A13 ^ 2 /\ y4 * z4 = A23 ^ 2) ∧
    (A01 * A02 = w4 * A12 /\ A01 * A03 = w4 * A13 /\ A02 * A03 = w4 * A23 ∧
     A01 * A12 = x4 * A02 /\ A01 * A13 = x4 * A03 /\ A12 * A13 = x4 * A23 ∧
     A02 * A12 = y4 * A01 /\ A02 * A23 = y4 * A03 /\ A12 * A23 = y4 * A13 ∧
     A03 * A13 = z4 * A01 /\ A03 * A23 = z4 * A02 /\ A13 * A23 = z4 * A12) := by
  intro w4 x4 y4 z4 A01 A02 A03 A12 A13 A23
  have hO' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hO
  have hadj : Q.adjugate = Qᵀ := by
    calc Q.adjugate = (Qᵀ * Q) * Q.adjugate := by rw [hO, Matrix.one_mul]
      _ = Qᵀ * (Q * Q.adjugate) := Matrix.mul_assoc _ _ _
      _ = Qᵀ * (Q.det • 1) := by rw [Matrix.mul_adjugate]
      _ = Qᵀ := by rw [hD, one_smul, Matrix.mul_one]
  have hc00 : Q 0 0 ^ 2 + Q 1 0 ^ 2 + Q 2 0 ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 0) hO
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hc11 : Q 0 1 ^ 2 + Q 1 1 ^ 2 + Q 2 1 ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 1 1) hO
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hc22 : Q 0 2 ^ 2 + Q 1 2 ^ 2 + Q 2 2 ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 2 2) hO
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hr00 : Q 0 0 ^ 2 + Q 0 1 ^ 2 + Q 0 2 ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 0) hO'
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hr11 : Q 1 0 ^ 2 + Q 1 1 ^ 2 + Q 1 2 ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 1 1) hO'
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hr22 : Q 2 0 ^ 2 + Q 2 1 ^ 2 + Q 2 2 ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 2 2) hO'
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hc01 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 + Q 2 0 * Q 2 1 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 1) hO
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hc02 : Q 0 0 * Q 0 2 + Q 1 0 * Q 1 2 + Q 2 0 * Q 2 2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 2) hO
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hc12 : Q 0 1 * Q 0 2 + Q 1 1 * Q 1 2 + Q 2 1 * Q 2 2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 1 2) hO
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hr01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 + Q 0 2 * Q 1 2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 1) hO'
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hr02 : Q 0 0 * Q 2 0 + Q 0 1 * Q 2 1 + Q 0 2 * Q 2 2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 0 2) hO'
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hr12 : Q 1 0 * Q 2 0 + Q 1 1 * Q 2 1 + Q 1 2 * Q 2 2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) RR => X 1 2) hO'
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hcof : ∀ i j : Fin 3, Q.adjugate i j = Q j i := fun i j => by rw [hadj]; rfl
  have cof00 : Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 = Q 0 0 := by
    have h := hcof 0 0; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof11 : Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0 = Q 1 1 := by
    have h := hcof 1 1; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof22 : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = Q 2 2 := by
    have h := hcof 2 2; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof01 : Q 1 2 * Q 2 0 - Q 1 0 * Q 2 2 = Q 0 1 := by
    have h := hcof 1 0; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof10 : Q 0 2 * Q 2 1 - Q 0 1 * Q 2 2 = Q 1 0 := by
    have h := hcof 0 1; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof02 : Q 1 0 * Q 2 1 - Q 1 1 * Q 2 0 = Q 0 2 := by
    have h := hcof 2 0; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof20 : Q 0 1 * Q 1 2 - Q 0 2 * Q 1 1 = Q 2 0 := by
    have h := hcof 0 2; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof12 : Q 0 1 * Q 2 0 - Q 0 0 * Q 2 1 = Q 1 2 := by
    have h := hcof 2 1; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof21 : Q 0 2 * Q 1 0 - Q 0 0 * Q 1 2 = Q 2 1 := by
    have h := hcof 1 2; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have hs1 : 1 + Q 0 0 ^ 2 - Q 1 1 ^ 2 - Q 2 2 ^ 2 = Q 1 2 ^ 2 + Q 2 1 ^ 2 := by linarith [hr11, hc00, hr22]
  have hs2 : 1 + Q 1 1 ^ 2 - Q 0 0 ^ 2 - Q 2 2 ^ 2 = Q 0 2 ^ 2 + Q 2 0 ^ 2 := by linarith [hr00, hc11, hr22]
  have hs3 : 1 + Q 2 2 ^ 2 - Q 0 0 ^ 2 - Q 1 1 ^ 2 = Q 0 1 ^ 2 + Q 1 0 ^ 2 := by linarith [hr00, hc22, hr11]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [w4, x4, A01]; linear_combination hs1 - 2 * cof00
  · dsimp [w4, y4, A02]; linear_combination hs2 - 2 * cof11
  · dsimp [w4, z4, A03]; linear_combination hs3 - 2 * cof22
  · dsimp [x4, y4, A12]; linear_combination hs3 + 2 * cof22
  · dsimp [x4, z4, A13]; linear_combination hs2 + 2 * cof11
  · dsimp [y4, z4, A23]; linear_combination hs1 + 2 * cof00
  · dsimp [w4, A01, A02, A12]; linear_combination cof01 + cof10 - hc01 - hr01
  · dsimp [w4, A01, A03, A13]; linear_combination cof02 + cof20 - hc02 - hr02
  · dsimp [w4, A02, A03, A23]; linear_combination cof21 + cof12 - hc12 - hr12
  · dsimp [x4, A01, A12, A02]; linear_combination cof02 - cof20 - hc02 + hr02
  · dsimp [x4, A01, A13, A03]; linear_combination -cof01 + cof10 + hc01 - hr01
  · dsimp [x4, A12, A13, A23]; linear_combination cof12 + cof21 + hc12 + hr12
  · dsimp [y4, A02, A12, A01]; linear_combination -cof12 + cof21 + hc12 - hr12
  · dsimp [y4, A02, A23, A03]; linear_combination -cof01 + cof10 - hc01 + hr01
  · dsimp [y4, A12, A23, A13]; linear_combination cof02 + cof20 + hc02 + hr02
  · dsimp [z4, A03, A13, A01]; linear_combination -cof12 + cof21 - hc12 + hr12
  · dsimp [z4, A03, A23, A02]; linear_combination cof02 - cof20 + hc02 - hr02
  · dsimp [z4, A13, A23, A12]; linear_combination cof01 + cof10 + hc01 + hr01
private lemma q_from_quads (Q : Matrix (Fin 3) (Fin 3) RR) (q : Fin 4 -> RR)
    (hw : 4 * q 0 ^ 2 = 1 + Q 0 0 + Q 1 1 + Q 2 2)
    (hx : 4 * q 1 ^ 2 = 1 + Q 0 0 - Q 1 1 - Q 2 2)
    (hy : 4 * q 2 ^ 2 = 1 - Q 0 0 + Q 1 1 - Q 2 2)
    (hz : 4 * q 3 ^ 2 = 1 - Q 0 0 - Q 1 1 + Q 2 2)
    (h01 : 4 * q 0 * q 1 = Q 2 1 - Q 1 2)
    (h02 : 4 * q 0 * q 2 = Q 0 2 - Q 2 0)
    (h03 : 4 * q 0 * q 3 = Q 1 0 - Q 0 1)
    (h12 : 4 * q 1 * q 2 = Q 0 1 + Q 1 0)
    (h13 : 4 * q 1 * q 3 = Q 2 0 + Q 0 2)
    (h23 : 4 * q 2 * q 3 = Q 1 2 + Q 2 1) :
    q ⬝ᵥ q = 1 /\ Q_hom q = Q := by
  constructor
  · simp only [dotProduct, Fin.sum_univ_four]; linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q_hom] <;> linarith
private lemma sq_div4 {a b c d : RR} (hc : c ≠ 0) (hb : b ≠ 0) (hc2 : 4 * c ^ 2 = b) (hab : b * a = d ^ 2) :
    4 * (d / (4 * c)) ^ 2 = a := by
  have h0 : 4 * (d / (4 * c)) ^ 2 = d ^ 2 / (4 * c ^ 2) := by field_simp [hc]
  rw [h0, ← hab, hc2, mul_div_cancel_left₀ _ hb]
private lemma mul_div4 {b c d1 d2 e : RR} (hc : c ≠ 0) (hb : b ≠ 0) (hc2 : 4 * c ^ 2 = b) (hd : d1 * d2 = b * e) :
    4 * (d1 / (4 * c)) * (d2 / (4 * c)) = e := by
  have h0 : 4 * (d1 / (4 * c)) * (d2 / (4 * c)) = (d1 * d2) / (4 * c ^ 2) := by field_simp [hc]
  rw [h0, hd, hc2, mul_div_cancel_left₀ _ hb]
lemma so3_exists_quat (Q : Matrix (Fin 3) (Fin 3) RR) (hO : Qᵀ * Q = 1) (hD : Q.det = 1) :
    ∃ q : Fin 4 -> RR, 0 <= q 0 /\ q ⬝ᵥ q = 1 /\ Q_hom q = Q := by
  have hQ := so3_quad_identities Q hO hD
  set w4 := 1 + Q 0 0 + Q 1 1 + Q 2 2
  set x4 := 1 + Q 0 0 - Q 1 1 - Q 2 2
  set y4 := 1 - Q 0 0 + Q 1 1 - Q 2 2
  set z4 := 1 - Q 0 0 - Q 1 1 + Q 2 2
  set A01 := Q 2 1 - Q 1 2; set A02 := Q 0 2 - Q 2 0; set A03 := Q 1 0 - Q 0 1
  set A12 := Q 0 1 + Q 1 0; set A13 := Q 2 0 + Q 0 2; set A23 := Q 1 2 + Q 2 1
  rcases hQ with ⟨⟨sq01, sq02, sq03, sq12, sq13, sq23⟩,
    ⟨tpw12, tpw13, tpw23, tpx02, tpx03, tpx23, tpy01, tpy03, tpy13, tpz01, tpz02, tpz12⟩⟩
  have hsum : w4 + x4 + y4 + z4 = 4 := by dsimp [w4, x4, y4, z4]; ring
  have hchoose : 1 <= w4 \/ 1 <= x4 \/ 1 <= y4 \/ 1 <= z4 := by by_contra! h; linarith
  have orient : ∀ q : Fin 4 -> RR, (q ⬝ᵥ q = 1 /\ Q_hom q = Q) →
      ∃ q' : Fin 4 -> RR, 0 <= q' 0 /\ q' ⬝ᵥ q' = 1 /\ Q_hom q' = Q := by
    rintro q ⟨hn, hqm⟩
    by_cases h0 : 0 <= q 0
    · exact ⟨q, h0, hn, hqm⟩
    · refine ⟨-q, by simp; linarith, ?_, by rw [Q_hom_neg, hqm]⟩
      simpa [dotProduct, Fin.sum_univ_four] using hn
  rcases hchoose with hw | hx | hy | hz
  · let w := Real.sqrt (w4 / 4)
    have hw2 : 4 * w ^ 2 = w4 := by
      have := Real.sq_sqrt (by linarith : 0 <= w4 / 4)
      dsimp [w]; linarith
    have hwpos : 0 < w := Real.sqrt_pos.mpr (by linarith)
    have hwne : w ≠ 0 := ne_of_gt hwpos
    have hw4ne : w4 ≠ 0 := by linarith
    let q : Fin 4 -> RR := ![w, A01 / (4 * w), A02 / (4 * w), A03 / (4 * w)]
    refine ⟨q, le_of_lt hwpos, ?_⟩
    apply q_from_quads Q q
    · exact hw2
    · exact sq_div4 hwne hw4ne hw2 sq01
    · exact sq_div4 hwne hw4ne hw2 sq02
    · exact sq_div4 hwne hw4ne hw2 sq03
    · dsimp [q, A01]; field_simp [hwne]
    · dsimp [q, A02]; field_simp [hwne]
    · dsimp [q, A03]; field_simp [hwne]
    · exact mul_div4 hwne hw4ne hw2 tpw12
    · exact mul_div4 hwne hw4ne hw2 tpw13
    · exact mul_div4 hwne hw4ne hw2 tpw23
  · let x := Real.sqrt (x4 / 4)
    have hx2 : 4 * x ^ 2 = x4 := by
      have := Real.sq_sqrt (by linarith : 0 <= x4 / 4)
      dsimp [x]; linarith
    have hxne : x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hx4ne : x4 ≠ 0 := by linarith
    let q : Fin 4 -> RR := ![A01 / (4 * x), x, A12 / (4 * x), A13 / (4 * x)]
    apply orient q
    apply q_from_quads Q q
    · exact sq_div4 hxne hx4ne hx2 (by linarith [sq01])
    · exact hx2
    · exact sq_div4 hxne hx4ne hx2 sq12
    · exact sq_div4 hxne hx4ne hx2 sq13
    · dsimp [q, A01]; field_simp [hxne]
    · exact mul_div4 hxne hx4ne hx2 tpx02
    · exact mul_div4 hxne hx4ne hx2 tpx03
    · dsimp [q, A12]; field_simp [hxne]
    · dsimp [q, A13]; field_simp [hxne]
    · exact mul_div4 hxne hx4ne hx2 tpx23
  · let y := Real.sqrt (y4 / 4)
    have hy2 : 4 * y ^ 2 = y4 := by
      have := Real.sq_sqrt (by linarith : 0 <= y4 / 4)
      dsimp [y]; linarith
    have hyne : y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hy4ne : y4 ≠ 0 := by linarith
    let q : Fin 4 -> RR := ![A02 / (4 * y), A12 / (4 * y), y, A23 / (4 * y)]
    apply orient q
    apply q_from_quads Q q
    · exact sq_div4 hyne hy4ne hy2 (by linarith [sq02])
    · exact sq_div4 hyne hy4ne hy2 (by linarith [sq12])
    · exact hy2
    · exact sq_div4 hyne hy4ne hy2 sq23
    · exact mul_div4 hyne hy4ne hy2 tpy01
    · dsimp [q, A02]; field_simp [hyne]
    · exact mul_div4 hyne hy4ne hy2 tpy03
    · dsimp [q, A12]; field_simp [hyne]
    · exact mul_div4 hyne hy4ne hy2 tpy13
    · dsimp [q, A23]; field_simp [hyne]
  · let z := Real.sqrt (z4 / 4)
    have hz2 : 4 * z ^ 2 = z4 := by
      have := Real.sq_sqrt (by linarith : 0 <= z4 / 4)
      dsimp [z]; linarith
    have hzne : z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hz4ne : z4 ≠ 0 := by linarith
    let q : Fin 4 -> RR := ![A03 / (4 * z), A13 / (4 * z), A23 / (4 * z), z]
    apply orient q
    apply q_from_quads Q q
    · exact sq_div4 hzne hz4ne hz2 (by linarith [sq03])
    · exact sq_div4 hzne hz4ne hz2 (by linarith [sq13])
    · exact sq_div4 hzne hz4ne hz2 (by linarith [sq23])
    · exact hz2
    · exact mul_div4 hzne hz4ne hz2 tpz01
    · exact mul_div4 hzne hz4ne hz2 tpz02
    · dsimp [q, A03]; field_simp [hzne]
    · exact mul_div4 hzne hz4ne hz2 tpz12
    · dsimp [q, A13]; field_simp [hzne]
    · dsimp [q, A23]; field_simp [hzne]
/-! ### Part 4: Q(√5) Arithmetic, Icosahedron Data, I_60 Symmetry, Schwarz Cone, A_4 Reduction -/
structure Q5 where
  a : Int
  b : Int
deriving DecidableEq, Inhabited
def Q5.add (x y : Q5) : Q5 := ⟨x.a + y.a, x.b + y.b⟩
def Q5.sub (x y : Q5) : Q5 := ⟨x.a - y.a, x.b - y.b⟩
def Q5.neg (x : Q5) : Q5 := ⟨-x.a, -x.b⟩
def Q5.mul (x y : Q5) : Q5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def Q5.conj (x : Q5) : Q5 := ⟨x.a, -x.b⟩
def Q5.smulZ (k : Int) (x : Q5) : Q5 := ⟨k * x.a, k * x.b⟩
noncomputable def Q5.toReal (x : Q5) : RR := (x.a : RR) + (x.b : RR) * Real.sqrt 5
noncomputable def Q5.toConjReal (x : Q5) : RR := (x.a : RR) - (x.b : RR) * Real.sqrt 5
lemma Q5.toReal_add (x y : Q5) : (x.add y).toReal = x.toReal + y.toReal := by
  simp [Q5.add, Q5.toReal]; ring
lemma Q5.toReal_sub (x y : Q5) : (x.sub y).toReal = x.toReal - y.toReal := by
  simp [Q5.sub, Q5.toReal]; ring
lemma Q5.toReal_neg (x : Q5) : x.neg.toReal = -x.toReal := by
  simp [Q5.neg, Q5.toReal]; ring
lemma Q5.toReal_mul (x y : Q5) : (x.mul y).toReal = x.toReal * y.toReal := by
  simp only [Q5.mul, Q5.toReal]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
lemma Q5.toConjReal_eq_toReal_conj (x : Q5) : x.toConjReal = x.conj.toReal := by
  simp [Q5.toConjReal, Q5.conj, Q5.toReal]; ring
lemma Q5.toConjReal_eq_sigma (σ : ℂ ≃+* ℂ)
    (hσ5 : σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ)) (hσq : ∀ q : ℚ, σ q = q) (x : Q5) :
    (x.toConjReal : ℂ) = σ (x.toReal : ℂ) := by
  simp only [Q5.toConjReal, Q5.toReal]
  push_cast
  have ha : (x.a : ℂ) = ((x.a : ℚ) : ℂ) := by push_cast; rfl
  have hb : (x.b : ℂ) = ((x.b : ℚ) : ℂ) := by push_cast; rfl
  rw [ha, hb, map_add, map_mul, hσq, hσq, hσ5]
  ring
def Q5.matMul (A B : Matrix (Fin 3) (Fin 3) Q5) : Matrix (Fin 3) (Fin 3) Q5 :=
  Matrix.of fun i j => (A i 0).mul (B 0 j) |>.add ((A i 1).mul (B 1 j)) |>.add ((A i 2).mul (B 2 j))
def Q5.matT (A : Matrix (Fin 3) (Fin 3) Q5) : Matrix (Fin 3) (Fin 3) Q5 :=
  Matrix.of fun i j => A j i
def Q5.matMulVec (A : Matrix (Fin 3) (Fin 3) Q5) (v : Fin 3 -> Q5) : Fin 3 -> Q5 :=
  fun i => (A i 0).mul (v 0) |>.add ((A i 1).mul (v 1)) |>.add ((A i 2).mul (v 2))
def Q5.dot3 (u v : Fin 3 -> Q5) : Q5 :=
  (u 0).mul (v 0) |>.add ((u 1).mul (v 1)) |>.add ((u 2).mul (v 2))
lemma Q5.toReal_dot3 (u v : Fin 3 -> Q5) :
    (Q5.dot3 u v).toReal = (fun i => (u i).toReal) ⬝ᵥ (fun i => (v i).toReal) := by
  simp [Q5.dot3, dotProduct, Fin.sum_univ_three, Q5.toReal_add, Q5.toReal_mul]
def verts_2 : Fin 12 -> Fin 3 -> Q5
|0=>![⟨0,0⟩,⟨2,0⟩,⟨1,1⟩]
|1=>![⟨2,0⟩,⟨1,1⟩,⟨0,0⟩]
|2=>![⟨1,1⟩,⟨0,0⟩,⟨2,0⟩]
|3=>![⟨0,0⟩,⟨2,0⟩,⟨-1,-1⟩]
|4=>![⟨2,0⟩,⟨-1,-1⟩,⟨0,0⟩]
|5=>![⟨-1,-1⟩,⟨0,0⟩,⟨2,0⟩]
|6=>![⟨0,0⟩,⟨-2,0⟩,⟨1,1⟩]
|7=>![⟨-2,0⟩,⟨1,1⟩,⟨0,0⟩]
|8=>![⟨1,1⟩,⟨0,0⟩,⟨-2,0⟩]
|9=>![⟨0,0⟩,⟨-2,0⟩,⟨-1,-1⟩]
|10=>![⟨-2,0⟩,⟨-1,-1⟩,⟨0,0⟩]
|11=>![⟨-1,-1⟩,⟨0,0⟩,⟨-2,0⟩]
def anti_idx : Fin 12 -> Fin 12
  | 0 => 9 | 1 => 10 | 2 => 11 | 3 => 6 | 4 => 7 | 5 => 8
  | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 0 | 10 => 1 | 11 => 2
def F_verts : Fin 10 -> Fin 3 -> Fin 12
|0=>![0,1,2]|1=>![0,1,7]|2=>![0,2,6]|3=>![0,5,6]|4=>![0,5,7]
|5=>![1,2,8]|6=>![1,3,7]|7=>![1,3,8]|8=>![2,4,6]|9=>![2,4,8]
def u_2 : Fin 10 -> Fin 3 -> Q5
  | 0 => ![⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩]
  | 1 => ![⟨0,0⟩, ⟨1,1⟩, ⟨-1,1⟩]
  | 2 => ![⟨-1,1⟩, ⟨0,0⟩, ⟨1,1⟩]
  | 3 => ![⟨1,-1⟩, ⟨0,0⟩, ⟨1,1⟩]
  | 4 => ![⟨-2,0⟩, ⟨2,0⟩, ⟨2,0⟩]
  | 5 => ![⟨1,1⟩, ⟨-1,1⟩, ⟨0,0⟩]
  | 6 => ![⟨0,0⟩, ⟨1,1⟩, ⟨1,-1⟩]
  | 7 => ![⟨2,0⟩, ⟨2,0⟩, ⟨-2,0⟩]
  | 8 => ![⟨2,0⟩, ⟨-2,0⟩, ⟨2,0⟩]
  | 9 => ![⟨1,1⟩, ⟨1,-1⟩, ⟨0,0⟩]
def su_2 (f : Fin 10) (i : Fin 3) : Q5 := (u_2 f i).conj
noncomputable def V12_pt (k : Fin 12) : OMA.S_mo_452847.Point :=
  WithLp.toLp 2 fun i => (verts_2 k i).toReal / 2
noncomputable def V12_vec (k : Fin 12) : Fin 3 -> RR := fun i => (verts_2 k i).toReal / 2
noncomputable def F_point (f : Fin 10) (v : Fin 3) : OMA.S_mo_452847.Point := V12_pt (F_verts f v)
noncomputable def F_vec (f : Fin 10) (v : Fin 3) : Fin 3 -> RR := V12_vec (F_verts f v)
noncomputable def U_face (f : Fin 10) : Fin 3 -> RR := fun i => (u_2 f i).toReal / 2
noncomputable def SU_face (f : Fin 10) : Fin 3 -> RR := fun i => (su_2 f i).toReal / 2
lemma V12_mem_vertices (k : Fin 12) : V12_pt k ∈ OMA.S_mo_452847.vertices := by
  dsimp [OMA.S_mo_452847.vertices]
  fin_cases k
  · refine ⟨1, (1 + Real.sqrt 5) / 2, Or.inl rfl, Or.inl rfl, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨1, (1 + Real.sqrt 5) / 2, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨1, (1 + Real.sqrt 5) / 2, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨1, -((1 + Real.sqrt 5) / 2), Or.inl rfl, Or.inr rfl, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨1, -((1 + Real.sqrt 5) / 2), Or.inl rfl, Or.inr rfl, Or.inr (Or.inl ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨1, -((1 + Real.sqrt 5) / 2), Or.inl rfl, Or.inr rfl, Or.inr (Or.inr ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨-1, (1 + Real.sqrt 5) / 2, Or.inr rfl, Or.inl rfl, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨-1, (1 + Real.sqrt 5) / 2, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨-1, (1 + Real.sqrt 5) / 2, Or.inr rfl, Or.inl rfl, Or.inr (Or.inr ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨-1, -((1 + Real.sqrt 5) / 2), Or.inr rfl, Or.inr rfl, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨-1, -((1 + Real.sqrt 5) / 2), Or.inr rfl, Or.inr rfl, Or.inr (Or.inl ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
  · refine ⟨-1, -((1 + Real.sqrt 5) / 2), Or.inr rfl, Or.inr rfl, Or.inr (Or.inr ?_)⟩
    ext i; fin_cases i <;> simp [V12_pt, verts_2, Q5.toReal] <;> ring
lemma F_point_mem_vertices (f : Fin 10) (v : Fin 3) : F_point f v ∈ OMA.S_mo_452847.vertices :=
  V12_mem_vertices (F_verts f v)
lemma anti_dot_check : ∀ k : Fin 12, ∀ i : Fin 3, (verts_2 (anti_idx k) i).add (verts_2 k i) = ⟨0, 0⟩ := by
  decide
lemma V12_pt_anti (k : Fin 12) : V12_pt (anti_idx k) = -V12_pt k := by
  ext i
  have h : (verts_2 (anti_idx k) i).toReal + (verts_2 k i).toReal = 0 := by
    have h0 := congrArg Q5.toReal (anti_dot_check k i)
    rw [Q5.toReal_add] at h0
    have hz : (⟨0, 0⟩ : Q5).toReal = 0 := by simp [Q5.toReal]
    linarith
  change (verts_2 (anti_idx k) i).toReal / 2 = -((verts_2 k i).toReal / 2)
  linarith
lemma F_verts_dist_q5 : ∀ f : Fin 10, ∀ v1 v2 : Fin 3, v1 ≠ v2 →
    Q5.dot3 (fun i => (verts_2 (F_verts f v1) i).sub (verts_2 (F_verts f v2) i))
            (fun i => (verts_2 (F_verts f v1) i).sub (verts_2 (F_verts f v2) i)) = ⟨16, 0⟩ := by
  decide
lemma F_point_dist (f : Fin 10) (v1 v2 : Fin 3) (hne : v1 ≠ v2) :
    dist (F_point f v1) (F_point f v2) = 2 := by
  have hd : Q5.dot3 (fun i => (verts_2 (F_verts f v1) i).sub (verts_2 (F_verts f v2) i))
                    (fun i => (verts_2 (F_verts f v1) i).sub (verts_2 (F_verts f v2) i)) = ⟨16, 0⟩ :=
    F_verts_dist_q5 f v1 v2 hne
  have h1 := congrArg Q5.toReal hd
  rw [Q5.toReal_dot3] at h1
  simp_rw [Q5.toReal_sub] at h1
  have h16 : (⟨16, 0⟩ : Q5).toReal = 16 := by simp [Q5.toReal]
  rw [h16] at h1
  have hsq : dist (F_point f v1) (F_point f v2) ^ 2 = 4 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [F_point, V12_pt, Real.dist_eq, sq_abs, Fin.sum_univ_three]
    simp only [dotProduct, Fin.sum_univ_three] at h1
    change (((verts_2 (F_verts f v1) 0).toReal / 2 - (verts_2 (F_verts f v2) 0).toReal / 2) ^ 2 +
            ((verts_2 (F_verts f v1) 1).toReal / 2 - (verts_2 (F_verts f v2) 1).toReal / 2) ^ 2 +
            ((verts_2 (F_verts f v1) 2).toReal / 2 - (verts_2 (F_verts f v2) 2).toReal / 2) ^ 2) = 4
    linarith
  have hnn : 0 <= dist (F_point f v1) (F_point f v2) := dist_nonneg
  nlinarith
lemma U_dot_F_q5 : ∀ f : Fin 10, ∀ v : Fin 3, Q5.dot3 (u_2 f) (verts_2 (F_verts f v)) = ⟨6, 2⟩ := by
  decide
lemma U_dot_F_vec (f : Fin 10) (v : Fin 3) :
    U_face f ⬝ᵥ F_vec f v = ((1 + Real.sqrt 5) / 2) ^ 2 := by
  have hd := congrArg Q5.toReal (U_dot_F_q5 f v)
  rw [Q5.toReal_dot3] at hd
  have h4 : 4 * (U_face f ⬝ᵥ F_vec f v) = (fun i => (u_2 f i).toReal) ⬝ᵥ (fun i => (verts_2 (F_verts f v) i).toReal) := by
    simp only [U_face, F_vec, V12_vec, dotProduct, Fin.sum_univ_three]; ring
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : ((⟨6, 2⟩ : Q5).toReal) = 6 + 2 * Real.sqrt 5 := by simp [Q5.toReal]
  nlinarith
lemma U_dot_conv (f : Fin 10) (y : Fin 3 -> RR)
    (hy : (WithLp.toLp 2 y) ∈ convexHull RR (Set.range (F_point f))) :
    U_face f ⬝ᵥ y = ((1 + Real.sqrt 5) / 2) ^ 2 := by
  let S : Set OMA.S_mo_452847.Point := {p | (fun i => p i) ⬝ᵥ U_face f = ((1 + Real.sqrt 5) / 2) ^ 2}
  have hconv : Convex RR S := by
    intro a ha b hb x y hx hy hxy
    simp only [S, Set.mem_setOf_eq] at ha hb ⊢
    simp only [dotProduct, Fin.sum_univ_three] at ha hb ⊢
    change (x * a 0 + y * b 0) * U_face f 0 + (x * a 1 + y * b 1) * U_face f 1 + (x * a 2 + y * b 2) * U_face f 2 =
      ((1 + Real.sqrt 5) / 2) ^ 2
    linear_combination x * ha + y * hb + ((1 + Real.sqrt 5) / 2) ^ 2 * hxy
  have hsub : Set.range (F_point f) ⊆ S := by
    rintro p ⟨v, rfl⟩
    simp only [S, Set.mem_setOf_eq, dotProduct_comm _ (U_face f)]
    exact U_dot_F_vec f v
  have hmem : WithLp.toLp 2 y ∈ S := convexHull_min hsub hconv hy
  simpa only [S, Set.mem_setOf_eq, dotProduct_comm _ (U_face f)] using hmem
lemma SU_norm_sq_q5 : ∀ f : Fin 10, Q5.dot3 (su_2 f) (su_2 f) = ⟨12, 0⟩ := by decide
lemma V12_norm_sq_q5 : ∀ k : Fin 12, Q5.dot3 (verts_2 k) (verts_2 k) = ⟨10, 2⟩ := by decide
lemma SU_norm_sq (f : Fin 10) : SU_face f ⬝ᵥ SU_face f = 3 := by
  have hd := congrArg Q5.toReal (SU_norm_sq_q5 f)
  rw [Q5.toReal_dot3] at hd
  have hs : (⟨12, 0⟩ : Q5).toReal = 12 := by simp [Q5.toReal]
  have h4 : 4 * (SU_face f ⬝ᵥ SU_face f) = (fun i => (su_2 f i).toReal) ⬝ᵥ (fun i => (su_2 f i).toReal) := by
    simp only [SU_face, dotProduct, Fin.sum_univ_three]; ring
  linarith
lemma V12_norm_sq (k : Fin 12) : V12_vec k ⬝ᵥ V12_vec k = 2 + (1 + Real.sqrt 5) / 2 := by
  have hd := congrArg Q5.toReal (V12_norm_sq_q5 k)
  rw [Q5.toReal_dot3] at hd
  have hs : (⟨10, 2⟩ : Q5).toReal = 10 + 2 * Real.sqrt 5 := by simp [Q5.toReal]
  have h4 : 4 * (V12_vec k ⬝ᵥ V12_vec k) = (fun i => (verts_2 k i).toReal) ⬝ᵥ (fun i => (verts_2 k i).toReal) := by
    simp only [V12_vec, dotProduct, Fin.sum_univ_three]; ring
  linarith
lemma dot_le_sqrt_norm {n : ℕ} (a b : Fin n -> RR) :
    (a ⬝ᵥ b) ^ 2 <= (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have h : ∀ t : RR, 0 <= (t • a - b) ⬝ᵥ (t • a - b) := fun t => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases ha : a ⬝ᵥ a = 0
  · have ha0 : a = 0 := dot_self_eq_zero a ha
    simp [ha0]
  · have hapos : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)) (Ne.symm ha)
    have hq := h ((a ⬝ᵥ b) / (a ⬝ᵥ a))
    have hexp : ((((a ⬝ᵥ b) / (a ⬝ᵥ a)) • a - b) ⬝ᵥ (((a ⬝ᵥ b) / (a ⬝ᵥ a)) • a - b)) =
        ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) / (a ⬝ᵥ a) := by
      simp_rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm b a]
      field_simp [ne_of_gt hapos]; ring
    rw [hexp, le_div_iff₀ hapos, zero_mul] at hq
    linarith
lemma convexHull_norm_le (f : Fin 10) (y : Fin 3 -> RR)
    (hy : WithLp.toLp 2 y ∈ convexHull RR (Set.range (F_point f))) :
    y ⬝ᵥ y <= 2 + (1 + Real.sqrt 5) / 2 := by
  let R := 2 + (1 + Real.sqrt 5) / 2
  let S : Set OMA.S_mo_452847.Point := {p | (fun i => p i) ⬝ᵥ (fun i => p i) <= R}
  have hconv : Convex RR S := by
    intro a ha b hb u v hu hv huv
    simp only [S, Set.mem_setOf_eq] at ha hb ⊢
    have hcs : ((fun i => a i) ⬝ᵥ (fun i => b i)) <= R := by
      have hsq := dot_le_sqrt_norm (fun i => a i) (fun i => b i)
      have ha0 : 0 <= (fun i => a i) ⬝ᵥ (fun i => a i) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hb0 : 0 <= (fun i => b i) ⬝ᵥ (fun i => b i) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hR : 0 <= R := by positivity
      nlinarith
    have hexp : (fun i => (u • a + v • b) i) ⬝ᵥ (fun i => (u • a + v • b) i) =
        u ^ 2 * ((fun i => a i) ⬝ᵥ (fun i => a i)) + 2 * u * v * ((fun i => a i) ⬝ᵥ (fun i => b i)) +
        v ^ 2 * ((fun i => b i) ⬝ᵥ (fun i => b i)) := by
      simp only [dotProduct, Fin.sum_univ_three]
      change (u * a 0 + v * b 0) * (u * a 0 + v * b 0) + (u * a 1 + v * b 1) * (u * a 1 + v * b 1) +
        (u * a 2 + v * b 2) * (u * a 2 + v * b 2) = _
      ring
    rw [hexp]
    have hl : (u + v) ^ 2 * R - (u ^ 2 * ((fun i => a i) ⬝ᵥ (fun i => a i)) +
        2 * u * v * ((fun i => a i) ⬝ᵥ (fun i => b i)) + v ^ 2 * ((fun i => b i) ⬝ᵥ (fun i => b i))) =
        u ^ 2 * (R - (fun i => a i) ⬝ᵥ (fun i => a i)) + 2 * u * v * (R - (fun i => a i) ⬝ᵥ (fun i => b i)) +
        v ^ 2 * (R - (fun i => b i) ⬝ᵥ (fun i => b i)) := by ring
    have hnn : 0 <= u ^ 2 * (R - (fun i => a i) ⬝ᵥ (fun i => a i)) +
        2 * u * v * (R - (fun i => a i) ⬝ᵥ (fun i => b i)) + v ^ 2 * (R - (fun i => b i) ⬝ᵥ (fun i => b i)) := by
      nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg hu hv]
    rw [huv, one_pow, one_mul] at hl
    linarith
  have hsub : Set.range (F_point f) ⊆ S := by
    rintro p ⟨v, rfl⟩
    simp only [S, Set.mem_setOf_eq]
    change V12_vec (F_verts f v) ⬝ᵥ V12_vec (F_verts f v) <= R
    exact le_of_eq (V12_norm_sq (F_verts f v))
  have hmem := convexHull_min hsub hconv hy
  simpa [S] using hmem
lemma C_im_bound_lemma (j k : Fin 10) (u yj yk : Fin 3 -> RR) (Q : Matrix (Fin 3) (Fin 3) RR)
    (hu : u ⬝ᵥ u = 1) (hQ : Qᵀ * Q = 1)
    (hyj : WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point j)))
    (hyk : WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point k))) :
    |(SU_face j ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ yj)) - (SU_face k ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ yk))| <= 8039 / 1220 := by
  have hQnorm : ∀ y : Fin 3 -> RR, (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := fun y => by
    rw [dot_mulVec_mulVec, hQ, Matrix.one_mulVec]
  have bnd1 : ∀ f : Fin 10, ∀ y : Fin 3 -> RR,
      WithLp.toLp 2 y ∈ convexHull RR (Set.range (F_point f)) →
      ((SU_face f ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y))) ^ 2 <= (8039 / 2440 : RR) ^ 2 := fun f y hy => by
    have h1 := dot_le_sqrt_norm (SU_face f) u
    rw [SU_norm_sq, hu, mul_one] at h1
    have h2 := dot_le_sqrt_norm u (Q *ᵥ y)
    rw [hu, one_mul, hQnorm] at h2
    have h3 := convexHull_norm_le f y hy
    have hprod : ((SU_face f ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y))) ^ 2 <= 3 * (2 + (1 + Real.sqrt 5) / 2) := by
      have : ((SU_face f ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y))) ^ 2 = (SU_face f ⬝ᵥ u) ^ 2 * (u ⬝ᵥ (Q *ᵥ y)) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (SU_face f ⬝ᵥ u), sq_nonneg (u ⬝ᵥ (Q *ᵥ y))]
    have hs5 : Real.sqrt 5 < 223607 / 100000 := by
      have : (Real.sqrt 5) ^ 2 < (223607 / 100000 : RR) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  have bnd_abs : ∀ f : Fin 10, ∀ y : Fin 3 -> RR,
      WithLp.toLp 2 y ∈ convexHull RR (Set.range (F_point f)) →
      |(SU_face f ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y))| <= 8039 / 2440 := fun f y hy =>
    abs_le.mpr (abs_le_of_sq_le_sq' (bnd1 f y hy) (by norm_num))
  have hj := bnd_abs j yj hyj
  have hk := bnd_abs k yk hyk
  rw [abs_le] at hj hk ⊢
  constructor <;> linarith
/-! ### Explicit 60-element I_60 group in Q5 (scale 4) -/
def G_ico_4 (i : Fin 60) : Matrix (Fin 3) (Fin 3) Q5 :=
match i.1 with
|0=>Matrix.of ![![⟨4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨4,0⟩]]
|1=>Matrix.of ![![⟨4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨-4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩]]
|2=>Matrix.of ![![⟨-4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩]]
|3=>Matrix.of ![![⟨-4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨-4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨4,0⟩]]
|4=>Matrix.of ![![⟨0,0⟩,⟨4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨4,0⟩],![⟨4,0⟩,⟨0,0⟩,⟨0,0⟩]]
|5=>Matrix.of ![![⟨0,0⟩,⟨4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩],![⟨-4,0⟩,⟨0,0⟩,⟨0,0⟩]]
|6=>Matrix.of ![![⟨0,0⟩,⟨-4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨4,0⟩],![⟨-4,0⟩,⟨0,0⟩,⟨0,0⟩]]
|7=>Matrix.of ![![⟨0,0⟩,⟨-4,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩],![⟨4,0⟩,⟨0,0⟩,⟨0,0⟩]]
|8=>Matrix.of ![![⟨0,0⟩,⟨0,0⟩,⟨4,0⟩],![⟨4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨4,0⟩,⟨0,0⟩]]
|9=>Matrix.of ![![⟨0,0⟩,⟨0,0⟩,⟨4,0⟩],![⟨-4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨-4,0⟩,⟨0,0⟩]]
|10=>Matrix.of ![![⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩],![⟨4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨-4,0⟩,⟨0,0⟩]]
|11=>Matrix.of ![![⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩],![⟨-4,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨4,0⟩,⟨0,0⟩]]
|12=>Matrix.of ![![⟨-2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨-1,1⟩]]
|13=>Matrix.of ![![⟨-2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨1,-1⟩]]
|14=>Matrix.of ![![⟨2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨1,-1⟩]]
|15=>Matrix.of ![![⟨2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨-1,1⟩]]
|16=>Matrix.of ![![⟨1,-1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨1,1⟩]]
|17=>Matrix.of ![![⟨1,-1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨-1,-1⟩]]
|18=>Matrix.of ![![⟨-1,1⟩,⟨1,1⟩,⟨2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨-1,-1⟩]]
|19=>Matrix.of ![![⟨-1,1⟩,⟨1,1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨1,1⟩]]
|20=>Matrix.of ![![⟨1,1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨-2,0⟩]]
|21=>Matrix.of ![![⟨1,1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨2,0⟩]]
|22=>Matrix.of ![![⟨-1,-1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨2,0⟩]]
|23=>Matrix.of ![![⟨-1,-1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨-2,0⟩]]
|24=>Matrix.of ![![⟨-2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨1,-1⟩]]
|25=>Matrix.of ![![⟨2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨1,-1⟩]]
|26=>Matrix.of ![![⟨2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨-1,1⟩]]
|27=>Matrix.of ![![⟨1,1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨-2,0⟩]]
|28=>Matrix.of ![![⟨-1,-1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨2,0⟩]]
|29=>Matrix.of ![![⟨1,1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨2,0⟩]]
|30=>Matrix.of ![![⟨1,-1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨1,1⟩]]
|31=>Matrix.of ![![⟨-1,1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨1,1⟩]]
|32=>Matrix.of ![![⟨1,-1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨-1,-1⟩]]
|33=>Matrix.of ![![⟨-2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨-1,1⟩]]
|34=>Matrix.of ![![⟨2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨-1,1⟩]]
|35=>Matrix.of ![![⟨2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨1,-1⟩]]
|36=>Matrix.of ![![⟨1,1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨2,0⟩]]
|37=>Matrix.of ![![⟨-1,-1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨-2,0⟩]]
|38=>Matrix.of ![![⟨1,1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨-2,0⟩]]
|39=>Matrix.of ![![⟨1,-1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨-1,-1⟩]]
|40=>Matrix.of ![![⟨-1,1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨-1,-1⟩]]
|41=>Matrix.of ![![⟨1,-1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨1,1⟩]]
|42=>Matrix.of ![![⟨2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨-1,1⟩]]
|43=>Matrix.of ![![⟨-2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨-1,1⟩]]
|44=>Matrix.of ![![⟨-2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨1,-1⟩]]
|45=>Matrix.of ![![⟨-1,-1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨2,0⟩]]
|46=>Matrix.of ![![⟨1,1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨-2,0⟩]]
|47=>Matrix.of ![![⟨-1,-1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨-2,0⟩]]
|48=>Matrix.of ![![⟨-1,1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨-1,-1⟩]]
|49=>Matrix.of ![![⟨1,-1⟩,⟨1,1⟩,⟨2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨-1,-1⟩]]
|50=>Matrix.of ![![⟨-1,1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨1,1⟩]]
|51=>Matrix.of ![![⟨2,0⟩,⟨1,-1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨1,-1⟩]]
|52=>Matrix.of ![![⟨-2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨1,-1⟩]]
|53=>Matrix.of ![![⟨-2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨2,0⟩,⟨-1,1⟩]]
|54=>Matrix.of ![![⟨-1,-1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨-1,1⟩,⟨1,1⟩],![⟨-1,1⟩,⟨1,1⟩,⟨-2,0⟩]]
|55=>Matrix.of ![![⟨1,1⟩,⟨2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨-1,-1⟩],![⟨1,-1⟩,⟨1,1⟩,⟨2,0⟩]]
|56=>Matrix.of ![![⟨-1,-1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨-1,-1⟩],![⟨-1,1⟩,⟨-1,-1⟩,⟨2,0⟩]]
|57=>Matrix.of ![![⟨-1,1⟩,⟨-1,-1⟩,⟨2,0⟩],![⟨1,1⟩,⟨2,0⟩,⟨-1,1⟩],![⟨-2,0⟩,⟨-1,1⟩,⟨1,1⟩]]
|58=>Matrix.of ![![⟨1,-1⟩,⟨1,1⟩,⟨2,0⟩],![⟨-1,-1⟩,⟨-2,0⟩,⟨-1,1⟩],![⟨2,0⟩,⟨1,-1⟩,⟨1,1⟩]]
|59=>Matrix.of ![![⟨-1,1⟩,⟨1,1⟩,⟨-2,0⟩],![⟨1,1⟩,⟨-2,0⟩,⟨1,-1⟩],![⟨-2,0⟩,⟨1,-1⟩,⟨-1,-1⟩]]
|_=>Matrix.of ![![⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]]
def vperm (i : Fin 60) : Fin 12 -> Fin 12 :=
match i.1 with
|0=>fun k=>match k.1 with|0=>0|1=>1|2=>2|3=>3|4=>4|5=>5|6=>6|7=>7|8=>8|9=>9|10=>10|11=>11|_=>0
|1=>fun k=>match k.1 with|0=>9|1=>4|2=>8|3=>6|4=>1|5=>11|6=>3|7=>10|8=>2|9=>0|10=>7|11=>5|_=>0
|2=>fun k=>match k.1 with|0=>3|1=>7|2=>11|3=>0|4=>10|5=>8|6=>9|7=>1|8=>5|9=>6|10=>4|11=>2|_=>0
|3=>fun k=>match k.1 with|0=>6|1=>10|2=>5|3=>9|4=>7|5=>2|6=>0|7=>4|8=>11|9=>3|10=>1|11=>8|_=>0
|4=>fun k=>match k.1 with|0=>1|1=>2|2=>0|3=>4|4=>5|5=>3|6=>7|7=>8|8=>6|9=>10|10=>11|11=>9|_=>0
|5=>fun k=>match k.1 with|0=>4|1=>8|2=>9|3=>1|4=>11|5=>6|6=>10|7=>2|8=>3|9=>7|10=>5|11=>0|_=>0
|6=>fun k=>match k.1 with|0=>7|1=>11|2=>3|3=>10|4=>8|5=>0|6=>1|7=>5|8=>9|9=>4|10=>2|11=>6|_=>0
|7=>fun k=>match k.1 with|0=>10|1=>5|2=>6|3=>7|4=>2|5=>9|6=>4|7=>11|8=>0|9=>1|10=>8|11=>3|_=>0
|8=>fun k=>match k.1 with|0=>2|1=>0|2=>1|3=>5|4=>3|5=>4|6=>8|7=>6|8=>7|9=>11|10=>9|11=>10|_=>0
|9=>fun k=>match k.1 with|0=>8|1=>9|2=>4|3=>11|4=>6|5=>1|6=>2|7=>3|8=>10|9=>5|10=>0|11=>7|_=>0
|10=>fun k=>match k.1 with|0=>11|1=>3|2=>7|3=>8|4=>0|5=>10|6=>5|7=>9|8=>1|9=>2|10=>6|11=>4|_=>0
|11=>fun k=>match k.1 with|0=>5|1=>6|2=>10|3=>2|4=>9|5=>7|6=>11|7=>0|8=>4|9=>8|10=>3|11=>1|_=>0
|12=>fun k=>match k.1 with|0=>4|1=>10|2=>6|3=>11|4=>0|5=>8|6=>2|7=>9|8=>5|9=>7|10=>1|11=>3|_=>0
|13=>fun k=>match k.1 with|0=>1|1=>7|2=>3|3=>5|4=>9|5=>2|6=>8|7=>0|8=>11|9=>10|10=>4|11=>6|_=>0
|14=>fun k=>match k.1 with|0=>10|1=>4|2=>9|3=>2|4=>3|5=>5|6=>11|7=>6|8=>8|9=>1|10=>7|11=>0|_=>0
|15=>fun k=>match k.1 with|0=>7|1=>1|2=>0|3=>8|4=>6|5=>11|6=>5|7=>3|8=>2|9=>4|10=>10|11=>9|_=>0
|16=>fun k=>match k.1 with|0=>5|1=>11|2=>7|3=>9|4=>1|5=>6|6=>0|7=>10|8=>3|9=>8|10=>2|11=>4|_=>0
|17=>fun k=>match k.1 with|0=>11|1=>5|2=>10|3=>0|4=>4|5=>3|6=>9|7=>7|8=>6|9=>2|10=>8|11=>1|_=>0
|18=>fun k=>match k.1 with|0=>8|1=>2|2=>1|3=>6|4=>7|5=>9|6=>3|7=>4|8=>0|9=>5|10=>11|11=>10|_=>0
|19=>fun k=>match k.1 with|0=>2|1=>8|2=>4|3=>3|4=>10|5=>0|6=>6|7=>1|8=>9|9=>11|10=>5|11=>7|_=>0
|20=>fun k=>match k.1 with|0=>3|1=>9|2=>8|3=>10|4=>2|5=>7|6=>1|7=>11|8=>4|9=>6|10=>0|11=>5|_=>0
|21=>fun k=>match k.1 with|0=>6|1=>0|2=>2|3=>7|4=>8|5=>10|6=>4|7=>5|8=>1|9=>3|10=>9|11=>11|_=>0
|22=>fun k=>match k.1 with|0=>0|1=>6|2=>5|3=>4|4=>11|5=>1|6=>7|7=>2|8=>10|9=>9|10=>3|11=>8|_=>0
|23=>fun k=>match k.1 with|0=>9|1=>3|2=>11|3=>1|4=>5|5=>4|6=>10|7=>8|8=>7|9=>0|10=>6|11=>2|_=>0
|24=>fun k=>match k.1 with|0=>7|1=>0|2=>5|3=>2|4=>10|5=>3|6=>11|7=>1|8=>6|9=>4|10=>9|11=>8|_=>0
|25=>fun k=>match k.1 with|0=>11|1=>9|2=>3|3=>4|4=>1|5=>5|6=>7|7=>10|8=>8|9=>2|10=>0|11=>6|_=>0
|26=>fun k=>match k.1 with|0=>2|1=>1|2=>8|3=>7|4=>9|5=>6|6=>4|7=>0|8=>3|9=>11|10=>10|11=>5|_=>0
|27=>fun k=>match k.1 with|0=>10|1=>6|2=>4|3=>0|4=>8|5=>11|6=>9|7=>5|8=>2|9=>1|10=>3|11=>7|_=>0
|28=>fun k=>match k.1 with|0=>0|1=>5|2=>7|3=>10|4=>3|5=>2|6=>1|7=>6|8=>11|9=>9|10=>8|11=>4|_=>0
|29=>fun k=>match k.1 with|0=>1|1=>8|2=>2|3=>9|4=>6|5=>7|6=>0|7=>3|8=>4|9=>10|10=>5|11=>11|_=>0
|30=>fun k=>match k.1 with|0=>6|1=>4|2=>10|3=>8|4=>11|5=>0|6=>5|7=>2|8=>9|9=>3|10=>7|11=>1|_=>0
|31=>fun k=>match k.1 with|0=>5|1=>7|2=>0|3=>3|4=>2|5=>10|6=>6|7=>11|8=>1|9=>8|10=>4|11=>9|_=>0
|32=>fun k=>match k.1 with|0=>3|1=>11|2=>9|3=>5|4=>4|5=>1|6=>8|7=>7|8=>10|9=>6|10=>2|11=>0|_=>0
|33=>fun k=>match k.1 with|0=>10|1=>9|2=>11|3=>8|4=>7|5=>6|6=>5|7=>4|8=>3|9=>1|10=>0|11=>2|_=>0
|34=>fun k=>match k.1 with|0=>5|1=>0|2=>6|3=>1|4=>4|5=>11|6=>10|7=>7|8=>2|9=>8|10=>9|11=>3|_=>0
|35=>fun k=>match k.1 with|0=>8|1=>4|2=>2|3=>10|4=>0|5=>3|6=>1|7=>9|8=>6|9=>5|10=>7|11=>11|_=>0
|36=>fun k=>match k.1 with|0=>7|1=>3|2=>1|3=>9|4=>2|5=>5|6=>0|7=>11|8=>8|9=>4|10=>6|11=>10|_=>0
|37=>fun k=>match k.1 with|0=>9|1=>11|2=>10|3=>7|4=>6|5=>8|6=>4|7=>3|8=>5|9=>0|10=>2|11=>1|_=>0
|38=>fun k=>match k.1 with|0=>4|1=>2|2=>8|3=>0|4=>3|5=>10|6=>9|7=>6|8=>1|9=>7|10=>11|11=>5|_=>0
|39=>fun k=>match k.1 with|0=>3|1=>1|2=>7|3=>2|4=>5|5=>9|6=>11|7=>8|8=>0|9=>6|10=>10|11=>4|_=>0
|40=>fun k=>match k.1 with|0=>11|1=>10|2=>9|3=>6|4=>8|5=>7|6=>3|7=>5|8=>4|9=>2|10=>1|11=>0|_=>0
|41=>fun k=>match k.1 with|0=>6|1=>5|2=>0|3=>11|4=>1|5=>4|6=>2|7=>10|8=>7|9=>3|10=>8|11=>9|_=>0
|42=>fun k=>match k.1 with|0=>1|1=>3|2=>8|3=>11|4=>4|5=>0|6=>2|7=>7|8=>9|9=>10|10=>6|11=>5|_=>0
|43=>fun k=>match k.1 with|0=>2|1=>6|2=>0|3=>10|4=>7|5=>8|6=>1|7=>4|8=>5|9=>11|10=>3|11=>9|_=>0
|44=>fun k=>match k.1 with|0=>11|1=>7|2=>5|3=>1|4=>6|5=>9|6=>10|7=>3|8=>0|9=>2|10=>4|11=>8|_=>0
|45=>fun k=>match k.1 with|0=>4|1=>9|2=>10|3=>3|4=>5|5=>2|6=>6|7=>8|8=>11|9=>7|10=>0|11=>1|_=>0
|46=>fun k=>match k.1 with|0=>3|1=>8|2=>1|3=>4|4=>0|5=>11|6=>7|7=>9|8=>2|9=>6|10=>5|11=>10|_=>0
|47=>fun k=>match k.1 with|0=>7|1=>5|2=>11|3=>6|4=>9|5=>1|6=>3|7=>0|8=>10|9=>4|10=>8|11=>2|_=>0
|48=>fun k=>match k.1 with|0=>9|1=>10|2=>4|3=>5|4=>2|5=>3|6=>8|7=>11|8=>6|9=>0|10=>1|11=>7|_=>0
|49=>fun k=>match k.1 with|0=>8|1=>1|2=>3|3=>0|4=>11|5=>4|6=>9|7=>2|8=>7|9=>5|10=>10|11=>6|_=>0
|50=>fun k=>match k.1 with|0=>0|1=>2|2=>6|3=>8|4=>10|5=>7|6=>5|7=>1|8=>4|9=>9|10=>11|11=>3|_=>0
|51=>fun k=>match k.1 with|0=>4|1=>6|2=>2|3=>5|4=>1|5=>9|6=>8|7=>10|8=>0|9=>7|10=>3|11=>11|_=>0
|52=>fun k=>match k.1 with|0=>8|1=>3|2=>9|3=>7|4=>10|5=>2|6=>4|7=>1|8=>11|9=>5|10=>6|11=>0|_=>0
|53=>fun k=>match k.1 with|0=>5|1=>10|2=>11|3=>4|4=>3|5=>0|6=>7|7=>6|8=>9|9=>8|10=>1|11=>2|_=>0
|54=>fun k=>match k.1 with|0=>1|1=>0|2=>7|3=>6|4=>11|5=>8|6=>3|7=>2|8=>5|9=>10|10=>9|11=>4|_=>0
|55=>fun k=>match k.1 with|0=>6|1=>2|2=>4|3=>1|4=>9|5=>5|6=>10|7=>0|8=>8|9=>3|10=>11|11=>7|_=>0
|56=>fun k=>match k.1 with|0=>10|1=>11|2=>5|3=>3|4=>0|5=>4|6=>6|7=>9|8=>7|9=>1|10=>2|11=>8|_=>0
|57=>fun k=>match k.1 with|0=>0|1=>7|2=>1|3=>11|4=>8|5=>6|6=>2|7=>5|8=>3|9=>9|10=>4|11=>10|_=>0
|58=>fun k=>match k.1 with|0=>2|1=>4|2=>6|3=>9|4=>5|5=>1|6=>0|7=>8|8=>10|9=>11|10=>7|11=>3|_=>0
|59=>fun k=>match k.1 with|0=>9|1=>8|2=>3|3=>2|4=>7|5=>10|6=>11|7=>4|8=>1|9=>0|10=>5|11=>6|_=>0
|_=>fun k=>k
def fperm (i : Fin 60) : Fin 10 -> Fin 10 × Bool :=
match i.1 with
|0=>fun f=>match f.1 with|0=>(0,false)|1=>(1,false)|2=>(2,false)|3=>(3,false)|4=>(4,false)|5=>(5,false)|6=>(6,false)|7=>(7,false)|8=>(8,false)|9=>(9,false)|_=>(0,false)
|1=>fun f=>match f.1 with|0=>(4,true)|1=>(1,true)|2=>(3,true)|3=>(2,true)|4=>(0,true)|5=>(9,false)|6=>(6,true)|7=>(8,false)|8=>(7,false)|9=>(5,false)|_=>(0,false)
|2=>fun f=>match f.1 with|0=>(8,true)|1=>(6,false)|2=>(2,true)|3=>(3,true)|4=>(7,false)|5=>(9,true)|6=>(1,false)|7=>(4,false)|8=>(0,true)|9=>(5,true)|_=>(0,false)
|3=>fun f=>match f.1 with|0=>(7,true)|1=>(6,true)|2=>(3,false)|3=>(2,false)|4=>(8,false)|5=>(5,true)|6=>(1,true)|7=>(0,true)|8=>(4,false)|9=>(9,true)|_=>(0,false)
|4=>fun f=>match f.1 with|0=>(0,false)|1=>(5,false)|2=>(1,false)|3=>(6,false)|4=>(7,false)|5=>(2,false)|6=>(9,false)|7=>(8,false)|8=>(4,false)|9=>(3,false)|_=>(0,false)
|5=>fun f=>match f.1 with|0=>(4,true)|1=>(9,false)|2=>(1,true)|3=>(6,true)|4=>(8,false)|5=>(3,true)|6=>(5,false)|7=>(7,false)|8=>(0,true)|9=>(2,true)|_=>(0,false)
|6=>fun f=>match f.1 with|0=>(8,true)|1=>(9,true)|2=>(6,false)|3=>(1,false)|4=>(4,false)|5=>(2,true)|6=>(5,true)|7=>(0,true)|8=>(7,false)|9=>(3,true)|_=>(0,false)
|7=>fun f=>match f.1 with|0=>(7,true)|1=>(5,true)|2=>(6,true)|3=>(1,true)|4=>(0,true)|5=>(3,false)|6=>(9,true)|7=>(4,false)|8=>(8,false)|9=>(2,false)|_=>(0,false)
|8=>fun f=>match f.1 with|0=>(0,false)|1=>(2,false)|2=>(5,false)|3=>(9,false)|4=>(8,false)|5=>(1,false)|6=>(3,false)|7=>(4,false)|8=>(7,false)|9=>(6,false)|_=>(0,false)
|9=>fun f=>match f.1 with|0=>(4,true)|1=>(3,true)|2=>(9,false)|3=>(5,false)|4=>(7,false)|5=>(1,true)|6=>(2,true)|7=>(0,true)|8=>(8,false)|9=>(6,true)|_=>(0,false)
|10=>fun f=>match f.1 with|0=>(8,true)|1=>(2,true)|2=>(9,true)|3=>(5,true)|4=>(0,true)|5=>(6,false)|6=>(3,true)|7=>(7,false)|8=>(4,false)|9=>(1,false)|_=>(0,false)
|11=>fun f=>match f.1 with|0=>(7,true)|1=>(3,false)|2=>(5,true)|3=>(9,true)|4=>(4,false)|5=>(6,true)|6=>(2,false)|7=>(8,false)|8=>(0,true)|9=>(1,true)|_=>(0,false)
|12=>fun f=>match f.1 with|0=>(6,true)|1=>(1,true)|2=>(8,false)|3=>(9,false)|4=>(4,true)|5=>(7,true)|6=>(0,true)|7=>(5,true)|8=>(2,false)|9=>(3,false)|_=>(0,false)
|13=>fun f=>match f.1 with|0=>(6,false)|1=>(1,false)|2=>(7,false)|3=>(5,false)|4=>(0,false)|5=>(8,true)|6=>(4,false)|7=>(9,true)|8=>(3,true)|9=>(2,true)|_=>(0,false)
|14=>fun f=>match f.1 with|0=>(1,true)|1=>(6,true)|2=>(0,true)|3=>(5,true)|4=>(7,true)|5=>(4,true)|6=>(8,false)|7=>(9,false)|8=>(2,true)|9=>(3,true)|_=>(0,false)
|15=>fun f=>match f.1 with|0=>(1,false)|1=>(6,false)|2=>(4,false)|3=>(9,true)|4=>(8,true)|5=>(0,false)|6=>(7,false)|7=>(5,false)|8=>(3,false)|9=>(2,false)|_=>(0,false)
|16=>fun f=>match f.1 with|0=>(9,true)|1=>(5,true)|2=>(4,false)|3=>(3,false)|4=>(7,true)|5=>(8,true)|6=>(0,true)|7=>(2,true)|8=>(1,false)|9=>(6,false)|_=>(0,false)
|17=>fun f=>match f.1 with|0=>(5,true)|1=>(9,true)|2=>(0,true)|3=>(2,true)|4=>(8,true)|5=>(7,true)|6=>(4,false)|7=>(3,false)|8=>(1,true)|9=>(6,true)|_=>(0,false)
|18=>fun f=>match f.1 with|0=>(5,false)|1=>(9,false)|2=>(7,false)|3=>(3,true)|4=>(4,true)|5=>(0,false)|6=>(8,false)|7=>(2,false)|8=>(6,false)|9=>(1,false)|_=>(0,false)
|19=>fun f=>match f.1 with|0=>(9,false)|1=>(5,false)|2=>(8,false)|3=>(2,false)|4=>(0,false)|5=>(4,true)|6=>(7,false)|7=>(3,true)|8=>(6,true)|9=>(1,true)|_=>(0,false)
|20=>fun f=>match f.1 with|0=>(3,true)|1=>(2,true)|2=>(7,false)|3=>(6,false)|4=>(8,true)|5=>(4,true)|6=>(0,true)|7=>(1,true)|8=>(5,false)|9=>(9,false)|_=>(0,false)
|21=>fun f=>match f.1 with|0=>(2,false)|1=>(3,false)|2=>(8,false)|3=>(6,true)|4=>(7,true)|5=>(0,false)|6=>(4,false)|7=>(1,false)|8=>(9,false)|9=>(5,false)|_=>(0,false)
|22=>fun f=>match f.1 with|0=>(3,false)|1=>(2,false)|2=>(4,false)|3=>(1,false)|4=>(0,false)|5=>(7,true)|6=>(8,false)|7=>(6,true)|8=>(9,true)|9=>(5,true)|_=>(0,false)
|23=>fun f=>match f.1 with|0=>(2,true)|1=>(3,true)|2=>(0,true)|3=>(1,true)|4=>(4,true)|5=>(8,true)|6=>(7,false)|7=>(6,false)|8=>(5,true)|9=>(9,true)|_=>(0,false)
|24=>fun f=>match f.1 with|0=>(4,false)|1=>(1,false)|2=>(9,true)|3=>(8,true)|4=>(6,false)|5=>(3,false)|6=>(0,false)|7=>(2,false)|8=>(5,true)|9=>(7,true)|_=>(0,false)
|25=>fun f=>match f.1 with|0=>(2,true)|1=>(0,true)|2=>(8,true)|3=>(9,true)|4=>(5,true)|5=>(3,true)|6=>(1,true)|7=>(4,true)|8=>(6,false)|9=>(7,false)|_=>(0,false)
|26=>fun f=>match f.1 with|0=>(5,false)|1=>(0,false)|2=>(9,false)|3=>(8,false)|4=>(2,false)|5=>(7,false)|6=>(1,false)|7=>(6,false)|8=>(4,true)|9=>(3,true)|_=>(0,false)
|27=>fun f=>match f.1 with|0=>(6,true)|1=>(7,true)|2=>(1,true)|3=>(0,true)|4=>(5,true)|5=>(8,false)|6=>(3,false)|7=>(2,false)|8=>(4,true)|9=>(9,false)|_=>(0,false)
|28=>fun f=>match f.1 with|0=>(4,false)|1=>(3,false)|2=>(1,false)|3=>(0,false)|4=>(2,false)|5=>(9,true)|6=>(7,true)|7=>(5,true)|8=>(6,false)|9=>(8,true)|_=>(0,false)
|29=>fun f=>match f.1 with|0=>(5,false)|1=>(7,false)|2=>(0,false)|3=>(1,false)|4=>(6,false)|5=>(9,false)|6=>(3,true)|7=>(4,true)|8=>(2,false)|9=>(8,false)|_=>(0,false)
|30=>fun f=>match f.1 with|0=>(6,true)|1=>(8,false)|2=>(7,true)|3=>(3,false)|4=>(2,false)|5=>(1,true)|6=>(9,false)|7=>(4,true)|8=>(5,true)|9=>(0,true)|_=>(0,false)
|31=>fun f=>match f.1 with|0=>(4,false)|1=>(9,true)|2=>(3,false)|3=>(7,true)|4=>(5,true)|5=>(1,false)|6=>(8,true)|7=>(6,false)|8=>(2,false)|9=>(0,false)|_=>(0,false)
|32=>fun f=>match f.1 with|0=>(2,true)|1=>(8,true)|2=>(3,true)|3=>(7,false)|4=>(6,false)|5=>(0,true)|6=>(9,true)|7=>(5,true)|8=>(4,true)|9=>(1,true)|_=>(0,false)
|33=>fun f=>match f.1 with|0=>(0,true)|1=>(1,true)|2=>(5,true)|3=>(7,true)|4=>(6,true)|5=>(2,true)|6=>(4,true)|7=>(3,true)|8=>(9,true)|9=>(8,true)|_=>(0,false)
|34=>fun f=>match f.1 with|0=>(3,false)|1=>(4,false)|2=>(7,true)|3=>(5,true)|4=>(9,true)|5=>(2,false)|6=>(1,false)|7=>(0,false)|8=>(6,true)|9=>(8,false)|_=>(0,false)
|35=>fun f=>match f.1 with|0=>(9,false)|1=>(4,true)|2=>(5,false)|3=>(7,false)|4=>(3,true)|5=>(8,false)|6=>(1,true)|7=>(6,true)|8=>(0,false)|9=>(2,false)|_=>(0,false)
|36=>fun f=>match f.1 with|0=>(6,false)|1=>(8,true)|2=>(1,false)|3=>(4,false)|4=>(9,true)|5=>(7,false)|6=>(2,true)|7=>(3,true)|8=>(0,false)|9=>(5,false)|_=>(0,false)
|37=>fun f=>match f.1 with|0=>(0,true)|1=>(2,true)|2=>(1,true)|3=>(4,true)|4=>(3,true)|5=>(5,true)|6=>(8,true)|7=>(9,true)|8=>(6,true)|9=>(7,true)|_=>(0,false)
|38=>fun f=>match f.1 with|0=>(9,false)|1=>(8,false)|2=>(4,true)|3=>(1,true)|4=>(6,true)|5=>(5,false)|6=>(2,false)|7=>(0,false)|8=>(3,true)|9=>(7,false)|_=>(0,false)
|39=>fun f=>match f.1 with|0=>(6,false)|1=>(7,false)|2=>(8,true)|3=>(2,true)|4=>(3,true)|5=>(1,false)|6=>(5,false)|7=>(0,false)|8=>(9,true)|9=>(4,false)|_=>(0,false)
|40=>fun f=>match f.1 with|0=>(0,true)|1=>(5,true)|2=>(2,true)|3=>(8,true)|4=>(9,true)|5=>(1,true)|6=>(7,true)|7=>(6,true)|8=>(3,true)|9=>(4,true)|_=>(0,false)
|41=>fun f=>match f.1 with|0=>(3,false)|1=>(7,true)|2=>(2,false)|3=>(8,false)|4=>(6,true)|5=>(4,false)|6=>(5,true)|7=>(9,true)|8=>(0,false)|9=>(1,false)|_=>(0,false)
|42=>fun f=>match f.1 with|0=>(7,false)|1=>(6,false)|2=>(5,false)|3=>(0,false)|4=>(1,false)|5=>(3,true)|6=>(8,true)|7=>(2,true)|8=>(9,false)|9=>(4,true)|_=>(0,false)
|43=>fun f=>match f.1 with|0=>(2,false)|1=>(8,false)|2=>(0,false)|3=>(5,false)|4=>(9,false)|5=>(3,false)|6=>(6,true)|7=>(7,true)|8=>(1,false)|9=>(4,false)|_=>(0,false)
|44=>fun f=>match f.1 with|0=>(9,true)|1=>(8,true)|2=>(5,true)|3=>(0,true)|4=>(2,true)|5=>(4,false)|6=>(6,false)|7=>(1,false)|8=>(7,true)|9=>(3,false)|_=>(0,false)
|45=>fun f=>match f.1 with|0=>(1,true)|1=>(4,true)|2=>(6,true)|3=>(8,false)|4=>(9,false)|5=>(0,true)|6=>(3,true)|7=>(2,true)|8=>(7,true)|9=>(5,true)|_=>(0,false)
|46=>fun f=>match f.1 with|0=>(7,false)|1=>(3,true)|2=>(6,false)|3=>(8,true)|4=>(2,true)|5=>(5,false)|6=>(4,true)|7=>(9,false)|8=>(1,false)|9=>(0,false)|_=>(0,false)
|47=>fun f=>match f.1 with|0=>(9,true)|1=>(4,false)|2=>(8,true)|3=>(6,false)|4=>(1,false)|5=>(5,true)|6=>(3,false)|7=>(7,true)|8=>(2,true)|9=>(0,true)|_=>(0,false)
|48=>fun f=>match f.1 with|0=>(1,true)|1=>(0,true)|2=>(4,true)|3=>(3,true)|4=>(2,true)|5=>(6,true)|6=>(5,true)|7=>(7,true)|8=>(9,false)|9=>(8,false)|_=>(0,false)
|49=>fun f=>match f.1 with|0=>(7,false)|1=>(5,false)|2=>(3,true)|3=>(4,true)|4=>(9,false)|5=>(6,false)|6=>(0,false)|7=>(1,false)|8=>(2,true)|9=>(8,true)|_=>(0,false)
|50=>fun f=>match f.1 with|0=>(2,false)|1=>(0,false)|2=>(3,false)|3=>(4,false)|4=>(1,false)|5=>(8,false)|6=>(5,false)|7=>(9,false)|8=>(7,true)|9=>(6,true)|_=>(0,false)
|51=>fun f=>match f.1 with|0=>(8,false)|1=>(6,true)|2=>(9,false)|3=>(4,true)|4=>(1,true)|5=>(2,false)|6=>(7,true)|7=>(3,false)|8=>(5,false)|9=>(0,false)|_=>(0,false)
|52=>fun f=>match f.1 with|0=>(3,true)|1=>(7,false)|2=>(4,true)|3=>(9,false)|4=>(5,false)|5=>(2,true)|6=>(6,false)|7=>(8,true)|8=>(1,true)|9=>(0,true)|_=>(0,false)
|53=>fun f=>match f.1 with|0=>(5,true)|1=>(7,true)|2=>(9,true)|3=>(4,false)|4=>(3,false)|5=>(0,true)|6=>(6,true)|7=>(1,true)|8=>(8,true)|9=>(2,true)|_=>(0,false)
|54=>fun f=>match f.1 with|0=>(1,false)|1=>(0,false)|2=>(6,false)|3=>(7,false)|4=>(5,false)|5=>(4,false)|6=>(2,false)|7=>(3,false)|8=>(8,true)|9=>(9,true)|_=>(0,false)
|55=>fun f=>match f.1 with|0=>(8,false)|1=>(2,false)|2=>(6,true)|3=>(7,true)|4=>(3,false)|5=>(9,false)|6=>(0,false)|7=>(5,false)|8=>(1,true)|9=>(4,true)|_=>(0,false)
|56=>fun f=>match f.1 with|0=>(5,true)|1=>(0,true)|2=>(7,true)|3=>(6,true)|4=>(1,true)|5=>(9,true)|6=>(2,true)|7=>(8,true)|8=>(3,false)|9=>(4,false)|_=>(0,false)
|57=>fun f=>match f.1 with|0=>(1,false)|1=>(4,false)|2=>(0,false)|3=>(2,false)|4=>(3,false)|5=>(6,false)|6=>(9,true)|7=>(8,true)|8=>(5,false)|9=>(7,false)|_=>(0,false)
|58=>fun f=>match f.1 with|0=>(8,false)|1=>(9,false)|2=>(2,false)|3=>(0,false)|4=>(5,false)|5=>(6,true)|6=>(4,true)|7=>(1,true)|8=>(3,false)|9=>(7,true)|_=>(0,false)
|59=>fun f=>match f.1 with|0=>(3,true)|1=>(4,true)|2=>(2,true)|3=>(0,true)|4=>(1,true)|5=>(7,false)|6=>(9,false)|7=>(5,false)|8=>(8,true)|9=>(6,false)|_=>(0,false)
|_=>fun f=>(f,false)
private def vo0 : Fin 3 -> Fin 3|0=>0|1=>1|_=>2
private def vo1 : Fin 3 -> Fin 3|0=>0|1=>2|_=>1
private def vo2 : Fin 3 -> Fin 3|0=>1|1=>0|_=>2
private def vo3 : Fin 3 -> Fin 3|0=>1|1=>2|_=>0
private def vo4 : Fin 3 -> Fin 3|0=>2|1=>0|_=>1
private def vo5 : Fin 3 -> Fin 3|0=>2|1=>1|_=>0
def vorder (i : Fin 60) : Fin 10 -> Fin 3 -> Fin 3 :=
match i.1 with
|0=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo0|3=>vo0|4=>vo0|5=>vo0|6=>vo0|7=>vo0|8=>vo0|9=>vo0|_=>fun v=>v)
|1=>(fun f=>match f.1 with|0=>vo1|1=>vo1|2=>vo0|3=>vo0|4=>vo1|5=>vo3|6=>vo5|7=>vo3|8=>vo4|9=>vo4|_=>fun v=>v)
|2=>(fun f=>match f.1 with|0=>vo5|1=>vo3|2=>vo5|3=>vo5|4=>vo3|5=>vo2|6=>vo4|7=>vo4|8=>vo5|9=>vo2|_=>fun v=>v)
|3=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo5|3=>vo5|4=>vo4|5=>vo1|6=>vo2|7=>vo2|8=>vo3|9=>vo5|_=>fun v=>v)
|4=>(fun f=>match f.1 with|0=>vo3|1=>vo0|2=>vo2|3=>vo0|4=>vo0|5=>vo2|6=>vo0|7=>vo0|8=>vo0|9=>vo0|_=>fun v=>v)
|5=>(fun f=>match f.1 with|0=>vo5|1=>vo3|2=>vo4|3=>vo5|4=>vo3|5=>vo2|6=>vo4|7=>vo4|8=>vo1|9=>vo0|_=>fun v=>v)
|6=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo5|3=>vo4|4=>vo4|5=>vo3|6=>vo2|7=>vo5|8=>vo3|9=>vo5|_=>fun v=>v)
|7=>(fun f=>match f.1 with|0=>vo1|1=>vo1|2=>vo0|3=>vo2|4=>vo2|5=>vo3|6=>vo5|7=>vo3|8=>vo4|9=>vo5|_=>fun v=>v)
|8=>(fun f=>match f.1 with|0=>vo4|1=>vo2|2=>vo2|3=>vo0|4=>vo0|5=>vo0|6=>vo0|7=>vo0|8=>vo0|9=>vo0|_=>fun v=>v)
|9=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo5|3=>vo4|4=>vo4|5=>vo1|6=>vo0|7=>vo1|8=>vo3|9=>vo5|_=>fun v=>v)
|10=>(fun f=>match f.1 with|0=>vo1|1=>vo3|2=>vo0|3=>vo2|4=>vo5|5=>vo3|6=>vo5|7=>vo3|8=>vo4|9=>vo4|_=>fun v=>v)
|11=>(fun f=>match f.1 with|0=>vo5|1=>vo3|2=>vo4|3=>vo5|4=>vo3|5=>vo2|6=>vo5|7=>vo4|8=>vo2|9=>vo2|_=>fun v=>v)
|12=>(fun f=>match f.1 with|0=>vo4|1=>vo5|2=>vo3|3=>vo3|4=>vo5|5=>vo0|6=>vo3|7=>vo0|8=>vo4|9=>vo4|_=>fun v=>v)
|13=>(fun f=>match f.1 with|0=>vo1|1=>vo3|2=>vo0|3=>vo0|4=>vo3|5=>vo3|6=>vo5|7=>vo3|8=>vo4|9=>vo4|_=>fun v=>v)
|14=>(fun f=>match f.1 with|0=>vo3|1=>vo1|2=>vo2|3=>vo1|4=>vo1|5=>vo4|6=>vo2|7=>vo2|8=>vo1|9=>vo1|_=>fun v=>v)
|15=>(fun f=>match f.1 with|0=>vo5|1=>vo4|2=>vo4|3=>vo2|4=>vo2|5=>vo2|6=>vo1|7=>vo1|8=>vo1|9=>vo1|_=>fun v=>v)
|16=>(fun f=>match f.1 with|0=>vo4|1=>vo5|2=>vo3|3=>vo3|4=>vo5|5=>vo0|6=>vo4|7=>vo2|8=>vo5|9=>vo4|_=>fun v=>v)
|17=>(fun f=>match f.1 with|0=>vo3|1=>vo1|2=>vo5|3=>vo3|4=>vo1|5=>vo4|6=>vo2|7=>vo2|8=>vo3|9=>vo1|_=>fun v=>v)
|18=>(fun f=>match f.1 with|0=>vo5|1=>vo4|2=>vo4|3=>vo2|4=>vo2|5=>vo5|6=>vo1|7=>vo3|8=>vo1|9=>vo3|_=>fun v=>v)
|19=>(fun f=>match f.1 with|0=>vo1|1=>vo3|2=>vo0|3=>vo2|4=>vo4|5=>vo3|6=>vo5|7=>vo3|8=>vo4|9=>vo5|_=>fun v=>v)
|20=>(fun f=>match f.1 with|0=>vo4|1=>vo4|2=>vo3|3=>vo3|4=>vo5|5=>vo0|6=>vo0|7=>vo0|8=>vo5|9=>vo4|_=>fun v=>v)
|21=>(fun f=>match f.1 with|0=>vo4|1=>vo4|2=>vo4|3=>vo2|4=>vo2|5=>vo1|6=>vo1|7=>vo1|8=>vo1|9=>vo3|_=>fun v=>v)
|22=>(fun f=>match f.1 with|0=>vo1|1=>vo1|2=>vo0|3=>vo0|4=>vo0|5=>vo3|6=>vo5|7=>vo3|8=>vo4|9=>vo5|_=>fun v=>v)
|23=>(fun f=>match f.1 with|0=>vo1|1=>vo1|2=>vo1|3=>vo1|4=>vo1|5=>vo4|6=>vo2|7=>vo2|8=>vo3|9=>vo1|_=>fun v=>v)
|24=>(fun f=>match f.1 with|0=>vo4|1=>vo4|2=>vo3|3=>vo3|4=>vo5|5=>vo0|6=>vo1|7=>vo0|8=>vo4|9=>vo4|_=>fun v=>v)
|25=>(fun f=>match f.1 with|0=>vo2|1=>vo4|2=>vo1|3=>vo1|4=>vo3|5=>vo1|6=>vo1|7=>vo1|8=>vo2|9=>vo2|_=>fun v=>v)
|26=>(fun f=>match f.1 with|0=>vo2|1=>vo5|2=>vo1|3=>vo1|4=>vo3|5=>vo1|6=>vo3|7=>vo1|8=>vo2|9=>vo2|_=>fun v=>v)
|27=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo3|3=>vo3|4=>vo0|5=>vo5|6=>vo4|7=>vo4|8=>vo5|9=>vo3|_=>fun v=>v)
|28=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo1|3=>vo1|4=>vo0|5=>vo5|6=>vo4|7=>vo4|8=>vo5|9=>vo3|_=>fun v=>v)
|29=>(fun f=>match f.1 with|0=>vo1|1=>vo1|2=>vo3|3=>vo3|4=>vo1|5=>vo4|6=>vo2|7=>vo2|8=>vo3|9=>vo1|_=>fun v=>v)
|30=>(fun f=>match f.1 with|0=>vo3|1=>vo5|2=>vo2|3=>vo4|4=>vo4|5=>vo5|6=>vo3|7=>vo5|8=>vo0|9=>vo3|_=>fun v=>v)
|31=>(fun f=>match f.1 with|0=>vo3|1=>vo5|2=>vo2|3=>vo4|4=>vo4|5=>vo4|6=>vo3|7=>vo5|8=>vo0|9=>vo1|_=>fun v=>v)
|32=>(fun f=>match f.1 with|0=>vo5|1=>vo4|2=>vo4|3=>vo2|4=>vo2|5=>vo4|6=>vo1|7=>vo3|8=>vo1|9=>vo1|_=>fun v=>v)
|33=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo0|3=>vo0|4=>vo0|5=>vo0|6=>vo0|7=>vo0|8=>vo0|9=>vo0|_=>fun v=>v)
|34=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo5|3=>vo5|4=>vo4|5=>vo1|6=>vo0|7=>vo0|8=>vo3|9=>vo5|_=>fun v=>v)
|35=>(fun f=>match f.1 with|0=>vo5|1=>vo3|2=>vo5|3=>vo5|4=>vo3|5=>vo2|6=>vo5|7=>vo4|8=>vo4|9=>vo2|_=>fun v=>v)
|36=>(fun f=>match f.1 with|0=>vo5|1=>vo3|2=>vo5|3=>vo5|4=>vo3|5=>vo2|6=>vo4|7=>vo4|8=>vo3|9=>vo0|_=>fun v=>v)
|37=>(fun f=>match f.1 with|0=>vo1|1=>vo0|2=>vo0|3=>vo0|4=>vo0|5=>vo2|6=>vo0|7=>vo0|8=>vo0|9=>vo0|_=>fun v=>v)
|38=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo5|3=>vo5|4=>vo4|5=>vo3|6=>vo2|7=>vo4|8=>vo3|9=>vo5|_=>fun v=>v)
|39=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo5|3=>vo4|4=>vo4|5=>vo3|6=>vo0|7=>vo3|8=>vo3|9=>vo5|_=>fun v=>v)
|40=>(fun f=>match f.1 with|0=>vo5|1=>vo2|2=>vo2|3=>vo0|4=>vo0|5=>vo2|6=>vo0|7=>vo0|8=>vo0|9=>vo0|_=>fun v=>v)
|41=>(fun f=>match f.1 with|0=>vo5|1=>vo3|2=>vo4|3=>vo5|4=>vo3|5=>vo2|6=>vo5|7=>vo4|8=>vo0|9=>vo0|_=>fun v=>v)
|42=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo1|3=>vo2|4=>vo2|5=>vo5|6=>vo4|7=>vo5|8=>vo5|9=>vo3|_=>fun v=>v)
|43=>(fun f=>match f.1 with|0=>vo3|1=>vo1|2=>vo4|3=>vo3|4=>vo1|5=>vo4|6=>vo2|7=>vo2|8=>vo1|9=>vo1|_=>fun v=>v)
|44=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo3|3=>vo4|4=>vo2|5=>vo5|6=>vo4|7=>vo5|8=>vo5|9=>vo3|_=>fun v=>v)
|45=>(fun f=>match f.1 with|0=>vo4|1=>vo4|2=>vo4|3=>vo2|4=>vo2|5=>vo0|6=>vo1|7=>vo1|8=>vo1|9=>vo1|_=>fun v=>v)
|46=>(fun f=>match f.1 with|0=>vo3|1=>vo5|2=>vo2|3=>vo4|4=>vo5|5=>vo4|6=>vo3|7=>vo5|8=>vo2|9=>vo2|_=>fun v=>v)
|47=>(fun f=>match f.1 with|0=>vo3|1=>vo5|2=>vo2|3=>vo4|4=>vo5|5=>vo5|6=>vo3|7=>vo5|8=>vo2|9=>vo4|_=>fun v=>v)
|48=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo1|3=>vo1|4=>vo1|5=>vo1|6=>vo1|7=>vo1|8=>vo2|9=>vo2|_=>fun v=>v)
|49=>(fun f=>match f.1 with|0=>vo4|1=>vo4|2=>vo3|3=>vo3|4=>vo5|5=>vo0|6=>vo2|7=>vo2|8=>vo5|9=>vo4|_=>fun v=>v)
|50=>(fun f=>match f.1 with|0=>vo0|1=>vo1|2=>vo1|3=>vo1|4=>vo1|5=>vo1|6=>vo3|7=>vo1|8=>vo2|9=>vo2|_=>fun v=>v)
|51=>(fun f=>match f.1 with|0=>vo3|1=>vo5|2=>vo2|3=>vo4|4=>vo4|5=>vo5|6=>vo3|7=>vo5|8=>vo2|9=>vo5|_=>fun v=>v)
|52=>(fun f=>match f.1 with|0=>vo3|1=>vo5|2=>vo2|3=>vo4|4=>vo5|5=>vo4|6=>vo3|7=>vo5|8=>vo0|9=>vo0|_=>fun v=>v)
|53=>(fun f=>match f.1 with|0=>vo4|1=>vo4|2=>vo4|3=>vo2|4=>vo2|5=>vo3|6=>vo1|7=>vo3|8=>vo1|9=>vo3|_=>fun v=>v)
|54=>(fun f=>match f.1 with|0=>vo2|1=>vo2|2=>vo1|3=>vo1|4=>vo1|5=>vo1|6=>vo1|7=>vo1|8=>vo2|9=>vo2|_=>fun v=>v)
|55=>(fun f=>match f.1 with|0=>vo4|1=>vo5|2=>vo3|3=>vo3|4=>vo5|5=>vo0|6=>vo5|7=>vo2|8=>vo4|9=>vo4|_=>fun v=>v)
|56=>(fun f=>match f.1 with|0=>vo0|1=>vo3|2=>vo1|3=>vo1|4=>vo3|5=>vo1|6=>vo3|7=>vo1|8=>vo2|9=>vo2|_=>fun v=>v)
|57=>(fun f=>match f.1 with|0=>vo1|1=>vo1|2=>vo0|3=>vo1|4=>vo1|5=>vo4|6=>vo2|7=>vo2|8=>vo1|9=>vo1|_=>fun v=>v)
|58=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo3|3=>vo5|4=>vo2|5=>vo5|6=>vo4|7=>vo4|8=>vo5|9=>vo3|_=>fun v=>v)
|59=>(fun f=>match f.1 with|0=>vo0|1=>vo0|2=>vo1|3=>vo0|4=>vo0|5=>vo5|6=>vo4|7=>vo5|8=>vo5|9=>vo3|_=>fun v=>v)
|_=>fun _ v=>v
def rgx_fn (i : Fin 60) : Fin 60 := ⟨(match i.1 with
|0=>1
|1=>0
|2=>3
|3=>2
|4=>7
|5=>6
|6=>5
|7=>4
|8=>10
|9=>11
|10=>8
|11=>9
|12=>24
|13=>33
|14=>42
|15=>51
|16=>49
|17=>58
|18=>31
|19=>40
|20=>55
|21=>46
|22=>37
|23=>28
|24=>12
|25=>26
|26=>25
|27=>29
|28=>23
|29=>27
|30=>32
|31=>18
|32=>30
|33=>13
|34=>35
|35=>34
|36=>38
|37=>22
|38=>36
|39=>41
|40=>19
|41=>39
|42=>14
|43=>44
|44=>43
|45=>47
|46=>21
|47=>45
|48=>50
|49=>16
|50=>48
|51=>15
|52=>53
|53=>52
|54=>56
|55=>20
|56=>54
|57=>59
|58=>17
|59=>57
|_=>0) % 60,Nat.mod_lt _ (by decide)⟩
def rgy_fn (i : Fin 60) : Fin 60 := ⟨(match i.1 with
|0=>2
|1=>3
|2=>0
|3=>1
|4=>5
|5=>4
|6=>7
|7=>6
|8=>11
|9=>10
|10=>9
|11=>8
|12=>25
|13=>34
|14=>43
|15=>52
|16=>48
|17=>57
|18=>30
|19=>39
|20=>56
|21=>47
|22=>38
|23=>29
|24=>26
|25=>12
|26=>24
|27=>28
|28=>27
|29=>23
|30=>18
|31=>32
|32=>31
|33=>35
|34=>13
|35=>33
|36=>37
|37=>36
|38=>22
|39=>19
|40=>41
|41=>40
|42=>44
|43=>14
|44=>42
|45=>46
|46=>45
|47=>21
|48=>16
|49=>50
|50=>49
|51=>53
|52=>15
|53=>51
|54=>55
|55=>54
|56=>20
|57=>17
|58=>59
|59=>58
|_=>0) % 60,Nat.mod_lt _ (by decide)⟩
def rg2_fn (i : Fin 60) : Fin 60 := ⟨(match i.1 with
|0=>12
|1=>13
|2=>14
|3=>15
|4=>16
|5=>17
|6=>18
|7=>19
|8=>20
|9=>21
|10=>22
|11=>23
|12=>0
|13=>1
|14=>2
|15=>3
|16=>4
|17=>5
|18=>6
|19=>7
|20=>8
|21=>9
|22=>10
|23=>11
|24=>33
|25=>54
|26=>48
|27=>52
|28=>46
|29=>41
|30=>44
|31=>58
|32=>38
|33=>24
|34=>45
|35=>57
|36=>43
|37=>55
|38=>32
|39=>53
|40=>49
|41=>29
|42=>51
|43=>36
|44=>30
|45=>34
|46=>28
|47=>59
|48=>26
|49=>40
|50=>56
|51=>42
|52=>27
|53=>39
|54=>25
|55=>37
|56=>50
|57=>35
|58=>31
|59=>47
|_=>0) % 60,Nat.mod_lt _ (by decide)⟩
def G_scale16_id : Matrix (Fin 3) (Fin 3) Q5 :=
  !![⟨16, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩]
lemma G_ico_orth_q5 : ∀ i : Fin 60, Q5.matMul (Q5.matT (G_ico_4 i)) (G_ico_4 i) = G_scale16_id := by
  decide
lemma G_ico_vperm_q5 : ∀ (i : Fin 60) (k : Fin 12) (r : Fin 3),
    Q5.matMulVec (G_ico_4 i) (verts_2 k) r = (verts_2 (vperm i k) r).smulZ 4 := by
  decide
lemma G_ico_fperm_check : ∀ (i : Fin 60) (f : Fin 10) (v : Fin 3),
    vperm i (F_verts f v) =
      let (f', neg) := fperm i f
      if neg then anti_idx (F_verts f' (vorder i f v)) else F_verts f' (vorder i f v) := by
  decide
lemma G_ico_vorder_surj : ∀ (i : Fin 60) (f : Fin 10),
    ∃ a b c : Fin 3, vorder i f a = 0 /\ vorder i f b = 1 /\ vorder i f c = 2 := by
  decide
lemma G_ico_rclose_gx : ∀ (i : Fin 60) (r c : Fin 3),
    Q5.matMul (G_ico_4 i) (G_ico_4 1) r c = (G_ico_4 (rgx_fn i) r c).smulZ 4 := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := Q5.matMul (G_ico_4 i) (G_ico_4 1) r c
        let rhs := (G_ico_4 (rgx_fn i) r c).smulZ 4
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i r c
  have h1 := List.all_eq_true.mp hc i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
  have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMul (G_ico_4 i) (G_ico_4 1) r c
  cases hr : (G_ico_4 (rgx_fn i) r c).smulZ 4
  simp_all
lemma G_ico_rclose_gy : ∀ (i : Fin 60) (r c : Fin 3),
    Q5.matMul (G_ico_4 i) (G_ico_4 2) r c = (G_ico_4 (rgy_fn i) r c).smulZ 4 := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := Q5.matMul (G_ico_4 i) (G_ico_4 2) r c
        let rhs := (G_ico_4 (rgy_fn i) r c).smulZ 4
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i r c
  have h1 := List.all_eq_true.mp hc i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
  have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMul (G_ico_4 i) (G_ico_4 2) r c
  cases hr : (G_ico_4 (rgy_fn i) r c).smulZ 4
  simp_all
lemma G_ico_rclose_G2 : ∀ (i : Fin 60) (r c : Fin 3),
    Q5.matMul (G_ico_4 i) (G_ico_4 12) r c = (G_ico_4 (rg2_fn i) r c).smulZ 4 := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := Q5.matMul (G_ico_4 i) (G_ico_4 12) r c
        let rhs := (G_ico_4 (rg2_fn i) r c).smulZ 4
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i r c
  have h1 := List.all_eq_true.mp hc i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
  have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMul (G_ico_4 i) (G_ico_4 12) r c
  cases hr : (G_ico_4 (rg2_fn i) r c).smulZ 4
  simp_all
lemma G_ico_A4_int : ∀ (i : Fin 12) (r c : Fin 3), (G_ico_4 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ r c).b = 0 := by
  decide
noncomputable def G_real (i : Fin 60) : Matrix (Fin 3) (Fin 3) RR :=
  Matrix.of fun r c => (G_ico_4 i r c).toReal / 4
noncomputable def sG_real (i : Fin 60) : Matrix (Fin 3) (Fin 3) RR :=
  Matrix.of fun r c => (G_ico_4 i r c).toConjReal / 4
lemma G_real_orth (i : Fin 60) : (G_real i)ᵀ * G_real i = 1 := by
  have h := G_ico_orth_q5 i
  have hds : ∀ r c : Fin 3, (G_scale16_id r c).toReal = if r = c then 16 else 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> simp [G_scale16_id, Q5.toReal]
  ext r c
  have hij := congrArg Q5.toReal (congrFun (congrFun h r) c)
  rw [hds r c] at hij
  simp only [Q5.matMul, Q5.matT, Matrix.of_apply, Q5.toReal_add, Q5.toReal_mul] at hij
  simp only [G_real, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.one_apply]
  split_ifs at hij ⊢ <;> linear_combination hij / 16
lemma sG_real_orth (i : Fin 60) : (sG_real i)ᵀ * sG_real i = 1 := by
  have h := G_ico_orth_q5 i
  have hds : ∀ r c : Fin 3, (G_scale16_id r c).toConjReal = if r = c then 16 else 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> simp [G_scale16_id, Q5.toConjReal]
  have hca : ∀ x y : Q5, (x.add y).toConjReal = x.toConjReal + y.toConjReal := fun x y => by
    simp [Q5.toConjReal_eq_toReal_conj, Q5.conj, Q5.add, Q5.toReal]; ring
  have hcm : ∀ x y : Q5, (x.mul y).toConjReal = x.toConjReal * y.toConjReal := fun x y => by
    simp only [Q5.toConjReal_eq_toReal_conj]
    have hconj : (x.mul y).conj = x.conj.mul y.conj := by
      simp only [Q5.mul, Q5.conj, Q5.mk.injEq]; constructor <;> ring
    rw [hconj, Q5.toReal_mul]
  ext r c
  have hij := congrArg Q5.toConjReal (congrFun (congrFun h r) c)
  rw [hds r c] at hij
  simp only [Q5.matMul, Q5.matT, Matrix.of_apply, hca, hcm] at hij
  simp only [sG_real, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.one_apply]
  split_ifs at hij ⊢ <;> linear_combination hij / 16
def Q5.det3 (M : Matrix (Fin 3) (Fin 3) Q5) : Q5 :=
  let t0 := (M 0 0).mul (((M 1 1).mul (M 2 2)).sub ((M 1 2).mul (M 2 1)))
  let t1 := (M 0 1).mul (((M 1 0).mul (M 2 2)).sub ((M 1 2).mul (M 2 0)))
  let t2 := (M 0 2).mul (((M 1 0).mul (M 2 1)).sub ((M 1 1).mul (M 2 0)))
  (t0.sub t1).add t2
lemma G_ico_det_q5 : ∀ j : Fin 60, Q5.det3 (G_ico_4 j) = ⟨64, 0⟩ := by decide
lemma G_real_det (i : Fin 60) : (G_real i).det = 1 := by
  have hr := congrArg Q5.toReal (G_ico_det_q5 i)
  simp only [Q5.det3, Q5.toReal_add, Q5.toReal_sub, Q5.toReal_mul] at hr
  have h64 : (⟨64, 0⟩ : Q5).toReal = 64 := by simp [Q5.toReal]
  rw [h64] at hr
  rw [Matrix.det_fin_three]
  simp only [G_real, Matrix.of_apply]
  linarith
lemma G_real_sigma_eq (σ : ℂ ≃+* ℂ)
    (hσ5 : σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ)) (hσq : ∀ q : ℚ, σ q = q) (i : Fin 60) :
    (G_real i).map (fun x => σ (x : ℂ)) = (sG_real i).map Complex.ofReal := by
  ext r c
  simp only [Matrix.map_apply, G_real, sG_real, Matrix.of_apply]
  have h4 : σ ((4 : RR) : ℂ) = ((4 : RR) : ℂ) := by
    have : ((4 : RR) : ℂ) = ((4 : ℚ) : ℂ) := by norm_num
    rw [this, hσq]
  rw [Complex.ofReal_div, Complex.ofReal_div, map_div₀, h4, ← Q5.toConjReal_eq_sigma σ hσ5 hσq]
/-! ### Part 4b: Left Closure, Face/Normal Action, Schwarz Cone & A_4 Reductions -/
def lgx_fn (i : Fin 60) : Fin 60 := ⟨(match i.1 with
|0=>1
|1=>0
|2=>3
|3=>2
|4=>5
|5=>4
|6=>7
|7=>6
|8=>9
|9=>8
|10=>11
|11=>10
|12=>13
|13=>12
|14=>15
|15=>14
|16=>17
|17=>16
|18=>19
|19=>18
|20=>21
|21=>20
|22=>23
|23=>22
|24=>33
|25=>34
|26=>35
|27=>36
|28=>37
|29=>38
|30=>39
|31=>40
|32=>41
|33=>24
|34=>25
|35=>26
|36=>27
|37=>28
|38=>29
|39=>30
|40=>31
|41=>32
|42=>51
|43=>52
|44=>53
|45=>54
|46=>55
|47=>56
|48=>57
|49=>58
|50=>59
|51=>42
|52=>43
|53=>44
|54=>45
|55=>46
|56=>47
|57=>48
|58=>49
|59=>50
|_=>0) % 60,Nat.mod_lt _ (by decide)⟩
def lgy_fn (i : Fin 60) : Fin 60 := ⟨(match i.1 with
|0=>2
|1=>3
|2=>0
|3=>1
|4=>6
|5=>7
|6=>4
|7=>5
|8=>10
|9=>11
|10=>8
|11=>9
|12=>14
|13=>15
|14=>12
|15=>13
|16=>18
|17=>19
|18=>16
|19=>17
|20=>22
|21=>23
|22=>20
|23=>21
|24=>42
|25=>43
|26=>44
|27=>45
|28=>46
|29=>47
|30=>48
|31=>49
|32=>50
|33=>51
|34=>52
|35=>53
|36=>54
|37=>55
|38=>56
|39=>57
|40=>58
|41=>59
|42=>24
|43=>25
|44=>26
|45=>27
|46=>28
|47=>29
|48=>30
|49=>31
|50=>32
|51=>33
|52=>34
|53=>35
|54=>36
|55=>37
|56=>38
|57=>39
|58=>40
|59=>41
|_=>0) % 60,Nat.mod_lt _ (by decide)⟩
def lg2_fn (i : Fin 60) : Fin 60 := ⟨(match i.1 with
|0=>12
|1=>24
|2=>25
|3=>26
|4=>27
|5=>28
|6=>23
|7=>29
|8=>30
|9=>31
|10=>32
|11=>18
|12=>0
|13=>33
|14=>54
|15=>48
|16=>52
|17=>46
|18=>11
|19=>41
|20=>44
|21=>58
|22=>38
|23=>6
|24=>1
|25=>2
|26=>3
|27=>4
|28=>5
|29=>7
|30=>8
|31=>9
|32=>10
|33=>13
|34=>35
|35=>34
|36=>37
|37=>36
|38=>22
|39=>40
|40=>39
|41=>19
|42=>56
|43=>55
|44=>20
|45=>57
|46=>17
|47=>59
|48=>15
|49=>53
|50=>51
|51=>50
|52=>16
|53=>49
|54=>14
|55=>43
|56=>42
|57=>45
|58=>21
|59=>47
|_=>0) % 60,Nat.mod_lt _ (by decide)⟩
lemma G_ico_lclose_gx : ∀ (i : Fin 60) (r c : Fin 3),
    Q5.matMul (G_ico_4 1) (G_ico_4 i) r c = (G_ico_4 (lgx_fn i) r c).smulZ 4 := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := Q5.matMul (G_ico_4 1) (G_ico_4 i) r c
        let rhs := (G_ico_4 (lgx_fn i) r c).smulZ 4
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i r c
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) r (List.mem_finRange r)) c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMul (G_ico_4 1) (G_ico_4 i) r c
  cases hr : (G_ico_4 (lgx_fn i) r c).smulZ 4
  simp_all
lemma G_ico_lclose_gy : ∀ (i : Fin 60) (r c : Fin 3),
    Q5.matMul (G_ico_4 2) (G_ico_4 i) r c = (G_ico_4 (lgy_fn i) r c).smulZ 4 := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := Q5.matMul (G_ico_4 2) (G_ico_4 i) r c
        let rhs := (G_ico_4 (lgy_fn i) r c).smulZ 4
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i r c
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) r (List.mem_finRange r)) c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMul (G_ico_4 2) (G_ico_4 i) r c
  cases hr : (G_ico_4 (lgy_fn i) r c).smulZ 4
  simp_all
lemma G_ico_lclose_G2 : ∀ (i : Fin 60) (r c : Fin 3),
    Q5.matMul (G_ico_4 12) (G_ico_4 i) r c = (G_ico_4 (lg2_fn i) r c).smulZ 4 := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := Q5.matMul (G_ico_4 12) (G_ico_4 i) r c
        let rhs := (G_ico_4 (lg2_fn i) r c).smulZ 4
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i r c
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) r (List.mem_finRange r)) c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMul (G_ico_4 12) (G_ico_4 i) r c
  cases hr : (G_ico_4 (lg2_fn i) r c).smulZ 4
  simp_all
lemma G_ico_u2_q5 : ∀ (i : Fin 60) (f : Fin 10) (r : Fin 3),
    Q5.matMulVec (G_ico_4 i) (u_2 f) r =
      (u_2 (fperm i f).1 r).smulZ (if (fperm i f).2 then -4 else 4) := by
  have hc : (List.finRange 60).all (fun i =>
      (List.finRange 10).all (fun f => (List.finRange 3).all (fun r =>
        let lhs := Q5.matMulVec (G_ico_4 i) (u_2 f) r
        let rhs := (u_2 (fperm i f).1 r).smulZ (if (fperm i f).2 then -4 else 4)
        lhs.a == rhs.a && lhs.b == rhs.b))) = true := by decide
  intro i f r
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) f (List.mem_finRange f)) r (List.mem_finRange r)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : Q5.matMulVec (G_ico_4 i) (u_2 f) r
  cases hr : (u_2 (fperm i f).1 r).smulZ (if (fperm i f).2 then -4 else 4)
  simp_all
lemma fperm_surj (i : Fin 60) (f' : Fin 10) : ∃ f : Fin 10, (fperm i f).1 = f' := by
  have hc : (List.finRange 60).all (fun j =>
      (List.finRange 10).all (fun g =>
        (List.finRange 10).any (fun f => (fperm j f).1 == g))) = true := by decide
  have h1 := List.all_eq_true.mp hc i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 f' (List.mem_finRange f')
  rcases List.any_eq_true.mp h2 with ⟨f, _, hf⟩
  exact ⟨f, eq_of_beq hf⟩
lemma sG_real_det (i : Fin 60) : (sG_real i).det = 1 := by
  have hr := congrArg Q5.toConjReal (G_ico_det_q5 i)
  have hcs : ∀ x y : Q5, (x.sub y).toConjReal = x.toConjReal - y.toConjReal := fun x y => by
    simp [Q5.toConjReal_eq_toReal_conj, Q5.conj, Q5.sub, Q5.toReal]; ring
  have hca : ∀ x y : Q5, (x.add y).toConjReal = x.toConjReal + y.toConjReal := fun x y => by
    simp [Q5.toConjReal_eq_toReal_conj, Q5.conj, Q5.add, Q5.toReal]; ring
  have hcm : ∀ x y : Q5, (x.mul y).toConjReal = x.toConjReal * y.toConjReal := fun x y => by
    simp only [Q5.toConjReal_eq_toReal_conj]
    have hconj : (x.mul y).conj = x.conj.mul y.conj := by
      simp only [Q5.mul, Q5.conj, Q5.mk.injEq]; constructor <;> ring
    rw [hconj, Q5.toReal_mul]
  simp only [Q5.det3, hca, hcs, hcm] at hr
  have h64 : (⟨64, 0⟩ : Q5).toConjReal = 64 := by simp [Q5.toConjReal]
  rw [h64] at hr
  rw [Matrix.det_fin_three]
  simp only [sG_real, Matrix.of_apply]
  linarith
lemma sG_real_fperm_SU (i : Fin 60) (f : Fin 10) :
    (sG_real i) *ᵥ SU_face f = (if (fperm i f).2 then (-1 : RR) else 1) • SU_face (fperm i f).1 := by
  have hca : ∀ x y : Q5, (x.add y).toConjReal = x.toConjReal + y.toConjReal := fun x y => by
    simp [Q5.toConjReal_eq_toReal_conj, Q5.conj, Q5.add, Q5.toReal]; ring
  have hcm : ∀ x y : Q5, (x.mul y).toConjReal = x.toConjReal * y.toConjReal := fun x y => by
    simp only [Q5.toConjReal_eq_toReal_conj]
    have hconj : (x.mul y).conj = x.conj.mul y.conj := by
      simp only [Q5.mul, Q5.conj, Q5.mk.injEq]; constructor <;> ring
    rw [hconj, Q5.toReal_mul]
  ext r
  have hr := congrArg Q5.toConjReal (G_ico_u2_q5 i f r)
  simp only [Q5.matMulVec, hca, hcm] at hr
  have hsml : ∀ (q : Q5) (k : ℤ), (q.smulZ k).toConjReal = (k : RR) * q.toConjReal := fun q k => by
    simp [Q5.smulZ, Q5.toConjReal]; push_cast; ring
  rw [hsml] at hr
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sG_real, Matrix.of_apply, SU_face, su_2,
    Q5.toConjReal_eq_toReal_conj, Pi.smul_apply, smul_eq_mul]
  have heq : ∀ c : Fin 3, (u_2 f c).toConjReal = (u_2 f c).conj.toReal := fun _ => Q5.toConjReal_eq_toReal_conj _
  have heq2 : (u_2 (fperm i f).1 r).toConjReal = (u_2 (fperm i f).1 r).conj.toReal := Q5.toConjReal_eq_toReal_conj _
  simp only [Q5.toConjReal_eq_toReal_conj] at hr
  split_ifs <;> simp_all <;> linarith
lemma G_real_F_vec_perm (i : Fin 60) (f : Fin 10) (v : Fin 3) :
    (G_real i) *ᵥ F_vec f v =
      (if (fperm i f).2 then (-1 : RR) else 1) • F_vec (fperm i f).1 (vorder i f v) := by
  have hv : ∀ k : Fin 12, (G_real i) *ᵥ V12_vec k = V12_vec (vperm i k) := fun k => by
    ext r
    have hr := congrArg Q5.toReal (G_ico_vperm_q5 i k r)
    simp only [Q5.matMulVec, Q5.toReal_add, Q5.toReal_mul] at hr
    have hs4 : ((verts_2 (vperm i k) r).smulZ 4).toReal = 4 * (verts_2 (vperm i k) r).toReal := by
      simp [Q5.smulZ, Q5.toReal]; ring
    rw [hs4] at hr
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, G_real, Matrix.of_apply, V12_vec]
    linarith
  have hfp := G_ico_fperm_check i f v
  have hvn : ∀ k : Fin 12, V12_vec (anti_idx k) = -V12_vec k := fun k => by
    ext r
    have h := congrArg (fun p : OMA.S_mo_452847.Point => p r) (V12_pt_anti k)
    simpa [V12_pt, V12_vec] using h
  rw [F_vec, hv, hfp]
  cases hpair : fperm i f with
  | mk f' neg =>
    dsimp
    cases neg
    · simp [F_vec]
    · simp [F_vec, hvn]
lemma G_real_F_conv (i : Fin 60) (f : Fin 10) (y : Fin 3 -> RR)
    (hy : WithLp.toLp 2 y ∈ convexHull RR (Set.range (F_point f))) :
    WithLp.toLp 2 ((if (fperm i f).2 then (-1 : RR) else 1) • ((G_real i) *ᵥ y)) ∈
      convexHull RR (Set.range (F_point (fperm i f).1)) := by
  let sgn : RR := if (fperm i f).2 then -1 else 1
  let T : OMA.S_mo_452847.Point →ₗ[RR] OMA.S_mo_452847.Point :=
    { toFun := fun p => WithLp.toLp 2 (sgn • ((G_real i) *ᵥ (fun c => p c)))
      map_add' := fun p q => by
        ext r; change sgn * (((G_real i) *ᵥ (fun c => p c + q c)) r) =
          sgn * (((G_real i) *ᵥ (fun c => p c)) r) + sgn * (((G_real i) *ᵥ (fun c => q c)) r)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      map_smul' := fun a p => by
        ext r; change sgn * (((G_real i) *ᵥ (fun c => a * p c)) r) =
          a * (sgn * (((G_real i) *ᵥ (fun c => p c)) r))
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring }
  have him : T '' Set.range (F_point f) ⊆ Set.range (F_point (fperm i f).1) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨vorder i f v, ?_⟩
    have hfv' : sgn • ((G_real i) *ᵥ F_vec f v) = F_vec (fperm i f).1 (vorder i f v) := by
      rw [G_real_F_vec_perm]
      dsimp only [sgn]
      cases (fperm i f).2 <;> simp
    ext r
    change (verts_2 (F_verts (fperm i f).1 (vorder i f v)) r).toReal / 2 =
      sgn * ((G_real i) *ᵥ V12_vec (F_verts f v)) r
    exact (congrFun hfv' r).symm
  have hmem : T (WithLp.toLp 2 y) ∈ convexHull RR (T '' Set.range (F_point f)) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨WithLp.toLp 2 y, hy, rfl⟩
  exact convexHull_mono him hmem
private lemma exists_max_fin60_bool (f : Fin 60 × Bool -> RR) :
    ∃ m : Fin 60 × Bool, ∀ p : Fin 60 × Bool, f p <= f m := by
  have hex : ∀ n : ℕ, ∃ m : Fin 60 × Bool,
      ∀ i : Fin 60, i.1 <= n -> f (i, false) <= f m /\ f (i, true) <= f m := by
    intro n
    induction n with
    | zero =>
      by_cases h : f (0, false) <= f (0, true)
      · exact ⟨(0, true), fun i hi => by
          have : i = 0 := Fin.ext (by omega)
          subst this; exact ⟨h, le_rfl⟩⟩
      · exact ⟨(0, false), fun i hi => by
          have : i = 0 := Fin.ext (by omega)
          subst this; exact ⟨le_rfl, le_of_not_ge h⟩⟩
    | succ n ih =>
      rcases ih with ⟨m0, hm0⟩
      by_cases hn : n + 1 < 60
      · let j : Fin 60 := ⟨n + 1, hn⟩
        let m1 := if f m0 <= f (j, false) then (j, false) else m0
        let m2 := if f m1 <= f (j, true) then (j, true) else m1
        refine ⟨m2, fun i hi => ?_⟩
        have hm0_1 : f m0 <= f m1 := by dsimp [m1]; split_ifs with h <;> [exact h; exact le_rfl]
        have hm1_2 : f m1 <= f m2 := by dsimp [m2]; split_ifs with h <;> [exact h; exact le_rfl]
        by_cases hij : i.1 = n + 1
        · have heq : i = j := Fin.ext hij
          subst heq
          constructor
          · exact le_trans (by dsimp [m1]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]) hm1_2
          · dsimp [m2]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
        · have hi' := hm0 i (by omega)
          exact ⟨le_trans hi'.1 (le_trans hm0_1 hm1_2), le_trans hi'.2 (le_trans hm0_1 hm1_2)⟩
      · exact ⟨m0, fun i hi => hm0 i (by omega)⟩
  rcases hex 59 with ⟨m, hm⟩
  exact ⟨m, fun ⟨i, b⟩ => by cases b <;> [exact (hm i (by omega)).1; exact (hm i (by omega)).2]⟩
lemma ico_schwarz_reduction (u : Fin 3 -> RR) (hu : u ⬝ᵥ u = 1) :
    ∃ (i : Fin 60) (ε : RR), (ε = 1 \/ ε = -1) ∧
      let u' := ε • ((sG_real i) *ᵥ u)
      u' ⬝ᵥ u' = 1 ∧
      ∃ c0 c1 c2 : RR, 0 <= c0 /\ 0 <= c1 /\ 0 <= c2 ∧
        u' = c0 • ![0, (0 : RR), 1] + c1 • ![0, 89, 233] + c2 • ![89, 0, 144] := by
  let w : Fin 3 -> RR := ![1, 1, 10]
  let score : Fin 60 × Bool -> RR := fun p =>
    w ⬝ᵥ ((if p.2 then (-1 : RR) else 1) • ((sG_real p.1) *ᵥ u))
  rcases exists_max_fin60_bool score with ⟨⟨i, b⟩, hmax⟩
  let ε : RR := if b then -1 else 1
  have hε : ε = 1 \/ ε = -1 := by by_cases b <;> simp [ε, *]
  let u' : Fin 3 -> RR := ε • ((sG_real i) *ᵥ u)
  have hu'u : u' ⬝ᵥ u' = 1 := by
    have hO := sG_real_orth i
    have he2 : ε * ε = 1 := by simp only [ε]; split_ifs <;> norm_num
    calc u' ⬝ᵥ u' = (ε * ε) * (((sG_real i) *ᵥ u) ⬝ᵥ ((sG_real i) *ᵥ u)) := by
          dsimp only [u']; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      _ = 1 * (u ⬝ᵥ u) := by rw [he2, dot_mulVec_mulVec, hO, Matrix.one_mulVec]
      _ = 1 := by rw [one_mul]; exact hu
  have hlclose : ∀ (g : Fin 60) (j : Fin 60),
      (∀ r c : Fin 3, Q5.matMul (G_ico_4 g) (G_ico_4 i) r c = (G_ico_4 j r c).smulZ 4) →
      (sG_real g) *ᵥ u' = ε • ((sG_real j) *ᵥ u) := by
    intro g j hq
    have hM : (sG_real g) * (sG_real i) = sG_real j := by
      have hca : ∀ x y : Q5, (x.add y).toConjReal = x.toConjReal + y.toConjReal := fun x y => by
        simp only [Q5.toConjReal, Q5.add]; push_cast; ring
      have hcm : ∀ x y : Q5, (x.mul y).toConjReal = x.toConjReal * y.toConjReal := fun x y => by
        simp only [Q5.toConjReal_eq_toReal_conj]
        have hconj : (x.mul y).conj = x.conj.mul y.conj := by
          simp only [Q5.mul, Q5.conj, Q5.mk.injEq]; constructor <;> ring
        rw [hconj, Q5.toReal_mul]
      ext r c
      have hqr := congrArg Q5.toConjReal (hq r c)
      simp only [Q5.matMul, Matrix.of_apply, hca, hcm] at hqr
      have hs4 : ((G_ico_4 j r c).smulZ 4).toConjReal = 4 * (G_ico_4 j r c).toConjReal := by
        simp only [Q5.smulZ, Q5.toConjReal]; push_cast; ring
      rw [hs4] at hqr
      simp only [sG_real, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
      linarith
    calc (sG_real g) *ᵥ u' = (sG_real g) *ᵥ (ε • ((sG_real i) *ᵥ u)) := rfl
      _ = ε • ((sG_real g) *ᵥ ((sG_real i) *ᵥ u)) := Matrix.mulVec_smul _ _ _
      _ = ε • (((sG_real g) * (sG_real i)) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = ε • ((sG_real j) *ᵥ u) := by rw [hM]
  have hgx_mat : sG_real ⟨1, by decide⟩ = Matrix.diagonal ![1, -1, -1] := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [sG_real, G_ico_4, Q5.toConjReal] <;> norm_num
  have hgy_mat : sG_real ⟨2, by decide⟩ = Matrix.diagonal ![-1, 1, -1] := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [sG_real, G_ico_4, Q5.toConjReal] <;> norm_num
  have hu0 : 0 <= u' 0 := by
    have hm := hmax (lgx_fn i, !b)
    have hmul := hlclose ⟨1, by decide⟩ (lgx_fn i) (G_ico_lclose_gx i)
    have hneg : (if (!b) = true then (-1 : RR) else 1) = -ε := by cases b <;> simp [ε]
    have hsc : score (lgx_fn i, !b) = w ⬝ᵥ (-((sG_real ⟨1, by decide⟩) *ᵥ u')) := by
      simp only [score, hneg]
      rw [neg_smul, ← hmul, dotProduct_neg]
    rw [hsc, hgx_mat] at hm
    simp only [score, ← neg_smul, dotProduct_neg] at hm
    change (-((![1, 1, 10] : Fin 3 -> RR) ⬝ᵥ (Matrix.diagonal ![1, -1, -1] *ᵥ u'))) ≤
      (![1, 1, 10] : Fin 3 -> RR) ⬝ᵥ u' at hm
    simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.diagonal] at hm
    linarith
  have hu1 : 0 <= u' 1 := by
    have hm := hmax (lgy_fn i, !b)
    have hmul := hlclose ⟨2, by decide⟩ (lgy_fn i) (G_ico_lclose_gy i)
    have hneg : (if (!b) = true then (-1 : RR) else 1) = -ε := by cases b <;> simp [ε]
    have hsc : score (lgy_fn i, !b) = w ⬝ᵥ (-((sG_real ⟨2, by decide⟩) *ᵥ u')) := by
      simp only [score, hneg]
      rw [neg_smul, ← hmul, dotProduct_neg]
    rw [hsc, hgy_mat] at hm
    simp only [score, ← neg_smul, dotProduct_neg] at hm
    change (-((![1, 1, 10] : Fin 3 -> RR) ⬝ᵥ (Matrix.diagonal ![-1, 1, -1] *ᵥ u'))) ≤
      (![1, 1, 10] : Fin 3 -> RR) ⬝ᵥ u' at hm
    simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.diagonal] at hm
    linarith
  have hmG2 := hmax (lg2_fn i, !b)
  have hmulG2 := hlclose ⟨12, by decide⟩ (lg2_fn i) (G_ico_lclose_G2 i)
  have hneg2 : (if (!b) = true then (-1 : RR) else 1) = -ε := by cases b <;> simp [ε]
  have hscG2 : score (lg2_fn i, !b) = (-(sG_real ⟨12, by decide⟩) *ᵥ u') ⬝ᵥ w := by
    simp only [score, hneg2, neg_smul, ← hmulG2, Matrix.neg_mulVec]
    exact dotProduct_comm _ _
  have hRw : (-sG_real ⟨12, by decide⟩)ᵀ *ᵥ w - w =
      ((29 - 11 * Real.sqrt 5) / 4) • ![(1 + Real.sqrt 5) / 2, ((1 + Real.sqrt 5) / 2) ^ 2, -1] := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    ext r; fin_cases r <;>
    · simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.neg_apply, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sG_real, G_ico_4, Q5.toConjReal, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
      try rw [hgr]
      nlinarith [hs5]
  have hdotG2 : ((-sG_real ⟨12, by decide⟩) *ᵥ u') ⬝ᵥ w <= w ⬝ᵥ u' := by
    have := hmG2; rw [hscG2] at this; exact this
  have hdiff : 0 <= (((29 - 11 * Real.sqrt 5) / 4) *
      (u' 2 - ((1 + Real.sqrt 5) / 2) * u' 0 - ((1 + Real.sqrt 5) / 2) ^ 2 * u' 1)) := by
    have hdot_eq : ((-sG_real ⟨12, by decide⟩) *ᵥ u') ⬝ᵥ w =
        u' ⬝ᵥ ((-sG_real ⟨12, by decide⟩)ᵀ *ᵥ w) := by
      rw [dotProduct_comm, dot_mulVec_eq_transpose, dotProduct_comm]
    rw [hdot_eq, dotProduct_comm w u'] at hdotG2
    have hsub0 : u' ⬝ᵥ ((-sG_real ⟨12, by decide⟩)ᵀ *ᵥ w - w) <= 0 := by
      rw [dotProduct_sub]; linarith
    rw [hRw, dotProduct_smul, smul_eq_mul] at hsub0
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsub0
    linarith
  have hc_pos : 0 < (29 - 11 * Real.sqrt 5) / 4 := by
    have hsq : (11 * Real.sqrt 5) ^ 2 < 29 ^ 2 := by
      have : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : 11 * Real.sqrt 5 < 29 := by nlinarith [Real.sqrt_nonneg 5]
    linarith
  have hcone : ((1 + Real.sqrt 5) / 2) * u' 0 + ((1 + Real.sqrt 5) / 2) ^ 2 * u' 1 <= u' 2 := by
    have hnn : 0 <= u' 2 - ((1 + Real.sqrt 5) / 2) * u' 0 - ((1 + Real.sqrt 5) / 2) ^ 2 * u' 1 :=
      nonneg_of_mul_nonneg_right hdiff hc_pos
    linarith
  have h199 : (199 : RR) < 89 * Real.sqrt 5 := by
    have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq : (199 : RR) ^ 2 < (89 * Real.sqrt 5) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 5]
  have hr1 : (144 / 89 : RR) < (1 + Real.sqrt 5) / 2 := by linarith
  have hr2 : (233 / 89 : RR) < ((1 + Real.sqrt 5) / 2) ^ 2 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hphi2 : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by nlinarith
    rw [hphi2]; linarith
  refine ⟨i, ε, hε, hu'u, u' 2 - (144 / 89) * u' 0 - (233 / 89) * u' 1, u' 1 / 89, u' 0 / 89, ?_, by linarith, by linarith, ?_⟩
  · nlinarith
  · ext r
    have h0 : u' 0 = (u' 2 - 144 / 89 * u' 0 - 233 / 89 * u' 1) * 0 + u' 1 / 89 * 0 + u' 0 / 89 * 89 := by ring
    have h1 : u' 1 = (u' 2 - 144 / 89 * u' 0 - 233 / 89 * u' 1) * 0 + u' 1 / 89 * 89 + u' 0 / 89 * 0 := by ring
    have h2 : u' 2 = (u' 2 - 144 / 89 * u' 0 - 233 / 89 * u' 1) * 1 + u' 1 / 89 * 233 + u' 0 / 89 * 144 := by ring
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
def a4_act (i : Fin 12) (q : Fin 4 -> RR) : Fin 4 -> RR :=
match i.1 with
|0=>(fun k=>match k.1 with|0=>q 0|1=>q 1|2=>q 2|_=>q 3)
|1=>(fun k=>match k.1 with|0=>q 0|1=>q 1|2=>-q 2|_=>-q 3)
|2=>(fun k=>match k.1 with|0=>q 0|1=>-q 1|2=>q 2|_=>-q 3)
|3=>(fun k=>match k.1 with|0=>q 0|1=>-q 1|2=>-q 2|_=>q 3)
|4=>(fun k=>match k.1 with|0=>q 0|1=>q 2|2=>q 3|_=>q 1)
|5=>(fun k=>match k.1 with|0=>q 0|1=>q 2|2=>-q 3|_=>-q 1)
|6=>(fun k=>match k.1 with|0=>q 0|1=>-q 2|2=>q 3|_=>-q 1)
|7=>(fun k=>match k.1 with|0=>q 0|1=>-q 2|2=>-q 3|_=>q 1)
|8=>(fun k=>match k.1 with|0=>q 0|1=>q 3|2=>q 1|_=>q 2)
|9=>(fun k=>match k.1 with|0=>q 0|1=>q 3|2=>-q 1|_=>-q 2)
|10=>(fun k=>match k.1 with|0=>q 0|1=>-q 3|2=>q 1|_=>-q 2)
|11=>(fun k=>match k.1 with|0=>q 0|1=>-q 3|2=>-q 1|_=>q 2)
|_=>q
lemma a4_act_norm (i : Fin 12) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    a4_act i q ⬝ᵥ a4_act i q = 1 := by
  fin_cases i <;> simp [a4_act, dotProduct, Fin.sum_univ_four] at hq ⊢ <;> linear_combination hq
lemma a4_act_q0 (i : Fin 12) (q : Fin 4 -> RR) : a4_act i q 0 = q 0 := by
  fin_cases i <;> rfl
def A4_entry (i : Fin 12) : Fin 3 -> Fin 3 -> ℤ :=
  match i.1 with
  | 0 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 1 | 1 => 0 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => 1 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => 1)
    | _ => fun _ => 0)
  | 1 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 1 | 1 => 0 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => -1 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => -1)
    | _ => fun _ => 0)
  | 2 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => -1 | 1 => 0 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => 1 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => -1)
    | _ => fun _ => 0)
  | 3 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => -1 | 1 => 0 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => -1 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => 1)
    | _ => fun _ => 0)
  | 4 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => 1 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => 1)
    | 2 => (fun c => match c.1 with | 0 => 1 | 1 => 0 | _ => 0)
    | _ => fun _ => 0)
  | 5 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => 1 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => -1)
    | 2 => (fun c => match c.1 with | 0 => -1 | 1 => 0 | _ => 0)
    | _ => fun _ => 0)
  | 6 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => -1 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => 1)
    | 2 => (fun c => match c.1 with | 0 => -1 | 1 => 0 | _ => 0)
    | _ => fun _ => 0)
  | 7 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => -1 | _ => 0)
    | 1 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => -1)
    | 2 => (fun c => match c.1 with | 0 => 1 | 1 => 0 | _ => 0)
    | _ => fun _ => 0)
  | 8 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => 1)
    | 1 => (fun c => match c.1 with | 0 => 1 | 1 => 0 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => 1 | _ => 0)
    | _ => fun _ => 0)
  | 9 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => 1)
    | 1 => (fun c => match c.1 with | 0 => -1 | 1 => 0 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => -1 | _ => 0)
    | _ => fun _ => 0)
  | 10 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => -1)
    | 1 => (fun c => match c.1 with | 0 => 1 | 1 => 0 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => -1 | _ => 0)
    | _ => fun _ => 0)
  | 11 => (fun r => match r.1 with
    | 0 => (fun c => match c.1 with | 0 => 0 | 1 => 0 | _ => -1)
    | 1 => (fun c => match c.1 with | 0 => -1 | 1 => 0 | _ => 0)
    | 2 => (fun c => match c.1 with | 0 => 0 | 1 => 1 | _ => 0)
    | _ => fun _ => 0)
  | _ => fun _ _ => 0
lemma G_ico_A4_spec : ∀ (i : Fin 12) (r c : Fin 3),
    G_ico_4 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ r c = ⟨4 * A4_entry i r c, 0⟩ := by
  have hc : (List.finRange 12).all (fun i =>
      (List.finRange 3).all (fun r => (List.finRange 3).all (fun c =>
        let lhs := G_ico_4 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ r c
        lhs.a == 4 * A4_entry i r c && lhs.b == 0))) = true := by decide
  intro i r c
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) r (List.mem_finRange r)) c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  cases hl : G_ico_4 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ r c
  simp_all
lemma G_real_A4_entry (i : Fin 12) (r c : Fin 3) :
    G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ r c = (A4_entry i r c : RR) := by
  simp only [G_real, Matrix.of_apply, G_ico_A4_spec, Q5.toReal]
  push_cast; ring
lemma Q_hom_a4_gen (q : Fin 4 -> RR) (e0 e1 e2 : RR) (h0 : e0 ^ 2 = 1) (h1 : e1 ^ 2 = 1)
    (h2 : e2 ^ 2 = 1) (hp : e0 * e1 * e2 = 1) :
    Q_hom (fun k => match k.1 with | 0 => q 0 | 1 => e0 * q 1 | 2 => e1 * q 2 | _ => e2 * q 3) =
      (Matrix.diagonal ![e0, e1, e2]) * Q_hom q * (Matrix.diagonal ![e0, e1, e2])ᵀ := by
  rcases sq_eq_one_iff.mp h0 with rfl | rfl <;>
  rcases sq_eq_one_iff.mp h1 with rfl | rfl <;>
  rcases sq_eq_one_iff.mp h2 with rfl | rfl
  all_goals first
    | (exfalso; linarith)
    | (ext r c; fin_cases r <;> fin_cases c <;>
       simp [Q_hom, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, Fin.sum_univ_three] <;> ring)
lemma Q_hom_cyc1 (q : Fin 4 -> RR) :
    Q_hom (fun k => match k.1 with | 0 => q 0 | 1 => q 2 | 2 => q 3 | _ => q 1) =
      !![0, 1, 0; 0, 0, 1; 1, 0, 0] * Q_hom q * (!![0, 1, 0; 0, 0, 1; 1, 0, 0])ᵀ := by
  ext r c; fin_cases r <;> fin_cases c <;>
  simp [Q_hom, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
lemma Q_hom_cyc2 (q : Fin 4 -> RR) :
    Q_hom (fun k => match k.1 with | 0 => q 0 | 1 => q 3 | 2 => q 1 | _ => q 2) =
      !![0, 0, 1; 1, 0, 0; 0, 1, 0] * Q_hom q * (!![0, 0, 1; 1, 0, 0; 0, 1, 0])ᵀ := by
  ext r c; fin_cases r <;> fin_cases c <;>
  simp [Q_hom, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
lemma a4_act_Q_hom (i : Fin 12) (q : Fin 4 -> RR) :
    Q_hom (a4_act i q) =
      (G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩) * Q_hom q *
        (G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩)ᵀ := by
  have hE : ∀ r c : Fin 3, G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ r c = (A4_entry i r c : RR) :=
    G_real_A4_entry i
  have hG : (G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩) = Matrix.of (fun r c => (A4_entry i r c : RR)) := by
    ext r c; exact hE r c
  rw [hG]
  fin_cases i
  · change Q_hom (a4_act 0 q) = (Matrix.of fun r c => (A4_entry 0 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 0 r c : RR))ᵀ
    have hq := Q_hom_a4_gen q (1) (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 0 q = fun k => match k.1 with | 0 => q 0 | 1 => (1 : RR) * q 1 | 2 => (1 : RR) * q 2 | _ => (1 : RR) * q 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act] <;> norm_num
    rw [hact, hq]
    have hD : Matrix.diagonal ![(1 : RR), (1 : RR), (1 : RR)] = Matrix.of (fun r c => (A4_entry 0 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.of_apply]
    rw [hD]
  · change Q_hom (a4_act 1 q) = (Matrix.of fun r c => (A4_entry 1 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 1 r c : RR))ᵀ
    have hq := Q_hom_a4_gen q (1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 1 q = fun k => match k.1 with | 0 => q 0 | 1 => (1 : RR) * q 1 | 2 => (-1 : RR) * q 2 | _ => (-1 : RR) * q 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act] <;> norm_num
    rw [hact, hq]
    have hD : Matrix.diagonal ![(1 : RR), (-1 : RR), (-1 : RR)] = Matrix.of (fun r c => (A4_entry 1 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.of_apply]
    rw [hD]
  · change Q_hom (a4_act 2 q) = (Matrix.of fun r c => (A4_entry 2 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 2 r c : RR))ᵀ
    have hq := Q_hom_a4_gen q (-1) (1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 2 q = fun k => match k.1 with | 0 => q 0 | 1 => (-1 : RR) * q 1 | 2 => (1 : RR) * q 2 | _ => (-1 : RR) * q 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act] <;> norm_num
    rw [hact, hq]
    have hD : Matrix.diagonal ![(-1 : RR), (1 : RR), (-1 : RR)] = Matrix.of (fun r c => (A4_entry 2 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.of_apply]
    rw [hD]
  · change Q_hom (a4_act 3 q) = (Matrix.of fun r c => (A4_entry 3 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 3 r c : RR))ᵀ
    have hq := Q_hom_a4_gen q (-1) (-1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 3 q = fun k => match k.1 with | 0 => q 0 | 1 => (-1 : RR) * q 1 | 2 => (-1 : RR) * q 2 | _ => (1 : RR) * q 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act] <;> norm_num
    rw [hact, hq]
    have hD : Matrix.diagonal ![(-1 : RR), (-1 : RR), (1 : RR)] = Matrix.of (fun r c => (A4_entry 3 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.of_apply]
    rw [hD]
  · change Q_hom (a4_act 4 q) = (Matrix.of fun r c => (A4_entry 4 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 4 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 2 | 2 => q 3 | _ => q 1
    have hc := Q_hom_cyc1 q
    have hq := Q_hom_a4_gen qc (1) (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 4 q = fun k => match k.1 with | 0 => qc 0 | 1 => (1 : RR) * qc 1 | 2 => (1 : RR) * qc 2 | _ => (1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(1 : RR), (1 : RR), (1 : RR)]) * !![0, 1, 0; 0, 0, 1; 1, 0, 0] =
        Matrix.of (fun r c => (A4_entry 4 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 5 q) = (Matrix.of fun r c => (A4_entry 5 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 5 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 2 | 2 => q 3 | _ => q 1
    have hc := Q_hom_cyc1 q
    have hq := Q_hom_a4_gen qc (1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 5 q = fun k => match k.1 with | 0 => qc 0 | 1 => (1 : RR) * qc 1 | 2 => (-1 : RR) * qc 2 | _ => (-1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(1 : RR), (-1 : RR), (-1 : RR)]) * !![0, 1, 0; 0, 0, 1; 1, 0, 0] =
        Matrix.of (fun r c => (A4_entry 5 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 6 q) = (Matrix.of fun r c => (A4_entry 6 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 6 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 2 | 2 => q 3 | _ => q 1
    have hc := Q_hom_cyc1 q
    have hq := Q_hom_a4_gen qc (-1) (1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 6 q = fun k => match k.1 with | 0 => qc 0 | 1 => (-1 : RR) * qc 1 | 2 => (1 : RR) * qc 2 | _ => (-1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(-1 : RR), (1 : RR), (-1 : RR)]) * !![0, 1, 0; 0, 0, 1; 1, 0, 0] =
        Matrix.of (fun r c => (A4_entry 6 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 7 q) = (Matrix.of fun r c => (A4_entry 7 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 7 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 2 | 2 => q 3 | _ => q 1
    have hc := Q_hom_cyc1 q
    have hq := Q_hom_a4_gen qc (-1) (-1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 7 q = fun k => match k.1 with | 0 => qc 0 | 1 => (-1 : RR) * qc 1 | 2 => (-1 : RR) * qc 2 | _ => (1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(-1 : RR), (-1 : RR), (1 : RR)]) * !![0, 1, 0; 0, 0, 1; 1, 0, 0] =
        Matrix.of (fun r c => (A4_entry 7 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 8 q) = (Matrix.of fun r c => (A4_entry 8 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 8 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 3 | 2 => q 1 | _ => q 2
    have hc := Q_hom_cyc2 q
    have hq := Q_hom_a4_gen qc (1) (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 8 q = fun k => match k.1 with | 0 => qc 0 | 1 => (1 : RR) * qc 1 | 2 => (1 : RR) * qc 2 | _ => (1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(1 : RR), (1 : RR), (1 : RR)]) * !![0, 0, 1; 1, 0, 0; 0, 1, 0] =
        Matrix.of (fun r c => (A4_entry 8 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 9 q) = (Matrix.of fun r c => (A4_entry 9 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 9 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 3 | 2 => q 1 | _ => q 2
    have hc := Q_hom_cyc2 q
    have hq := Q_hom_a4_gen qc (1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 9 q = fun k => match k.1 with | 0 => qc 0 | 1 => (1 : RR) * qc 1 | 2 => (-1 : RR) * qc 2 | _ => (-1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(1 : RR), (-1 : RR), (-1 : RR)]) * !![0, 0, 1; 1, 0, 0; 0, 1, 0] =
        Matrix.of (fun r c => (A4_entry 9 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 10 q) = (Matrix.of fun r c => (A4_entry 10 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 10 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 3 | 2 => q 1 | _ => q 2
    have hc := Q_hom_cyc2 q
    have hq := Q_hom_a4_gen qc (-1) (1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 10 q = fun k => match k.1 with | 0 => qc 0 | 1 => (-1 : RR) * qc 1 | 2 => (1 : RR) * qc 2 | _ => (-1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(-1 : RR), (1 : RR), (-1 : RR)]) * !![0, 0, 1; 1, 0, 0; 0, 1, 0] =
        Matrix.of (fun r c => (A4_entry 10 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · change Q_hom (a4_act 11 q) = (Matrix.of fun r c => (A4_entry 11 r c : RR)) * Q_hom q * (Matrix.of fun r c => (A4_entry 11 r c : RR))ᵀ
    let qc : Fin 4 -> RR := fun k => match k.1 with | 0 => q 0 | 1 => q 3 | 2 => q 1 | _ => q 2
    have hc := Q_hom_cyc2 q
    have hq := Q_hom_a4_gen qc (-1) (-1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hact : a4_act 11 q = fun k => match k.1 with | 0 => qc 0 | 1 => (-1 : RR) * qc 1 | 2 => (-1 : RR) * qc 2 | _ => (1 : RR) * qc 3 := by
      ext k; fin_cases k <;> dsimp only [a4_act, qc] <;> norm_num
    rw [hact, hq, hc]
    have hD : (Matrix.diagonal ![(-1 : RR), (-1 : RR), (1 : RR)]) * !![0, 0, 1; 1, 0, 0; 0, 1, 0] =
        Matrix.of (fun r c => (A4_entry 11 r c : RR)) := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [A4_entry, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    rw [← hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
lemma a4_q_reduction (q : Fin 4 -> RR) (hq0 : 0 <= q 0) (hq1 : q ⬝ᵥ q = 1) :
    ∃ (i : Fin 12) (q' : Fin 4 -> RR),
      0 <= q' 0 /\ q' ⬝ᵥ q' = 1 /\ 0 <= q' 1 /\ 0 <= q' 2 /\ q' 1 <= |q' 3| /\ q' 2 <= |q' 3| ∧
      Q_hom q' = (G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩) * Q_hom q *
        (G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩)ᵀ := by
  let m := max (|q 1|) (max (|q 2|) (|q 3|))
  have hm3 : m = |q 1| \/ m = |q 2| \/ m = |q 3| := by
    rcases le_total (|q 2|) (|q 3|) with h23 | h32
    · have hmax23 : max (|q 2|) (|q 3|) = |q 3| := max_eq_right h23
      rcases le_total (|q 1|) (|q 3|) with h13 | h31
      · exact Or.inr (Or.inr (by simp [m, hmax23, max_eq_right h13]))
      · exact Or.inl (by simp [m, hmax23, max_eq_left h31])
    · have hmax23 : max (|q 2|) (|q 3|) = |q 2| := max_eq_left h32
      rcases le_total (|q 1|) (|q 2|) with h12 | h21
      · exact Or.inr (Or.inl (by simp [m, hmax23, max_eq_right h12]))
      · exact Or.inl (by simp [m, hmax23, max_eq_left h21])
  have hle1 : |q 1| <= m := le_max_left _ _
  have hle2 : |q 2| <= m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hle3 : |q 3| <= m := le_trans (le_max_right _ _) (le_max_right _ _)
  have pick : ∀ i : Fin 12, 0 <= a4_act i q 1 -> 0 <= a4_act i q 2 →
      a4_act i q 1 <= |a4_act i q 3| -> a4_act i q 2 <= |a4_act i q 3| →
      ∃ (j : Fin 12) (q' : Fin 4 -> RR),
        0 <= q' 0 /\ q' ⬝ᵥ q' = 1 /\ 0 <= q' 1 /\ 0 <= q' 2 /\ q' 1 <= |q' 3| /\ q' 2 <= |q' 3| ∧
        Q_hom q' = (G_real ⟨j.1, Nat.lt_trans j.2 (by decide)⟩) * Q_hom q *
          (G_real ⟨j.1, Nat.lt_trans j.2 (by decide)⟩)ᵀ :=
    fun i h1 h2 h13 h23 =>
      ⟨i, a4_act i q, (a4_act_q0 i q).symm ▸ hq0, a4_act_norm i q hq1, h1, h2, h13, h23, a4_act_Q_hom i q⟩
  rcases hm3 with h1 | h2 | h3
  · rcases le_total 0 (q 2) with hp0 | hn0 <;> rcases le_total 0 (q 3) with hp1 | hn1
    · refine pick 4 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp0, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h1])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp1, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h1])
    · refine pick 5 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp0, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h1])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn1, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h1])
    · refine pick 6 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn0, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h1])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp1, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h1])
    · refine pick 7 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn0, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h1])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn1, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h1])
  · rcases le_total 0 (q 3) with hp0 | hn0 <;> rcases le_total 0 (q 1) with hp1 | hn1
    · refine pick 8 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp0, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h2])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp1, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h2])
    · refine pick 9 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp0, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h2])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn1, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h2])
    · refine pick 10 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn0, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h2])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp1, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h2])
    · refine pick 11 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn0, le_abs_self (q 3), neg_le_abs (q 3)]) hle3) (by rw [h2])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn1, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h2])
  · rcases le_total 0 (q 1) with hp0 | hn0 <;> rcases le_total 0 (q 2) with hp1 | hn1
    · refine pick 0 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp0, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h3])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp1, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h3])
    · refine pick 1 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp0, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h3])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn1, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h3])
    · refine pick 2 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn0, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h3])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hp1, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h3])
    · refine pick 3 (by simp [a4_act]; linarith) (by simp [a4_act]; linarith) ?_ ?_
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn0, le_abs_self (q 1), neg_le_abs (q 1)]) hle1) (by rw [h3])
      · simp [a4_act]; try rw [abs_neg]
        exact le_trans (le_trans (by linarith [hn1, le_abs_self (q 2), neg_le_abs (q 2)]) hle2) (by rw [h3])
structure PN21 where
  p00 : Nat
  p01 : Nat
  p02 : Nat
  p03 : Nat
  p11 : Nat
  p12 : Nat
  p13 : Nat
  p22 : Nat
  p23 : Nat
  p33 : Nat
  n00 : Nat
  n01 : Nat
  n02 : Nat
  n03 : Nat
  n11 : Nat
  n12 : Nat
  n13 : Nat
  n22 : Nat
  n23 : Nat
  n33 : Nat
  eb : Nat
deriving Inhabited
structure V3N where
  x : Nat
  y : Nat
  z : Nat
deriving Inhabited
def q0 : PN21 := ⟨3194,0,1974,0,0,1220,1974,0,3194,754,0,754,0,1220,3194,0,0,754,0,0,24⟩
def q1 : PN21 := ⟨0,0,0,0,754,0,0,3194,754,0,754,3194,0,0,0,0,0,0,0,3194,16⟩
def q2 : PN21 := ⟨0,0,1974,0,0,1220,1974,0,0,0,0,0,0,1220,0,0,0,0,0,0,8⟩
def q3 : PN21 := ⟨1220,0,0,0,0,0,0,1220,1974,0,0,1974,0,0,1220,0,0,0,0,1220,8⟩
def q4 : PN21 := ⟨1974,1220,0,0,0,0,0,0,1220,1974,0,0,0,0,1974,0,0,1974,0,0,8⟩
def q5 : PN21 := ⟨1974,1220,0,1220,0,0,0,0,1220,1974,0,0,1974,0,1974,1220,1974,1974,0,0,16⟩
def q6 : PN21 := ⟨0,1974,1974,0,1220,1220,1974,0,0,1220,1220,0,0,1220,0,0,0,1220,1974,0,16⟩
def q7 : PN21 := ⟨3194,1974,0,0,0,3194,1220,754,1974,0,0,0,1220,754,754,0,0,0,0,3194,24⟩
def q8 : PN21 := ⟨1974,0,1220,1220,0,1220,0,1974,0,0,0,1974,0,0,1974,0,1220,0,1974,1974,16⟩
def q9 : PN21 := ⟨1220,0,0,0,1220,1974,0,0,0,0,0,0,0,1974,0,0,0,1220,0,1220,8⟩
def q10 : PN21 := ⟨1974,0,0,1220,0,1220,0,1974,0,0,0,0,0,0,1974,0,0,0,0,1974,8⟩
def q11 : PN21 := ⟨0,1974,0,0,0,0,1220,0,1974,0,0,0,1220,0,0,0,0,0,0,0,8⟩
def q12 : PN21 := ⟨0,1974,0,1974,0,0,1220,1220,1974,1220,1220,0,1220,0,1220,1974,0,0,0,0,16⟩
def q13 : PN21 := ⟨0,0,0,0,3194,754,0,0,0,754,754,0,0,3194,0,0,0,3194,0,0,16⟩
def q14 : PN21 := ⟨3194,0,0,1974,754,1974,3194,0,1220,0,0,1220,754,0,0,0,0,3194,0,754,24⟩
def q15 : PN21 := ⟨0,0,1974,1974,1220,1974,0,1220,1220,0,1220,1220,0,0,0,0,1974,0,0,1220,16⟩
def q16 : PN21 := ⟨1974,0,1220,0,1974,0,1220,0,0,0,0,0,0,0,0,0,0,1974,0,1974,8⟩
def q17 : PN21 := ⟨0,0,0,1974,0,1974,0,0,1220,0,0,1220,0,0,0,0,0,0,0,0,8⟩
def q18 : PN21 := ⟨1220,0,0,0,0,0,1974,0,0,1220,0,0,1974,0,1220,0,0,1220,0,0,8⟩
def q19 : PN21 := ⟨0,0,0,0,0,0,754,754,0,3194,754,0,3194,0,3194,0,0,0,0,0,16⟩
def q20 : PN21 := ⟨1974,1220,1220,0,1974,0,1220,0,0,0,0,0,0,1974,0,1974,0,1974,1220,1974,16⟩
def q21 : PN21 := ⟨0,0,0,0,3948,0,0,2440,0,0,3948,754,0,0,0,0,0,0,3194,2440,16⟩
def q22 : PN21 := ⟨0,3948,0,0,754,0,0,0,0,3194,754,0,0,0,0,0,0,3194,2440,0,16⟩
def q23 : PN21 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def q24 : PN21 := ⟨0,0,3194,0,0,1974,3194,0,0,0,0,0,0,1974,0,0,0,0,0,0,16⟩
def q25 : PN21 := ⟨0,0,0,754,0,0,0,0,0,0,0,0,1220,0,0,754,1220,0,0,0,8⟩
def q26 : PN21 := ⟨0,1220,0,0,754,0,0,0,0,754,754,0,0,0,0,0,0,754,1220,0,8⟩
def q27 : PN21 := ⟨0,0,0,0,1220,0,0,1220,0,0,1220,754,0,0,0,0,0,0,754,1220,8⟩
def q28 : PN21 := ⟨0,0,0,1974,0,0,0,0,0,0,0,0,3194,0,0,1974,3194,0,0,0,16⟩
def q29 : PN21 := ⟨0,3194,0,0,1974,0,0,0,0,1974,1974,0,0,0,0,0,0,1974,3194,0,16⟩
def q30 : PN21 := ⟨0,0,0,0,3194,0,0,3194,0,0,3194,1974,0,0,0,0,0,0,1974,3194,16⟩
def q31 : PN21 := ⟨0,0,1974,0,1220,0,0,0,0,1220,1220,3194,0,754,0,754,1974,1220,3194,0,24⟩
def q32 : PN21 := ⟨0,1220,0,0,3194,0,754,0,1220,3194,3194,0,754,1974,0,1974,0,3194,0,0,24⟩
def q33 : PN21 := ⟨1974,0,0,0,1974,3194,0,0,0,0,0,0,0,3194,0,0,0,1974,0,1974,16⟩
def q34 : PN21 := ⟨0,0,0,1220,0,0,0,754,0,754,754,0,0,0,754,1220,0,0,0,0,8⟩
def q35 : PN21 := ⟨0,0,0,0,1220,0,0,0,0,1220,1220,0,0,754,0,754,0,1220,0,0,8⟩
def q36 : PN21 := ⟨0,0,754,0,0,0,0,0,0,0,0,1220,0,0,0,0,754,0,1220,0,8⟩
def q37 : PN21 := ⟨0,0,0,3194,0,0,0,1974,0,1974,1974,0,0,0,1974,3194,0,0,0,0,16⟩
def q38 : PN21 := ⟨0,0,0,0,3194,0,0,0,0,3194,3194,0,0,1974,0,1974,0,3194,0,0,16⟩
def q39 : PN21 := ⟨0,0,1974,0,0,0,0,0,0,0,0,3194,0,0,0,0,1974,0,3194,0,16⟩
def q40 : PN21 := ⟨0,0,0,754,1220,754,1974,0,0,1220,1220,3194,1974,0,0,0,0,1220,3194,0,24⟩
def q41 : PN21 := ⟨0,1220,754,1974,3194,1974,0,0,1220,3194,3194,0,0,0,0,0,754,3194,0,0,24⟩
def q42 : PN21 := ⟨0,0,0,0,0,3194,0,1974,0,1974,1974,0,0,3194,1974,0,0,0,0,0,16⟩
def q43 : PN21 := ⟨754,0,0,1220,754,0,0,0,0,0,0,0,0,0,0,1220,0,754,0,754,8⟩
def q44 : PN21 := ⟨0,0,0,754,1220,754,0,0,0,1220,1220,0,0,0,0,0,0,1220,0,0,8⟩
def q45 : PN21 := ⟨0,0,0,0,0,0,754,0,0,0,0,1220,754,0,0,0,0,0,1220,0,8⟩
def q46 : PN21 := ⟨1974,0,0,3194,1974,0,0,0,0,0,0,0,0,0,0,3194,0,1974,0,1974,16⟩
def q47 : PN21 := ⟨0,0,0,1974,3194,1974,0,0,0,3194,3194,0,0,0,0,0,0,3194,0,0,16⟩
def q48 : PN21 := ⟨0,0,0,0,0,0,1974,0,0,0,0,3194,1974,0,0,0,0,0,3194,0,16⟩
def q49 : PN21 := ⟨0,0,0,1974,1220,0,0,1220,0,0,1220,754,3194,0,0,1974,3194,0,754,1220,24⟩
def q50 : PN21 := ⟨0,0,1220,0,3194,754,1220,3194,0,0,3194,1974,0,754,0,0,0,0,1974,3194,24⟩
def q51 : PN21 := ⟨1974,0,0,0,0,0,0,1974,3194,0,0,3194,0,0,1974,0,0,0,0,1974,16⟩
def q52 : PN21 := ⟨0,0,0,0,0,0,0,3948,0,2440,3948,0,754,0,2440,0,3194,0,0,0,16⟩
def q53 : PN21 := ⟨0,754,0,0,0,0,0,0,0,0,0,0,0,1220,0,1220,0,0,754,0,8⟩
def q54 : PN21 := ⟨0,0,0,0,0,0,0,3194,0,3194,3194,0,1974,0,3194,0,1974,0,0,0,16⟩
def q55 : PN21 := ⟨0,1974,0,0,0,0,0,0,0,0,0,0,0,3194,0,3194,0,0,1974,0,16⟩
def q56 : PN21 := ⟨0,0,3194,0,1974,0,0,1974,0,0,1974,0,0,0,0,0,3194,0,0,1974,16⟩
def q57 : PN21 := ⟨0,0,3948,0,3194,0,0,754,0,0,754,0,0,0,0,0,2440,0,0,3194,16⟩
def q58 : PN21 := ⟨0,0,0,3194,0,3194,0,0,1974,0,0,1974,0,0,0,0,0,0,0,0,16⟩
def q59 : PN21 := ⟨0,0,0,0,0,0,0,1220,0,1220,1220,0,754,0,1220,0,754,0,0,0,8⟩
def q60 : PN21 := ⟨0,0,1220,0,754,0,0,754,0,0,754,0,0,0,0,0,1220,0,0,754,8⟩
def q61 : PN21 := ⟨0,754,0,0,1220,1974,0,1220,754,0,1220,0,3194,1974,0,0,3194,0,0,1220,24⟩
def q62 : PN21 := ⟨754,1220,0,0,0,0,0,754,0,0,0,0,0,0,754,0,0,0,1220,754,8⟩
def q63 : PN21 := ⟨0,0,0,0,0,1974,0,0,0,0,0,0,3194,1974,0,0,3194,0,0,0,16⟩
def q64 : PN21 := ⟨1974,3194,0,0,0,0,0,1974,0,0,0,0,0,0,1974,0,0,0,3194,1974,16⟩
def q65 : PN21 := ⟨0,1974,0,0,3194,0,0,3194,1974,0,3194,0,0,0,0,0,0,0,0,3194,16⟩
def q66 : PN21 := ⟨0,1974,1220,754,3194,0,1220,3194,1974,0,3194,0,0,0,0,754,0,0,0,3194,24⟩
def q67 : PN21 := ⟨0,0,0,0,1974,0,0,0,3194,1974,1974,3194,0,0,0,0,0,1974,0,0,16⟩
def q68 : PN21 := ⟨0,0,0,0,0,754,0,0,0,0,0,0,1220,754,0,0,1220,0,0,0,8⟩
def q69 : PN21 := ⟨0,754,0,0,1220,0,0,1220,754,0,1220,0,0,0,0,0,0,0,0,1220,8⟩
def q70 : PN21 := ⟨0,0,3194,0,1220,1974,3194,1220,0,0,1220,754,0,1974,0,0,0,0,754,1220,24⟩
def q71 : PN21 := ⟨3194,1974,0,0,0,0,0,0,1974,3194,0,0,0,0,3194,0,0,3194,0,0,16⟩
def q72 : PN21 := ⟨3194,1974,1220,0,0,754,1220,0,1974,3194,0,0,0,754,3194,0,0,3194,0,0,24⟩
def q73 : PN21 := ⟨0,0,754,0,0,0,3194,3948,0,2440,3948,0,0,0,2440,0,0,0,0,0,16⟩
def q74 : PN21 := ⟨0,754,0,1220,0,1220,0,0,0,0,0,0,0,0,0,0,0,0,754,0,8⟩
def q75 : PN21 := ⟨0,0,1974,0,0,0,1974,3194,0,3194,3194,0,0,0,3194,0,0,0,0,0,16⟩
def q76 : PN21 := ⟨0,0,0,0,0,0,0,0,1974,0,0,1974,0,3194,0,3194,0,0,0,0,16⟩
def q77 : PN21 := ⟨1974,0,3194,0,0,0,0,0,0,1974,0,0,0,0,1974,0,3194,1974,0,0,16⟩
def q78 : PN21 := ⟨754,0,3948,0,0,0,0,0,0,3194,0,0,0,0,3194,0,2440,754,0,0,16⟩
def q79 : PN21 := ⟨0,1974,0,3194,0,3194,0,0,0,0,0,0,0,0,0,0,0,0,1974,0,16⟩
def q80 : PN21 := ⟨1220,0,0,0,1220,0,0,0,0,0,0,0,754,0,0,0,754,1220,0,1220,8⟩
def q81 : PN21 := ⟨0,0,0,0,754,0,1220,754,0,0,754,0,1220,0,0,0,0,0,0,754,8⟩
def q82 : PN21 := ⟨0,754,3194,1974,1220,0,3194,1220,754,0,1220,0,0,0,0,1974,0,0,0,1220,24⟩
def q83 : PN21 := ⟨0,0,3194,1974,0,0,3194,0,0,0,0,0,0,0,0,1974,0,0,0,0,16⟩
def q84 : PN21 := ⟨3194,0,0,0,0,0,0,0,0,3194,0,1974,0,0,3194,0,0,3194,1974,0,16⟩
def q85 : PN21 := ⟨3194,0,1220,754,0,0,1220,0,0,3194,0,1974,0,0,3194,754,0,3194,1974,0,24⟩
def q86 : PN21 := ⟨3194,0,0,1220,0,0,0,0,3194,754,0,754,1974,0,3194,1220,1974,754,0,0,24⟩
def q87 : PN21 := ⟨0,0,0,1220,0,0,0,0,0,0,0,0,1974,0,0,1220,1974,0,0,0,8⟩
def q88 : PN21 := ⟨0,1974,0,0,1220,0,0,0,0,1220,1220,0,0,0,0,0,0,1220,1974,0,8⟩
def q89 : PN21 := ⟨0,0,0,0,1974,0,0,1974,0,0,1974,1220,0,0,0,0,0,0,1220,1974,8⟩
def q90 : PN21 := ⟨0,0,0,1220,1974,0,0,1974,0,0,1974,1220,1974,0,0,1220,1974,0,1220,1974,16⟩
def q91 : PN21 := ⟨1220,0,1974,0,0,1220,1974,1220,1974,0,0,1974,0,1220,1220,0,0,0,0,1220,16⟩
def q92 : PN21 := ⟨3194,0,754,0,754,0,0,0,1220,0,0,1220,0,1974,0,1974,3194,3194,0,754,24⟩
def q93 : PN21 := ⟨0,0,0,0,1220,0,1974,1220,1220,0,1220,1220,1974,1974,0,1974,0,0,0,1220,16⟩
def q94 : PN21 := ⟨1974,0,0,0,1974,0,0,0,0,0,0,0,1220,0,0,0,1220,1974,0,1974,8⟩
def q95 : PN21 := ⟨0,1220,0,1974,0,1974,0,0,0,0,0,0,0,0,0,0,0,0,1220,0,8⟩
def q96 : PN21 := ⟨0,0,0,0,1220,0,1974,1220,0,0,1220,0,1974,0,0,0,0,0,0,1220,8⟩
def q97 : PN21 := ⟨754,0,0,0,3194,0,754,0,0,0,0,0,3194,0,0,0,0,754,0,3194,16⟩
def q98 : PN21 := ⟨0,0,1220,0,0,0,1220,1974,0,1974,1974,0,0,0,1974,0,0,0,0,0,8⟩
def q99 : PN21 := ⟨0,0,0,0,0,0,0,0,1220,0,0,1220,0,1974,0,1974,0,0,0,0,8⟩
def q100 : PN21 := ⟨1220,0,1974,0,0,0,0,0,0,1220,0,0,0,0,1220,0,1974,1220,0,0,8⟩
def q101 : PN21 := ⟨0,0,1220,0,0,0,1220,1974,1220,1974,1974,1220,0,1974,1974,1974,0,0,0,0,16⟩
def q102 : PN21 := ⟨3194,1974,1220,754,0,0,0,754,1974,0,0,0,0,0,754,3194,1220,0,0,3194,24⟩
def q103 : PN21 := ⟨1974,0,0,0,0,0,1220,1974,0,0,0,1974,1220,1220,1974,1220,0,0,1974,1974,16⟩
def q104 : PN21 := ⟨1220,0,0,1974,1220,0,0,0,0,0,0,0,0,0,0,1974,0,1220,0,1220,8⟩
def q105 : PN21 := ⟨0,0,0,1220,1974,1220,0,0,0,1974,1974,0,0,0,0,0,0,1974,0,0,8⟩
def q106 : PN21 := ⟨0,0,0,0,0,0,1220,0,0,0,0,1974,1220,0,0,0,0,0,1974,0,8⟩
def q107 : PN21 := ⟨1220,0,0,1974,1220,0,1220,0,0,0,0,1974,1220,0,0,1974,0,1220,1974,1220,16⟩
def q108 : PN21 := ⟨0,0,0,0,0,1974,0,1220,0,1220,1220,0,0,1974,1220,0,0,0,0,0,8⟩
def q109 : PN21 := ⟨1974,0,0,0,0,0,0,1974,0,0,0,0,0,1220,1974,1220,0,0,0,1974,8⟩
def q110 : PN21 := ⟨0,1974,1220,0,0,0,0,0,1974,0,0,0,0,0,0,0,1220,0,0,0,8⟩
def q111 : PN21 := ⟨754,0,0,0,0,754,0,3194,0,0,0,0,0,3194,3194,0,0,0,0,754,16⟩
def q112 : PN21 := ⟨0,0,0,0,2440,0,0,0,0,3948,3948,0,0,754,0,3194,0,2440,0,0,16⟩
def q113 : PN21 := ⟨0,3194,0,0,0,0,1974,0,3194,0,0,0,1974,0,0,0,0,0,0,0,16⟩
def q114 : PN21 := ⟨0,0,0,3948,0,0,0,3194,0,754,754,0,0,0,3194,2440,0,0,0,0,16⟩
def q115 : PN21 := ⟨0,1974,0,0,0,0,0,1220,0,1220,1220,0,754,3194,1220,3194,754,0,1974,0,24⟩
def q116 : PN21 := ⟨1974,0,0,0,0,0,3194,0,0,1974,0,0,3194,0,1974,0,0,1974,0,0,16⟩
def q117 : PN21 := ⟨0,0,0,1220,0,1220,0,3194,754,3194,3194,754,1974,0,3194,0,1974,0,0,0,24⟩
def q118 : PN21 := ⟨0,0,754,0,0,0,754,1220,1974,1220,1220,1974,0,3194,1220,3194,0,0,0,0,24⟩
def q119 : PN21 := ⟨0,0,0,0,1974,0,3194,1974,0,0,1974,0,3194,0,0,0,0,0,0,1974,16⟩
def q120 : PN21 := ⟨0,0,754,0,0,0,754,1220,0,1220,1220,0,0,0,1220,0,0,0,0,0,8⟩
def q121 : PN21 := ⟨0,0,0,0,0,0,0,0,754,0,0,754,0,1220,0,1220,0,0,0,0,8⟩
def q122 : PN21 := ⟨754,0,1220,0,0,0,0,0,0,754,0,0,0,0,754,0,1220,754,0,0,8⟩
def q123 : PN21 := ⟨0,754,1974,1220,0,1220,1974,3194,0,3194,3194,0,0,0,3194,0,0,0,754,0,24⟩
def q124 : PN21 := ⟨0,3194,0,0,1220,0,1974,0,3194,1220,1220,0,1974,754,0,754,0,1220,0,0,24⟩
def q125 : PN21 := ⟨3194,1220,0,1974,0,1974,754,3194,1220,0,0,0,754,0,3194,0,0,0,0,3194,24⟩
def q126 : PN21 := ⟨3194,0,0,1974,0,1974,0,3194,0,0,0,0,0,0,3194,0,0,0,0,3194,16⟩
def q127 : PN21 := ⟨0,754,0,0,3948,0,0,2440,3194,0,3948,0,0,0,0,0,0,0,0,2440,16⟩
def q128 : PN21 := ⟨754,3948,0,0,0,0,0,3194,0,0,0,0,0,0,754,0,0,0,2440,3194,16⟩
def q129 : PN21 := ⟨0,0,1220,754,0,0,1220,0,0,0,0,0,0,0,0,754,0,0,0,0,8⟩
def q130 : PN21 := ⟨0,0,0,0,754,0,0,0,1220,754,754,1220,0,0,0,0,0,754,0,0,8⟩
def q131 : PN21 := ⟨1220,0,0,0,0,0,0,0,0,1220,0,754,0,0,1220,0,0,1220,754,0,8⟩
def q132 : PN21 := ⟨0,3194,1974,754,1220,754,0,0,3194,1220,1220,0,0,0,0,0,1974,1220,0,0,24⟩
def q133 : PN21 := ⟨3194,1220,754,0,0,0,0,3194,1220,0,0,0,0,1974,3194,1974,754,0,0,3194,24⟩
def q134 : PN21 := ⟨3194,0,0,0,0,0,0,3194,0,0,0,0,0,1974,3194,1974,0,0,0,3194,16⟩
def q135 : PN21 := ⟨0,3194,1974,0,0,0,0,0,3194,0,0,0,0,0,0,0,1974,0,0,0,16⟩
def q136 : PN21 := ⟨3194,0,1220,0,0,3194,0,754,0,0,0,1974,0,754,754,0,1220,0,1974,3194,24⟩
def q137 : PN21 := ⟨0,0,1220,0,1974,0,0,0,0,1974,1974,1974,0,1220,0,1220,1220,1974,1974,0,16⟩
def q138 : PN21 := ⟨1220,1974,0,0,1220,1974,1220,0,1974,0,0,0,1220,1974,0,0,0,1220,0,1220,16⟩
def q139 : PN21 := ⟨0,0,0,1974,0,0,0,1220,0,1220,1220,0,0,0,1220,1974,0,0,0,0,8⟩
def q140 : PN21 := ⟨0,0,0,0,1974,0,0,0,0,1974,1974,0,0,1220,0,1220,0,1974,0,0,8⟩
def q141 : PN21 := ⟨0,0,1220,0,0,0,0,0,0,0,0,1974,0,0,0,0,1220,0,1974,0,8⟩
def q142 : PN21 := ⟨3194,754,0,0,0,1220,0,0,0,754,0,0,1974,1220,3194,0,1974,754,3194,0,24⟩
def q143 : PN21 := ⟨754,0,0,0,0,0,0,0,754,3194,0,3194,0,0,754,0,0,3194,0,0,16⟩
def q144 : PN21 := ⟨0,0,0,0,0,1220,0,0,0,0,0,0,1974,1220,0,0,1974,0,0,0,8⟩
def q145 : PN21 := ⟨1220,1974,0,0,0,0,0,1220,0,0,0,0,0,0,1220,0,0,0,1974,1220,8⟩
def q146 : PN21 := ⟨0,1220,0,0,1974,0,0,1974,1220,0,1974,0,0,0,0,0,0,0,0,1974,8⟩
def q147 : PN21 := ⟨0,1220,0,0,1974,1220,0,1974,1220,0,1974,0,1974,1220,0,0,1974,0,0,1974,16⟩
def q148 : PN21 := ⟨0,0,0,0,1220,1220,0,0,1974,1220,1220,1974,1974,1220,0,0,1974,1220,0,0,16⟩
def q149 : PN21 := ⟨0,0,1974,1220,0,0,1974,0,0,0,0,0,0,0,0,1220,0,0,0,0,8⟩
def q150 : PN21 := ⟨0,0,0,0,1220,0,0,0,1974,1220,1220,1974,0,0,0,0,0,1220,0,0,8⟩
def q151 : PN21 := ⟨1974,0,0,0,0,0,0,0,0,1974,0,1220,0,0,1974,0,0,1974,1220,0,8⟩
def q152 : PN21 := ⟨3194,1220,754,1974,754,1974,0,0,0,0,0,0,0,0,0,0,3194,3194,1220,754,24⟩
def q153 : PN21 := ⟨1220,0,1974,0,0,0,0,0,1220,1220,0,1220,0,1974,1220,1974,1974,1220,0,0,16⟩
def q154 : PN21 := ⟨1974,0,0,0,1974,0,0,0,1220,0,0,1220,1220,1974,0,1974,1220,1974,0,1974,16⟩
def q155 : PN21 := ⟨3194,1220,0,0,754,0,3194,0,0,0,0,0,754,1974,0,1974,0,3194,1220,754,24⟩
def q156 : PN21 := ⟨1220,0,0,1974,0,1974,1974,0,1220,1220,0,1220,1974,0,1220,0,0,1220,0,0,16⟩
def q157 : PN21 := ⟨0,0,0,0,0,0,0,1974,0,1974,1974,0,1220,0,1974,0,1220,0,0,0,8⟩
def q158 : PN21 := ⟨0,1220,0,0,0,0,0,0,0,0,0,0,0,1974,0,1974,0,0,1220,0,8⟩
def q159 : PN21 := ⟨0,0,1974,0,1220,0,0,1220,0,0,1220,0,0,0,0,0,1974,0,0,1220,8⟩
def q160 : PN21 := ⟨0,1220,0,0,0,0,0,1974,0,1974,1974,0,1220,1974,1974,1974,1220,0,1220,0,16⟩
def q161 : PN21 := ⟨3194,0,0,754,0,0,1220,754,0,0,0,1974,1220,0,754,3194,0,0,1974,3194,24⟩
def q162 : PN21 := ⟨0,0,0,1220,1974,1220,1220,0,0,1974,1974,1974,1220,0,0,0,0,1974,1974,0,16⟩
def q163 : PN21 := ⟨0,0,0,0,0,1974,1220,1220,0,1220,1220,1974,1220,1974,1220,0,0,0,1974,0,16⟩
def q164 : PN21 := ⟨3194,754,1974,1220,0,0,1974,0,0,754,0,0,0,0,3194,1220,0,754,3194,0,24⟩
def q165 : PN21 := ⟨1974,0,0,0,0,1220,0,0,0,1974,0,1220,1974,1220,1974,0,1974,1974,1220,0,16⟩
def q166 : PN21 := ⟨1220,1974,0,0,0,1220,0,1220,0,0,0,0,1974,1220,1220,0,1974,0,1974,1220,16⟩
def q167 : PN21 := ⟨0,0,0,3194,0,3194,0,1220,1974,1220,1220,1974,754,0,1220,0,754,0,0,0,24⟩
def q168 : PN21 := ⟨3194,0,1974,0,3194,0,1974,0,0,0,0,0,0,0,0,0,0,3194,0,3194,16⟩
def q169 : PN21 := ⟨3194,0,1974,1220,3194,1220,1974,0,754,0,0,754,0,0,0,0,0,3194,0,3194,24⟩
def q170 : PN21 := ⟨0,0,0,754,2440,3194,0,0,0,3948,3948,0,0,0,0,0,0,2440,0,0,16⟩
def q171 : PN21 := ⟨0,0,0,0,0,1220,0,754,0,754,754,0,0,1220,754,0,0,0,0,0,8⟩
def q172 : PN21 := ⟨1220,0,0,0,0,0,0,1220,0,0,0,0,0,754,1220,754,0,0,0,1220,8⟩
def q173 : PN21 := ⟨0,1220,754,0,0,0,0,0,1220,0,0,0,0,0,0,0,754,0,0,0,8⟩
def q174 : PN21 := ⟨754,0,0,3948,3194,0,0,0,0,0,0,0,0,0,0,2440,0,3194,0,754,16⟩
def q175 : PN21 := ⟨0,1974,754,3194,0,3194,754,1220,0,1220,1220,0,0,0,1220,0,0,0,1974,0,24⟩
def q176 : PN21 := ⟨3194,0,0,0,3194,0,0,0,0,0,0,0,1974,0,0,0,1974,3194,0,3194,16⟩
def q177 : PN21 := ⟨3194,754,0,1220,3194,1220,0,0,0,0,0,0,1974,0,0,0,1974,3194,754,3194,24⟩
def getReP (f v : Nat) : PN21 := match f with
|0=>match v with|0=>q0|1=>q7|_=>q14
|1=>match v with|0=>q21|1=>q31|_=>q40
|2=>match v with|0=>q49|1=>q52|_=>q61
|3=>match v with|0=>q70|1=>q73|_=>q82
|4=>match v with|0=>q86|1=>q92|_=>q102
|5=>match v with|0=>q112|1=>q115|_=>q118
|6=>match v with|0=>q124|1=>q127|_=>q132
|7=>match v with|0=>q136|1=>q142|_=>q152
|8=>match v with|0=>q155|1=>q161|_=>q164
|9=>match v with|0=>q167|1=>q170|_=>q175
|_=>default
def getImP (f v a : Nat) : PN21 := match f with
|0=>match v,a with|0,0=>q1|0,1=>q5|0,_=>q6|1,0=>q8|1,1=>q12|1,_=>q13|2,0=>q15|2,1=>q19|2,_=>q20|_,_=>default
|1=>match v,a with|0,0=>q22|0,1=>q24|0,_=>q25|1,0=>q32|1,1=>q33|1,_=>q34|2,0=>q41|2,1=>q42|2,_=>q43|_,_=>default
|2=>match v,a with|0,0=>q26|0,1=>q50|0,_=>q51|1,0=>q53|1,1=>q57|1,_=>q58|2,0=>q62|2,1=>q66|2,_=>q67|_,_=>default
|3=>match v,a with|0,0=>q26|0,1=>q72|0,_=>q29|1,0=>q74|1,1=>q78|1,_=>q79|2,0=>q62|2,1=>q85|2,_=>q64|_,_=>default
|4=>match v,a with|0,0=>q1|0,1=>q90|0,_=>q91|1,0=>q93|1,1=>q97|1,_=>q101|2,0=>q103|2,1=>q107|2,_=>q111|_,_=>default
|5=>match v,a with|0,0=>q113|0,1=>q36|0,_=>q114|1,0=>q116|1,1=>q60|1,_=>q117|2,0=>q119|2,1=>q122|2,_=>q123|_,_=>default
|6=>match v,a with|0,0=>q125|0,1=>q37|0,_=>q34|1,0=>q128|1,1=>q83|1,_=>q129|2,0=>q133|2,1=>q46|2,_=>q43|_,_=>default
|7=>match v,a with|0,0=>q137|0,1=>q138|0,_=>q13|1,0=>q143|1,1=>q147|1,_=>q148|2,0=>q153|2,1=>q97|2,_=>q154|_,_=>default
|8=>match v,a with|0,0=>q156|0,1=>q19|0,_=>q160|1,0=>q162|1,1=>q163|1,_=>q111|2,0=>q143|2,1=>q165|2,_=>q166|_,_=>default
|9=>match v,a with|0,0=>q56|0,1=>q60|0,_=>q169|1,0=>q135|1,1=>q173|1,_=>q174|2,0=>q77|2,1=>q122|2,_=>q177|_,_=>default
|_=>default
def getNabPF0 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q2|0,0,1=>q3|0,0,_=>q4|0,1,0=>q2|0,1,1=>q3|0,1,_=>q4|0,2,0=>q2|0,2,1=>q3|0,2,_=>q4|1,0,0=>q9|1,0,1=>q10|1,0,_=>q11|1,1,0=>q9|1,1,1=>q10|1,1,_=>q11|1,2,0=>q9|1,2,1=>q10|1,2,_=>q11|2,0,0=>q16|2,0,1=>q17|2,0,_=>q18|2,1,0=>q16|2,1,1=>q17|2,1,_=>q18|2,2,0=>q16|2,2,1=>q17|2,2,_=>q18|_,_,_=>default
def getNabPF1 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q23|0,0,1=>q23|0,0,_=>q23|0,1,0=>q25|0,1,1=>q26|0,1,_=>q27|0,2,0=>q28|0,2,1=>q29|0,2,_=>q30|1,0,0=>q23|1,0,1=>q23|1,0,_=>q23|1,1,0=>q34|1,1,1=>q35|1,1,_=>q36|1,2,0=>q37|1,2,1=>q38|1,2,_=>q39|2,0,0=>q23|2,0,1=>q23|2,0,_=>q23|2,1,0=>q43|2,1,1=>q44|2,1,_=>q45|2,2,0=>q46|2,2,1=>q47|2,2,_=>q48|_,_,_=>default
def getNabPF2 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q28|0,0,1=>q29|0,0,_=>q30|0,1,0=>q23|0,1,1=>q23|0,1,_=>q23|0,2,0=>q25|0,2,1=>q26|0,2,_=>q27|1,0,0=>q54|1,0,1=>q55|1,0,_=>q56|1,1,0=>q23|1,1,1=>q23|1,1,_=>q23|1,2,0=>q59|1,2,1=>q53|1,2,_=>q60|2,0,0=>q63|2,0,1=>q64|2,0,_=>q65|2,1,0=>q23|2,1,1=>q23|2,1,_=>q23|2,2,0=>q68|2,2,1=>q62|2,2,_=>q69|_,_,_=>default
def getNabPF3 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q24|0,0,1=>q51|0,0,_=>q71|0,1,0=>q23|0,1,1=>q23|0,1,_=>q23|0,2,0=>q25|0,2,1=>q26|0,2,_=>q27|1,0,0=>q75|1,0,1=>q76|1,0,_=>q77|1,1,0=>q23|1,1,1=>q23|1,1,_=>q23|1,2,0=>q80|1,2,1=>q74|1,2,_=>q81|2,0,0=>q83|2,0,1=>q67|2,0,_=>q84|2,1,0=>q23|2,1,1=>q23|2,1,_=>q23|2,2,0=>q68|2,2,1=>q62|2,2,_=>q69|_,_,_=>default
def getNabPF4 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q87|0,0,1=>q88|0,0,_=>q89|0,1,0=>q2|0,1,1=>q3|0,1,_=>q4|0,2,0=>q2|0,2,1=>q3|0,2,_=>q4|1,0,0=>q94|1,0,1=>q95|1,0,_=>q96|1,1,0=>q98|1,1,1=>q99|1,1,_=>q100|1,2,0=>q98|1,2,1=>q99|1,2,_=>q100|2,0,0=>q104|2,0,1=>q105|2,0,_=>q106|2,1,0=>q108|2,1,1=>q109|2,1,_=>q110|2,2,0=>q108|2,2,1=>q109|2,2,_=>q110|_,_,_=>default
def getNabPF5 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q34|0,0,1=>q35|0,0,_=>q36|0,1,0=>q37|0,1,1=>q38|0,1,_=>q39|0,2,0=>q23|0,2,1=>q23|0,2,_=>q23|1,0,0=>q59|1,0,1=>q53|1,0,_=>q60|1,1,0=>q54|1,1,1=>q55|1,1,_=>q56|1,2,0=>q23|1,2,1=>q23|1,2,_=>q23|2,0,0=>q120|2,0,1=>q121|2,0,_=>q122|2,1,0=>q75|2,1,1=>q76|2,1,_=>q77|2,2,0=>q23|2,2,1=>q23|2,2,_=>q23|_,_,_=>default
def getNabPF6 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q23|0,0,1=>q23|0,0,_=>q23|0,1,0=>q34|0,1,1=>q35|0,1,_=>q36|0,2,0=>q33|0,2,1=>q126|0,2,_=>q113|1,0,0=>q23|1,0,1=>q23|1,0,_=>q23|1,1,0=>q129|1,1,1=>q130|1,1,_=>q131|1,2,0=>q63|1,2,1=>q64|1,2,_=>q65|2,0,0=>q23|2,0,1=>q23|2,0,_=>q23|2,1,0=>q43|2,1,1=>q44|2,1,_=>q45|2,2,0=>q42|2,2,1=>q134|2,2,_=>q135|_,_,_=>default
def getNabPF7 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q9|0,0,1=>q10|0,0,_=>q11|0,1,0=>q9|0,1,1=>q10|0,1,_=>q11|0,2,0=>q139|0,2,1=>q140|0,2,_=>q141|1,0,0=>q144|1,0,1=>q145|1,0,_=>q146|1,1,0=>q144|1,1,1=>q145|1,1,_=>q146|1,2,0=>q149|1,2,1=>q150|1,2,_=>q151|2,0,0=>q94|2,0,1=>q95|2,0,_=>q96|2,1,0=>q94|2,1,1=>q95|2,1,_=>q96|2,2,0=>q98|2,2,1=>q99|2,2,_=>q100|_,_,_=>default
def getNabPF8 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q16|0,0,1=>q17|0,0,_=>q18|0,1,0=>q157|0,1,1=>q158|0,1,_=>q159|0,2,0=>q16|0,2,1=>q17|0,2,_=>q18|1,0,0=>q104|1,0,1=>q105|1,0,_=>q106|1,1,0=>q108|1,1,1=>q109|1,1,_=>q110|1,2,0=>q104|1,2,1=>q105|1,2,_=>q106|2,0,0=>q149|2,0,1=>q150|2,0,_=>q151|2,1,0=>q144|2,1,1=>q145|2,1,_=>q146|2,2,0=>q149|2,2,1=>q150|2,2,_=>q151|_,_,_=>default
def getNabPF9 (v a b : Nat) : PN21 := match v,a,b with|0,0,0=>q59|0,0,1=>q53|0,0,_=>q60|0,1,0=>q168|0,1,1=>q58|0,1,_=>q116|0,2,0=>q23|0,2,1=>q23|0,2,_=>q23|1,0,0=>q171|1,0,1=>q172|1,0,_=>q173|1,1,0=>q46|1,1,1=>q47|1,1,_=>q48|1,2,0=>q23|1,2,1=>q23|1,2,_=>q23|2,0,0=>q120|2,0,1=>q121|2,0,_=>q122|2,1,0=>q176|2,1,1=>q79|2,1,_=>q119|2,2,0=>q23|2,2,1=>q23|2,2,_=>q23|_,_,_=>default
def getNabP (f v a b : Nat) : PN21 := match f with
  | 0 => getNabPF0 v a b
  | 1 => getNabPF1 v a b
  | 2 => getNabPF2 v a b
  | 3 => getNabPF3 v a b
  | 4 => getNabPF4 v a b
  | 5 => getNabPF5 v a b
  | 6 => getNabPF6 v a b
  | 7 => getNabPF7 v a b
  | 8 => getNabPF8 v a b
  | 9 => getNabPF9 v a b
  | _ => default
def PN21.add (A B : PN21) : PN21 :=
  let ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,an00,an01,an02,an03,an11,an12,an13,an22,an23,an33,aeb⟩ := A
  let ⟨bp00,bp01,bp02,bp03,bp11,bp12,bp13,bp22,bp23,bp33,bn00,bn01,bn02,bn03,bn11,bn12,bn13,bn22,bn23,bn33,beb⟩ := B
  ⟨Nat.add ap00 bp00, Nat.add ap01 bp01, Nat.add ap02 bp02, Nat.add ap03 bp03,
   Nat.add ap11 bp11, Nat.add ap12 bp12, Nat.add ap13 bp13,
   Nat.add ap22 bp22, Nat.add ap23 bp23, Nat.add ap33 bp33,
   Nat.add an00 bn00, Nat.add an01 bn01, Nat.add an02 bn02, Nat.add an03 bn03,
   Nat.add an11 bn11, Nat.add an12 bn12, Nat.add an13 bn13,
   Nat.add an22 bn22, Nat.add an23 bn23, Nat.add an33 bn33, Nat.add aeb beb⟩
def PN21.sub (A B : PN21) : PN21 :=
  let ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,an00,an01,an02,an03,an11,an12,an13,an22,an23,an33,aeb⟩ := A
  let ⟨bp00,bp01,bp02,bp03,bp11,bp12,bp13,bp22,bp23,bp33,bn00,bn01,bn02,bn03,bn11,bn12,bn13,bn22,bn23,bn33,beb⟩ := B
  ⟨Nat.add ap00 bn00, Nat.add ap01 bn01, Nat.add ap02 bn02, Nat.add ap03 bn03,
   Nat.add ap11 bn11, Nat.add ap12 bn12, Nat.add ap13 bn13,
   Nat.add ap22 bn22, Nat.add ap23 bn23, Nat.add ap33 bn33,
   Nat.add an00 bp00, Nat.add an01 bp01, Nat.add an02 bp02, Nat.add an03 bp03,
   Nat.add an11 bp11, Nat.add an12 bp12, Nat.add an13 bp13,
   Nat.add an22 bp22, Nat.add an23 bp23, Nat.add an33 bp33, Nat.add aeb beb⟩
def PN21.scaleN (k : Nat) (A : PN21) : PN21 :=
  let ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,an00,an01,an02,an03,an11,an12,an13,an22,an23,an33,aeb⟩ := A
  ⟨Nat.mul k ap00, Nat.mul k ap01, Nat.mul k ap02, Nat.mul k ap03,
   Nat.mul k ap11, Nat.mul k ap12, Nat.mul k ap13,
   Nat.mul k ap22, Nat.mul k ap23, Nat.mul k ap33,
   Nat.mul k an00, Nat.mul k an01, Nat.mul k an02, Nat.mul k an03,
   Nat.mul k an11, Nat.mul k an12, Nat.mul k an13,
   Nat.mul k an22, Nat.mul k an23, Nat.mul k an33, Nat.mul k aeb⟩
def PN21.lin3N (k0 k1 k2 : Nat) (A B C : PN21) : PN21 :=
  let ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,an00,an01,an02,an03,an11,an12,an13,an22,an23,an33,aeb⟩ := A
  let ⟨bp00,bp01,bp02,bp03,bp11,bp12,bp13,bp22,bp23,bp33,bn00,bn01,bn02,bn03,bn11,bn12,bn13,bn22,bn23,bn33,beb⟩ := B
  let ⟨cp00,cp01,cp02,cp03,cp11,cp12,cp13,cp22,cp23,cp33,cn00,cn01,cn02,cn03,cn11,cn12,cn13,cn22,cn23,cn33,ceb⟩ := C
  let f3 (a b c : Nat) := Nat.add (Nat.mul k0 a) (Nat.add (Nat.mul k1 b) (Nat.mul k2 c))
  ⟨f3 ap00 bp00 cp00, f3 ap01 bp01 cp01, f3 ap02 bp02 cp02, f3 ap03 bp03 cp03,
   f3 ap11 bp11 cp11, f3 ap12 bp12 cp12, f3 ap13 bp13 cp13,
   f3 ap22 bp22 cp22, f3 ap23 bp23 cp23, f3 ap33 bp33 cp33,
   f3 an00 bn00 cn00, f3 an01 bn01 cn01, f3 an02 bn02 cn02, f3 an03 bn03 cn03,
   f3 an11 bn11 cn11, f3 an12 bn12 cn12, f3 an13 bn13 cn13,
   f3 an22 bn22 cn22, f3 an23 bn23 cn23, f3 an33 bn33 cn33, f3 aeb beb ceb⟩
def PN21.shiftDiagNeg (c : Nat) (A : PN21) : PN21 :=
  let ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,an00,an01,an02,an03,an11,an12,an13,an22,an23,an33,aeb⟩ := A
  ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,
   Nat.add an00 c, an01, an02, an03, Nat.add an11 c, an12, an13, Nat.add an22 c, an23, Nat.add an33 c, aeb⟩
def bxor (a b : Bool) : Bool := match a, b with | true, false => true | false, true => true | _, _ => false
def flipPN (s1 s2 s3 : Bool) (M : PN21) : PN21 :=
  let ⟨p00,p01,p02,p03,p11,p12,p13,p22,p23,p33,n00,n01,n02,n03,n11,n12,n13,n22,n23,n33,eb⟩ := M
  let s12 := bxor s1 s2; let s13 := bxor s1 s3; let s23 := bxor s2 s3
  ⟨p00, cond s1 n01 p01, cond s2 n02 p02, cond s3 n03 p03,
   p11, cond s12 n12 p12, cond s13 n13 p13,
   p22, cond s23 n23 p23, p33,
   n00, cond s1 p01 n01, cond s2 p02 n02, cond s3 p03 n03,
   n11, cond s12 p12 n12, cond s13 p13 n13,
   n22, cond s23 p23 n23, n33, eb⟩
def chkNatSR (mp00 mp01 mp02 mp03 mp11 mp12 mp13 mp22 mp23 mp33
              mn00 mn01 mn02 mn03 mn11 mn12 mn13 mn22 mn23 mn33
              eb q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let pq0 := Nat.add (Nat.mul mp00 q0) (Nat.add (Nat.mul mp01 q1) (Nat.add (Nat.mul mp02 q2) (Nat.mul mp03 q3)))
  let pq1 := Nat.add (Nat.mul mp01 q0) (Nat.add (Nat.mul mp11 q1) (Nat.add (Nat.mul mp12 q2) (Nat.mul mp13 q3)))
  let pq2 := Nat.add (Nat.mul mp02 q0) (Nat.add (Nat.mul mp12 q1) (Nat.add (Nat.mul mp22 q2) (Nat.mul mp23 q3)))
  let pq3 := Nat.add (Nat.mul mp03 q0) (Nat.add (Nat.mul mp13 q1) (Nat.add (Nat.mul mp23 q2) (Nat.mul mp33 q3)))
  let nq0 := Nat.add (Nat.mul mn00 q0) (Nat.add (Nat.mul mn01 q1) (Nat.add (Nat.mul mn02 q2) (Nat.mul mn03 q3)))
  let nq1 := Nat.add (Nat.mul mn01 q0) (Nat.add (Nat.mul mn11 q1) (Nat.add (Nat.mul mn12 q2) (Nat.mul mn13 q3)))
  let nq2 := Nat.add (Nat.mul mn02 q0) (Nat.add (Nat.mul mn12 q1) (Nat.add (Nat.mul mn22 q2) (Nat.mul mn23 q3)))
  let nq3 := Nat.add (Nat.mul mn03 q0) (Nat.add (Nat.mul mn13 q1) (Nat.add (Nat.mul mn23 q2) (Nat.mul mn33 q3)))
  let vp := Nat.add (Nat.mul pq0 q0) (Nat.add (Nat.mul pq1 q1) (Nat.add (Nat.mul pq2 q2) (Nat.mul pq3 q3)))
  let vn := Nat.add (Nat.mul nq0 q0) (Nat.add (Nat.mul nq1 q1) (Nat.add (Nat.mul nq2 q2) (Nat.mul nq3 q3)))
  let cp := Nat.shiftRight vp 20
  let cn := Nat.shiftRight vn 20
  let q2N := Nat.add (Nat.mul q0 q0) (Nat.add (Nat.mul q1 q1) (Nat.add (Nat.mul q2 q2) (Nat.mul q3 q3)))
  let absD (a b : Nat) : Nat := cond (Nat.ble b a) (Nat.sub a b) (Nat.sub b a)
  let smq0 := absD (Nat.add (Nat.mul pq0 64) (Nat.mul cn q0)) (Nat.add (Nat.mul nq0 64) (Nat.mul cp q0))
  let smq1 := absD (Nat.add (Nat.mul pq1 64) (Nat.mul cn q1)) (Nat.add (Nat.mul nq1 64) (Nat.mul cp q1))
  let smq2 := absD (Nat.add (Nat.mul pq2 64) (Nat.mul cn q2)) (Nat.add (Nat.mul nq2 64) (Nat.mul cp q2))
  let smq3 := absD (Nat.add (Nat.mul pq3 64) (Nat.mul cn q3)) (Nat.add (Nat.mul nq3 64) (Nat.mul cp q3))
  let e1 := Nat.add (Nat.mul smq0 r0) (Nat.add (Nat.mul smq1 r1) (Nat.add (Nat.mul smq2 r2) (Nat.mul smq3 r3)))
  let s00 := absD (Nat.add (Nat.mul mp00 64) cn) (Nat.add (Nat.mul mn00 64) cp)
  let s11 := absD (Nat.add (Nat.mul mp11 64) cn) (Nat.add (Nat.mul mn11 64) cp)
  let s22 := absD (Nat.add (Nat.mul mp22 64) cn) (Nat.add (Nat.mul mn22 64) cp)
  let s33 := absD (Nat.add (Nat.mul mp33 64) cn) (Nat.add (Nat.mul mn33 64) cp)
  let b01 := Nat.mul (absD mp01 mn01) 64; let b02 := Nat.mul (absD mp02 mn02) 64; let b03 := Nat.mul (absD mp03 mn03) 64
  let b12 := Nat.mul (absD mp12 mn12) 64; let b13 := Nat.mul (absD mp13 mn13) 64; let b23 := Nat.mul (absD mp23 mn23) 64
  let mr0 := Nat.add (Nat.mul s00 r0) (Nat.add (Nat.mul b01 r1) (Nat.add (Nat.mul b02 r2) (Nat.mul b03 r3)))
  let mr1 := Nat.add (Nat.mul b01 r0) (Nat.add (Nat.mul s11 r1) (Nat.add (Nat.mul b12 r2) (Nat.mul b13 r3)))
  let mr2 := Nat.add (Nat.mul b02 r0) (Nat.add (Nat.mul b12 r1) (Nat.add (Nat.mul s22 r2) (Nat.mul b23 r3)))
  let mr3 := Nat.add (Nat.mul b03 r0) (Nat.add (Nat.mul b13 r1) (Nat.add (Nat.mul b23 r2) (Nat.mul s33 r3)))
  let e2 := Nat.add (Nat.mul mr0 r0) (Nat.add (Nat.mul mr1 r1) (Nat.add (Nat.mul mr2 r2) (Nat.mul mr3 r3)))
  let lhs := Nat.add (Nat.mul cp 67108864) (Nat.add (Nat.mul cn q2N) (Nat.mul vp 64))
  let rhs := Nat.add (Nat.mul cn 67108864) (Nat.add (Nat.mul cp q2N) (Nat.add (Nat.mul vn 64) (Nat.add (Nat.mul 2 e1) (Nat.add e2 (Nat.mul 3148804 eb)))))
  Nat.ble (Nat.add rhs 1) lhs
def runDiffPN (A B : PN21) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let ⟨ap00,ap01,ap02,ap03,ap11,ap12,ap13,ap22,ap23,ap33,an00,an01,an02,an03,an11,an12,an13,an22,an23,an33,aeb⟩ := A
  let ⟨bp00,bp01,bp02,bp03,bp11,bp12,bp13,bp22,bp23,bp33,bn00,bn01,bn02,bn03,bn11,bn12,bn13,bn22,bn23,bn33,beb⟩ := B
  chkNatSR (Nat.add ap00 bn00) (Nat.add ap01 bn01) (Nat.add ap02 bn02) (Nat.add ap03 bn03)
           (Nat.add ap11 bn11) (Nat.add ap12 bn12) (Nat.add ap13 bn13) (Nat.add ap22 bn22) (Nat.add ap23 bn23) (Nat.add ap33 bn33)
           (Nat.add an00 bp00) (Nat.add an01 bp01) (Nat.add an02 bp02) (Nat.add an03 bp03)
           (Nat.add an11 bp11) (Nat.add an12 bp12) (Nat.add an13 bp13) (Nat.add an22 bp22) (Nat.add an23 bp23) (Nat.add an33 bp33)
           (Nat.add aeb beb) q0 q1 q2 q3 r0 r1 r2 r3
def run9PN (j0 j1 j2 k0 k1 k2 : PN21) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  runDiffPN j0 k0 q0 q1 q2 q3 r0 r1 r2 r3 && runDiffPN j0 k1 q0 q1 q2 q3 r0 r1 r2 r3 && runDiffPN j0 k2 q0 q1 q2 q3 r0 r1 r2 r3 &&
  runDiffPN j1 k0 q0 q1 q2 q3 r0 r1 r2 r3 && runDiffPN j1 k1 q0 q1 q2 q3 r0 r1 r2 r3 && runDiffPN j1 k2 q0 q1 q2 q3 r0 r1 r2 r3 &&
  runDiffPN j2 k0 q0 q1 q2 q3 r0 r1 r2 r3 && runDiffPN j2 k1 q0 q1 q2 q3 r0 r1 r2 r3 && runDiffPN j2 k2 q0 q1 q2 q3 r0 r1 r2 r3
def minSq (lo hi : Int) : Nat :=
  if 0 < lo then (lo * lo).natAbs else if hi < 0 then (hi * hi).natAbs else 0
def maxSq (lo hi : Int) : Nat :=
  let a := Int.natAbs lo; let b := Int.natAbs hi
  let m := cond (Nat.ble b a) a b
  Nat.mul m m
def checkClamp (dLo dHi : Int) (lo0 hi0 lo1 hi1 lo2 hi2 : Int) : Bool :=
  let s2Lo := Nat.add (minSq lo0 hi0) (Nat.add (minSq lo1 hi1) (minSq lo2 hi2))
  let s2Hi := Nat.add (maxSq lo0 hi0) (Nat.add (maxSq lo1 hi1) (maxSq lo2 hi2))
  if dLo < 2048 || dHi < dLo then false
  else
    let dlN := dLo.natAbs; let dhN := dHi.natAbs
    (Nat.beq dlN 2048 || Nat.ble (Nat.add (Nat.mul dlN dlN) s2Hi) 16777216) &&
    Nat.ble 16777216 (Nat.add (Nat.mul dhN dhN) s2Lo)
def mkQR_PN (dom : Nat) (dp : Bool) (dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 : Int) :
    (Bool × Bool × Bool × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  let dl := cond dp dLo (-dHi)
  let dh := cond dp dHi (-dLo)
  let (l0,h0,l1,h1,l2,h2,l3,h3) :=
    if Nat.beq dom 0 then (dl,dh,lo0,hi0,lo1,hi1,lo2,hi2)
    else if Nat.beq dom 1 then (lo0,hi0,dl,dh,lo1,hi1,lo2,hi2)
    else if Nat.beq dom 2 then (lo0,hi0,lo1,hi1,dl,dh,lo2,hi2)
    else (lo0,hi0,lo1,hi1,lo2,hi2,dl,dh)
  let s0 := l0 < 0 || h0 < 0
  let s1 := bxor (l1 < 0 || h1 < 0) s0
  let s2 := bxor (l2 < 0 || h2 < 0) s0
  let s3 := bxor (l3 < 0 || h3 < 0) s0
  (s1, s2, s3, (l0+h0).natAbs, (l1+h1).natAbs, (l2+h2).natAbs, (l3+h3).natAbs,
               (h0-l0).natAbs, (h1-l1).natAbs, (h2-l2).natAbs, (h3-l3).natAbs)
def checkT1Leaf (dom : Nat) (dp : Bool) (dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 : Int) (j k : Nat) : Bool :=
  if !(checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)) then false
  else
    let (s1,s2,s3,q0,q1,q2,q3,r0,r1,r2,r3) := mkQR_PN dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2
    let fj (v : Nat) := flipPN s1 s2 s3 ((getReP j v).scaleN 25 |>.shiftDiagNeg 1830)
    let fk (v : Nat) := flipPN s1 s2 s3 ((getReP k v).scaleN 25)
    run9PN (fj 0) (fj 1) (fj 2) (fk 0) (fk 1) (fk 2) q0 q1 q2 q3 r0 r1 r2 r3
def checkImLeaf (j k : Nat) (u0 u1 u2 : V3N) (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let chk (u : V3N) :=
    let fj (v : Nat) := flipPN s1 s2 s3 (PN21.lin3N u.x u.y u.z (getImP j v 0) (getImP j v 1) (getImP j v 2))
    let fk (v : Nat) := flipPN s1 s2 s3 (PN21.lin3N u.x u.y u.z (getImP k v 0) (getImP k v 1) (getImP k v 2))
    run9PN (fj 0) (fj 1) (fj 2) (fk 0) (fk 1) (fk 2) q0 q1 q2 q3 r0 r1 r2 r3
  chk u0 && chk u1 && chk u2
def checkReHi9 (j k : Nat) (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let fj (v : Nat) := flipPN s1 s2 s3 ((getReP j v).scaleN 200 |>.shiftDiagNeg 24117)
  let fk (v : Nat) := flipPN s1 s2 s3 ((getReP k v).scaleN 200)
  run9PN (fj 0) (fj 1) (fj 2) (fk 0) (fk 1) (fk 2) q0 q1 q2 q3 r0 r1 r2 r3
def checkLagDiag (j k e2n : Nat) (u : V3N) (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let n2 := Nat.add (Nat.mul u.x u.x) (Nat.add (Nat.mul u.y u.y) (Nat.mul u.z u.z))
  let pen := Nat.mul (Nat.mul e2n n2) 8039
  let evalN (f v : Nat) :=
    let t0 := PN21.lin3N u.x u.y u.z (getNabP f v 0 0) (getNabP f v 0 1) (getNabP f v 0 2)
    let t1 := PN21.lin3N u.x u.y u.z (getNabP f v 1 0) (getNabP f v 1 1) (getNabP f v 1 2)
    let t2 := PN21.lin3N u.x u.y u.z (getNabP f v 2 0) (getNabP f v 2 1) (getNabP f v 2 2)
    PN21.lin3N u.x u.y u.z t0 t1 t2
  let fj (v : Nat) := flipPN s1 s2 s3 ((((getReP j v).scaleN n2).sub (evalN j v)).scaleN 3000 |>.shiftDiagNeg pen)
  let fk (v : Nat) := flipPN s1 s2 s3 ((((getReP k v).scaleN n2).sub (evalN k v)).scaleN 3000)
  run9PN (fj 0) (fj 1) (fj 2) (fk 0) (fk 1) (fk 2) q0 q1 q2 q3 r0 r1 r2 r3
def checkLagLeaf (j k e2n : Nat) (u0 u1 u2 : V3N) (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let okPair (a b : V3N) :=
    let n2a := Nat.add (Nat.mul a.x a.x) (Nat.add (Nat.mul a.y a.y) (Nat.mul a.z a.z))
    let n2b := Nat.add (Nat.mul b.x b.x) (Nat.add (Nat.mul b.y b.y) (Nat.mul b.z b.z))
    let dab := Nat.add (Nat.mul a.x b.x) (Nat.add (Nat.mul a.y b.y) (Nat.mul a.z b.z))
    let c := Nat.sub 2000 e2n
    let lhs := Nat.mul (Nat.mul c c) (Nat.mul n2a n2b)
    let rhs := Nat.mul (Nat.mul 2000 dab) (Nat.mul 2000 dab)
    Nat.ble lhs rhs
  if !(Nat.ble e2n 2000 && okPair u0 u1 && okPair u0 u2 && okPair u1 u2) then false
  else
    checkLagDiag j k e2n u0 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 &&
    checkLagDiag j k e2n u1 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 &&
    checkLagDiag j k e2n u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 &&
    checkReHi9 j k s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3
def checkRecLeaf (j k : Nat) (u0 u1 u2 : V3N) (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : Nat) : Bool :=
  let mkTb (f v : Nat) (u : V3N) :=
    (PN21.lin3N u.x u.y u.z (getNabP f v 0 0) (getNabP f v 0 1) (getNabP f v 0 2),
     PN21.lin3N u.x u.y u.z (getNabP f v 1 0) (getNabP f v 1 1) (getNabP f v 1 2),
     PN21.lin3N u.x u.y u.z (getNabP f v 2 0) (getNabP f v 2 1) (getNabP f v 2 2))
  let j0 := (getReP j 0, getReP j 1, getReP j 2)
  let k0 := (getReP k 0, getReP k 1, getReP k 2)
  let tj_0 := (mkTb j 0 u0, mkTb j 1 u0, mkTb j 2 u0)
  let tj_1 := (mkTb j 0 u1, mkTb j 1 u1, mkTb j 2 u1)
  let tj_2 := (mkTb j 0 u2, mkTb j 1 u2, mkTb j 2 u2)
  let tk_0 := (mkTb k 0 u0, mkTb k 1 u0, mkTb k 2 u0)
  let tk_1 := (mkTb k 0 u1, mkTb k 1 u1, mkTb k 2 u1)
  let tk_2 := (mkTb k 0 u2, mkTb k 1 u2, mkTb k 2 u2)
  let chkDiag (u : V3N) (tj0 tj1 tj2 tk0 tk1 tk2 : PN21 × PN21 × PN21) :=
    let n2 := Nat.add (Nat.mul u.x u.x) (Nat.add (Nat.mul u.y u.y) (Nat.mul u.z u.z))
    let fj0 := flipPN s1 s2 s3 ((j0.1.scaleN n2).sub (PN21.lin3N u.x u.y u.z tj0.1 tj0.2.1 tj0.2.2))
    let fj1 := flipPN s1 s2 s3 ((j0.2.1.scaleN n2).sub (PN21.lin3N u.x u.y u.z tj1.1 tj1.2.1 tj1.2.2))
    let fj2 := flipPN s1 s2 s3 ((j0.2.2.scaleN n2).sub (PN21.lin3N u.x u.y u.z tj2.1 tj2.2.1 tj2.2.2))
    let fk0 := flipPN s1 s2 s3 ((k0.1.scaleN n2).sub (PN21.lin3N u.x u.y u.z tk0.1 tk0.2.1 tk0.2.2))
    let fk1 := flipPN s1 s2 s3 ((k0.2.1.scaleN n2).sub (PN21.lin3N u.x u.y u.z tk1.1 tk1.2.1 tk1.2.2))
    let fk2 := flipPN s1 s2 s3 ((k0.2.2.scaleN n2).sub (PN21.lin3N u.x u.y u.z tk2.1 tk2.2.1 tk2.2.2))
    run9PN fj0 fj1 fj2 fk0 fk1 fk2 q0 q1 q2 q3 r0 r1 r2 r3
  let chkCross (ua ub : V3N) (tja0 tja1 tja2 tjb0 tjb1 tjb2 tka0 tka1 tka2 tkb0 tkb1 tkb2 : PN21 × PN21 × PN21) :=
    let d2 := Nat.mul 2 (Nat.add (Nat.mul ua.x ub.x) (Nat.add (Nat.mul ua.y ub.y) (Nat.mul ua.z ub.z)))
    let mkC (rj : PN21) (ta tb : PN21 × PN21 × PN21) :=
      let na := PN21.lin3N ua.x ua.y ua.z tb.1 tb.2.1 tb.2.2
      let nb := PN21.lin3N ub.x ub.y ub.z ta.1 ta.2.1 ta.2.2
      flipPN s1 s2 s3 ((rj.scaleN d2).sub (na.add nb))
    run9PN (mkC j0.1 tja0 tjb0) (mkC j0.2.1 tja1 tjb1) (mkC j0.2.2 tja2 tjb2)
           (mkC k0.1 tka0 tkb0) (mkC k0.2.1 tka1 tkb1) (mkC k0.2.2 tka2 tkb2) q0 q1 q2 q3 r0 r1 r2 r3
  chkDiag u0 tj_0.1 tj_0.2.1 tj_0.2.2 tk_0.1 tk_0.2.1 tk_0.2.2 &&
  chkDiag u1 tj_1.1 tj_1.2.1 tj_1.2.2 tk_1.1 tk_1.2.1 tk_1.2.2 &&
  chkDiag u2 tj_2.1 tj_2.2.1 tj_2.2.2 tk_2.1 tk_2.2.1 tk_2.2.2 &&
  chkCross u0 u1 tj_0.1 tj_0.2.1 tj_0.2.2 tj_1.1 tj_1.2.1 tj_1.2.2 tk_0.1 tk_0.2.1 tk_0.2.2 tk_1.1 tk_1.2.1 tk_1.2.2 &&
  chkCross u0 u2 tj_0.1 tj_0.2.1 tj_0.2.2 tj_2.1 tj_2.2.1 tj_2.2.2 tk_0.1 tk_0.2.1 tk_0.2.2 tk_2.1 tk_2.2.1 tk_2.2.2 &&
  chkCross u1 u2 tj_1.1 tj_1.2.1 tj_1.2.2 tj_2.1 tj_2.2.1 tj_2.2.2 tk_1.1 tk_1.2.1 tk_1.2.2 tk_2.1 tk_2.2.1 tk_2.2.2 &&
  checkReHi9 j k s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3
inductive T1Tree where
  | e : T1Tree
  | l (dLo dHi : Int) (j k : Nat) : T1Tree
  | s (axis : Nat) (mid : Int) (l r : T1Tree) : T1Tree
def checkT1 (dom : Nat) (dp : Bool) (lo0 hi0 lo1 hi1 lo2 hi2 : Int) : T1Tree -> Bool
  | .e =>
    Nat.ble 50331649 (Nat.mul 4 (Nat.add (minSq lo0 hi0) (Nat.add (minSq lo1 hi1) (minSq lo2 hi2)))) ||
    (if Nat.beq dom 0 then
       let mq3 := cond (Nat.ble (Int.natAbs hi2) (Int.natAbs lo2)) (Int.natAbs lo2) (Int.natAbs hi2)
       (0 < lo0 && Nat.ble (Nat.add mq3 1) lo0.natAbs) || (0 < lo1 && Nat.ble (Nat.add mq3 1) lo1.natAbs)
     else
       let s2Lo := Nat.add (minSq lo0 hi0) (Nat.add (minSq lo1 hi1) (minSq lo2 hi2))
       let maxQ3 := Nat.sub 16777216 s2Lo
       (0 < lo1 && Nat.ble (Nat.add maxQ3 1) (Nat.mul lo1.natAbs lo1.natAbs)) ||
       (0 < lo2 && Nat.ble (Nat.add maxQ3 1) (Nat.mul lo2.natAbs lo2.natAbs)))
  | .s ax mid l r =>
    if Nat.beq ax 0 then lo0 <= mid && mid <= hi0 && checkT1 dom dp lo0 mid lo1 hi1 lo2 hi2 l && checkT1 dom dp mid hi0 lo1 hi1 lo2 hi2 r
    else if Nat.beq ax 1 then lo1 <= mid && mid <= hi1 && checkT1 dom dp lo0 hi0 lo1 mid lo2 hi2 l && checkT1 dom dp lo0 hi0 mid hi1 lo2 hi2 r
    else lo2 <= mid && mid <= hi2 && checkT1 dom dp lo0 hi0 lo1 hi1 lo2 mid l && checkT1 dom dp lo0 hi0 lo1 hi1 mid hi2 r
  | .l dLo dHi j k => checkT1Leaf dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 j k
inductive T2Tree where
  | e : T2Tree
  | i (dLo dHi : Int) (j k : Nat) : T2Tree
  | g (dLo dHi : Int) (e2n j k : Nat) : T2Tree
  | r (dLo dHi : Int) (j k : Nat) : T2Tree
  | q (axis : Nat) (mid : Int) (l r : T2Tree) : T2Tree
  | u (edge k1 k2 gm : Nat) (m : V3N) (l r : T2Tree) : T2Tree
def checkT2 (dom : Nat) (dp : Bool) (lo0 hi0 lo1 hi1 lo2 hi2 : Int) (u0 u1 u2 : V3N) : T2Tree -> Bool
  | .e => Nat.ble 50331649 (Nat.mul 4 (Nat.add (minSq lo0 hi0) (Nat.add (minSq lo1 hi1) (minSq lo2 hi2))))
  | .q ax mid l r =>
    if Nat.beq ax 0 then lo0 <= mid && mid <= hi0 && checkT2 dom dp lo0 mid lo1 hi1 lo2 hi2 u0 u1 u2 l && checkT2 dom dp mid hi0 lo1 hi1 lo2 hi2 u0 u1 u2 r
    else if Nat.beq ax 1 then lo1 <= mid && mid <= hi1 && checkT2 dom dp lo0 hi0 lo1 mid lo2 hi2 u0 u1 u2 l && checkT2 dom dp lo0 hi0 mid hi1 lo2 hi2 u0 u1 u2 r
    else lo2 <= mid && mid <= hi2 && checkT2 dom dp lo0 hi0 lo1 hi1 lo2 mid u0 u1 u2 l && checkT2 dom dp lo0 hi0 lo1 hi1 mid hi2 u0 u1 u2 r
  | .u edge k1 k2 gm m l r =>
    let (a, b) := if Nat.beq edge 0 then (u1, u2) else if Nat.beq edge 1 then (u2, u0) else (u0, u1)
    let okM := Nat.ble 1 gm && Nat.ble 1 k1 && Nat.ble 1 k2 &&
      Nat.beq (Nat.mul gm m.x) (Nat.add (Nat.mul k1 a.x) (Nat.mul k2 b.x)) &&
      Nat.beq (Nat.mul gm m.y) (Nat.add (Nat.mul k1 a.y) (Nat.mul k2 b.y)) &&
      Nat.beq (Nat.mul gm m.z) (Nat.add (Nat.mul k1 a.z) (Nat.mul k2 b.z))
    if !okM then false
    else if Nat.beq edge 0 then checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 u0 u1 m l && checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 u0 m u2 r
    else if Nat.beq edge 1 then checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 m u1 u2 l && checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 u0 u1 m r
    else checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 u0 m u2 l && checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 m u1 u2 r
  | .i dLo dHi j k =>
    if !(checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)) then false
    else
      let (s1,s2,s3,q0,q1,q2,q3,r0,r1,r2,r3) := mkQR_PN dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2
      checkImLeaf j k u0 u1 u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3
  | .g dLo dHi e2n j k =>
    if !(checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)) then false
    else
      let (s1,s2,s3,q0,q1,q2,q3,r0,r1,r2,r3) := mkQR_PN dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2
      checkLagLeaf j k e2n u0 u1 u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3
  | .r dLo dHi j k =>
    if !(checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)) then false
    else
      let (s1,s2,s3,q0,q1,q2,q3,r0,r1,r2,r3) := mkQR_PN dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2
      checkRecLeaf j k u0 u1 u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3
private abbrev uA0 : V3N := ⟨0,0,1⟩
private abbrev uA1 : V3N := ⟨0,89,233⟩
private abbrev uA2 : V3N := ⟨89,0,144⟩
private abbrev K2 (d : Nat) (p : Bool) (a b c e f g : Int) (t : T2Tree) : Prop := checkT2 d p a b c e f g uA0 uA1 uA2 t = true
def uV0 : V3N := ⟨1958,1335,6663⟩
def uV1 : V3N := ⟨623,0,2193⟩
def uV2 : V3N := ⟨0,89,249⟩
def uV3 : V3N := ⟨0,89,265⟩
def uV4 : V3N := ⟨17622,12015,123614⟩
abbrev m0 : Int := -1024
abbrev m1 : Int := -1536
abbrev m2 : Int := -3072
abbrev m3 : Int := -512
abbrev m4 : Int := -2048
abbrev m5 : Int := -2560
abbrev m6 : Int := -3584
abbrev m7 : Int := -4096
abbrev m8 : Int := -1792
abbrev m9 : Int := -768
abbrev m10 : Int := -1280
abbrev m11 : Int := -2304
abbrev m12 : Int := -2816
abbrev P0 : Int := 1024
abbrev P1 : Int := 1536
abbrev P2 : Int := 2048
abbrev P3 : Int := 512
abbrev P4 : Int := 3072
abbrev P5 : Int := 4096
abbrev P6 : Int := 2560
abbrev P7 : Int := 1280
abbrev P8 : Int := 3584
abbrev P9 : Int := 768
def Z0 : T2Tree := (.i 2048 3030 2 3)
def Z1 : T2Tree := (.i 2048 2710 2 3)
def Z2 : T2Tree := (.i 2048 2851 2 3)
def Z3 : T2Tree := (.i 2598 3008 3 2)
def Z4 : T2Tree := (.i 2048 2710 3 2)
def Z5 : T2Tree := (.i 2048 2509 3 4)
def Z6 : T2Tree := (.r 2048 2897 3 8)
def Z7 : T2Tree := (.r 2048 2710 3 2)
def Z8 : T2Tree := (.i 2048 2509 8 9)
def Z9 : T2Tree := (.i 2048 3030 4 9)
def Z10 : T2Tree := (.i 2598 3008 3 0)
def Z11 : T2Tree := (.i 2048 3030 3 2)
def Z12 : T2Tree := (.r 2048 2509 3 7)
def Z13 : T2Tree := (.i 3357 3763 0 8)
def Z14 : T2Tree := (.i 3620 3933 0 8)
def Z15 : T2Tree := (.r 2048 3397 5 7)
def Z16 : T2Tree := (.r 2048 2509 5 7)
def Z17 : T2Tree := (.i 2048 3030 2 8)
def Z18 : T2Tree := (.i 2048 2290 2 3)
def Z19 : T2Tree := (.i 2048 2232 2 0)
def Z20 : T2Tree := (.i 2048 2509 8 0)
def Z21 : T2Tree := (.i 2048 2710 8 0)
def Z22 : T2Tree := (.r 2757 3397 2 3)
def Z23 : T2Tree := (.i 2048 2232 4 9)
def Z24 : T2Tree := (.i 2048 2509 4 9)
def Z25 : T2Tree := (.r 2048 2710 9 3)
def Z26 : T2Tree := (.r 2048 3198 7 5)
def Z27 : T2Tree := (.i 3029 3621 2 8)
def Z28 : T2Tree := (.i 2048 3239 3 2)
def Z29 : T2Tree := (.i 2963 3309 3 2)
def Z30 : T2Tree := (.i 3156 3832 9 4)
def Z31 : T2Tree := (.r 2048 2456 3 7)
def Z32 : T2Tree := (.r 2048 2710 2 3)
def Z33 : T2Tree := (.r 2048 2710 5 7)
def Z34 : T2Tree := (.i 2048 3198 7 2)
def Z35 : T2Tree := (.i 2048 2885 3 8)
def Z36 : T2Tree := (.r 2048 3397 3 8)
def Z37 : T2Tree := (.i 3238 3966 8 9)
def Z38 : T2Tree := (.i 2048 2456 2 0)
def Z39 : T2Tree := (.i 2048 2710 4 3)
def Z40 : T2Tree := (.i 2048 2509 2 6)
def Z41 : T2Tree := (.i 2048 3030 2 1)
def Z42 : T2Tree := (.i 2346 3239 2 3)
def Z43 : T2Tree := (.i 2231 3157 2 3)
def Z44 : T2Tree := (.i 2455 3157 8 0)
def Z45 : T2Tree := (.i 2048 2290 4 9)
def Z46 : T2Tree := (.i 2048 3397 8 3)
def Z47 : T2Tree := (.i 3029 3621 8 1)
def Z48 : T2Tree := (.i 2048 2290 2 6)
def Z49 : T2Tree := (.r 2455 3548 2 3)
def Z50 : T2Tree := (.r 2048 3030 2 6)
def Z51 : T2Tree := (.i 2048 2509 1 4)
def Z52 : T2Tree := (.i 2048 2986 3 0)
def Z53 : T2Tree := (.i 2048 2456 0 3)
def Z54 : T2Tree := (.r 2048 2710 5 2)
def Z55 : T2Tree := (.i 2048 3239 4 3)
def Z56 : T2Tree := (.r 2048 3397 5 9)
def Z57 : T2Tree := (.i 2048 2290 0 9)
def Z58 : T2Tree := (.g 2048 3239 412 3 9)
def Z59 : T2Tree := (.r 2048 3198 8 9)
def Z60 : T2Tree := (.i 2048 2710 4 7)
def Z61 : T2Tree := (.i 2048 3239 2 8)
def Z62 : T2Tree := (.i 2048 2986 6 3)
def Z63 : T2Tree := (.g 2455 3157 133 3 2)
def Z64 : T2Tree := (.g 2455 3157 117 3 2)
def Z65 : T2Tree := (.i 2048 2456 6 7)
def Z66 : T2Tree := (.i 2048 2173 2 3)
def Z67 : T2Tree := (.r 2048 2710 5 3)
def Z68 : T2Tree := (.i 2048 3030 1 2)
def Z69 : T2Tree := (.i 2048 2456 8 2)
def Z70 : T2Tree := (.i 2048 2509 8 2)
def Z71 : T2Tree := (.i 2048 2290 8 2)
def Z72 : T2Tree := (.i 2048 2851 3 2)
def Z73 : T2Tree := (.i 2048 3397 3 0)
def Z74 : T2Tree := (.i 2048 3358 3 4)
def Z75 : T2Tree := (.i 2048 3239 6 2)
def Z76 : T2Tree := (.i 2048 3397 8 2)
def Z77 : T2Tree := (.i 2048 3198 3 7)
def Z78 : T2Tree := (.i 2048 2290 3 4)
def Z79 : T2Tree := (.i 2048 2509 5 7)
def Z80 : T2Tree := (.i 2048 2232 3 4)
def Z81 : T2Tree := (.r 2048 2851 0 8)
def Z82 : T2Tree := (.r 2048 2509 9 8)
def Z83 : T2Tree := (.r 2289 3115 3 7)
def Z84 : T2Tree := (.r 2157 2986 3 7)
def Z85 : T2Tree := (.i 2048 2805 0 3)
def Z86 : T2Tree := (.i 3620 3966 9 6)
def Z87 : T2Tree := (.i 3238 3728 2 8)
def Z88 : T2Tree := (.r 2048 2710 9 5)
def Z89 : T2Tree := (.r 2048 2509 9 5)
def Z90 : T2Tree := (.r 2048 2232 7 5)
def Z91 : T2Tree := (.r 2048 2897 7 8)
def Z92 : T2Tree := (.i 3692 4096 9 5)
def Z93 : T2Tree := (.i 2048 3198 2 4)
def Z94 : T2Tree := (.r 3238 3763 5 7)
def Z95 : T2Tree := (.i 3156 3657 0 8)
def Z96 : T2Tree := (.i 2048 2897 1 3)
def Z97 : T2Tree := (.r 2048 2897 4 0)
def Z98 : T2Tree := (.r 2048 2710 5 9)
def Z99 : T2Tree := (.r 2289 3548 5 9)
def Z100 : T2Tree := (.i 2048 2710 1 2)
def Z101 : T2Tree := (.i 3434 3832 0 8)
def Z102 : T2Tree := (.i 2048 2456 3 4)
def Z103 : T2Tree := (.i 2048 2986 0 6)
def Z104 : T2Tree := (.r 3357 3763 9 5)
def Z105 : T2Tree := (.i 2048 2897 3 6)
def Z106 : T2Tree := (.i 2048 2710 3 6)
def Z107 : T2Tree := (.r 3472 3798 9 5)
def Z108 : T2Tree := (.r 2048 2710 9 8)
def Z109 : T2Tree := (.i 2709 3435 2 0)
def Z110 : T2Tree := (.i 3156 3657 8 0)
def Z111 : T2Tree := (.i 3238 3966 4 0)
def Z112 : T2Tree := (.i 3620 3966 6 9)
def Z113 : T2Tree := (.i 2048 2456 7 3)
def Z114 : T2Tree := (.i 3797 4096 5 9)
def Z115 : T2Tree := (.i 3029 3621 1 0)
def Z116 : T2Tree := (.i 2804 3511 1 0)
def Z117 : T2Tree := (.q 2 P4 Z25 .e)
def Z118 : T2Tree := (.q 0 P3 Z6 Z81)
def Z119 : T2Tree := (.q 2 P4 Z96 .e)
def Z120 : T2Tree := (.q 2 P4 Z1 .e)
def Z121 : T2Tree := (.q 2 P4 Z6 .e)
def Z122 : T2Tree := (.q 2 m2 .e Z118)
def Z123 : T2Tree := (.q 1 P4 Z121 .e)
def Z124 : T2Tree := (.q 1 m2 .e Z122)
def t1T_0 : T1Tree := (.s 0 P2 (.s 1 P2 (.s 2 m4 (.s 0 P0 (.s 1 P0 (.s 2 m2 (.s 0 P3 (.s 1 P3 (.s 2 m6 .e (.l 2048 2710 5 9)) (.l 2048 2661 5 6)) (.s 1 P3 (.s 2 m6 .e (.s 0 P9 (.l 2048 2661 5 9) (.l 2048 2599 5 3))) (.s 2 m6 .e (.s 0 P9 (.l 2048 2611 5 6) (.s 1 P9 (.s 2 (-3328) (.l 2048 2203 5 3) (.l 2048 2548 5 3)) (.s 2 (-3328) (.l 2048 2127 5 0) (.s 0 896 (.l 2048 2483 5 6) (.s 1 896 (.l 2048 2439 5 3) (.l 2048 2395 5 6))))))))) (.s 0 P3 (.s 1 P3 (.l 2610 3548 5 9) (.s 2 m5 (.l 2455 3157 5 9) (.l 2985 3511 7 9))) (.s 1 P3 (.l 2455 3511 5 9) (.s 2 m5 (.l 2289 3115 5 9) (.l 2850 3473 7 9))))) (.s 2 m2 (.s 0 P3 (.l 2048 2509 5 6) (.s 1 P1 (.s 2 m6 .e (.s 0 P9 (.l 2048 2456 5 6) (.s 1 P7 (.s 2 (-3328) .e (.s 0 896 (.l 2048 2388 5 6) (.s 1 1152 (.s 2 (-3200) (.l 2048 2165 5 0) (.l 2048 2343 5 6)) (.s 2 (-3200) (.l 2048 2100 5 0) (.l 2048 2283 7 6))))) (.s 2 (-3328) .e (.l 2048 2261 7 6))))) (.s 2 m6 .e (.l 2048 2173 7 6)))) (.s 0 P3 (.s 1 P1 (.s 2 m5 (.l 2172 3030 5 9) (.l 2757 3397 7 9)) (.l 2048 3198 7 6)) (.s 1 P1 (.s 2 m5 (.s 0 P9 (.l 2095 2986 7 6) (.s 1 P7 (.s 2 m12 (.l 2157 2685 7 6) (.l 2482 2931 7 9)) (.l 2048 2828 7 6))) (.l 2610 3358 7 9)) (.l 2048 3157 7 6))))) (.s 1 P0 (.s 2 m2 (.s 0 P1 (.s 1 P3 (.l 2048 2509 5 3) (.s 2 m6 .e (.s 0 P7 (.s 1 P9 (.l 2048 2456 5 3) (.s 2 (-3328) .e (.s 0 1152 (.s 1 896 (.l 2048 2388 5 3) (.l 2048 2343 5 3)) (.l 2048 2329 7 3)))) (.l 2048 2333 7 3)))) (.s 1 P3 (.l 2048 2232 5 3) (.s 2 m6 .e (.l 2048 2173 7 3)))) (.s 0 P1 (.s 1 P3 (.s 2 m5 (.l 2172 3030 7 3) (.l 2757 3397 7 3)) (.s 2 m5 (.s 0 P7 (.s 1 P9 (.l 2260 2986 7 3) (.s 2 m12 (.s 0 1152 (.s 1 896 (.l 2282 2685 7 3) (.l 2228 2645 7 3)) (.l 2157 2633 7 3)) (.l 2482 2931 7 9))) (.l 2048 2885 7 3)) (.l 2610 3358 7 9))) (.l 2048 3198 7 3))) (.s 2 m2 (.s 0 P1 (.s 1 P1 (.s 2 m6 .e (.s 0 P7 (.s 1 P7 (.s 2 (-3328) .e (.l 2048 2290 5 0)) (.l 2048 2158 7 0)) (.l 2048 2158 7 3))) .e) .e) (.s 0 P1 (.s 1 P1 (.s 2 m5 (.s 0 P7 (.s 1 P7 (.s 2 m12 (.s 0 1152 (.s 1 1152 (.s 2 (-2944) (.s 0 1088 (.s 1 1088 (.l 2229 2453 7 3) (.l 2197 2425 7 6)) (.l 2164 2425 7 0)) (.l 2335 2599 7 9)) (.l 2091 2544 7 6)) (.l 2048 2544 7 0)) (.l 2360 2851 7 9)) (.l 2048 2746 7 6)) (.l 2048 2746 7 0)) (.l 2346 3239 7 9)) (.s 2 m5 (.l 2048 2611 7 6) (.l 2048 3030 7 6))) (.s 1 P1 (.l 2048 3030 7 3) (.l 2048 2805 7 0)))))) (.s 0 P0 (.s 1 P0 (.l 3238 4096 7 9) (.l 2709 3966 7 2)) (.s 1 P0 (.l 2709 3966 7 1) (.s 2 m0 (.s 0 P1 (.l 2455 3693 7 2) (.s 1 P1 (.l 2455 3511 7 1) (.s 2 m1 (.s 0 1792 (.l 2275 3115 7 2) (.l 2048 2975 7 1)) (.l 2455 3319 7 1)))) (.l 2709 3832 7 2))))) (.s 2 m4 (.s 0 P0 (.s 1 P4 (.s 2 m2 .e (.l 2048 2897 7 6)) .e) (.s 1 P4 (.s 2 m2 .e (.s 0 P1 (.l 2048 2710 7 6) (.l 2048 2456 7 0))) .e)) (.s 0 P0 (.s 1 P4 (.s 2 m0 (.s 0 P3 (.s 1 P6 (.l 2401 3397 7 6) .e) (.s 1 P6 (.s 2 m1 (.l 2231 3157 7 6) .e) .e)) .e) .e) (.s 1 P4 (.s 2 m0 (.s 0 P1 (.s 1 P6 (.s 2 m1 (.l 2048 3030 7 6) .e) .e) (.s 1 P6 (.l 2048 3030 7 2) .e)) .e) .e)))) (.s 1 P2 (.s 2 m4 (.s 0 P4 (.s 1 P0 (.s 2 m2 .e (.l 2048 2897 7 3)) (.s 2 m2 .e (.s 0 P6 (.l 2048 2710 7 3) (.l 2048 2232 7 8)))) .e) (.s 0 P4 (.s 1 P0 (.s 2 m0 (.s 0 P6 (.l 2231 3397 7 3) .e) .e) (.s 2 m0 (.s 0 P6 (.s 1 P1 (.l 2048 3239 7 1) (.s 2 m1 (.l 2048 2805 7 8) .e)) .e) .e)) .e)) (.s 2 m4 (.s 0 P4 (.s 1 P4 (.s 2 m2 .e (.s 0 P6 (.l 2048 2048 7 0) .e)) .e) .e) (.s 0 P4 (.s 1 P4 (.s 2 m0 (.s 0 P6 (.s 1 P6 (.l 2048 2710 7 5) .e) .e) .e) .e) .e))))
def t1T_1 : T1Tree := (.s 0 P2 (.s 1 P2 (.s 2 P2 (.s 0 P0 (.s 1 P0 (.l 3238 4096 0 5) (.l 2709 3966 0 2)) (.s 1 P0 (.l 2709 3966 0 1) (.l 2048 3832 0 5))) (.s 0 P0 (.s 1 P0 (.s 2 P4 (.l 2289 3548 9 5) (.s 0 P3 (.l 2048 2710 9 5) (.l 2048 2661 9 2))) (.s 2 P4 (.s 0 P3 (.s 1 P1 (.s 2 P6 (.l 2757 3397 0 1) (.l 2172 3030 9 5)) (.l 2048 3198 0 1)) (.l 2048 3358 9 1)) (.l 2048 2509 9 1))) (.s 1 P0 (.s 2 P4 (.s 0 P1 (.l 2048 3397 9 5) (.l 2048 3198 0 2)) (.l 2048 2509 9 2)) (.s 2 P4 (.l 2048 3239 9 1) (.l 2048 2290 9 2))))) (.s 2 P2 (.s 0 P0 (.s 1 P4 (.s 2 P0 .e (.s 0 P3 (.s 1 P6 (.l 2401 3397 0 1) .e) (.l 2048 3358 0 1))) .e) (.s 1 P4 (.s 2 P0 .e (.l 2048 3239 3 5)) .e)) (.s 0 P0 (.s 1 P4 (.s 2 P4 (.s 0 P3 (.l 2048 2897 0 1) (.l 2048 2851 0 1)) .e) .e) (.s 1 P4 (.l 2048 2710 9 1) .e)))) (.s 1 P2 (.s 2 P2 (.s 0 P4 (.s 1 P0 (.s 2 P0 .e (.s 0 P6 (.l 2231 3397 0 2) .e)) (.s 2 P0 .e (.l 2048 3239 6 2))) .e) (.s 0 P4 (.s 1 P0 (.s 2 P4 (.s 0 P6 (.l 2048 2897 0 2) (.l 2048 2456 3 2)) .e) (.l 2048 2710 9 2)) .e)) (.s 2 P2 (.s 0 P4 (.s 1 P4 (.s 2 P0 .e (.l 2048 2710 0 5)) .e) .e) (.s 0 P4 (.s 1 P4 (.s 2 P4 (.l 2048 2048 0 1) .e) .e) .e))))
def t1T_2 : T1Tree := (.s 1 P2 (.s 2 P2 (.s 0 P0 (.s 1 P0 (.s 2 P0 (.s 0 P3 (.s 1 P3 (.s 2 P3 (.l 3998 4096 9 7) (.l 3899 4064 9 7)) (.l 3797 4064 9 7)) (.l 3692 4064 9 7)) (.l 3238 3966 9 7)) (.l 2709 3966 9 7)) (.s 1 P0 (.s 2 P0 (.s 0 P1 (.l 3510 3966 9 7) (.l 3238 3798 9 2)) (.l 2709 3832 9 1)) (.s 2 P0 (.l 2709 3832 9 2) (.l 2048 3693 9 1)))) (.s 0 P0 (.l 2048 3548 6 8) (.s 1 P0 (.s 2 P4 (.l 2048 3397 6 1) .e) (.l 2048 3239 3 1)))) (.s 2 P2 (.s 0 P0 (.s 1 P4 (.l 2048 3548 3 7) .e) (.s 1 P4 (.l 2048 3397 3 2) .e)) (.s 0 P0 (.s 1 P4 (.l 2048 2897 0 8) .e) (.s 1 P4 (.s 2 P4 (.l 2048 2710 3 5) .e) .e))))
def t1T_3 : T1Tree := (.s 1 P2 (.s 2 P2 (.s 0 P0 (.s 1 P0 (.s 2 P0 (.s 0 P3 (.l 3797 4096 5 0) (.l 3692 4064 5 0)) (.l 3238 3966 5 0)) (.s 2 P0 (.l 3238 3966 5 0) (.s 0 P3 (.l 2850 3832 2 0) (.s 1 P1 (.l 3029 3798 5 0) (.l 2709 3621 7 0))))) (.s 1 P0 (.s 2 P0 (.s 0 P1 (.l 3510 3966 5 0) (.s 1 P3 (.l 3357 3798 5 6) (.l 3238 3763 5 3))) (.s 0 P1 (.l 3029 3832 5 0) (.s 1 P3 (.l 2850 3657 5 6) (.s 2 P1 (.l 3029 3621 5 0) (.l 2709 3435 7 6))))) (.s 2 P0 (.s 0 P1 (.l 3029 3832 5 0) (.s 1 P1 (.l 3029 3657 5 0) (.s 2 P3 (.l 2850 3473 5 3) (.l 2709 3435 7 3)))) (.s 0 P1 (.s 1 P1 (.s 2 P1 (.l 3114 3693 5 0) (.l 2804 3511 7 0)) (.l 2455 3511 7 0)) (.s 1 P1 (.s 2 P1 (.s 0 1792 (.l 2974 3511 5 0) (.s 1 P7 (.l 2930 3387 5 0) (.l 2804 3299 7 0))) (.l 2455 3319 7 0)) (.l 2048 3319 7 0)))))) (.s 0 P0 (.s 1 P0 (.s 2 P4 (.l 2289 3548 1 0) .e) (.s 2 P4 (.l 2048 3397 7 4) .e)) (.s 1 P0 (.s 2 P4 (.l 2048 3397 7 6) .e) (.s 2 P4 (.l 2048 3239 7 0) .e)))) (.s 2 P2 (.s 0 P0 (.s 1 P4 (.s 2 P0 (.l 2289 3548 2 0) (.l 2048 3397 7 0)) .e) (.s 1 P4 (.s 2 P0 (.s 0 P1 (.s 1 P6 (.l 2610 3397 2 0) (.l 2048 3030 7 3)) (.l 2048 3198 7 3)) (.s 0 P1 (.l 2048 3239 7 0) (.l 2048 3030 7 8))) .e)) (.s 0 P0 (.s 1 P4 (.s 2 P4 (.l 2048 2897 7 4) .e) .e) (.s 1 P4 (.s 2 P4 (.s 0 P1 (.l 2048 2710 7 4) (.l 2048 2456 7 4)) .e) .e))))
def t2T_0_0 : T2Tree := (.q 1 m4 (.q 2 m4 (.q 0 m2 .e (.q 1 m2 .e (.q 2 m2 .e (.i 2048 2048 2 3)))) (.q 0 m2 .e (.q 1 m2 .e (.q 2 m0 (.q 0 m5 (.i 2048 2232 2 1) Z1) (.q 0 m5 (.i 2048 2456 2 1) (.q 1 m5 (.q 2 m3 (.i 2048 2402 2 1) (.u 0 15 22 1 uV0 Z38 (.u 1 7 1185 1 uV1 (.i 2048 2456 2 1) Z38))) (.q 2 m3 Z2 (.u 0 15 22 1 uV0 (.i 2048 2897 2 6) (.i 2048 2897 2 1))))))))) (.q 2 m4 (.q 0 m2 .e (.q 1 m0 (.q 2 m2 .e Z39) (.q 2 m2 .e (.i 2048 2897 0 3)))) (.q 0 m2 (.q 1 m0 (.q 2 m0 (.q 0 m6 .e Z18) Z40) (.q 2 m0 (.i 2048 2509 7 3) (.i 2048 2710 2 5))) (.q 1 m0 (.q 2 m0 (.q 0 m5 Z2 (.i 2048 3239 7 1)) (.q 0 m5 Z41 (.i 2231 3397 2 3))) (.q 2 m0 (.i 2048 3397 4 3) (.i 2289 3548 2 5))))))
def t2T_0_1 : T2Tree := (.q 0 m0 (.q 1 m2 .e (.q 2 m2 .e Z39)) (.q 1 m2 .e (.q 2 m2 .e (.i 2048 2897 8 3))))
def t2T_0_2 : T2Tree := (.q 2 m0 (.q 0 m1 .e (.q 1 m6 .e Z18)) (.q 0 m1 (.q 1 m6 .e (.q 2 m3 (.i 2048 2173 2 0) (.u 0 15 22 1 uV0 Z19 (.u 1 7 1185 1 uV1 (.i 2048 2232 8 1) Z19)))) (.q 1 m6 .e (.q 2 m3 Z38 Z20))))
def t2T_0_3 : T2Tree := (.q 2 m0 (.q 0 m1 Z0 (.q 1 m5 Z2 (.q 2 m1 (.i 2048 3030 4 3) (.u 0 15 22 1 uV0 (.i 2346 3239 7 3) Z42)))) (.q 0 m1 (.q 1 m5 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2048 2758 2 0) (.u 1 7 1185 1 uV1 (.i 2048 2758 2 1) (.i 2048 2758 2 0))) (.u 0 15 22 1 uV0 (.i 2048 2805 2 0) (.u 1 7 1185 1 uV1 (.q 0 m8 (.i 2048 2649 2 1) (.i 2048 2805 8 1)) (.i 2048 2805 2 0)))) (.q 2 m3 Z43 (.u 0 15 22 1 uV0 (.q 0 m8 (.i 2401 3062 2 0) (.r 2598 3198 0 3)) (.u 1 7 1185 1 uV1 (.i 2401 3198 2 1) (.q 0 m8 (.i 2401 3062 2 6) (.g 2598 3198 117 0 3)))))) (.q 1 m5 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 m10 (.i 2048 2885 2 0) (.q 1 m12 (.i 2157 2746 8 6) (.g 2482 2986 133 2 3))) (.u 1 7 1185 1 uV1 (.i 2048 2986 8 1) (.q 0 m10 (.i 2048 2885 2 0) (.q 1 m12 (.i 2157 2746 8 6) (.g 2482 2986 117 2 3))))) (.u 0 15 22 1 uV0 (.g 2172 3030 133 2 3) (.u 1 7 1185 1 uV1 (.i 2172 3030 8 1) (.r 2172 3030 2 3)))) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 m10 (.q 1 m11 (.i 2610 3094 2 6) (.q 2 m9 (.i 2839 3218 7 3) (.r 2918 3269 0 3))) (.q 1 m11 (.q 2 m9 (.u 2 16 1 1 uV2 (.u 2 16 1 1 uV3 (.u 1 9 63647 1 uV4 (.i 2745 3136 8 3) (.i 2745 3136 2 6)) (.i 2745 3136 8 6)) (.i 2745 3136 8 6)) (.g 2827 3188 133 2 3)) (.q 2 m9 (.u 2 16 1 1 uV2 (.u 2 16 1 1 uV3 (.r 2963 3309 0 3) (.i 2963 3309 8 6)) (.i 2963 3309 8 6)) (.g 3039 3358 133 7 3)))) (.u 1 7 1185 1 uV1 (.i 2610 3358 8 1) (.q 0 m10 (.r 2610 3269 0 3) (.r 2745 3358 0 3)))) (.r 2757 3397 0 3)))))
def t2T_0_4 : T2Tree := (.q 1 m2 (.q 2 m0 (.q 0 m3 (.i 2048 2456 4 0) Z8) Z21) (.q 2 m0 (.q 0 m3 (.q 1 m5 (.i 2048 2986 8 3) (.q 2 m1 (.i 2231 3157 8 3) (.u 0 15 22 1 uV0 (.q 0 m9 (.q 1 m11 (.i 2610 3136 8 6) (.i 2839 3309 8 3)) (.i 2697 3358 8 6)) (.u 1 7 1185 1 uV1 (.i 2610 3358 8 1) (.q 0 m9 (.q 1 m11 (.i 2610 3136 8 6) (.i 2839 3309 8 3)) (.i 2697 3358 8 6)))))) (.q 1 m5 (.i 2048 3030 8 3) (.q 2 m1 (.i 2401 3198 8 3) Z22))) (.q 0 m3 (.q 1 m5 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2289 3115 8 6) (.u 1 7 1185 1 uV1 (.i 2289 3115 8 1) (.i 2289 3115 8 6))) Z44) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 m9 (.q 1 m11 (.g 2850 3259 133 2 3) (.g 3061 3426 133 4 3)) (.g 2930 3473 133 4 3)) (.u 1 7 1185 1 uV1 (.i 2850 3473 8 1) (.q 0 m9 (.q 1 m11 (.g 2850 3259 117 2 3) (.g 3061 3426 117 0 3)) (.g 2930 3473 117 4 3)))) (.r 2985 3511 0 3))) (.q 1 m5 (.i 2455 3198 8 0) (.r 2985 3548 2 3)))))
def t2T_0_5 : T2Tree := (.q 0 m0 (.q 1 m0 (.q 2 m2 Z45 (.i 2048 3239 4 6)) (.q 2 m2 (.q 0 m1 Z23 Z24) (.i 2048 3397 4 6))) (.q 1 m0 (.q 2 m2 (.i 2048 2509 7 9) Z46) (.q 2 m2 (.i 2048 2710 7 9) (.q 0 m3 (.i 2289 3511 7 6) (.i 2455 3548 8 1)))))
def t2T_0_6 : T2Tree := (.q 1 m0 (.q 2 m0 (.q 0 m1 (.i 2048 3511 7 3) (.q 1 m1 (.q 2 m1 (.i 2455 3319 4 3) (.u 0 15 22 1 uV0 (.i 2804 3511 7 3) (.u 1 7 1185 1 uV1 (.i 2804 3511 8 3) (.i 2804 3511 7 3)))) (.i 2804 3693 7 1))) (.q 0 m1 (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2709 3435 7 3) (.i 2709 3435 2 3)) (.r 2850 3473 0 3)) (.q 2 m3 (.i 3029 3621 7 3) (.r 3156 3657 0 3))) (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 m10 (.q 1 m8 (.q 2 m9 (.i 3029 3368 7 3) (.g 3103 3416 133 0 3)) (.i 3187 3538 7 3)) (.r 3145 3621 0 3)) (.r 3029 3621 0 3)) (.r 3156 3657 0 3)) (.q 2 m3 (.u 0 15 22 1 uV0 (.r 3318 3798 0 6) (.r 3318 3798 0 6)) (.r 3434 3832 0 3))))) (.q 2 m0 (.q 0 m1 (.i 2709 3657 7 5) (.q 1 m3 (.i 3029 3798 7 1) (.i 3156 3832 7 5))) (.q 0 m1 (.q 1 m3 (.q 2 m3 (.i 3238 3728 7 3) (.i 3357 3763 2 5)) (.i 3357 3798 7 5)) (.r 3510 3966 4 6))))
def t2T_0_7 : T2Tree := (.q 1 m0 (.q 2 m0 (.q 0 m3 (.q 1 m1 (.q 2 m1 (.i 2709 3435 7 1) (.u 0 15 22 1 uV0 (.q 0 m9 (.q 1 m8 (.i 3029 3454 7 3) (.i 3187 3575 7 3)) (.q 1 m8 (.q 2 m10 (.i 3103 3416 7 3) (.g 3217 3501 133 4 3)) (.q 2 m10 (.i 3258 3538 7 6) (.g 3367 3621 133 4 3)))) (.u 1 7 1185 1 uV1 Z47 (.q 0 m9 (.q 1 m8 (.q 2 m10 (.i 3029 3368 7 3) (.r 3145 3454 0 3)) (.i 3187 3575 7 1)) (.g 3103 3621 117 4 3))))) (.i 3029 3798 7 1)) (.q 1 m1 (.q 2 m1 (.i 2850 3473 8 3) (.r 3156 3657 4 3)) (.q 2 m1 (.i 3156 3657 7 1) (.r 3434 3832 4 9)))) (.q 0 m3 (.r 3238 3933 4 3) (.r 3357 3966 4 3))) (.q 2 m0 (.q 0 m3 (.q 1 m3 (.q 2 m1 (.i 3238 3728 7 1) (.i 3510 3900 7 1)) (.i 3357 3933 7 5)) (.i 3357 3966 8 5)) (.r 3692 4096 4 6)))
def t2T_1_0 : T2Tree := (.q 1 m4 (.q 2 P2 (.q 0 m2 .e (.q 1 m2 .e (.q 2 P0 (.q 0 m5 (.r 2048 2456 7 5) (.r 2048 2897 7 5)) (.g 2048 2710 412 7 5)))) (.q 0 m2 .e (.q 1 m2 .e (.q 2 P4 (.r 2048 2048 2 5) .e)))) (.q 2 P2 (.q 0 m2 (.q 1 m0 (.q 2 P0 (.q 0 m6 .e Z40) (.q 0 m6 .e (.q 1 m1 .e (.q 2 P1 Z48 .e)))) (.q 2 P0 (.i 2048 2710 2 5) (.q 0 m6 .e (.q 1 m3 (.q 2 P1 (.i 2048 2456 9 6) (.u 0 15 22 1 uV0 (.i 2048 2173 9 4) (.i 2048 2173 9 6))) (.i 2048 2509 9 8))))) (.q 1 m0 (.q 2 P0 (.q 0 m5 (.q 1 m1 (.q 2 P3 (.i 2048 2805 2 6) (.r 2048 2758 7 5)) (.q 2 P3 (.i 2172 3030 2 1) (.u 0 15 22 1 uV0 (.i 2048 2986 2 0) (.i 2048 2986 2 6)))) (.q 1 m1 (.r 2231 3198 7 5) (.r 2610 3397 0 5))) (.q 0 m5 (.r 2048 2851 7 3) (.r 2048 3239 7 3))) (.q 2 P0 (.q 0 m5 (.i 2289 3198 2 5) (.q 1 m3 (.r 2850 3511 0 5) (.i 2985 3548 9 3))) (.q 0 m5 (.q 1 m3 (.q 2 P1 (.u 0 15 22 1 uV0 (.i 2048 2986 2 0) (.i 2048 2986 2 6)) (.i 2048 2758 2 4)) (.q 2 P1 (.i 2172 3030 9 5) (.i 2048 2805 2 4))) (.q 1 m3 (.q 2 P1 (.r 2610 3358 7 5) (.r 2231 3157 2 5)) (.q 2 P1 (.i 2757 3397 9 5) (.i 2401 3198 9 0))))))) (.q 0 m2 .e (.q 1 m0 Z117 (.q 2 P4 (.q 0 m5 (.i 2048 2456 9 4) (.i 2048 2897 9 4)) .e)))))
def t2T_1_1 : T2Tree := (.q 2 P2 (.q 0 m0 (.q 1 m2 (.q 2 P0 (.q 0 m1 (.q 1 m6 .e (.r 2048 2232 2 5)) Z20) (.r 2048 2290 2 6)) (.q 2 P0 (.q 0 m1 Z26 (.q 1 m5 (.r 2048 3030 2 5) (.r 2610 3397 7 5))) (.r 2048 3239 2 5))) (.q 1 m2 (.q 2 P0 Z21 Z20) (.q 2 P0 (.q 0 m3 (.q 1 m5 (.i 2289 3157 8 0) (.g 2850 3511 412 2 3)) Z49) (.q 0 m3 (.r 2048 3358 2 5) (.q 1 m5 Z50 (.q 2 P1 (.g 2757 3397 412 2 3) (.r 2401 3198 2 6))))))) (.q 0 m0 (.q 1 m2 .e (.q 2 P4 (.q 0 m1 (.r 2048 2456 2 5) (.r 2048 2710 2 5)) .e)) (.q 1 m2 .e (.q 2 P4 (.q 0 m3 (.i 2048 2851 5 0) (.q 1 m5 (.i 2048 2456 5 0) (.i 2048 2897 3 0))) .e))))
def t2T_1_2 : T2Tree := (.q 2 P2 (.q 0 m0 (.q 1 m0 (.q 2 P0 (.r 2709 3832 7 3) (.g 2048 3693 412 7 5)) (.q 2 P0 (.q 0 m1 (.q 1 m3 (.r 3238 3763 0 5) (.r 3357 3798 4 6)) (.r 3510 3966 4 6)) (.q 0 m1 (.q 1 m3 (.r 2709 3621 4 3) (.g 2850 3657 412 4 5)) (.g 3029 3832 412 4 5)))) (.q 1 m0 (.q 2 P0 (.g 3238 3966 412 7 3) (.q 0 m3 (.g 2709 3798 412 7 5) (.q 1 m1 (.r 2850 3657 7 3) (.g 3156 3832 412 7 5)))) (.r 3238 4096 4 5))) (.q 0 m0 (.q 1 m0 (.q 2 P4 (.q 0 m1 (.r 2048 3030 2 3) (.q 1 m1 (.r 2048 3030 2 3) (.q 2 P6 (.g 2346 3239 412 2 5) (.r 2048 2851 9 5)))) (.q 0 m1 .e (.i 2048 2290 5 4))) (.q 2 P4 (.i 2048 3397 9 4) Z51)) (.q 1 m0 (.q 2 P4 (.q 0 m3 (.q 1 m1 (.q 2 P6 (.r 2231 3157 2 5) (.i 2048 2758 3 0)) (.q 2 P6 (.r 2610 3358 7 5) Z52)) (.q 1 m1 (.i 2048 3198 3 0) (.i 2172 3397 3 0))) (.i 2048 2509 5 4)) (.q 2 P4 (.q 0 m3 (.i 2289 3511 9 4) (.i 2455 3548 9 4)) (.i 2048 2710 1 4)))))
def t2T_2_0 : T2Tree := (.q 1 P2 (.q 2 m4 (.q 0 m2 .e (.q 1 P0 (.q 2 m2 .e (.q 0 m5 (.q 1 P3 Z53 (.r 2048 2402 5 2)) (.i 2048 2897 4 1))) (.q 2 m2 .e Z54))) (.q 0 m2 (.q 1 P0 (.q 2 m0 (.i 2048 2509 0 3) (.i 2048 2710 7 3)) (.q 2 m0 (.q 0 m6 .e (.q 1 P1 (.i 2048 2290 0 3) .e)) (.q 0 m6 .e (.q 1 P1 (.q 2 m3 Z53 (.i 2048 2509 9 3)) (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2048 2173 1 3) (.i 2048 2173 0 3)) (.i 2048 2232 9 3)))))) (.q 1 P0 (.q 2 m0 (.i 2048 3397 4 5) (.q 0 m5 (.i 2289 3198 2 5) (.i 2850 3548 2 5))) (.q 2 m0 (.q 0 m5 (.q 1 P1 (.q 2 m1 (.i 2048 2611 0 5) (.i 2048 2851 4 3)) (.r 2048 2611 5 9)) Z55) (.i 2048 3397 4 3))))) (.q 2 m4 (.q 0 m2 .e (.q 1 P4 (.q 2 m2 .e (.r 2048 2048 5 2)) .e)) (.q 0 m2 .e (.q 1 P4 (.q 2 m0 (.r 2048 2710 3 9) (.i 2048 2897 4 3)) .e))))
def t2T_2_1 : T2Tree := (.q 2 m4 (.q 0 m0 (.q 1 P0 (.q 2 m2 Z24 (.q 0 m1 (.q 1 P3 (.i 2048 3198 4 1) (.i 2048 3157 4 1)) Z56)) (.q 2 m2 Z57 (.q 0 m1 (.r 2048 3030 5 9) (.q 1 P1 (.q 2 m5 (.i 2048 2851 4 9) (.i 2346 3239 4 1)) Z9)))) (.q 1 P0 (.q 2 m2 (.q 0 m3 (.i 2048 2661 4 9) (.i 2048 2710 8 9)) (.q 0 m3 (.q 1 P3 (.i 2455 3511 4 6) (.q 2 m5 (.i 2289 3115 4 9) (.i 2850 3473 0 5))) (.q 1 P3 (.i 2610 3548 8 5) (.q 2 m5 (.i 2455 3157 8 1) (.i 2985 3511 0 5))))) (.q 2 m2 (.q 0 m3 (.i 2048 2456 0 9) Z8) (.q 0 m3 (.q 1 P1 (.q 2 m5 (.i 2048 2986 4 9) (.i 2610 3358 4 1)) (.i 2048 3157 4 2)) (.q 1 P1 (.q 2 m5 (.i 2172 3030 0 9) (.i 2757 3397 0 1)) (.i 2048 3198 4 2)))))) (.q 0 m0 (.q 1 P0 (.q 2 m0 (.i 2709 3832 4 5) (.q 0 m1 (.q 1 P3 (.q 2 m3 (.i 3357 3763 4 5) (.i 3472 3798 9 5)) (.i 3238 3763 9 5)) (.r 3510 3966 4 9))) (.q 2 m0 (.q 0 m1 (.i 2048 3511 4 5) (.i 2455 3693 4 1)) (.q 0 m1 (.r 2709 3657 4 9) (.q 1 P1 (.q 2 m3 (.i 3318 3798 4 5) (.g 3434 3832 412 0 9)) (.r 3029 3657 8 9))))) (.q 1 P0 (.r 3238 4096 0 9) (.q 2 m0 (.q 0 m3 (.g 2709 3798 412 8 9) (.r 2850 3832 8 6)) (.q 0 m3 (.r 3238 3933 0 9) (.r 3357 3966 7 2))))))
def t2T_2_2 : T2Tree := (.q 2 m4 (.q 0 m0 (.q 1 P4 (.q 2 m2 .e (.q 0 m1 (.r 2048 2456 5 2) (.i 2048 2710 4 9))) .e) (.q 1 P4 (.q 2 m2 .e (.q 0 m3 (.q 1 P6 (.i 2048 2851 4 2) (.i 2048 2402 4 9)) (.q 1 P6 (.i 2048 2897 4 2) (.i 2048 2456 4 2)))) .e)) (.q 0 m0 (.q 1 P4 (.q 2 m0 Z58 (.q 0 m1 Z59 (.q 1 P6 (.r 2610 3397 8 9) (.r 2048 3030 3 9)))) (.q 2 m0 (.q 0 m1 .e Z45) (.r 2048 2509 3 9))) (.q 1 P4 (.q 2 m0 (.q 0 m3 (.i 2048 3358 4 1) (.q 1 P6 (.r 2401 3397 8 6) (.i 2048 3030 4 1))) (.q 0 m3 (.q 1 P6 (.r 2850 3511 8 2) (.i 2289 3157 4 1)) (.q 1 P6 (.g 2985 3548 412 8 2) (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2455 3157 4 7) (.i 2455 3157 4 1)) (.r 2610 3198 3 2))))) (.q 2 m0 (.i 2048 2509 4 1) Z60))))
def t2T_3_0 : T2Tree := (.q 1 P2 (.q 2 P2 (.q 0 m2 (.q 1 P0 (.q 2 P0 (.i 2048 2710 9 3) (.i 2048 2509 9 8)) (.q 2 P0 (.i 2048 2509 9 3) (.i 2048 2290 9 3))) (.q 1 P0 (.q 2 P0 (.i 2289 3548 9 3) (.i 2048 3397 9 8)) (.q 2 P0 (.q 0 m5 Z0 (.i 2231 3397 2 3)) Z61))) (.q 0 m2 .e (.q 1 P0 (.q 2 P4 (.q 0 m5 (.i 2048 2456 2 4) (.i 2048 2897 2 4)) .e) (.q 2 P4 (.i 2048 2710 2 8) .e)))) (.q 2 P2 (.q 0 m2 .e (.q 1 P4 (.q 2 P0 (.i 2048 2897 6 3) Z1) .e)) (.q 0 m2 .e (.q 1 P4 (.q 2 P4 (.i 2048 2048 2 3) .e) .e))))
def t2T_3_1 : T2Tree := (.q 0 m0 (.q 1 P0 (.q 2 P0 (.q 0 m1 (.q 1 P3 (.i 3357 3798 9 5) (.i 3238 3763 9 3)) (.i 3510 3966 9 1)) (.r 2709 3832 4 5)) (.q 2 P0 (.q 0 m1 (.q 1 P1 (.q 2 P3 (.r 3156 3657 4 2) Z27) (.q 2 P3 (.r 2850 3473 4 2) (.i 2709 3435 2 8))) (.q 1 P1 (.r 3318 3832 4 2) (.q 2 P3 (.r 3156 3657 4 2) (.u 0 15 22 1 uV0 (.q 0 m10 (.i 3029 3538 2 8) (.r 3145 3621 4 2)) (.r 3029 3621 4 2))))) (.i 2048 3693 2 8))) (.q 1 P0 (.r 3238 4096 4 5) (.q 2 P0 (.q 0 m3 (.q 1 P1 (.r 3510 3933 4 2) (.r 3238 3763 0 2)) (.q 1 P1 (.r 3620 3966 0 5) (.r 3357 3798 0 2))) (.q 0 m3 (.q 1 P1 (.i 3029 3798 9 8) (.i 2709 3621 6 8)) (.q 1 P1 (.i 3156 3832 9 8) (.i 2850 3657 6 8))))))
def t2T_3_2 : T2Tree := (.q 0 m0 (.q 1 P0 (.q 2 P4 (.i 2048 3397 9 0) (.q 0 m1 (.i 2048 2232 1 0) (.q 1 P3 Z51 (.q 2 P8 (.i 2048 2456 1 0) .e)))) (.q 2 P4 Z61 (.q 0 m1 .e (.q 1 P1 (.i 2048 2290 1 0) .e)))) (.q 1 P0 (.q 2 P4 (.q 0 m3 (.i 2289 3511 9 0) (.q 1 P3 (.i 2610 3548 9 4) (.q 2 P6 (.i 2985 3511 9 8) (.i 2455 3157 2 8)))) (.q 0 m3 (.q 1 P3 (.i 2048 2661 1 4) (.q 2 P8 (.i 2048 2611 1 4) .e)) (.i 2048 2710 5 0))) (.q 2 P4 (.i 2048 3397 2 8) (.q 0 m3 (.q 1 P1 (.q 2 P8 (.i 2048 2456 1 0) .e) (.q 2 P8 (.i 2048 2173 2 8) .e)) (.i 2048 2509 5 0)))))
def t2T_3_3 : T2Tree := (.q 1 P4 (.q 2 P0 (.q 0 m1 (.q 1 P6 (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 m8 (.i 2401 3062 4 3) (.r 2598 3198 4 2)) (.i 2401 3198 4 3)) (.i 2231 3157 6 3)) (.i 2048 2805 4 3)) (.q 1 P6 (.q 2 P3 (.r 2757 3397 4 2) (.u 0 15 22 1 uV0 (.q 0 m10 (.q 1 2304 (.i 2839 3269 6 8) (.i 2610 3094 6 3)) (.q 1 2304 (.q 2 P9 (.g 3039 3358 133 8 2) (.i 2963 3309 6 8)) (.q 2 P9 (.r 2827 3188 4 2) (.i 2745 3136 6 3)))) (.i 2610 3358 6 3))) (.q 2 P3 (.u 0 15 22 1 uV0 (.r 2172 3030 3 2) (.u 1 7 1185 1 uV1 (.i 2172 3030 4 8) (.g 2172 3030 117 3 2))) (.u 0 15 22 1 uV0 (.q 0 m10 (.i 2048 2885 6 3) (.i 2157 2986 6 3)) Z62)))) (.q 0 m1 Z0 (.q 1 P6 (.i 2048 3239 6 8) (.i 2048 2851 6 3)))) (.q 2 P0 (.q 0 m1 (.i 2048 2232 4 3) (.q 1 P8 (.q 2 P3 (.i 2048 2509 4 3) (.i 2048 2456 4 3)) .e)) (.q 0 m1 .e (.q 1 P8 (.i 2048 2290 6 3) .e))))
def t2T_3_4 : T2Tree := (.q 1 P4 (.q 2 P0 (.q 0 m3 (.q 1 P6 (.q 2 P3 (.g 2985 3511 412 0 2) (.u 0 15 22 1 uV0 (.q 0 m9 (.q 1 2304 (.g 3061 3426 133 0 2) (.q 2 P9 (.r 2930 3259 4 2) (.i 2850 3208 6 7))) (.g 2930 3473 133 0 2)) (.r 2850 3473 4 2))) (.q 2 P3 (.u 0 15 22 1 uV0 Z63 (.u 1 7 1185 1 uV1 (.i 2455 3157 6 1) Z64)) (.u 0 15 22 1 uV0 (.i 2289 3115 6 7) (.u 1 7 1185 1 uV1 (.i 2289 3115 6 1) (.r 2289 3115 3 2))))) (.q 1 P6 (.g 2985 3548 412 0 2) (.q 2 P3 (.u 0 15 22 1 uV0 (.i 2610 3198 6 7) (.u 1 7 1185 1 uV1 (.i 2610 3198 6 1) (.i 2610 3198 4 7))) (.i 2455 3157 6 7)))) (.q 0 m3 (.q 1 P6 (.i 2231 3358 6 8) (.q 2 P1 (.u 0 15 22 1 uV0 (.i 2048 2986 6 7) Z62) (.i 2048 2758 2 8))) (.q 1 P6 (.q 2 P1 (.u 0 15 22 1 uV0 (.i 2757 3397 6 7) (.u 1 7 1185 1 uV1 (.i 2757 3397 6 8) (.i 2757 3397 6 7))) (.i 2401 3198 6 8)) (.q 2 P1 (.i 2172 3030 6 7) (.i 2048 2805 6 7))))) (.q 2 P0 (.q 0 m3 (.q 1 P8 (.q 2 P3 (.i 2048 2661 4 1) (.u 0 15 22 1 uV0 (.i 2048 2611 6 7) (.u 1 7 1185 1 uV1 (.i 2048 2611 6 1) (.i 2048 2611 6 7)))) .e) (.i 2048 2710 6 7)) (.q 0 m3 (.q 1 P8 (.q 2 P1 (.u 0 15 22 1 uV0 Z65 (.u 1 7 1185 1 uV1 (.i 2048 2456 6 3) Z65)) Z66) .e) (.r 2048 2509 3 1))))
def t2T_3_5 : T2Tree := (.q 0 m0 (.q 1 P4 (.q 2 P4 (.i 2048 2710 2 8) .e) .e) (.q 1 P4 (.q 2 P4 (.q 0 m3 (.i 2048 2851 2 8) (.i 2048 2897 2 8)) .e) .e))
def t2T_4_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m2 .e (.q 2 m2 .e (.q 0 P3 (.i 2048 2897 8 9) (.i 2048 2851 8 9)))) (.q 1 m2 .e (.q 2 m2 .e (.q 0 P1 (.r 2048 2710 2 1) (.r 2048 2456 5 9))))) (.q 0 P0 (.q 1 m2 (.q 2 m0 Z8 Z21) (.q 2 m0 (.q 0 P3 (.q 1 m5 (.i 2048 3030 8 0) (.i 2401 3397 8 1)) (.r 2048 3358 2 9)) (.q 0 P3 Z49 (.q 1 m5 (.r 2289 3157 2 9) (.g 2850 3511 412 2 3))))) (.q 1 m2 (.q 2 m0 (.r 2048 2290 2 1) (.q 0 P1 (.q 1 m6 .e (.r 2048 2509 2 1)) (.q 1 m6 .e (.r 2048 2232 2 9)))) (.q 2 m0 (.r 2048 3239 2 9) (.q 0 P1 (.q 1 m5 (.r 2048 3030 2 9) (.g 2610 3397 412 4 1)) (.r 2048 3198 4 9))))))
def t2T_4_1 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m0 (.q 2 m2 (.i 2048 2509 7 9) (.q 0 P3 Z46 (.q 1 m1 (.r 2048 3157 5 9) (.r 2048 3358 5 9)))) (.q 2 m2 (.i 2048 2710 7 9) (.q 0 P3 (.i 2455 3548 7 5) (.i 2289 3511 7 5)))) (.q 1 m0 (.q 2 m2 (.r 2048 2290 5 3) (.q 0 P1 (.q 1 m1 (.r 2048 3030 5 3) (.r 2048 3239 5 9)) (.g 2048 3030 412 5 3))) (.q 2 m2 (.i 2048 2509 7 6) (.i 2048 3397 7 2)))) (.q 0 P0 (.q 1 m0 (.q 2 m0 (.q 0 P3 (.r 2850 3832 4 9) (.r 2709 3798 4 9)) (.r 3238 3966 7 3)) (.r 3238 4096 7 9)) (.q 1 m0 (.q 2 m0 (.q 0 P1 (.r 2455 3693 4 3) (.r 2048 3511 4 3)) (.r 2709 3832 8 9)) (.q 2 m0 (.q 0 P1 (.r 3029 3832 7 9) (.q 1 m3 (.r 2709 3621 7 3) (.q 2 m1 (.i 2850 3473 8 5) (.i 3156 3657 9 5)))) (.q 0 P1 (.r 3510 3966 8 9) (.r 3238 3798 8 3))))))
def t2T_4_2 : T2Tree := (.q 1 m4 (.q 2 m4 (.q 0 P4 (.q 1 m2 .e (.q 2 m2 .e (.r 2048 2048 5 3))) .e) (.q 0 P4 (.q 1 m2 .e (.q 2 m0 (.q 0 P6 (.g 2048 2710 412 5 9) (.r 2048 2232 5 9)) (.r 2048 2897 4 9))) .e)) (.q 2 m4 (.q 0 P4 (.q 1 m0 (.q 2 m2 .e Z67) (.q 2 m2 .e (.i 2048 2897 7 2))) .e) (.q 0 P4 (.q 1 m0 (.q 2 m0 (.q 0 P6 (.r 2048 3239 4 3) (.r 2048 2851 4 3)) (.q 0 P6 (.q 1 m1 (.r 2231 3198 4 9) (.r 2610 3397 8 9)) (.q 1 m1 (.i 2048 2805 1 2) Z68))) (.q 2 m0 (.q 0 P6 (.q 1 m3 (.q 2 m1 (.i 2231 3157 7 2) (.r 2610 3358 8 3)) (.i 2401 3397 1 5)) (.q 1 m3 (.q 2 m1 (.i 2048 2758 7 2) (.i 2048 2986 1 2)) (.i 2048 3030 1 5))) (.q 0 P6 (.i 2850 3548 1 2) (.i 2289 3198 1 2)))) (.q 1 m0 (.q 2 m0 (.q 0 P8 (.q 1 m1 .e (.q 2 m1 .e (.u 0 15 22 1 uV0 (.i 2048 2290 1 5) (.i 2048 2290 1 2)))) .e) (.q 0 P8 (.q 1 m1 (.q 2 m3 (.r 2048 2173 4 9) (.i 2048 2232 1 2)) Z51) .e)) (.q 2 m0 (.q 0 P8 (.i 2048 2509 1 5) .e) (.q 0 P8 (.i 2048 2710 9 2) .e))))))
def t2T_5_0 : T2Tree := (.q 2 P0 (.q 0 P3 Z21 (.q 1 m6 .e (.q 2 P3 (.u 0 15 22 1 uV0 (.i 2048 2661 8 2) (.i 2048 2661 8 0)) (.i 2048 2611 8 2)))) (.q 0 P3 (.q 1 m6 .e (.i 2048 2509 8 7)) (.q 1 m6 .e (.q 2 P1 Z69 (.i 2048 2173 5 2)))))
def t2T_5_1 : T2Tree := (.q 0 P3 (.q 1 m5 (.q 2 P3 (.i 2610 3198 8 0) (.u 0 15 22 1 uV0 (.g 2455 3157 133 2 3) Z44)) (.g 2985 3548 412 2 3)) (.q 1 m5 (.q 2 P3 (.u 0 15 22 1 uV0 (.g 2455 3157 133 2 3) Z44) (.u 0 15 22 1 uV0 (.i 2289 3115 8 2) (.u 1 7 1185 1 uV1 (.q 0 P9 (.i 2387 3115 8 0) (.q 1 m12 (.i 2289 2828 8 0) (.i 2598 3062 6 0))) (.q 0 P9 (.i 2387 3115 8 0) (.i 2289 3062 8 2))))) (.q 2 P3 (.g 2985 3511 412 2 3) (.u 0 15 22 1 uV0 (.g 2850 3473 133 8 3) (.u 1 7 1185 1 uV1 (.q 0 P9 (.g 2930 3473 107 2 3) (.g 2850 3426 107 8 1)) (.r 2850 3473 8 3))))))
def t2T_5_2 : T2Tree := (.q 0 P3 (.q 1 m5 (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 256 (.r 2217 3030 2 3) (.q 1 m12 (.g 2172 2781 133 2 6) (.g 2495 3019 133 2 3))) (.i 2172 3030 8 0)) (.u 0 15 22 1 uV0 (.g 2048 2805 133 2 6) (.i 2048 2805 3 0))) (.q 2 P1 Z22 (.u 0 15 22 1 uV0 (.q 0 256 (.q 1 m11 (.g 2442 3019 133 2 6) (.r 2684 3198 7 3)) (.q 1 m11 (.q 2 1792 (.u 2 16 1 1 uV2 (.u 2 16 1 1 uV3 (.u 1 9 63647 1 uV4 (.u 0 16 1 1 ⟨1958,2759,10903⟩ (.u 2 11 4936 1 ⟨193842,571469,2667794⟩ Z10 Z3) Z10) (.u 2 16 1 1 ⟨0,89,281⟩ (.u 2 16 1 1 ⟨0,89,297⟩ Z10 (.u 0 16 1 1 ⟨17622,13439,128110⟩ Z3 Z10)) (.u 0 16 1 1 ⟨17622,13439,127854⟩ Z3 (.u 1 7 2979 1 ⟨123354,349236,1702397⟩ Z10 Z3)))) Z3) Z3) (.i 2401 2863 3 0)) (.q 2 1792 (.g 2827 3188 133 2 3) (.i 2648 3051 3 0)))) (.i 2401 3198 3 0)))) (.q 1 m5 (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 m12 (.i 2095 2746 8 2) (.q 2 P7 (.i 2572 2986 8 2) (.i 2428 2885 3 2))) (.q 1 m12 (.i 2048 2685 8 2) (.i 2332 2931 3 2))) Z52) (.i 2048 2758 3 2)) (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 m11 (.g 2697 3188 133 2 3) (.r 2918 3358 8 3)) (.q 1 m11 (.i 2610 3136 3 2) (.i 2839 3309 3 2))) (.u 1 7 1185 1 uV1 (.i 2610 3358 6 0) (.q 0 P9 (.q 1 m11 (.i 2697 3188 3 0) (.q 2 P7 (.g 3039 3358 117 7 3) (.i 2918 3269 3 0))) (.q 1 m11 (.i 2610 3136 3 0) (.i 2839 3309 3 2))))) (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 m11 (.i 2332 2975 3 2) (.i 2585 3157 3 2)) (.i 2231 3104 3 2)) (.i 2231 3157 3 0)))))
def t2T_5_3 : T2Tree := (.q 1 m2 (.q 2 P0 (.q 0 P1 (.q 1 m6 .e (.q 2 P3 (.u 0 15 22 1 uV0 Z70 (.u 1 7 1185 1 uV1 (.q 0 P7 Z20 (.i 2048 2388 8 0)) Z70)) Z69)) (.q 1 m6 .e (.q 2 P3 (.u 0 15 22 1 uV0 (.i 2048 2232 8 2) (.u 1 7 1185 1 uV1 (.r 2048 2232 8 9) (.i 2048 2232 8 2))) (.i 2048 2173 8 2)))) (.q 0 P1 Z71 .e)) (.q 2 P0 (.q 0 P1 (.q 1 m5 (.q 2 P3 (.u 0 15 22 1 uV0 (.i 2172 3030 8 2) (.u 1 7 1185 1 uV1 (.q 0 P7 (.q 1 m12 (.i 2332 2793 8 0) (.r 2635 3030 2 3)) (.q 1 m12 (.q 2 256 (.g 2217 2685 107 8 9) (.i 2172 2673 6 2)) (.r 2495 2931 8 9))) (.i 2172 3030 8 2))) (.u 0 15 22 1 uV0 (.i 2048 2986 8 2) (.u 1 7 1185 1 uV1 (.q 0 P7 (.q 1 m12 (.i 2157 2746 6 0) (.i 2482 2986 6 2)) (.i 2048 2885 6 2)) (.i 2048 2986 8 2)))) (.q 2 P3 (.r 2757 3397 8 3) (.u 0 15 22 1 uV0 (.i 2610 3358 8 2) (.u 1 7 1185 1 uV1 (.g 2610 3358 107 8 1) (.g 2610 3358 117 8 3))))) (.q 1 m5 (.q 2 P3 (.r 2048 2805 8 9) (.u 0 15 22 1 uV0 (.i 2048 2758 8 2) (.u 1 7 1185 1 uV1 (.i 2048 2758 6 2) (.i 2048 2758 8 2)))) (.q 2 P3 (.r 2401 3198 8 9) (.u 0 15 22 1 uV0 (.i 2231 3157 1 2) (.i 2231 3157 3 2))))) (.q 0 P1 (.q 1 m5 (.q 2 P1 (.i 2048 2851 8 2) (.i 2048 2611 3 2)) Z28) (.q 1 m5 (.i 2048 2611 6 2) Z11))))
def t2T_5_4 : T2Tree := (.q 0 P0 (.q 1 m2 .e (.q 2 P4 (.q 0 P3 (.q 1 m5 (.i 2048 2456 5 7) (.i 2048 2897 3 0)) Z72) .e)) (.q 1 m2 .e (.q 2 P4 Z4 .e)))
def t2T_5_5 : T2Tree := (.q 2 P0 (.r 3238 3966 8 3) (.q 0 P3 (.q 1 m1 (.q 2 P1 (.r 3156 3657 7 3) (.u 0 15 22 1 uV0 (.q 0 256 (.r 2884 3473 7 3) (.q 1 m8 (.q 2 1792 (.g 3018 3338 133 7 3) (.i 2850 3208 3 0)) (.q 2 1792 (.g 3176 3464 133 7 3) (.i 3018 3338 3 4)))) (.i 2850 3473 3 0))) (.q 2 P1 (.r 3434 3832 7 3) (.u 0 15 22 1 uV0 (.q 0 256 (.g 3187 3657 133 7 5) (.q 1 m10 (.q 2 1792 (.g 3308 3566 133 7 3) (.i 3156 3445 3 4)) (.i 3268 3648 3 4))) (.u 1 7 1185 1 uV1 (.i 3156 3657 6 0) (.q 0 256 (.i 3187 3657 6 0) (.i 3156 3648 6 4)))))) (.q 1 m1 (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3103 3621 133 7 3) (.q 1 m8 (.i 3029 3454 3 2) (.q 2 P7 (.i 3298 3575 3 2) (.i 3187 3492 3 4)))) (.u 1 7 1185 1 uV1 (.i 3029 3621 6 0) (.q 0 P9 (.g 3103 3621 117 7 3) (.q 1 m8 (.i 3029 3454 3 2) (.q 2 P7 (.i 3298 3575 3 2) (.i 3187 3492 3 4)))))) (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 m8 (.q 2 1792 (.u 2 16 1 1 uV2 (.u 2 16 1 1 uV3 (.u 1 9 63647 1 uV4 Z29 (.i 2963 3309 3 4)) Z29) Z29) (.i 2792 3177 3 4)) (.i 2963 3435 3 4)) (.i 2709 3387 3 4)) (.i 2709 3435 3 0))) (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3386 3798 133 7 3) (.q 1 m10 (.q 2 P7 (.g 3425 3675 133 7 3) (.i 3318 3594 3 4)) (.q 2 P7 (.i 3528 3754 9 2) (.i 3425 3675 3 4)))) (.u 1 7 1185 1 uV1 (.r 3318 3798 8 1) (.q 0 P9 (.g 3386 3798 117 7 3) (.q 1 m10 (.q 2 P7 (.g 3425 3675 117 7 3) (.i 3318 3594 6 4)) (.i 3425 3754 6 4))))) (.i 3029 3621 3 4)))))
def t2T_5_6 : T2Tree := (.q 2 P0 (.r 3692 4096 7 1) (.q 0 P3 (.i 3357 3966 9 0) (.q 1 m3 (.q 2 P1 (.r 3510 3900 7 5) (.i 3238 3728 6 4)) (.i 3357 3933 9 4))))
def t2T_5_7 : T2Tree := (.q 1 m0 (.q 2 P0 (.q 0 P1 (.r 3029 3832 8 3) (.r 2709 3657 8 1)) (.q 0 P1 (.q 1 m1 (.i 2455 3511 3 2) (.q 2 P1 (.i 3114 3693 3 2) (.i 2804 3511 3 4))) (.i 2048 3511 3 2))) (.q 2 P0 (.r 3238 3966 8 1) (.q 0 P1 (.q 1 m3 (.i 3029 3798 3 4) Z30) (.i 2709 3657 3 4))))
def t2T_5_8 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 P4 (.q 0 P3 Z73 Z74) (.i 2048 2509 5 4)) (.q 2 P4 (.i 2289 3548 6 4) (.i 2048 2710 5 4))) (.q 1 m0 (.q 2 P4 (.i 2048 3239 3 4) (.i 2048 2290 1 7)) (.q 2 P4 (.i 2048 3397 3 4) (.i 2048 2509 1 7))))
def t2T_5_9 : T2Tree := (.q 1 m4 (.q 2 P2 (.q 0 P4 (.q 1 m2 .e (.q 2 P0 (.q 0 P6 (.q 1 m5 (.q 2 P3 (.g 2048 2456 412 8 9) (.i 2048 2402 6 2)) (.i 2048 2897 6 2)) (.i 2048 2456 6 2)) (.i 2048 2710 6 2))) .e) (.q 0 P4 (.q 1 m2 .e (.q 2 P4 (.i 2048 2048 1 2) .e)) .e)) (.q 2 P2 (.q 0 P4 (.q 1 m0 (.q 2 P0 (.i 2048 3397 6 2) Z75) (.q 2 P0 (.i 2289 3548 3 2) (.i 2048 3397 6 4))) (.q 1 m0 (.q 2 P0 (.q 0 P8 (.i 2048 2509 1 2) .e) (.q 0 P8 (.i 2048 2290 6 2) .e)) (.q 2 P0 (.i 2048 2710 9 2) (.q 0 P8 (.i 2048 2509 6 4) .e)))) (.q 0 P4 (.q 1 m0 (.q 2 P4 Z4 .e) (.q 2 P4 (.i 2048 2897 3 4) .e)) .e)))
def t2T_6_0 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 m2 (.i 2048 2710 8 6) (.q 0 P3 (.i 2455 3548 8 5) (.i 2289 3511 8 5))) (.q 2 m2 (.q 0 P3 Z8 Z69) (.q 0 P3 (.q 1 P1 (.i 2172 3397 0 2) (.q 2 m5 (.i 2048 2805 0 2) (.i 2401 3198 4 2))) (.i 2048 3358 0 2)))) (.q 1 P0 (.q 2 m2 (.q 0 P1 (.i 2048 2509 8 6) (.i 2048 2232 8 6)) Z76) (.q 2 m2 Z71 (.i 2048 3239 0 2))))
def t2T_6_1 : T2Tree := (.q 0 P0 (.q 1 P0 (.r 3238 4096 7 9) (.q 2 m0 (.q 0 P3 (.q 1 P1 (.q 2 m1 (.u 0 15 22 1 uV0 (.q 0 256 (.g 3187 3657 133 8 9) (.q 1 P7 (.i 3268 3648 0 5) (.r 3156 3566 8 9))) (.i 3156 3657 0 5)) (.g 3434 3832 412 8 6)) (.q 2 m1 (.u 0 15 22 1 uV0 (.q 0 256 (.r 2884 3473 8 2) (.q 1 1792 (.q 2 m8 (.i 3018 3338 0 2) (.g 3176 3464 133 8 2)) (.q 2 m8 (.i 2850 3208 4 2) (.g 3018 3338 133 8 2)))) (.i 2850 3473 0 1)) (.r 3156 3657 8 2))) (.q 1 P1 (.q 2 m1 (.i 3029 3621 0 2) (.r 3318 3798 7 9)) (.q 2 m1 (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 1792 (.i 2963 3435 0 2) (.q 2 m8 (.i 2792 3177 0 2) (.u 2 16 1 1 uV2 (.i 2963 3309 0 2) Z29))) (.i 2709 3387 0 2)) (.i 2709 3435 0 2)) (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3103 3621 133 8 2) (.i 3029 3575 3 1)) (.i 3029 3621 0 1))))) (.r 3238 3966 7 2))) (.q 1 P0 (.q 2 m0 (.q 0 P1 (.i 3029 3832 0 5) (.i 2709 3657 0 5)) (.r 3238 3966 7 1)) (.q 2 m0 (.q 0 P1 (.q 1 P1 (.i 2804 3693 0 2) (.q 2 m1 (.i 2455 3319 0 2) (.i 2804 3511 3 2))) (.i 2048 3511 3 2)) (.r 2709 3832 7 2))))
def t2T_6_2 : T2Tree := (.q 0 P0 (.q 1 P4 (.q 2 m2 .e (.q 0 P3 (.q 1 P6 (.i 2048 2897 4 2) (.i 2048 2456 4 2)) (.q 1 P6 (.q 2 m5 (.i 2048 2402 8 2) (.i 2048 2851 0 2)) (.i 2048 2402 3 2)))) .e) (.q 1 P4 (.q 2 m2 .e Z4) .e))
def t2T_6_3 : T2Tree := (.q 2 m0 (.q 0 P3 (.q 1 P6 (.q 2 m1 (.u 0 15 22 1 uV0 (.q 0 256 (.q 1 2304 (.g 2684 3198 133 8 2) (.g 2442 3019 133 3 6)) (.q 1 2304 (.q 2 m8 (.i 2648 3051 4 2) (.g 2827 3188 133 8 2)) (.i 2401 3008 3 1))) (.i 2401 3198 0 1)) (.u 0 15 22 1 uV0 (.q 0 256 (.g 2792 3397 133 8 2) (.q 1 2304 (.g 2974 3387 133 8 2) (.g 2757 3218 133 3 2))) (.u 1 7 1185 1 uV1 (.i 2757 3397 0 1) (.q 0 256 (.g 2792 3397 117 8 2) (.q 1 2304 (.i 2974 3387 0 1) (.i 2757 3218 0 1)))))) (.q 2 m1 (.r 2048 2805 3 6) (.u 0 15 22 1 uV0 (.q 0 256 (.g 2217 3030 133 3 2) (.q 1 2816 (.g 2495 3019 133 3 2) (.g 2172 2781 133 3 6))) (.u 1 7 1185 1 uV1 (.i 2172 3030 3 1) (.q 0 256 (.i 2217 3030 4 1) (.q 1 2816 (.g 2495 3019 117 3 2) (.i 2172 2781 4 1))))))) (.q 1 P6 (.q 2 m1 (.u 0 15 22 1 uV0 (.i 2231 3157 3 1) (.i 2231 3157 0 1)) (.i 2610 3358 3 1)) (.q 2 m1 (.i 2048 2758 3 2) (.i 2048 2986 3 1)))) (.q 0 P3 (.q 1 P6 (.g 2985 3548 412 8 2) (.q 2 m3 (.u 0 15 22 1 uV0 Z63 (.u 1 7 1185 1 uV1 (.q 0 256 (.i 2495 3157 4 1) (.i 2455 3146 0 7)) Z64)) (.u 0 15 22 1 uV0 (.g 2610 3198 133 3 2) (.u 1 7 1185 1 uV1 (.i 2610 3198 6 1) (.g 2610 3198 117 3 2))))) (.q 1 P6 (.r 2850 3511 7 2) (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2289 3115 3 7) (.u 1 7 1185 1 uV1 (.i 2289 3115 0 7) (.g 2289 3115 117 3 2))) (.u 0 15 22 1 uV0 Z63 (.u 1 7 1185 1 uV1 (.i 2455 3157 6 7) Z64))))))
def t2T_6_4 : T2Tree := (.q 2 m0 (.q 0 P3 (.r 2048 2509 3 6) (.q 1 P8 (.q 2 m1 (.i 2048 2173 3 1) (.i 2048 2456 3 7)) .e)) (.q 0 P3 (.q 1 P8 Z60 .e) (.q 1 P8 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2048 2611 3 7) (.u 1 7 1185 1 uV1 (.i 2048 2611 0 7) (.i 2048 2611 3 7))) (.r 2048 2661 3 5)) .e)))
def t2T_6_5 : T2Tree := (.q 1 P4 (.q 2 m0 (.q 0 P1 (.q 1 P6 Z28 (.i 2048 2851 3 1)) (.q 1 P6 Z11 (.i 2048 2611 3 1))) (.q 0 P1 (.q 1 P6 (.r 2610 3397 7 2) (.i 2048 3030 3 7)) Z77)) (.q 2 m0 (.q 0 P1 (.q 1 P8 (.q 2 m1 .e (.i 2048 2290 3 7)) .e) .e) (.q 0 P1 (.i 2048 2509 3 7) (.i 2048 2232 3 7))))
def t2T_6_6 : T2Tree := (.q 1 P2 (.q 2 m4 (.q 0 P4 (.q 1 P0 (.q 2 m2 .e (.q 0 P6 (.i 2048 2897 7 2) (.i 2048 2456 7 2))) (.q 2 m2 .e Z4)) .e) (.q 0 P4 (.q 1 P0 (.i 2048 3548 3 5) (.q 2 m0 (.i 2048 3239 3 5) (.q 0 P6 (.i 2231 3397 3 1) (.i 2048 3030 3 4)))) (.q 1 P0 (.q 2 m0 (.i 2048 2509 0 5) (.i 2048 2710 0 4)) (.q 2 m0 Z78 (.q 0 P8 Z5 .e))))) (.q 2 m4 (.q 0 P4 (.q 1 P4 (.q 2 m2 .e (.i 2048 2048 3 6)) .e) .e) (.q 0 P4 (.q 1 P4 (.q 2 m0 (.q 0 P6 (.i 2048 2710 3 1) (.i 2048 2232 3 1)) (.i 2048 2897 3 1)) .e) .e)))
def t2T_7_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P0 (.r 3238 4096 8 5) (.q 2 P0 (.q 0 P3 (.r 3357 3966 0 5) (.g 3238 3933 412 8 5)) (.i 2709 3832 9 7))) (.q 1 P0 (.q 2 P0 (.q 0 P1 (.r 3510 3966 7 5) (.i 3238 3798 9 2)) (.i 2709 3832 9 7)) (.q 2 P0 (.r 2709 3832 7 5) (.q 0 P1 (.i 2455 3693 9 7) (.i 2048 3511 3 7))))) (.q 0 P0 (.q 1 P0 (.q 2 P4 (.q 0 P3 (.i 2455 3548 6 0) (.q 1 P3 (.i 2455 3511 6 4) (.i 2289 3473 1 7))) (.q 0 P3 (.i 2048 2710 5 4) (.i 2048 2661 5 7))) (.q 2 P4 (.q 0 P3 (.i 2048 3397 2 8) (.i 2048 3358 2 7)) (.q 0 P3 (.i 2048 2509 5 8) (.i 2048 2456 5 8)))) (.q 1 P0 (.q 2 P4 (.q 0 P1 (.i 2048 3397 1 7) (.q 1 P3 Z77 (.i 2048 3157 1 8))) (.q 0 P1 Z79 (.i 2048 2232 1 7))) (.q 2 P4 (.q 0 P1 (.q 1 P1 (.i 2048 3239 1 8) (.i 2048 3030 2 7)) (.q 1 P1 (.i 2048 3030 1 8) (.r 2048 2805 9 5))) (.i 2048 2290 5 8)))))
def t2T_7_1 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.q 2 P0 (.q 0 P3 (.q 1 P6 (.g 2985 3548 412 0 2) (.i 2455 3198 6 7)) (.q 1 P6 (.r 2850 3511 0 2) (.r 2289 3157 3 2))) (.i 2048 3397 6 7)) (.q 2 P0 Z60 (.r 2048 2509 3 1))) (.q 1 P4 (.q 2 P0 (.q 0 P1 (.q 1 P6 (.r 2610 3397 0 5) (.r 2048 3030 3 5)) Z77) (.r 2048 3239 3 5)) (.q 2 P0 (.r 2048 2509 3 5) (.r 2048 2290 3 5)))) (.q 0 P0 (.q 1 P4 (.q 2 P4 (.i 2048 2897 2 7) .e) .e) (.q 1 P4 (.q 2 P4 (.q 0 P1 (.i 2048 2710 2 7) (.r 2048 2456 9 5)) .e) .e)))
def t2T_7_2 : T2Tree := (.q 1 P2 (.q 2 P2 (.q 0 P4 (.q 1 P0 (.q 2 P0 (.i 2289 3548 9 2) (.i 2048 3397 9 8)) (.q 2 P0 (.q 0 P6 (.q 1 P1 (.i 2610 3397 3 7) (.q 2 P3 (.i 2401 3198 3 1) (.i 2231 3157 3 8))) (.q 1 P1 (.i 2048 3030 3 4) (.i 2048 2805 3 8))) (.q 0 P6 (.i 2048 3239 3 8) (.i 2048 2851 3 8)))) (.q 1 P0 (.q 2 P0 (.i 2048 2710 9 4) (.i 2048 2509 3 8)) (.q 2 P0 (.q 0 P8 (.q 1 P1 Z5 (.q 2 P3 Z80 (.i 2048 2173 3 8))) .e) (.q 0 P8 (.i 2048 2290 3 8) .e)))) (.q 0 P4 (.q 1 P0 (.q 2 P4 (.q 0 P6 (.q 1 P3 (.i 2048 2897 3 7) (.i 2048 2851 1 8)) (.i 2048 2456 1 8)) .e) (.q 2 P4 (.r 2048 2710 9 2) .e)) .e)) (.q 2 P2 (.q 0 P4 (.q 1 P4 (.q 2 P0 (.q 0 P6 (.r 2048 2897 0 5) (.r 2048 2456 9 5)) (.q 0 P6 (.g 2048 2710 412 9 5) (.g 2048 2232 412 9 2))) .e) .e) (.q 0 P4 (.q 1 P4 (.q 2 P4 (.r 2048 2048 9 2) .e) .e) .e)))
def t2T_8_0 : T2Tree := (.q 2 m4 (.q 0 P0 Z124 (.q 1 m2 .e (.q 2 m2 .e Z1))) (.q 0 P0 (.q 1 m2 (.q 2 m0 (.r 2048 2509 0 8) (.q 0 P3 (.q 1 m6 .e (.r 2048 2710 9 4)) (.q 1 m6 .e (.r 2048 2661 9 8)))) (.q 2 m0 (.r 2048 3397 0 8) (.q 0 P3 (.r 2455 3548 9 8) (.r 2289 3511 9 8)))) (.q 1 m2 (.q 2 m0 (.q 0 P1 (.i 2048 2290 2 9) .e) (.q 0 P1 (.q 1 m6 .e Z82) (.q 1 m6 .e (.q 2 m3 (.i 2048 2173 2 1) (.u 0 15 22 1 uV0 Z19 (.u 1 7 1185 1 uV1 (.i 2048 2232 2 1) Z19)))))) (.q 2 m0 (.i 2048 3239 2 1) (.q 0 P1 (.q 1 m5 Z41 (.i 2610 3397 2 6)) (.q 1 m5 (.q 2 m3 (.i 2048 2758 2 1) (.i 2048 2805 2 1)) (.i 2231 3198 2 1)))))))
def t2T_8_1 : T2Tree := (.q 1 m0 (.q 2 m2 (.q 0 P3 (.q 1 m1 (.r 2048 2232 3 7) (.g 2048 2509 412 3 7)) (.q 1 m1 (.q 2 m6 .e (.u 0 15 22 1 uV0 (.q 0 P9 (.g 2048 2173 133 6 4) (.i 2048 2096 2 9)) Z66)) Z31)) (.q 0 P3 (.q 1 m1 (.r 2048 3198 3 4) (.r 2172 3397 6 4)) (.q 1 m1 (.q 2 m5 (.i 2048 2758 2 3) (.r 2231 3157 0 8)) (.q 2 m5 (.r 2048 2986 3 4) (.u 0 15 22 1 uV0 (.r 2610 3358 6 4) (.u 1 7 1185 1 uV1 (.g 2610 3358 107 3 4) (.r 2610 3358 6 4))))))) (.q 2 m2 (.r 2048 2710 3 7) (.q 0 P3 (.r 2455 3548 3 2) (.q 1 m3 (.q 2 m5 Z83 (.r 2850 3473 3 2)) (.r 2455 3511 1 2)))))
def t2T_8_2 : T2Tree := (.q 2 m2 (.q 0 P1 (.q 1 m1 .e (.q 2 m6 .e (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2048 2290 133 6 7) (.q 1 m10 .e (.q 2 (-3328) .e (.u 2 16 1 1 uV2 (.i 2048 2158 4 3) (.i 2048 2158 4 9))))) (.u 1 7 1185 1 uV1 Z48 (.q 0 P7 (.q 1 m10 (.i 2048 2158 2 6) (.g 2048 2290 117 3 7)) (.i 2048 2158 4 6)))))) .e) (.q 0 P1 (.q 1 m1 Z0 (.q 2 m5 (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 m10 (.q 2 m12 (.u 2 16 1 1 uV2 (.i 2048 2483 2 3) (.g 2048 2483 106 3 7)) (.i 2202 2746 2 3)) (.q 2 m12 (.r 2048 2599 3 7) (.i 2360 2851 0 3))) (.i 2048 2746 0 3)) Z2) Z42)) (.q 1 m1 (.i 2048 2805 4 3) (.i 2048 3030 7 3))))
def t2T_8_3 : T2Tree := (.q 2 m2 (.q 0 P1 (.q 1 m3 (.q 2 m6 .e (.u 0 15 22 1 uV0 Z31 (.u 1 7 1185 1 uV1 (.q 0 P7 (.g 2048 2456 107 3 7) (.i 2048 2333 4 6)) Z31))) Z12) (.q 1 m3 (.q 2 m6 .e (.u 0 15 22 1 uV0 (.q 0 1792 (.q 1 m9 (.i 2048 2096 4 9) (.r 2048 2173 3 7)) .e) (.i 2048 2173 4 6))) (.q 2 m6 .e (.u 0 15 22 1 uV0 (.r 2048 2232 5 2) (.u 1 7 1185 1 uV1 Z23 (.q 0 1792 (.i 2048 2232 0 6) .e)))))) (.q 0 P1 (.q 1 m3 (.q 2 m5 (.u 0 15 22 1 uV0 (.q 0 P7 Z84 (.q 1 m9 (.i 2048 2828 0 3) (.g 2095 2885 133 3 7))) (.u 1 7 1185 1 uV1 (.q 0 P7 (.g 2157 2986 107 3 4) (.i 2048 2885 0 6)) (.q 0 P7 Z84 (.q 1 m9 (.i 2048 2828 0 3) (.q 2 m12 (.r 2095 2636 3 7) (.i 2428 2885 0 3)))))) (.u 0 15 22 1 uV0 (.i 2610 3358 0 3) (.u 1 7 1185 1 uV1 (.i 2610 3358 0 6) (.i 2610 3358 0 3)))) (.r 2172 3397 1 2)) (.q 1 m3 (.q 2 m5 (.u 0 15 22 1 uV0 (.i 2048 2758 0 3) (.i 2048 2758 7 3)) (.i 2231 3157 7 3)) (.q 2 m5 (.u 0 15 22 1 uV0 Z85 (.i 2048 2805 0 6)) (.i 2401 3198 0 3)))))
def t2T_8_4 : T2Tree := (.q 1 m0 (.q 2 m0 (.q 0 P3 (.q 1 m1 (.r 2850 3657 0 4) (.q 2 m1 (.r 3156 3657 6 4) (.u 0 15 22 1 uV0 (.i 3434 3832 2 8) (.u 1 7 1185 1 uV1 (.i 3434 3832 0 6) (.i 3434 3832 2 8))))) (.q 1 m1 (.q 2 m1 (.r 2709 3435 0 8) (.u 0 15 22 1 uV0 Z27 (.r 3029 3621 0 4))) (.q 2 m1 (.u 0 15 22 1 uV0 Z27 (.u 1 7 1185 1 uV1 (.r 3029 3621 1 4) Z27)) (.u 0 15 22 1 uV0 (.i 3318 3798 2 8) (.u 1 7 1185 1 uV1 (.i 3318 3798 0 6) (.i 3318 3798 2 8)))))) (.q 0 P3 (.q 1 m1 (.q 2 m3 (.r 3357 3763 0 4) (.r 3472 3798 9 8)) Z86) (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 3238 3728 2 5) (.u 1 7 1185 1 uV1 (.i 3238 3728 2 6) Z87)) (.r 3357 3763 1 5)) (.q 2 m3 (.i 3510 3900 9 6) (.i 3620 3933 9 6))))) (.q 2 m0 (.q 0 P3 (.q 1 m3 (.q 2 m1 (.u 0 15 22 1 uV0 Z13 (.u 1 7 1185 1 uV1 (.g 3357 3763 107 3 2) Z13)) Z14) (.i 3472 3966 0 8)) (.q 1 m3 (.q 2 m1 (.u 0 15 22 1 uV0 Z87 (.u 1 7 1185 1 uV1 (.i 3238 3728 0 6) Z87)) (.i 3510 3900 0 8)) (.q 2 m1 Z13 Z14))) (.i 3692 4096 0 5)))
def t2T_8_5 : T2Tree := (.q 1 m0 (.q 2 m0 (.q 0 P1 (.q 1 m1 (.i 2455 3511 2 6) (.q 2 m1 (.i 2804 3511 2 3) (.i 3114 3693 7 6))) (.i 2048 3511 2 3)) (.q 0 P1 (.q 1 m1 (.i 3029 3657 2 6) (.i 3318 3832 7 6)) (.i 2709 3657 2 6))) (.q 2 m0 (.i 2709 3832 0 3) (.q 0 P1 (.i 3510 3966 7 6) (.i 3238 3798 2 5))))
def t2T_9_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m2 (.q 2 P0 (.q 0 P3 Z88 (.q 1 m6 .e (.r 2048 2661 9 5))) (.q 0 P3 Z89 (.q 1 m6 .e (.g 2048 2456 412 7 5)))) (.r 2048 3548 9 5)) (.q 1 m2 (.q 2 P0 (.q 0 P1 (.q 1 m6 .e Z82) (.q 1 m6 .e Z90)) (.q 0 P1 (.r 2048 2290 7 5) .e)) (.q 2 P0 (.q 0 P1 (.r 2048 3397 9 8) Z26) (.g 2048 3239 412 7 5)))) (.q 0 P0 (.q 1 m2 .e (.q 2 P4 Z91 .e)) (.q 1 m2 .e Z117)))
def t2T_9_1 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 P0 (.q 0 P3 (.q 1 m1 (.r 3357 3798 9 8) Z86) (.q 1 m1 (.r 3238 3763 1 8) (.i 3510 3933 9 6))) (.q 0 P3 (.q 1 m1 (.r 2850 3657 7 8) Z30) (.r 2709 3798 1 8))) (.q 2 P0 Z92 (.i 3238 3966 9 4))) (.q 1 m0 (.q 2 P0 (.q 0 P1 (.q 1 m1 (.r 3029 3657 1 8) (.i 3318 3832 7 6)) (.q 1 m1 (.i 2709 3473 2 6) (.q 2 P3 (.i 3156 3657 7 6) (.i 3029 3621 2 6)))) (.q 0 P1 (.r 2455 3693 1 8) (.q 1 m1 (.g 2048 3319 412 9 5) (.q 2 P1 (.r 2804 3511 1 8) (.r 2455 3319 7 3))))) (.q 2 P0 (.i 3238 3966 9 6) (.q 0 P1 (.q 1 m3 (.q 2 P1 (.i 3318 3798 9 6) (.i 3029 3621 9 4)) Z30) (.q 1 m3 (.q 2 P1 (.i 3029 3621 9 6) (.i 2709 3435 9 4)) (.i 2850 3657 9 8))))))
def t2T_9_2 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 P4 (.r 2048 3397 1 8) (.q 0 P3 (.q 1 m1 Z80 (.r 2048 2509 2 8)) (.r 2048 2456 9 8))) (.q 2 P4 (.i 2289 3548 1 4) Z32)) (.q 1 m0 (.q 2 P4 (.r 2048 3239 9 3) (.r 2048 2290 9 8)) (.q 2 P4 (.q 0 P1 (.r 2048 3397 1 3) Z93) Z82)))
def t2T_10_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P0 (.q 2 m2 (.g 2048 2710 412 3 4) (.r 2289 3548 1 7)) (.q 2 m2 (.r 2048 2509 5 4) Z15)) (.q 1 P0 (.q 2 m2 Z16 (.q 0 P1 (.r 2048 3397 1 2) (.q 1 P3 (.q 2 m5 (.r 2048 2805 5 2) (.i 2401 3198 0 3)) (.r 2048 3157 5 2)))) (.q 2 m2 Z57 (.g 2048 3239 412 5 2)))) (.q 0 P0 (.q 1 P0 (.i 3238 4096 0 8) (.q 2 m0 (.q 0 P3 (.r 2850 3832 5 7) (.r 2709 3798 5 7)) (.q 0 P3 (.q 1 P1 (.q 2 m3 Z14 (.i 3727 3966 9 8)) (.r 3357 3798 5 7)) (.q 1 P1 (.i 3510 3933 0 8) Z94)))) (.q 1 P0 (.q 2 m0 (.q 0 P1 (.r 3029 3832 1 2) (.i 2709 3657 0 3)) (.i 3238 3966 7 5)) (.q 2 m0 (.q 0 P1 (.r 2455 3693 1 2) (.r 2048 3511 1 2)) (.q 0 P1 (.q 1 P1 (.i 3318 3832 0 8) (.q 2 m3 (.r 3029 3621 5 9) (.u 0 15 22 1 uV0 (.i 3156 3657 6 8) (.u 1 7 1185 1 uV1 Z95 (.i 3156 3657 6 8))))) (.q 1 P1 (.i 3029 3657 0 3) (.q 2 m3 (.r 2709 3435 5 9) (.u 0 15 22 1 uV0 (.i 2850 3473 1 3) (.i 2850 3473 0 3)))))))))
def t2T_10_1 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P4 (.q 2 m2 .e (.q 0 P3 (.r 2048 2897 5 0) (.r 2048 2851 5 7))) .e) (.q 1 P4 (.q 2 m2 .e Z54) .e)) (.q 0 P0 (.q 1 P4 (.g 2048 3548 412 5 7) (.q 2 m0 (.q 0 P3 (.r 2048 2509 8 7) (.q 1 P8 (.g 2048 2456 412 8 7) .e)) Z33)) (.q 1 P4 (.q 2 m0 Z58 (.q 0 P1 Z15 Z59)) (.q 2 m0 (.r 2048 2290 3 9) (.q 0 P1 Z12 (.q 1 P8 (.r 2048 2232 3 9) .e))))))
def t2T_11_0 : T2Tree := (.q 0 P0 (.q 1 P0 (.i 3238 4096 7 8) (.q 2 P0 (.q 0 P3 (.q 1 P1 (.i 3620 3966 9 5) (.r 3357 3798 6 9)) (.q 1 P1 (.i 3510 3933 9 8) (.q 2 P3 (.i 3357 3763 1 8) (.i 3238 3728 1 8)))) (.q 0 P3 (.q 1 P1 (.q 2 P1 (.i 3434 3832 7 8) (.i 3156 3657 7 3)) (.r 2850 3657 4 0)) (.i 2709 3798 7 3)))) (.q 1 P0 (.q 2 P0 (.i 3238 3966 7 8) (.q 0 P1 (.i 3029 3832 9 4) (.i 2709 3657 9 8))) (.q 2 P0 (.q 0 P1 (.q 1 P1 (.i 3318 3832 9 8) (.i 3029 3657 7 3)) (.i 2709 3657 9 3)) (.q 0 P1 (.i 2455 3693 9 3) (.i 2048 3511 2 3)))))
def t2T_11_1 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 P4 (.q 0 P3 (.r 2455 3548 6 3) (.q 1 P3 (.i 2455 3511 1 4) (.q 2 P6 (.i 2850 3473 1 4) (.u 0 15 22 1 uV0 (.g 2289 3115 133 2 3) (.u 1 7 1185 1 uV1 (.i 2289 3115 1 4) (.g 2289 3115 117 2 3)))))) (.q 0 P3 Z32 (.r 2048 2661 2 8))) (.q 2 P4 (.q 0 P3 (.q 1 P1 (.r 2172 3397 6 0) (.r 2048 3198 6 0)) (.q 1 P1 (.q 2 P6 (.i 2610 3358 1 3) (.u 0 15 22 1 uV0 (.q 0 P9 (.g 2095 2986 133 6 0) (.q 1 P7 (.g 2157 2931 133 2 3) (.q 2 2816 (.i 2332 2828 2 3) (.g 2048 2573 133 6 8)))) (.i 2048 2986 1 3))) (.i 2048 3157 1 3))) (.q 0 P3 (.q 1 P1 (.r 2048 2509 2 8) (.r 2048 2232 6 0)) (.q 1 P1 (.r 2048 2456 6 8) (.q 2 P8 (.u 0 15 22 1 uV0 (.q 0 P9 (.g 2048 2173 133 6 0) (.r 2048 2096 6 8)) (.i 2048 2173 1 3)) .e))))) (.q 1 P0 (.q 2 P4 (.q 0 P1 (.q 1 P3 (.i 2172 3397 1 4) (.q 2 P6 (.i 2610 3358 2 4) (.i 2048 2986 1 4))) Z93) (.q 0 P1 (.q 1 P3 (.g 2048 2509 412 2 8) (.r 2048 2456 2 8)) (.i 2048 2232 1 0))) (.q 2 P4 (.q 0 P1 (.q 1 P1 (.q 2 P6 Z42 (.u 0 15 22 1 uV0 (.q 0 P7 (.i 2048 2851 2 4) (.i 2048 2746 2 4)) Z2)) Z0) Z17) (.q 0 P1 (.q 1 P1 (.q 2 P8 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2048 2290 133 6 8) (.i 2048 2158 1 0)) (.i 2048 2290 1 0)) .e) .e) .e))))
def t2T_11_2 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.q 2 P0 (.q 0 P3 (.r 2455 3548 5 7) (.q 1 P6 (.r 2850 3511 5 7) (.g 2289 3157 412 5 7))) (.i 2048 3397 1 3)) Z33) (.q 1 P4 (.q 2 P0 (.q 0 P1 (.q 1 P6 (.r 2610 3397 4 9) (.i 2048 3030 6 3)) (.q 1 P6 (.i 2231 3198 6 3) (.i 2048 2805 6 3))) (.q 0 P1 (.g 2048 3239 412 4 7) Z0)) (.q 2 P0 (.q 0 P1 (.q 1 P8 (.i 2048 2509 4 3) .e) (.i 2048 2232 4 3)) (.i 2048 2290 6 3)))) (.q 0 P0 (.q 1 P4 Z119 .e) (.q 1 P4 Z120 .e)))
def t2T_12_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m2 .e (.q 2 m2 .e Z97)) (.q 1 m2 .e (.q 2 m2 .e (.r 2048 2710 5 1)))) (.q 0 P0 (.q 1 m2 (.q 2 m0 (.q 0 P3 (.r 2048 2509 4 7) (.r 2048 2456 4 7)) Z98) (.q 2 m0 (.r 2048 3397 4 0) Z99)) (.q 1 m2 (.q 2 m0 (.q 0 P1 (.r 2048 2290 5 9) .e) (.q 0 P1 (.r 2048 2509 5 9) (.r 2048 2232 5 9))) (.q 2 m0 (.r 2048 3239 5 9) Z56))))
def t2T_12_1 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 m2 (.q 0 P3 (.q 1 m1 (.r 2048 2232 2 7) (.r 2048 2509 2 0)) (.r 2048 2456 5 0)) (.r 2048 3397 6 0)) (.q 2 m2 Z32 (.i 2289 3548 7 4))) (.q 1 m0 (.q 2 m2 (.r 2048 2290 2 3) (.r 2048 3239 5 3)) (.q 2 m2 (.q 0 P1 (.q 1 m3 (.r 2048 2456 2 3) (.r 2048 2509 2 3)) (.q 1 m3 (.i 2048 2173 7 6) (.q 2 m6 .e (.i 2048 2232 7 6)))) (.q 0 P1 (.i 2048 3397 7 4) Z34))))
def t2T_12_2 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 m0 (.q 0 P3 (.q 1 m1 (.r 2850 3657 4 0) (.r 3156 3832 6 0)) (.q 1 m1 (.r 2709 3621 4 0) (.q 2 m1 (.i 3029 3621 7 5) (.i 3318 3798 1 5)))) (.q 0 P3 (.q 1 m1 (.r 3357 3798 6 9) (.i 3620 3966 1 5)) (.q 1 m1 (.r 3238 3763 6 9) (.i 3510 3933 1 5)))) (.q 2 m0 (.i 3238 3966 7 5) Z92)) (.q 1 m0 (.q 2 m0 (.q 0 P1 (.q 1 m1 (.r 2455 3511 5 0) (.q 2 m1 (.r 2804 3511 4 0) (.i 3114 3693 1 5))) (.q 1 m1 (.q 2 m1 (.g 2048 3115 412 4 3) (.r 2455 3319 4 9)) (.q 2 m1 (.r 2455 3319 4 3) (.u 0 15 22 1 uV0 (.i 2804 3511 1 5) (.r 2804 3511 6 0))))) (.q 0 P1 (.q 1 m1 (.r 3029 3657 6 9) (.i 3318 3832 1 5)) (.q 1 m1 (.r 2709 3473 6 9) (.q 2 m3 (.u 0 15 22 1 uV0 (.i 3029 3621 1 5) (.i 3029 3621 1 4)) (.u 0 15 22 1 uV0 (.i 3156 3657 1 5) (.i 3156 3657 1 4)))))) (.q 2 m0 (.q 0 P1 (.q 1 m3 (.i 3029 3798 1 4) (.i 3156 3832 7 4)) (.q 1 m3 (.q 2 m1 (.i 2709 3435 7 4) (.i 3029 3621 1 5)) (.i 2850 3657 7 4))) (.i 3238 3966 1 5))))
def t2T_13_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m2 (.q 2 P0 (.q 0 P3 Z98 (.r 2048 2661 8 9)) (.r 2048 2509 8 0)) (.q 2 P0 Z99 (.r 2048 3397 8 7))) (.q 1 m2 (.q 2 P0 (.q 0 P1 (.q 1 m6 .e (.r 2048 2509 5 0)) (.q 1 m6 .e (.q 2 P3 (.g 2048 2232 412 8 9) (.i 2048 2173 6 2)))) (.q 0 P1 (.r 2048 2290 8 0) .e)) (.q 2 P0 (.q 0 P1 (.r 2048 3397 8 9) (.q 1 m5 (.r 2048 2805 8 9) (.i 2231 3198 6 2))) Z75))) (.q 0 P0 (.q 1 m2 .e (.q 2 P4 (.q 0 P3 (.q 1 m5 (.i 2048 2456 1 2) (.r 2048 2897 3 0)) (.i 2048 2851 1 2)) .e)) (.q 1 m2 .e (.q 2 P4 Z100 .e))))
def t2T_13_1 : T2Tree := (.q 1 m0 (.q 2 P0 (.q 0 P3 (.q 1 m1 (.r 3357 3798 5 9) (.i 3620 3966 1 5)) (.q 1 m1 (.q 2 P3 (.r 3357 3763 6 9) (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3308 3728 133 8 7) (.q 1 m8 (.g 3238 3566 133 5 9) (.r 3386 3684 5 9))) (.u 1 7 1185 1 uV1 (.q 0 P9 (.i 3308 3728 1 8) (.q 1 m8 (.i 3238 3566 1 2) (.i 3386 3684 1 8))) (.q 0 P9 (.g 3308 3728 117 5 9) (.q 1 m8 (.i 3238 3566 1 2) (.r 3386 3684 5 9)))))) (.i 3510 3933 1 5))) (.q 0 P3 (.q 1 m1 (.r 2850 3657 8 7) (.q 2 P1 (.u 0 15 22 1 uV0 Z101 (.u 1 7 1185 1 uV1 (.i 3434 3832 1 8) Z101)) (.u 0 15 22 1 uV0 Z95 (.r 3156 3657 1 7)))) (.q 1 m1 (.r 2709 3621 8 7) (.q 2 P1 (.u 0 15 22 1 uV0 (.i 3318 3798 0 8) (.u 1 7 1185 1 uV1 (.i 3318 3798 1 8) (.q 0 P9 (.i 3386 3798 0 8) (.i 3318 3754 0 2)))) (.u 0 15 22 1 uV0 (.i 3029 3621 6 8) (.u 1 7 1185 1 uV1 (.i 3029 3621 1 8) (.q 0 P9 (.i 3103 3621 0 2) (.i 3029 3575 0 2)))))))) (.q 2 P0 (.i 3692 4096 0 8) (.q 0 P3 (.q 1 m3 (.q 2 P1 Z14 (.u 0 15 22 1 uV0 Z13 (.u 1 7 1185 1 uV1 (.i 3357 3763 1 8) Z13))) (.i 3472 3966 0 8)) (.q 1 m3 (.q 2 P1 (.i 3510 3900 1 8) (.u 0 15 22 1 uV0 (.i 3238 3728 0 8) (.u 1 7 1185 1 uV1 (.i 3238 3728 1 8) (.i 3238 3728 0 8)))) (.i 3357 3933 1 8)))))
def t2T_13_2 : T2Tree := (.q 1 m0 (.q 2 P0 (.q 0 P1 (.q 1 m1 (.q 2 P3 (.r 3156 3657 6 9) (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 m8 (.i 3145 3501 6 2) (.r 3298 3621 6 9)) (.i 3029 3538 0 2)) (.i 3029 3621 1 2))) (.q 2 P3 (.i 3434 3832 1 5) (.u 0 15 22 1 uV0 (.q 0 P7 (.i 3425 3798 0 8) (.i 3318 3719 9 2)) (.i 3318 3798 1 2)))) (.q 1 m1 (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 1792 (.r 3018 3473 6 9) (.i 2850 3348 0 2)) (.i 2850 3473 1 2)) (.i 2709 3435 6 2)) (.i 3029 3657 9 2))) (.q 0 P1 (.q 1 m1 (.q 2 P1 (.r 2804 3511 8 7) (.i 2455 3319 6 2)) (.q 2 P1 (.u 0 15 22 1 uV0 (.i 3114 3693 0 2) (.i 3114 3693 1 2)) (.u 0 15 22 1 uV0 (.i 2804 3511 0 2) (.u 1 7 1185 1 uV1 (.i 2804 3511 1 2) (.i 2804 3511 0 2))))) (.q 1 m1 (.i 2048 3319 6 2) (.i 2455 3511 6 2)))) (.q 2 P0 (.q 0 P1 (.i 3510 3966 9 8) (.i 3238 3798 9 2)) (.q 0 P1 (.i 3029 3832 1 8) (.q 1 m3 (.q 2 P1 (.i 3029 3621 1 4) (.i 2709 3435 3 8)) (.i 2850 3657 3 8)))))
def t2T_13_3 : T2Tree := (.q 1 m0 (.q 2 P4 (.q 0 P3 (.q 1 m1 (.r 2048 3198 5 7) (.r 2172 3397 1 7)) (.q 1 m1 (.q 2 P6 (.r 2231 3157 8 7) (.u 0 15 22 1 uV0 (.i 2048 2758 0 2) (.u 1 7 1185 1 uV1 (.i 2048 2758 1 2) (.i 2048 2758 6 2)))) (.q 2 P6 (.u 0 15 22 1 uV0 (.r 2610 3358 1 7) (.u 1 7 1185 1 uV1 (.g 2610 3358 107 3 7) (.r 2610 3358 1 7))) (.r 2048 2986 3 7)))) (.q 0 P3 (.q 1 m1 (.q 2 P8 (.r 2048 2232 3 7) .e) Z12) (.q 1 m1 (.q 2 P8 (.i 2048 2173 3 2) .e) (.q 2 P8 (.u 0 15 22 1 uV0 (.q 0 P9 (.g 2048 2456 133 3 7) (.r 2048 2388 3 7)) (.u 1 7 1185 1 uV1 (.r 2048 2456 3 4) (.q 0 P9 (.g 2048 2456 117 3 4) (.g 2048 2388 117 3 7)))) .e)))) (.q 2 P4 (.q 0 P3 (.r 2455 3548 3 2) (.q 1 m3 (.q 2 P6 (.r 2850 3473 3 2) Z83) (.r 2455 3511 6 2))) (.q 0 P3 (.g 2048 2710 412 3 7) (.q 1 m3 (.r 2048 2611 3 7) (.g 2048 2661 412 3 7)))))
def t2T_13_4 : T2Tree := (.q 1 m0 (.q 2 P4 (.q 0 P1 (.q 1 m1 Z68 (.q 2 P6 (.u 0 15 22 1 uV0 (.i 2346 3239 6 2) (.u 1 7 1185 1 uV1 (.i 2346 3239 1 2) (.i 2346 3239 6 2))) (.u 0 15 22 1 uV0 (.q 0 P7 (.i 2048 2851 6 2) (.i 2048 2746 3 2)) Z72))) (.q 1 m1 (.i 2048 2805 1 2) Z11)) (.q 0 P1 (.q 1 m1 .e (.q 2 P8 (.i 2048 2290 3 2) .e)) .e)) (.q 2 P4 (.q 0 P1 (.q 1 m3 (.q 2 P6 (.u 0 15 22 1 uV0 (.q 0 P7 (.i 2745 3358 6 8) (.i 2610 3269 3 8)) (.u 1 7 1185 1 uV1 (.i 2610 3358 1 8) (.i 2610 3358 3 8))) (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 m9 (.q 2 2816 (.g 2482 2931 133 3 2) (.i 2157 2685 3 2)) (.g 2260 2986 133 3 2)) Z35) (.u 1 7 1185 1 uV1 (.q 0 P7 (.g 2157 2986 107 3 7) (.i 2048 2885 1 2)) (.q 0 P7 Z84 Z35)))) (.r 2172 3397 6 2)) (.q 1 m3 (.q 2 P6 (.i 2231 3157 3 8) (.i 2048 2758 3 4)) (.q 2 P6 (.i 2401 3198 3 8) (.u 0 15 22 1 uV0 (.i 2048 2805 3 8) (.i 2048 2805 1 8))))) (.q 0 P1 (.q 1 m3 (.q 2 P8 (.u 0 15 22 1 uV0 (.q 0 P7 Z31 (.q 1 m9 (.i 2048 2261 3 7) (.i 2048 2333 3 7))) (.u 1 7 1185 1 uV1 (.q 0 P7 (.i 2048 2456 1 7) (.i 2048 2333 1 7)) (.q 0 P7 (.g 2048 2456 117 3 7) (.q 1 m9 (.i 2048 2261 3 7) (.i 2048 2333 3 7))))) .e) (.q 2 P8 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2048 2509 133 3 7) (.q 1 (-256) (.q 2 3328 (.r 2048 2375 3 7) .e) (.g 2048 2388 133 3 4))) (.r 2048 2509 3 4)) .e)) (.q 1 m3 (.q 2 P8 (.i 2048 2173 3 7) .e) (.q 2 P8 (.u 0 15 22 1 uV0 (.i 2048 2232 6 7) (.u 1 7 1185 1 uV1 (.i 2048 2232 1 7) (.q 0 1792 (.i 2048 2232 6 7) .e))) .e)))))
def t2T_14_0 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 m2 (.q 0 P3 (.q 1 P3 Z32 (.r 2048 2661 2 3)) (.q 1 P3 (.r 2048 2661 2 0) (.q 2 m6 .e (.r 2048 2611 2 3)))) (.q 0 P3 (.r 2455 3548 1 3) (.q 1 P3 (.i 2455 3511 7 4) (.q 2 m5 (.u 0 15 22 1 uV0 (.g 2289 3115 133 2 3) (.u 1 7 1185 1 uV1 (.i 2289 3115 7 6) (.g 2289 3115 117 2 3))) (.i 2850 3473 7 6))))) (.q 2 m2 (.q 0 P3 (.q 1 P1 (.q 2 m6 .e Z5) Z80) (.q 1 P1 (.q 2 m6 .e (.u 0 15 22 1 uV0 (.q 0 P9 Z102 (.i 2048 2388 3 6)) (.u 1 7 1185 1 uV1 (.i 2048 2456 8 6) (.q 0 P9 Z102 (.i 2048 2388 3 6))))) (.q 2 m6 .e (.i 2048 2173 3 2)))) (.q 0 P3 (.q 1 P1 (.q 2 m5 (.i 2172 3030 3 4) (.g 2757 3397 412 7 3)) (.i 2048 3198 3 4)) Z74))) (.q 1 P0 (.q 2 m2 (.q 0 P1 (.q 1 P3 (.q 2 m6 .e (.r 2048 2509 2 3)) (.q 2 m6 .e (.i 2048 2456 8 6))) (.i 2048 2232 8 6)) (.q 0 P1 (.q 1 P3 (.i 2172 3397 7 6) (.q 2 m5 Z103 (.i 2610 3358 0 6))) Z34)) (.q 2 m2 (.q 0 P1 (.q 1 P1 (.i 2048 2290 8 6) .e) .e) (.q 0 P1 (.i 2048 3239 3 6) (.i 2048 3030 3 6)))))
def t2T_14_1 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 m0 (.i 3238 3966 7 4) Z92) (.q 2 m0 (.q 0 P3 (.q 1 P1 Z30 (.r 2850 3657 7 8)) (.q 1 P1 (.q 2 m1 (.u 0 15 22 1 uV0 (.i 3029 3621 7 6) (.i 3029 3621 3 4)) (.i 3318 3798 7 4)) (.r 2709 3621 7 8))) (.q 0 P3 (.q 1 P1 Z86 (.r 3357 3798 1 5)) (.q 1 P1 (.i 3510 3933 9 4) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3308 3728 133 9 5) (.i 3238 3684 0 6)) (.i 3238 3728 0 6)) (.u 0 15 22 1 uV0 Z104 (.i 3357 3763 0 6))))))) (.q 1 P0 (.i 2709 3966 0 4) (.q 2 m0 (.q 0 P1 (.q 1 P1 (.i 2804 3693 3 4) (.i 2455 3511 3 4)) (.q 1 P1 (.i 2455 3511 3 4) (.i 2048 3319 3 6))) (.q 0 P1 (.q 1 P1 (.i 3318 3832 9 5) (.q 2 m3 (.i 3029 3621 0 6) (.u 0 15 22 1 uV0 (.q 0 P7 (.r 3268 3657 9 5) (.q 1 1792 (.q 2 (-256) (.i 3308 3566 0 6) (.r 3337 3575 9 5)) (.g 3156 3454 133 9 5))) (.u 1 7 1185 1 uV1 (.i 3156 3657 0 4) (.i 3156 3657 0 6))))) (.q 1 P1 (.i 3029 3657 0 4) (.q 2 m3 (.i 2709 3435 3 4) (.u 0 15 22 1 uV0 (.q 0 1792 (.q 1 1792 (.i 3176 3473 3 4) (.i 3018 3348 3 6)) (.i 2850 3348 3 4)) (.i 2850 3473 3 4))))))))
def t2T_14_2 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P4 (.q 2 m2 .e Z105) .e) (.q 1 P4 (.q 2 m2 .e Z106) .e)) (.q 0 P0 (.q 1 P4 (.q 2 m0 (.r 2048 3397 7 4) (.r 2289 3548 9 5)) (.q 2 m0 (.r 2048 2509 7 4) (.r 2048 2710 9 4))) (.q 1 P4 (.q 2 m0 (.q 0 P1 (.g 2048 3239 412 7 4) (.i 2048 3030 3 1)) (.q 0 P1 (.r 2048 3397 7 5) Z26)) (.q 2 m0 (.q 0 P1 (.g 2048 2290 412 7 4) .e) (.q 0 P1 (.q 1 P8 (.r 2048 2509 7 5) .e) (.q 1 P8 Z90 .e))))))
def t2T_15_0 : T2Tree := (.q 1 P0 (.i 3238 4096 0 8) (.q 2 P0 (.q 0 P3 (.q 1 P1 (.q 2 P3 (.i 3727 3966 9 6) Z14) (.q 2 P3 Z107 (.r 3357 3763 0 4))) (.q 1 P1 (.q 2 P3 (.i 3620 3933 9 6) (.i 3510 3900 0 8)) (.q 2 P3 (.r 3357 3763 9 4) (.r 3238 3728 9 4)))) (.q 0 P3 (.q 1 P1 (.q 2 P1 Z101 (.r 3156 3657 6 4)) (.r 2850 3657 0 4)) (.r 2709 3798 6 4))))
def t2T_15_1 : T2Tree := (.q 1 P0 (.q 2 P0 (.i 3238 3966 9 4) (.q 0 P1 (.r 3029 3832 6 2) (.i 2709 3657 3 8))) (.q 2 P0 (.q 0 P1 (.q 1 P1 (.q 2 P3 (.i 3434 3832 9 5) (.i 3318 3798 0 8)) (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 P7 (.r 3268 3657 9 5) (.r 3156 3575 9 5)) (.u 1 7 1185 1 uV1 Z95 (.q 0 P7 (.r 3268 3657 9 4) (.r 3156 3575 9 5)))) (.r 3029 3621 9 4))) (.q 1 P1 (.i 3029 3657 9 4) (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 1792 (.q 1 1792 (.r 3176 3473 9 5) (.g 3018 3348 133 9 5)) (.r 2850 3348 0 5)) (.i 2850 3473 3 8)) (.u 0 15 22 1 uV0 (.r 2709 3435 0 5) (.i 2709 3435 3 8))))) (.q 0 P1 (.q 1 P1 (.i 2804 3693 0 8) (.r 2455 3511 9 4)) (.q 1 P1 (.i 2455 3511 3 8) (.i 2048 3319 3 8)))))
def t2T_15_2 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 P4 (.r 2289 3548 6 4) (.g 2048 2710 412 3 7)) (.q 2 P4 (.r 2048 3397 6 4) Z12)) (.q 1 P0 (.q 2 P4 (.q 0 P1 (.r 2048 3397 6 2) (.i 2048 3198 1 8)) (.q 0 P1 Z12 (.q 1 P3 (.q 2 P8 (.i 2048 2232 1 8) .e) (.i 2048 2173 5 8)))) (.q 2 P4 (.g 2048 3239 412 9 2) (.r 2048 2290 9 4))))
def t2T_15_3 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.q 2 P0 (.r 2289 3548 9 5) (.g 2048 3397 412 0 4)) (.q 2 P0 Z88 (.q 0 P3 (.r 2048 2509 9 4) (.r 2048 2456 9 4)))) (.q 1 P4 (.q 2 P0 (.r 2048 3397 9 5) (.r 2048 3239 9 5)) (.q 2 P0 Z89 (.r 2048 2290 9 5)))) (.q 0 P0 Z123 (.q 1 P4 (.q 2 P4 Z7 .e) .e)))
def t2T_16_0 : T2Tree := (.q 2 m4 (.q 0 P0 Z124 (.q 1 m2 .e (.q 2 m2 .e Z1))) (.q 0 P0 (.q 1 m2 (.q 2 m0 (.q 0 P3 (.r 2048 2509 0 4) (.q 1 m6 .e (.i 2048 2456 2 6))) (.q 0 P3 (.q 1 m6 .e Z108) (.q 1 m6 .e (.i 2048 2661 2 6)))) (.q 2 m0 (.r 2048 3397 0 8) (.r 2289 3548 9 8))) (.q 1 m2 (.q 2 m0 (.q 0 P1 (.q 1 m6 .e Z48) .e) (.q 0 P1 (.q 1 m6 .e Z40) (.i 2048 2232 2 6))) (.q 2 m0 (.i 2048 3239 2 1) (.q 0 P1 (.q 1 m5 Z41 (.r 2610 3397 9 8)) (.q 1 m5 (.i 2048 2805 2 1) (.q 2 m3 (.i 2231 3157 2 1) (.u 0 15 22 1 uV0 (.i 2401 3198 2 0) (.r 2401 3198 0 5)))))))))
def t2T_16_1 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 m2 (.q 0 P3 (.q 1 m1 (.g 2048 2232 412 3 8) (.i 2048 2509 2 9)) (.i 2048 2456 2 9)) (.q 0 P3 Z36 (.i 2048 3358 2 9))) (.q 2 m2 (.q 0 P3 (.i 2048 2710 5 9) (.i 2048 2661 2 9)) (.i 2289 3548 2 9))) (.q 1 m0 (.q 2 m2 (.q 0 P1 (.q 1 m1 .e Z45) .e) Z55) (.q 2 m2 (.q 0 P1 (.i 2048 2509 2 9) (.i 2048 2232 7 9)) (.i 2048 3397 4 9))))
def t2T_16_2 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 m0 (.q 0 P3 (.q 1 m1 (.i 2850 3657 2 1) (.i 3156 3832 4 9)) (.i 2709 3798 4 1)) (.q 0 P3 (.q 1 m1 (.q 2 m3 (.r 3357 3763 0 8) (.u 0 15 22 1 uV0 (.r 3472 3798 9 8) Z107)) (.i 3620 3966 5 9)) (.q 1 m1 (.q 2 m3 (.r 3238 3728 0 8) (.u 0 15 22 1 uV0 (.g 3357 3763 133 9 8) (.u 1 7 1185 1 uV1 (.i 3357 3763 8 1) (.r 3357 3763 9 8)))) (.i 3510 3933 5 9)))) (.i 3238 4096 5 9)) (.q 1 m0 (.q 2 m0 (.q 0 P1 (.i 2455 3693 2 9) (.i 2048 3511 2 9)) (.q 0 P1 (.q 1 m1 (.q 2 m3 (.i 3029 3621 2 9) (.u 0 15 22 1 uV0 (.i 3156 3657 2 0) (.u 1 7 1185 1 uV1 (.i 3156 3657 8 1) (.q 0 P7 (.g 3268 3657 117 9 8) (.i 3156 3575 2 0))))) (.q 2 m3 (.i 3318 3798 4 0) (.u 0 15 22 1 uV0 (.i 3434 3832 8 0) (.u 1 7 1185 1 uV1 (.i 3434 3832 8 1) (.i 3434 3832 8 0))))) (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 Z109 (.u 1 7 1185 1 uV1 (.i 2709 3435 2 1) Z109)) (.u 0 15 22 1 uV0 (.i 2850 3473 2 0) (.u 1 7 1185 1 uV1 (.i 2850 3473 8 1) (.i 2850 3473 2 0)))) (.q 2 m3 (.u 0 15 22 1 uV0 (.i 3029 3621 2 0) (.u 1 7 1185 1 uV1 Z47 (.i 3029 3621 2 0))) Z110)))) (.q 2 m0 (.i 2709 3832 8 9) Z111)))
def t2T_17_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m2 (.q 2 P0 Z108 (.r 2048 2509 7 8)) (.r 2048 3548 9 5)) (.q 1 m2 (.q 2 P0 (.q 0 P1 (.r 2048 2509 1 8) (.q 1 m6 .e (.i 2048 2232 2 6))) (.q 0 P1 (.g 2048 2290 412 9 8) .e)) (.q 2 P0 (.q 0 P1 (.r 2048 3397 9 8) Z26) (.g 2048 3239 412 7 5)))) (.q 0 P0 (.q 1 m2 .e (.q 2 P4 Z91 .e)) (.q 1 m2 .e Z117)))
def t2T_17_1 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 P0 (.q 0 P3 (.q 1 m1 (.r 3357 3798 9 5) (.i 3620 3966 5 1)) (.q 1 m1 (.q 2 P3 (.u 0 15 22 1 uV0 (.r 3357 3763 9 8) Z104) (.r 3238 3728 9 5)) (.i 3510 3933 5 1))) (.q 0 P3 (.q 1 m1 (.r 2850 3657 7 4) (.i 3156 3832 8 9)) (.q 1 m1 (.q 2 P1 (.r 3029 3621 9 5) (.r 2709 3435 9 6)) (.q 2 P1 (.i 3318 3798 8 1) Z47)))) (.i 3238 4096 8 9)) (.q 1 m0 (.q 2 P0 (.q 0 P1 (.q 1 m1 (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 P7 (.r 3268 3657 2 5) (.g 3156 3575 133 2 8)) (.r 3156 3657 9 5)) (.r 3029 3621 2 5)) (.i 3318 3832 8 0)) (.q 1 m1 (.r 2709 3473 2 5) (.i 3029 3657 8 0))) (.q 0 P1 (.q 1 m1 (.r 2455 3511 7 5) (.i 2804 3693 8 0)) (.r 2048 3511 2 6))) (.i 2709 3966 8 0)))
def t2T_17_2 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 P4 (.q 0 P3 (.q 1 m1 (.i 2048 3198 3 6) (.q 2 P6 (.i 2757 3397 8 7) (.i 2172 3030 3 6))) (.r 2048 3358 9 6)) Z5) (.q 2 P4 (.q 0 P3 (.i 2455 3548 3 9) (.i 2289 3511 3 0)) (.q 0 P3 Z4 (.i 2048 2661 3 4)))) (.q 1 m0 (.q 2 P4 (.q 0 P1 (.q 1 m1 (.r 2048 3030 9 3) (.i 2048 3239 3 0)) Z50) Z78) (.q 2 P4 Z73 Z5)))
def t2T_18_0 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 m2 Z33 (.i 2289 3548 5 3)) (.q 2 m2 (.q 0 P3 Z16 (.g 2048 2456 412 5 7)) (.r 2048 3397 2 7))) (.q 1 P0 (.q 2 m2 (.q 0 P1 Z16 (.i 2048 2232 7 9)) Z46) (.q 2 m2 (.r 2048 2290 5 8) (.r 2048 3239 2 1))))
def t2T_18_1 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 m0 Z111 (.i 3692 4096 5 9)) (.q 2 m0 (.q 0 P3 (.q 1 P1 (.i 3156 3832 4 0) (.r 2850 3657 4 7)) (.q 1 P1 (.q 2 m1 (.r 3029 3621 5 1) (.u 0 15 22 1 uV0 (.q 0 P9 (.i 3386 3798 4 0) (.r 3318 3754 2 1)) (.i 3318 3798 6 0))) (.r 2709 3621 4 7))) (.q 0 P3 (.q 1 P1 Z112 (.r 3357 3798 5 9)) (.q 1 P1 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P9 (.i 3574 3900 6 9) (.q 1 P7 (.i 3611 3858 5 9) (.r 3510 3780 5 9))) (.i 3510 3900 5 9)) (.i 3620 3933 6 9)) (.r 3238 3763 5 9))))) (.q 1 P0 (.q 2 m0 (.q 0 P1 (.i 3029 3832 4 9) (.i 2709 3657 8 9)) (.i 3238 3966 8 0)) (.q 2 m0 (.q 0 P1 (.q 1 P1 (.r 2804 3693 2 1) (.r 2455 3511 5 9)) (.r 2048 3511 2 1)) (.q 0 P1 (.q 1 P1 (.i 3318 3832 8 0) (.r 3029 3657 5 9)) (.q 1 P1 (.q 2 m3 (.i 3029 3621 8 0) (.u 0 15 22 1 uV0 (.i 3156 3657 8 9) Z110)) (.r 2709 3473 5 9))))))
def t2T_18_2 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P4 (.q 2 m2 .e Z97) .e) (.q 1 P4 (.q 2 m2 .e Z67) .e)) (.q 0 P0 (.q 1 P4 (.q 2 m0 Z15 Z99) (.q 2 m0 (.r 2048 2509 4 0) (.r 2048 2710 6 9))) (.q 1 P4 Z56 (.q 2 m0 (.q 0 P1 (.r 2048 2290 5 0) .e) (.r 2048 2509 6 9)))))
def t2T_19_0 : T2Tree := (.q 0 P0 (.q 1 P0 (.i 3238 4096 5 9) (.q 2 P0 (.q 0 P3 (.q 1 P1 Z112 (.q 2 P3 (.r 3472 3798 5 9) (.i 3357 3763 6 7))) (.q 1 P1 (.i 3510 3933 6 9) (.q 2 P3 (.r 3357 3763 8 9) (.r 3238 3728 8 0)))) (.q 0 P3 (.q 1 P1 (.i 3156 3832 6 7) (.r 2850 3657 8 0)) (.i 2709 3798 6 7)))) (.q 1 P0 (.q 2 P0 Z37 (.q 0 P1 (.i 3029 3832 8 7) (.q 1 P3 (.i 2850 3657 8 7) (.i 2709 3621 8 2)))) (.q 2 P0 (.q 0 P1 (.q 1 P1 (.q 2 P3 (.u 0 15 22 1 uV0 (.i 3434 3832 8 9) (.u 1 7 1185 1 uV1 (.i 3434 3832 6 9) (.i 3434 3832 8 9))) (.u 0 15 22 1 uV0 (.q 0 P7 (.i 3425 3798 8 9) (.i 3318 3719 8 2)) (.i 3318 3798 8 7))) (.q 2 P3 (.r 3156 3657 8 9) (.r 3029 3621 8 0))) (.q 1 P1 (.q 2 P3 (.u 0 15 22 1 uV0 (.i 3156 3657 8 9) Z110) (.u 0 15 22 1 uV0 (.i 3029 3621 8 2) (.u 1 7 1185 1 uV1 (.i 3029 3621 6 0) (.i 3029 3621 8 2)))) (.q 2 P3 (.r 2850 3473 8 9) (.u 0 15 22 1 uV0 (.i 2709 3435 8 2) (.u 1 7 1185 1 uV1 (.i 2709 3435 6 2) (.i 2709 3435 8 2)))))) (.q 0 P1 (.q 1 P1 (.i 2804 3693 5 2) (.i 2455 3511 6 2)) (.q 1 P1 (.i 2455 3511 8 2) (.i 2048 3319 6 2))))))
def t2T_19_1 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 P4 (.i 2289 3548 5 2) Z4) (.q 2 P4 (.q 0 P3 (.q 1 P1 (.i 2172 3397 5 2) (.r 2048 3198 5 0)) (.i 2048 3358 5 2)) (.q 0 P3 (.q 1 P1 (.i 2048 2509 3 2) (.i 2048 2232 3 2)) (.i 2048 2456 3 2)))) (.q 1 P0 (.q 2 P4 (.i 2048 3397 5 7) (.i 2048 2509 5 2)) (.q 2 P4 (.i 2048 3239 5 2) (.i 2048 2290 3 2))))
def t2T_19_2 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.q 2 P0 (.r 2289 3548 8 9) (.r 2048 3397 8 0)) (.q 2 P0 Z98 (.q 0 P3 (.r 2048 2509 8 7) (.r 2048 2456 8 7)))) (.q 1 P4 (.q 2 P0 (.q 0 P1 (.r 2048 3397 8 9) (.q 1 P6 (.r 2231 3198 8 9) (.i 2048 2805 6 2))) Z75) (.q 2 P0 (.q 0 P1 (.q 1 P8 (.q 2 P3 (.g 2048 2509 412 5 9) (.r 2048 2456 8 9)) .e) (.q 1 P8 (.q 2 P3 (.g 2048 2232 412 8 9) (.i 2048 2173 6 2)) .e)) (.q 0 P1 (.q 1 P8 (.g 2048 2290 412 8 0) .e) .e)))) (.q 0 P0 (.q 1 P4 (.q 2 P4 (.q 0 P3 (.q 1 P6 (.q 2 P6 (.i 2048 2897 1 2) (.i 2048 2456 1 2)) (.g 2048 2456 412 5 7)) (.q 1 P6 (.i 2048 2851 1 2) (.q 2 P6 (.g 2048 2402 412 8 0) .e))) .e) .e) (.q 1 P4 (.q 2 P4 Z100 .e) .e)))
def t2T_20_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m2 .e (.q 2 m2 .e (.q 0 P3 (.g 2048 2897 412 5 0) (.g 2048 2851 412 5 7)))) (.q 1 m2 .e (.q 2 m2 .e Z54))) (.q 0 P0 (.q 1 m2 Z33 (.r 2048 3548 5 7)) (.q 1 m2 (.q 2 m0 (.r 2048 2290 5 9) (.q 0 P1 (.q 1 m6 .e Z16) (.q 1 m6 .e (.q 2 m3 (.r 2048 2173 5 9) (.r 2048 2232 8 9))))) (.q 2 m0 Z58 (.q 0 P1 Z15 Z59)))))
def t2T_20_1 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m0 (.q 2 m2 (.r 2048 2509 5 4) (.q 0 P3 (.q 1 m1 (.r 2048 3198 3 0) (.r 2172 3397 3 0)) (.r 2048 3358 3 0))) (.i 2048 3548 3 9)) (.q 1 m0 (.q 2 m2 Z57 (.q 0 P1 (.q 1 m1 Z9 (.i 2048 3239 4 9)) Z9)) (.q 2 m2 Z8 (.q 0 P1 (.q 1 m3 (.i 2048 3358 4 9) (.i 2172 3397 8 9)) (.i 2048 3198 4 2))))) (.q 0 P0 (.q 1 m0 (.q 2 m0 (.q 0 P3 (.q 1 m1 (.r 2850 3657 8 0) (.i 3156 3832 6 9)) (.q 1 m1 (.q 2 m1 (.r 2709 3435 8 7) (.r 3029 3621 3 9)) (.i 3029 3798 6 9))) (.q 0 P3 (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 3357 3763 6 7) (.r 3357 3763 5 7)) (.i 3472 3798 6 9)) Z112) (.q 1 m1 Z94 (.i 3510 3933 6 9)))) (.q 2 m0 (.i 3238 3966 6 9) (.i 3692 4096 4 9))) (.q 1 m0 (.q 2 m0 (.r 2048 3693 3 9) (.q 0 P1 (.r 3029 3832 3 7) (.r 2709 3657 3 9))) (.q 2 m0 (.r 2709 3832 3 6) (.i 3238 3966 4 7)))))
def t2T_21_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m2 (.q 2 P0 (.q 0 P3 (.r 2048 2710 6 7) (.q 1 m6 .e (.q 2 P3 (.r 2048 2661 5 7) (.r 2048 2611 4 9)))) (.q 0 P3 (.r 2048 2509 4 0) (.q 1 m6 .e Z113))) (.q 2 P0 (.g 2289 3548 412 5 7) (.g 2048 3397 412 4 7))) (.q 1 m2 (.q 2 P0 (.q 0 P1 (.q 1 m6 .e (.q 2 P3 Z16 Z113)) (.i 2048 2232 7 3)) (.q 0 P1 (.q 1 m6 .e (.i 2048 2290 1 3)) .e)) (.q 2 P0 (.q 0 P1 (.q 1 m5 (.q 2 P3 (.r 2172 3030 4 9) Z62) (.i 2610 3397 6 3)) (.i 2048 3198 6 3)) (.r 2048 3239 4 7)))) (.q 0 P0 (.q 1 m2 .e Z119) (.q 1 m2 .e Z120)))
def t2T_21_1 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m0 (.q 2 P0 (.q 0 P3 (.q 1 m1 (.r 3357 3798 5 7) (.i 3620 3966 4 9)) (.q 1 m1 Z94 (.i 3510 3933 4 0))) (.q 0 P3 (.q 1 m1 (.i 2850 3657 6 3) (.i 3156 3832 4 3)) (.i 2709 3798 4 3))) (.q 2 P0 (.i 3692 4096 4 7) Z111)) (.q 1 m0 (.q 2 P0 (.q 0 P1 (.i 3029 3832 4 3) (.i 2709 3657 4 3)) (.i 2048 3693 6 3)) (.q 2 P0 (.q 0 P1 (.i 3510 3966 4 7) (.q 1 m3 (.q 2 P3 (.i 3357 3763 4 7) (.i 3238 3728 4 3)) (.i 3357 3798 4 7))) (.q 0 P1 (.r 3029 3832 3 7) (.q 1 m3 (.q 2 P1 (.r 3029 3621 3 7) (.i 2709 3435 2 3)) (.i 2850 3657 6 0)))))) (.q 0 P0 (.q 1 m0 (.q 2 P4 (.i 2048 3397 2 3) (.q 0 P3 (.q 1 m1 (.r 2048 2232 6 7) (.g 2048 2509 412 6 7)) (.q 1 m1 (.q 2 P8 Z66 .e) (.q 2 P8 (.i 2048 2456 5 3) .e)))) (.q 2 P4 (.i 2289 3548 5 3) (.q 0 P3 (.i 2048 2710 5 3) (.i 2048 2661 5 3)))) (.q 1 m0 (.q 2 P4 (.q 0 P1 (.i 2048 3239 2 3) Z17) (.q 0 P1 (.q 1 m1 .e (.q 2 P8 (.i 2048 2290 2 0) .e)) .e)) (.q 2 P4 (.i 2048 3397 2 0) (.q 0 P1 (.i 2048 2509 5 0) (.q 1 m3 (.q 2 P8 (.i 2048 2173 2 0) .e) (.i 2048 2232 5 0)))))))
def t2T_22_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P0 (.q 2 m2 (.i 2048 2710 8 9) (.i 2289 3548 3 9)) (.q 2 m2 (.q 0 P3 Z5 (.i 2048 2456 3 2)) (.r 2048 3397 7 4))) (.q 1 P0 (.q 2 m2 Z70 Z76) (.q 2 m2 Z71 (.q 0 P1 Z28 Z11)))) (.q 0 P0 (.q 1 P0 (.q 2 m0 (.i 3238 3966 8 1) (.i 3692 4096 5 7)) (.q 2 m0 (.q 0 P3 (.q 1 P1 (.i 3156 3832 8 7) (.r 2850 3657 7 4)) (.r 2709 3798 7 4)) (.q 0 P3 (.q 1 P1 (.q 2 m3 (.i 3620 3933 5 1) (.i 3727 3966 5 1)) (.r 3357 3798 9 5)) (.q 1 P1 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 3510 3900 5 7) (.i 3510 3900 8 7)) (.i 3620 3933 5 1)) (.r 3238 3763 9 4))))) (.q 1 P0 (.q 2 m0 (.q 0 P1 (.q 1 P3 (.r 3156 3832 3 4) (.i 3029 3798 3 7)) (.q 1 P3 (.r 2850 3657 3 6) (.q 2 m1 (.i 2709 3435 3 1) (.i 3029 3621 3 7)))) (.q 0 P1 (.i 3510 3966 4 7) (.q 1 P3 (.i 3357 3798 4 7) (.i 3238 3763 3 7)))) (.q 2 m0 (.q 0 P1 (.q 1 P1 (.i 2804 3693 3 7) (.i 2455 3511 3 7)) (.q 1 P1 (.q 2 m1 (.i 2455 3319 3 1) (.i 2804 3511 3 7)) (.i 2048 3319 3 1))) (.q 0 P1 (.q 1 P1 (.r 3318 3832 3 4) (.q 2 m3 (.r 3029 3621 7 4) (.r 3156 3657 3 4))) (.q 1 P1 (.i 3029 3657 3 7) (.i 2709 3473 3 7)))))))
def t2T_22_1 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P4 (.q 2 m2 .e Z105) .e) (.q 1 P4 (.q 2 m2 .e Z106) .e)) (.q 0 P0 (.q 1 P4 (.q 2 m0 (.g 2048 3397 412 7 4) (.g 2289 3548 412 9 4)) (.q 2 m0 (.q 0 P3 (.r 2048 2509 7 8) (.q 1 P8 (.i 2048 2456 3 6) .e)) (.q 0 P3 Z88 (.q 1 P8 (.r 2048 2661 9 5) .e)))) (.q 1 P4 (.q 2 m0 (.r 2048 3239 7 4) (.r 2048 3397 7 5)) (.q 2 m0 (.q 0 P1 (.q 1 P8 (.i 2048 2290 3 6) .e) .e) (.q 0 P1 (.q 1 P8 (.q 2 m3 (.i 2048 2456 3 6) Z89) .e) (.q 1 P8 Z90 .e))))))
def t2T_23_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P0 (.i 3238 4096 5 1) (.q 2 P0 (.q 0 P3 (.q 1 P1 (.i 3620 3966 5 1) (.q 2 P3 Z107 Z104)) (.q 1 P1 (.i 3510 3933 5 1) (.r 3238 3763 9 5))) (.q 0 P3 (.q 1 P1 (.q 2 P1 (.i 3434 3832 4 1) (.i 3156 3657 2 1)) (.i 2850 3657 2 1)) (.q 1 P1 (.q 2 P1 (.i 3318 3798 5 1) (.i 3029 3621 2 7)) (.r 2709 3621 9 4))))) (.q 1 P0 (.q 2 P0 (.i 3238 3966 4 7) (.i 2709 3832 2 7)) (.q 2 P0 (.r 2709 3832 3 5) (.r 2048 3693 3 5)))) (.q 0 P0 (.q 1 P0 (.q 2 P4 (.q 0 P3 (.i 2455 3548 2 3) (.i 2289 3511 5 0)) (.r 2048 2710 9 7)) (.q 2 P4 Z36 (.r 2048 2509 9 7))) (.q 1 P0 (.q 2 P4 (.q 0 P1 (.i 2048 3397 5 8) (.i 2048 3198 2 7)) (.i 2048 2509 5 8)) (.q 2 P4 (.q 0 P1 (.r 2048 3239 3 8) (.q 1 P1 (.i 2048 3030 5 7) (.i 2048 2805 2 8))) (.r 2048 2290 9 7)))))
def t2T_23_1 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.r 2048 3548 9 4) (.q 2 P0 (.q 0 P3 Z108 (.r 2048 2661 9 4)) (.r 2048 2509 0 4))) (.q 1 P4 (.r 2048 3397 9 5) (.q 2 P0 (.q 0 P1 (.q 1 P8 (.g 2048 2509 412 9 4) .e) (.q 1 P8 (.r 2048 2232 9 5) .e)) (.q 0 P1 (.r 2048 2290 9 4) .e)))) (.q 0 P0 Z123 (.q 1 P4 (.q 2 P4 (.r 2048 2710 9 2) .e) .e)))
def t2T_24_0 : T2Tree := (.q 0 P0 Z124 (.q 1 m2 .e (.q 2 m2 .e (.i 2048 2710 2 6))))
def t2T_24_1 : T2Tree := (.q 1 m2 (.q 2 m0 (.q 0 P3 (.q 1 m6 .e (.r 2048 2509 6 4)) (.q 1 m6 .e (.q 2 m1 (.u 0 15 22 1 uV0 (.i 2048 2173 2 8) (.r 2048 2173 0 4)) (.u 0 15 22 1 uV0 (.i 2048 2456 2 8) (.u 1 7 1185 1 uV1 (.g 2048 2456 107 3 4) (.i 2048 2456 2 8)))))) (.q 0 P3 (.q 1 m6 .e Z7) (.q 1 m6 .e (.r 2048 2661 3 2)))) (.q 2 m0 (.q 0 P3 (.r 2048 3397 3 4) (.q 1 m5 (.q 2 m1 (.r 2048 2758 0 4) (.r 2048 2986 6 4)) (.q 2 m1 Z43 (.r 2610 3358 3 4)))) (.r 2289 3548 3 7)))
def t2T_24_2 : T2Tree := (.q 2 m0 (.q 0 P1 (.q 1 m6 .e Z18) .e) (.q 0 P1 (.q 1 m6 .e (.q 2 m3 Z53 (.r 2048 2509 1 2))) (.i 2048 2232 0 3)))
def t2T_24_3 : T2Tree := (.q 2 m0 (.q 0 P1 (.q 1 m5 (.q 2 m1 (.i 2048 2611 2 3) (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 m12 (.i 2048 2599 2 3) (.i 2202 2851 0 3)) (.i 2048 2746 7 3)) Z2)) (.q 2 m1 Z0 (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 m11 (.q 2 m10 (.i 2495 2964 2 3) (.u 2 16 1 1 uV2 (.u 2 16 1 1 uV3 (.u 1 9 63647 1 uV4 (.g 2635 3062 95 3 4) (.i 2635 3062 0 3)) (.g 2635 3062 100 3 7)) (.g 2635 3062 106 3 7))) (.q 2 m10 (.u 2 16 1 1 uV2 (.i 2733 3146 4 3) (.r 2733 3146 3 7)) (.r 2862 3239 3 7))) (.i 2346 3146 0 3)) (.u 1 7 1185 1 uV1 (.i 2346 3239 2 6) (.q 0 P7 (.q 1 m11 (.i 2495 3062 2 3) (.i 2733 3239 2 6)) (.i 2346 3146 4 3)))))) (.q 1 m5 (.i 2048 2611 4 3) (.i 2048 3030 4 3))) (.q 0 P1 (.q 1 m5 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P7 (.r 2157 2986 3 2) (.i 2048 2885 0 3)) (.u 1 7 1185 1 uV1 Z103 (.q 0 P7 (.g 2157 2986 117 3 2) (.i 2048 2885 0 3)))) (.r 2172 3030 1 2)) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2745 3358 133 3 7) (.q 1 m11 (.i 2610 3094 0 3) (.r 2839 3269 3 7))) (.u 1 7 1185 1 uV1 (.q 0 P7 (.g 2745 3358 107 3 4) (.i 2610 3269 4 6)) (.q 0 P7 (.g 2745 3358 117 3 7) (.q 1 m11 (.i 2610 3094 0 3) (.q 2 m9 (.i 2839 3218 4 3) (.g 2918 3269 117 3 7)))))) (.r 2757 3397 3 7))) (.q 1 m5 Z85 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2231 3157 0 3) (.i 2231 3157 4 3)) (.u 0 15 22 1 uV0 (.q 0 1792 (.q 1 m11 (.i 2598 3019 0 3) (.i 2827 3198 0 6)) (.i 2401 3062 0 3)) (.i 2401 3198 0 6))))))
def t2T_24_4 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 m2 (.i 2048 2509 2 1) (.q 0 P3 Z36 (.i 2048 3358 2 9))) (.q 2 m2 (.i 2048 2710 2 9) (.i 2289 3548 2 9))) (.q 1 m0 (.q 2 m2 (.i 2048 2290 2 9) Z55) (.i 2048 3397 4 9)))
def t2T_24_5 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 m0 (.q 0 P3 (.r 2850 3832 3 7) (.q 1 m1 (.q 2 m1 (.i 2709 3435 2 9) (.r 3029 3621 3 7)) (.i 3029 3798 4 9))) (.q 0 P3 (.q 1 m1 (.g 3357 3798 412 3 7) (.r 3620 3966 5 7)) (.q 1 m1 (.r 3238 3763 3 7) (.i 3510 3933 4 9)))) (.q 2 m0 (.q 0 P3 (.i 3357 3966 5 9) (.i 3238 3933 1 9)) (.r 3692 4096 5 7))) (.q 1 m0 (.q 2 m0 (.q 0 P1 (.q 1 m1 (.q 2 m1 (.i 2455 3319 4 3) (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2930 3511 133 6 7) (.q 1 m8 (.i 2804 3299 4 3) (.i 2974 3426 4 9))) (.u 1 7 1185 1 uV1 (.i 2804 3511 4 9) (.q 0 P7 (.q 1 m8 (.i 2930 3387 2 6) (.i 3093 3511 4 9)) (.i 2804 3426 4 3))))) (.i 2804 3693 4 9)) (.q 1 m1 (.i 2048 3319 4 3) (.i 2455 3511 4 9))) (.q 0 P1 (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 3145 3621 133 3 7) (.q 1 m8 (.r 3029 3416 3 7) (.i 3187 3538 4 9))) (.u 1 7 1185 1 uV1 (.i 3029 3621 4 9) (.q 0 P7 (.g 3145 3621 117 3 7) (.i 3029 3538 4 6)))) (.r 3156 3657 5 7)) (.i 3318 3832 4 9)) (.q 1 m1 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 1792 (.q 1 m8 (.i 2884 3309 4 1) (.i 3050 3435 4 9)) (.i 2709 3309 4 1)) (.i 2709 3435 4 6)) (.i 2850 3473 0 6)) (.i 3029 3657 4 9)))) (.q 2 m0 (.i 2709 3832 7 9) (.q 0 P1 (.i 3510 3966 7 9) (.i 3238 3798 7 9)))))
def t2T_25_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m2 (.q 2 P0 Z7 (.r 2048 2509 1 7)) (.r 2048 3548 3 7)) (.q 1 m2 (.q 2 P0 (.q 0 P1 (.r 2048 2509 1 2) (.i 2048 2232 0 3)) (.r 2048 2290 1 2)) (.q 2 P0 (.q 0 P1 (.r 2048 3397 3 7) (.q 1 m5 (.q 2 P3 (.u 0 15 22 1 uV0 Z85 (.i 2048 2805 0 6)) (.g 2048 2758 412 1 2)) (.r 2231 3198 5 2))) (.g 2048 3239 412 5 2)))) (.q 0 P0 (.q 1 m2 .e (.q 2 P4 (.q 0 P3 (.r 2048 2897 5 0) (.r 2048 2851 5 7)) .e)) (.q 1 m2 .e (.q 2 P4 (.r 2048 2710 3 9) .e))))
def t2T_25_1 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m0 (.r 2709 3966 5 4) (.q 2 P0 (.q 0 P3 Z114 (.i 3692 4064 1 9)) (.r 3238 3966 5 4))) (.q 1 m0 (.q 2 P0 (.i 2709 3832 0 9) (.q 0 P1 (.i 2455 3693 0 9) (.r 2048 3511 5 2))) (.q 2 P0 (.q 0 P1 (.i 3510 3966 1 9) (.q 1 m3 (.i 3238 3763 0 9) (.i 3357 3798 8 9))) (.i 2709 3832 0 9)))) (.q 0 P0 (.q 1 m0 (.q 2 P4 (.r 2048 3397 3 0) (.q 0 P3 (.q 1 m1 (.r 2048 2232 8 0) (.i 2048 2509 6 9)) (.q 1 m1 (.q 2 P8 (.i 2048 2173 4 2) .e) (.i 2048 2456 6 9)))) (.q 2 P4 (.i 2289 3548 3 9) (.i 2048 2710 6 9))) (.q 1 m0 (.q 2 P4 (.q 0 P1 (.q 1 m1 Z9 (.i 2048 3239 4 9)) Z9) (.q 0 P1 (.r 2048 2290 3 6) .e)) (.q 2 P4 (.q 0 P1 (.q 1 m3 (.i 2048 3358 4 9) (.i 2172 3397 8 9)) (.q 1 m3 (.i 2048 3157 4 9) (.i 2048 3198 8 1))) (.q 0 P1 Z24 Z23)))))
def t2T_26_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P0 (.q 2 m2 Z39 (.q 0 P3 (.i 2455 3548 1 3) (.i 2289 3511 1 3))) (.q 2 m2 (.q 0 P3 (.i 2048 2509 6 3) (.q 1 P1 (.i 2048 2456 4 3) (.r 2048 2173 5 1))) Z15)) (.q 1 P0 (.q 2 m2 (.q 0 P1 Z24 Z23) (.q 0 P1 (.q 1 P3 (.i 2172 3397 5 9) (.i 2048 3358 8 3)) (.i 2048 3198 8 3))) (.q 2 m2 (.q 0 P1 (.q 1 P1 (.r 2048 2290 2 1) .e) .e) (.r 2048 3239 2 1)))) (.q 0 P0 (.q 1 P0 (.q 2 m0 (.r 3238 3966 5 7) (.q 0 P3 (.r 3797 4096 5 8) (.i 3692 4064 1 9))) (.q 2 m0 (.q 0 P3 (.q 1 P1 (.r 3156 3832 2 8) (.r 2850 3657 2 7)) (.r 2709 3798 5 8)) (.q 0 P3 (.r 3357 3966 2 8) (.q 1 P1 (.r 3510 3933 5 0) (.r 3238 3763 2 3))))) (.q 1 P0 (.q 2 m0 (.q 0 P1 (.i 3029 3832 7 9) (.i 2709 3657 7 9)) Z37) (.q 2 m0 (.q 0 P1 (.r 2455 3693 5 8) (.r 2048 3511 5 3)) (.q 0 P1 (.q 1 P1 (.r 3318 3832 5 0) (.q 2 m3 (.i 3029 3621 7 9) (.u 0 15 22 1 uV0 (.q 0 P7 (.g 3268 3657 133 2 8) (.i 3156 3575 8 6)) (.i 3156 3657 7 6)))) (.i 2709 3657 7 6))))))
def t2T_26_1 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 P4 (.q 2 m2 .e Z97) .e) (.q 1 P4 (.q 2 m2 .e Z67) .e)) (.q 0 P0 (.q 1 P4 (.q 2 m0 (.r 2048 3397 6 0) (.r 2289 3548 6 3)) (.q 2 m0 (.q 0 P3 (.q 1 P8 (.r 2048 2509 4 3) .e) (.q 1 P8 (.g 2048 2456 412 4 3) .e)) (.i 2048 2710 7 4))) (.q 1 P4 (.q 2 m0 (.r 2048 3239 5 3) (.q 0 P1 (.r 2048 3397 2 3) Z34)) (.q 2 m0 (.q 0 P1 (.q 1 P8 (.g 2048 2290 412 4 3) .e) .e) (.i 2048 2509 7 4)))))
def t2T_27_0 : T2Tree := (.q 2 P0 (.q 0 P3 (.q 1 P3 (.q 2 P3 (.r 3998 4096 5 0) (.u 0 15 22 1 uV0 (.i 3899 4064 5 9) (.r 3899 4064 5 0))) (.q 2 P3 (.r 3899 4064 5 0) (.r 3797 4032 9 0))) (.i 3692 4064 8 9)) Z37)
def t2T_27_1 : T2Tree := (.q 0 P3 (.q 1 P1 (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 256 (.g 3753 3966 133 9 0) (.q 1 P7 (.i 3822 3958 1 9) (.g 3727 3883 133 2 0))) (.u 1 7 1185 1 uV1 (.i 3727 3966 1 6) (.q 0 256 (.g 3753 3966 117 9 0) (.r 3727 3958 5 0)))) (.r 3620 3933 9 0)) (.r 3357 3798 2 0)) (.q 1 P1 (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 P7 (.i 3779 3933 1 9) (.g 3683 3858 133 2 0)) (.q 1 P7 (.i 3718 3891 8 9) (.q 2 256 (.g 3647 3815 133 2 8) (.i 3620 3806 8 6)))) (.r 3620 3933 5 0)) (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3574 3900 133 9 0) (.i 3510 3858 8 6)) (.u 1 7 1185 1 uV1 (.i 3510 3900 8 6) (.q 0 P9 (.g 3574 3900 117 9 0) (.i 3510 3858 8 6))))) (.q 2 P3 (.r 3357 3763 2 0) (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3308 3728 133 2 0) (.q 1 1792 (.i 3386 3684 8 6) (.r 3238 3566 2 8))) (.r 3238 3728 2 0)))))
def t2T_27_2 : T2Tree := (.q 0 P3 (.q 1 P1 (.q 2 P1 (.r 3434 3832 9 0) (.i 3156 3657 3 2)) (.q 2 P1 (.r 3156 3657 9 0) (.i 2850 3473 3 4))) (.q 1 P1 (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 P7 (.i 3491 3798 8 9) (.q 2 P7 (.r 3491 3719 1 0) (.i 3386 3639 3 2))) (.i 3318 3754 8 2)) (.r 3318 3798 1 0)) (.i 3029 3621 3 2)) (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 1792 (.q 2 P7 (.r 3367 3621 9 0) (.i 3258 3538 3 2)) (.i 3103 3501 3 6)) (.i 3029 3575 3 6)) (.r 3029 3621 1 0)) (.i 2709 3435 3 2))))
def t2T_27_3 : T2Tree := (.q 1 P0 (.q 2 P0 Z37 (.q 0 P1 (.i 3029 3832 8 9) (.i 2709 3657 8 2))) (.q 2 P0 (.q 0 P1 (.q 1 P1 (.i 3318 3832 8 6) (.i 3029 3657 8 6)) (.i 2709 3657 8 6)) (.i 2048 3693 8 2)))
def t2T_27_4 : T2Tree := (.q 0 P0 (.q 1 P0 (.i 2048 3548 3 9) (.q 2 P4 (.i 2048 3397 3 6) (.q 0 P3 (.q 1 P1 (.i 2048 2509 3 9) (.r 2048 2232 7 4)) (.i 2048 2456 3 9)))) (.q 1 P0 (.q 2 P4 Z76 (.q 0 P1 (.i 2048 2509 3 9) (.q 1 P3 (.i 2048 2232 8 1) (.i 2048 2173 8 2)))) (.q 2 P4 Z28 (.q 0 P1 (.i 2048 2290 3 9) .e))))
def t2T_27_5 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.q 2 P0 (.q 0 P3 Z49 (.q 1 P6 (.r 2850 3511 2 3) (.q 2 P3 (.i 2455 3157 7 4) (.i 2289 3115 3 4)))) (.q 0 P3 (.i 2048 3397 3 4) Z74)) (.q 2 P0 (.i 2048 2710 7 6) (.q 0 P3 (.q 1 P8 (.r 2048 2509 7 3) .e) (.q 1 P8 Z102 .e)))) (.q 1 P4 (.q 2 P0 (.q 0 P1 (.q 1 P6 (.q 2 P3 Z22 (.i 2610 3358 8 6)) (.q 2 P3 (.i 2172 3030 7 6) Z103)) Z34) (.q 0 P1 (.i 2048 3239 3 6) (.i 2048 3030 3 6))) (.q 2 P0 (.i 2048 2509 0 4) (.q 0 P1 Z78 .e)))) (.q 0 P0 (.q 1 P4 (.q 2 P4 Z105 .e) .e) (.q 1 P4 (.q 2 P4 Z106 .e) .e)))
def t2T_28_0 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m2 .e (.q 2 m2 .e Z91)) (.q 1 m2 .e (.q 2 m2 .e Z25))) (.q 0 P0 (.q 1 m2 (.q 2 m0 (.q 0 P3 (.q 1 m6 .e (.r 2048 2509 7 3)) (.q 1 m6 .e (.g 2048 2456 412 7 3))) (.i 2048 2710 7 4)) (.q 2 m0 (.r 2048 3397 1 8) (.r 2289 3548 2 3))) (.q 1 m2 (.q 2 m0 (.q 0 P1 (.q 1 m6 .e (.g 2048 2290 412 9 8)) .e) (.q 0 P1 (.i 2048 2509 9 4) (.i 2048 2232 9 4))) (.q 2 m0 (.g 2048 3239 412 9 3) (.r 2048 3397 2 3)))))
def t2T_28_1 : T2Tree := (.q 2 m4 (.q 0 P0 (.q 1 m0 (.q 2 m2 (.q 0 P3 (.r 2048 2509 9 6) (.q 1 m1 (.r 2048 2173 7 6) (.q 2 m6 .e (.i 2048 2456 3 0)))) (.q 0 P3 (.q 1 m1 (.i 2048 3198 3 6) (.i 2172 3397 3 6)) (.q 1 m1 (.r 2048 3157 9 6) (.q 2 m5 Z52 (.i 2610 3358 3 4))))) (.q 2 m2 (.i 2048 2710 8 7) (.q 0 P3 (.i 2455 3548 3 2) (.q 1 m3 (.i 2289 3473 3 7) (.i 2455 3511 3 9))))) (.q 1 m0 (.q 2 m2 (.q 0 P1 (.q 1 m1 .e (.i 2048 2290 8 0)) .e) (.q 0 P1 (.q 1 m1 (.r 2048 3030 9 3) (.i 2048 3239 3 0)) Z50)) (.q 2 m2 (.q 0 P1 Z79 (.i 2048 2232 8 0)) Z73))) (.q 0 P0 (.q 1 m0 (.q 2 m0 (.q 0 P3 (.r 2850 3832 9 0) (.r 2709 3798 9 0)) (.q 0 P3 (.r 3357 3966 2 0) (.r 3238 3933 9 8))) (.q 2 m0 (.r 3238 3966 9 4) (.q 0 P3 (.r 3797 4096 9 0) (.i 3692 4064 5 4)))) (.q 1 m0 (.q 2 m0 (.q 0 P1 (.r 2455 3693 9 0) (.r 2048 3511 9 3)) (.r 2709 3832 9 8)) (.q 2 m0 (.q 0 P1 (.i 3029 3832 5 4) (.i 2709 3657 5 4)) (.i 3238 3966 5 4)))))
def t2T_29_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 m2 (.q 2 P0 (.i 2048 2710 1 4) (.q 0 P3 (.i 2048 2509 7 3) Z113)) (.q 2 P0 (.q 0 P3 (.r 2455 3548 6 3) (.q 1 m5 (.q 2 P3 (.i 2455 3157 1 4) (.i 2289 3115 1 4)) (.r 2850 3511 2 3))) (.q 0 P3 (.q 1 m5 (.r 2048 3030 6 0) (.q 2 P1 Z22 (.i 2401 3198 1 3))) (.q 1 m5 (.q 2 P1 (.r 2048 2986 4 3) (.i 2048 2758 1 3)) (.q 2 P1 (.r 2610 3358 6 8) Z43))))) (.q 1 m2 (.q 2 P0 (.q 0 P1 (.i 2048 2509 2 4) (.i 2048 2232 9 8)) (.q 0 P1 (.q 1 m6 .e (.i 2048 2290 1 3)) .e)) (.q 2 P0 (.q 0 P1 (.q 1 m5 (.i 2048 3030 2 4) (.q 2 P3 (.i 2757 3397 1 4) (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2745 3358 133 2 8) (.i 2610 3269 1 4)) (.i 2610 3358 1 0)))) Z93) (.q 0 P1 (.q 1 m5 (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P7 (.r 2048 2851 4 3) (.i 2048 2746 2 8)) (.i 2048 2851 1 3)) (.i 2048 2611 2 3)) (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 m11 (.i 2495 3062 2 4) (.q 2 P7 (.r 2862 3239 2 8) (.i 2733 3146 2 4))) (.i 2346 3146 2 4)) (.u 1 7 1185 1 uV1 (.i 2346 3239 2 4) (.i 2346 3239 1 0))) Z0)) Z17)))) (.q 0 P0 (.q 1 m2 .e Z119) (.q 1 m2 .e Z120)))
def t2T_29_1 : T2Tree := (.q 1 m0 (.q 2 P0 (.q 0 P3 (.q 1 m1 (.g 3357 3798 412 2 8) (.q 2 P3 (.u 0 15 22 1 uV0 (.g 3727 3966 133 9 8) (.u 1 7 1185 1 uV1 (.i 3727 3966 1 6) (.g 3727 3966 117 9 8))) (.g 3620 3933 412 2 8))) (.q 1 m1 (.g 3238 3763 412 2 8) (.q 2 P3 (.r 3620 3933 9 8) (.u 0 15 22 1 uV0 (.g 3510 3900 133 9 8) (.u 1 7 1185 1 uV1 (.i 3510 3900 1 0) (.r 3510 3900 9 8)))))) (.q 0 P3 (.q 1 m1 (.q 2 P1 (.r 3156 3657 2 8) (.r 2850 3473 6 0)) (.r 3156 3832 6 8)) (.q 1 m1 (.q 2 P1 (.r 3029 3621 6 8) (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 m8 (.i 2792 3309 1 3) (.g 2963 3435 133 6 0)) (.q 1 m8 (.i 2709 3259 2 3) (.i 2884 3387 5 3))) (.i 2709 3435 1 3))) (.q 2 P1 (.g 3318 3798 412 6 8) (.r 3029 3621 6 8))))) (.q 2 P0 (.q 0 P3 (.q 1 m3 (.q 2 P3 (.r 3899 4064 9 8) (.r 3797 4032 5 8)) (.r 3899 4096 9 8)) (.r 3692 4064 9 8)) (.q 0 P3 (.q 1 m3 (.r 3357 3933 6 8) (.q 2 P1 (.u 0 15 22 1 uV0 (.i 3727 3966 5 9) (.i 3727 3966 5 0)) (.i 3472 3798 5 3))) (.i 3238 3933 5 0))))
def t2T_29_2 : T2Tree := (.q 1 m0 (.q 2 P0 (.q 0 P1 (.q 1 m1 (.q 2 P3 (.r 3156 3657 9 8) (.u 0 15 22 1 uV0 (.q 0 P7 (.g 3145 3621 133 2 8) (.i 3029 3538 1 0)) Z115)) (.r 3318 3832 9 8)) (.q 1 m1 (.i 2709 3473 1 0) (.q 2 P3 (.i 3156 3657 1 4) Z115))) (.q 0 P1 (.q 1 m1 (.q 2 P1 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2930 3511 133 6 8) (.i 2804 3426 1 0)) Z116) (.i 2455 3319 2 0)) (.q 2 P1 (.i 3114 3693 1 0) Z116)) (.q 1 m1 (.i 2048 3319 2 0) (.q 2 P1 Z116 (.i 2455 3319 2 0))))) (.q 2 P0 (.i 3238 3966 5 0) (.q 0 P1 (.i 3029 3832 5 0) (.q 1 m3 (.q 2 P1 Z115 Z109) (.i 2850 3657 5 0)))))
def t2T_29_3 : T2Tree := (.q 0 P0 (.q 1 m0 (.q 2 P4 (.q 0 P3 (.i 2048 3397 1 3) (.i 2048 3358 2 3)) (.i 2048 2509 5 3)) (.i 2048 3548 5 3)) (.q 1 m0 (.q 2 P4 (.q 0 P1 (.q 1 m1 Z0 (.i 2048 3239 2 0)) Z17) Z18) (.q 2 P4 (.i 2048 3397 2 0) (.q 0 P1 (.i 2048 2509 5 3) (.i 2048 2232 5 8)))))
def t2T_30_0 : T2Tree := (.q 0 P0 (.q 1 P0 (.q 2 m2 (.i 2048 2710 5 9) (.i 2289 3548 3 2)) (.q 2 m2 (.q 0 P3 (.q 1 P1 (.i 2048 2509 5 2) (.r 2048 2232 8 0)) Z65) (.q 0 P3 (.q 1 P1 (.i 2172 3397 5 2) (.q 2 m5 (.i 2048 2805 6 2) (.i 2401 3198 1 2))) (.i 2048 3358 5 2)))) (.q 1 P0 (.q 2 m2 Z79 (.i 2048 3397 5 7)) (.q 2 m2 (.i 2048 2290 5 2) (.i 2048 3239 5 2))))
def t2T_30_1 : T2Tree := (.q 1 P0 (.q 2 m0 (.q 0 P3 (.i 3357 3966 5 9) (.i 3238 3933 5 2)) (.q 0 P3 Z114 (.q 1 P3 (.i 3797 4064 5 9) (.q 2 m3 (.i 3692 3999 5 2) (.r 3797 4032 9 4))))) (.q 2 m0 (.q 0 P3 (.q 1 P1 (.q 2 m1 (.i 3156 3657 5 2) (.r 3434 3832 5 4)) (.q 2 m1 (.r 2850 3473 3 0) (.r 3156 3657 5 4))) (.q 1 P1 (.i 3029 3798 5 2) (.q 2 m1 (.i 2709 3435 3 2) (.u 0 15 22 1 uV0 (.q 0 P9 (.q 1 1792 (.r 3258 3621 5 4) (.g 3103 3501 133 3 7)) (.i 3029 3575 3 2)) (.u 1 7 1185 1 uV1 (.i 3029 3621 1 2) (.q 0 P9 (.g 3103 3621 117 3 4) (.i 3029 3575 3 2))))))) (.q 0 P3 (.q 1 P1 (.q 2 m3 (.r 3620 3933 5 4) (.u 0 15 22 1 uV0 (.q 0 256 (.g 3753 3966 133 5 4) (.r 3727 3958 9 7)) (.g 3727 3966 300 9 4))) (.g 3357 3798 412 5 4)) (.q 1 P1 (.q 2 m3 (.i 3510 3900 5 7) (.i 3620 3933 5 7)) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P9 (.g 3308 3728 133 5 4) (.q 1 1792 (.q 2 m9 (.i 3386 3639 5 7) (.g 3453 3684 133 3 4)) (.g 3238 3566 133 3 7))) (.g 3238 3728 300 3 4)) (.r 3357 3763 3 4))))))
def t2T_30_2 : T2Tree := (.q 1 P0 (.i 2709 3966 5 4) (.q 2 m0 (.q 0 P1 (.q 1 P1 (.i 2804 3693 5 7) (.i 2455 3511 3 2)) (.i 2048 3511 3 7)) (.q 0 P1 (.q 1 P1 (.i 3318 3832 5 7) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 1792 (.i 3298 3621 5 7) (.q 2 m9 (.i 3145 3454 3 7) (.r 3217 3501 3 7))) (.i 3029 3538 3 7)) (.u 1 7 1185 1 uV1 (.i 3029 3621 1 7) (.q 0 P7 (.r 3145 3621 3 4) (.i 3029 3538 3 7)))) (.u 0 15 22 1 uV0 (.q 0 P7 (.r 3268 3657 3 7) (.q 1 1792 (.i 3308 3575 5 7) (.q 2 (-256) (.i 3156 3445 3 7) (.g 3187 3454 133 3 4)))) (.r 3156 3657 9 4)))) (.q 1 P1 (.i 3029 3657 5 7) (.q 2 m3 (.i 2709 3435 3 7) (.i 2850 3473 1 7))))))
def t2T_30_3 : T2Tree := (.q 0 P0 (.q 1 P4 (.q 2 m2 .e (.q 0 P3 (.q 1 P6 (.i 2048 2897 1 2) (.r 2048 2456 5 7)) (.r 2048 2851 8 0))) .e) (.q 1 P4 (.q 2 m2 .e Z100) .e))
def t2T_30_4 : T2Tree := (.q 1 P4 (.q 2 m0 (.q 0 P3 (.q 1 P6 (.r 2401 3397 3 7) (.r 2048 3030 3 7)) (.q 1 P6 (.q 2 m1 (.u 0 15 22 1 uV0 (.i 2231 3157 0 2) (.u 1 7 1185 1 uV1 (.i 2231 3157 1 2) (.i 2231 3157 6 2))) (.r 2610 3358 3 7)) (.q 2 m1 (.r 2048 2758 8 7) (.u 0 15 22 1 uV0 (.r 2048 2986 1 7) (.r 2048 2986 1 7))))) (.q 0 P3 (.g 2455 3548 412 3 7) (.q 1 P6 (.r 2850 3511 3 7) (.q 2 m3 Z83 (.r 2455 3157 3 7))))) (.q 2 m0 (.q 0 P3 (.q 1 P8 (.r 2048 2509 1 7) .e) (.q 1 P8 (.q 2 m1 (.r 2048 2173 8 7) (.u 0 15 22 1 uV0 (.g 2048 2456 133 8 2) (.u 1 7 1185 1 uV1 (.g 2048 2456 107 3 7) (.r 2048 2456 8 2)))) .e)) (.q 0 P3 Z7 (.q 1 P8 (.r 2048 2661 3 2) .e))))
def t2T_30_5 : T2Tree := (.q 1 P4 (.q 2 m0 (.q 0 P1 (.q 1 P6 (.q 2 m1 Z68 (.i 2346 3239 3 2)) (.q 2 m1 (.i 2048 2611 1 2) (.u 0 15 22 1 uV0 (.i 2048 2851 6 2) Z72))) (.q 1 P6 Z11 (.i 2048 2611 3 2))) (.q 0 P1 (.q 1 P6 (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P7 (.q 1 2304 (.r 2963 3358 3 7) (.r 2745 3188 3 7)) (.q 1 2304 (.i 2839 3269 3 7) (.i 2610 3094 3 8))) (.u 1 7 1185 1 uV1 (.q 0 P7 (.g 2745 3358 107 3 7) (.i 2610 3269 1 7)) (.q 0 P7 (.r 2745 3358 3 7) (.q 1 2304 (.i 2839 3269 3 7) (.i 2610 3094 3 8))))) (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2884 3397 133 3 7) (.q 1 2304 (.q 2 (-256) (.u 2 16 1 1 uV2 (.u 2 16 1 1 uV3 (.r 2974 3299 3 4) (.i 2974 3299 3 7)) (.i 2974 3299 3 7)) (.g 3007 3309 133 3 4)) (.g 2757 3136 133 6 2))) (.r 2757 3397 3 4))) (.q 2 m3 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 2157 2986 133 3 2) Z35) (.u 1 7 1185 1 uV1 (.q 0 P7 (.g 2157 2986 107 3 7) (.i 2048 2885 1 2)) (.q 0 P7 (.g 2157 2986 117 3 2) Z35))) (.r 2172 3030 6 2))) (.q 1 P6 (.q 2 m3 (.i 2231 3157 3 7) (.u 0 15 22 1 uV0 (.i 2401 3198 3 8) (.i 2401 3198 1 8))) (.i 2048 2805 3 4)))) (.q 2 m0 (.q 0 P1 (.q 1 P8 (.q 2 m1 .e (.u 0 15 22 1 uV0 (.i 2048 2290 6 8) (.u 1 7 1185 1 uV1 (.i 2048 2290 1 2) (.i 2048 2290 0 2)))) .e) .e) (.q 0 P1 (.q 1 P8 (.q 2 m3 (.u 0 15 22 1 uV0 (.i 2048 2456 6 8) (.i 2048 2456 3 8)) (.i 2048 2509 1 8)) .e) (.q 1 P8 (.i 2048 2232 3 8) .e))))
def t2T_31_0 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P0 (.q 2 P0 (.q 0 P3 Z114 (.g 3692 4064 412 9 7)) (.r 3238 3966 9 7)) (.q 2 P0 (.q 0 P3 (.r 3357 3966 9 7) (.q 1 P1 (.r 3510 3933 9 7) (.r 3238 3763 3 7))) (.r 2709 3832 9 7))) (.q 1 P0 (.q 2 P0 (.i 3238 3966 5 4) (.i 2709 3832 5 8)) (.q 2 P0 (.q 0 P1 (.q 1 P1 (.i 3318 3832 5 7) (.q 2 P3 (.u 0 15 22 1 uV0 (.q 0 P7 (.g 3268 3657 133 3 7) (.q 1 1792 (.i 3308 3575 5 7) (.g 3156 3454 133 3 4))) (.i 3156 3657 5 8)) (.i 3029 3621 5 8))) (.q 1 P1 (.i 3029 3657 5 7) (.q 2 P3 (.u 0 15 22 1 uV0 (.i 2850 3473 6 7) (.i 2850 3473 1 8)) (.i 2709 3435 5 8)))) (.i 2048 3693 5 8)))) (.q 0 P0 (.q 1 P0 (.q 2 P4 (.q 0 P3 (.i 2455 3548 5 9) (.r 2289 3511 9 7)) (.i 2048 2710 5 1)) (.q 2 P4 Z36 (.r 2048 2509 3 8))) (.q 1 P0 (.q 2 P4 (.i 2048 3397 5 8) (.i 2048 2509 2 7)) (.q 2 P4 (.q 0 P1 (.q 1 P1 Z61 Z17) (.q 1 P1 (.i 2048 3030 5 7) (.g 2048 2805 412 9 5))) (.i 2048 2290 2 7)))))
def t2T_31_1 : T2Tree := (.q 2 P2 (.q 0 P0 (.q 1 P4 (.r 2048 3548 3 4) (.q 2 P0 Z7 (.r 2048 2509 6 4))) (.q 1 P4 (.q 2 P0 (.q 0 P1 (.q 1 P6 (.r 2610 3397 3 4) (.i 2048 3030 1 8)) (.i 2048 3198 1 8)) (.r 2048 3239 9 2)) (.q 2 P0 (.r 2048 2509 6 2) (.r 2048 2290 3 2)))) (.q 0 P0 Z123 (.q 1 P4 (.q 2 P4 Z7 .e) .e)))
theorem t1_ok_0 : checkT1 0 true 0 P5 0 P5 (-4096) 0 t1T_0 = true := by decide +kernel
theorem t1_ok_1 : checkT1 0 true 0 P5 0 P5 0 P5 t1T_1 = true := by decide +kernel
theorem t1_ok_2 : checkT1 3 true 0 P2 0 P5 0 P5 t1T_2 = true := by decide +kernel
theorem t1_ok_3 : checkT1 3 false 0 P2 0 P5 0 P5 t1T_3 = true := by decide +kernel
theorem t2_ok_0_0 : K2 0 true m7 m4 m7 0 m7 0 t2T_0_0 := by decide +kernel
theorem t2_ok_0_1 : K2 0 true m4 0 m7 m4 m7 m4 t2T_0_1 := by decide +kernel
theorem t2_ok_0_2 : K2 0 true m4 m0 m7 m2 m4 0 t2T_0_2 := by decide +kernel
theorem t2_ok_0_3 : K2 0 true m4 m0 m2 m4 m4 0 t2T_0_3 := by decide +kernel
theorem t2_ok_0_4 : K2 0 true m0 0 m7 m4 m4 0 t2T_0_4 := by decide +kernel
theorem t2_ok_0_5 : K2 0 true m4 0 m4 0 m7 m4 t2T_0_5 := by decide +kernel
theorem t2_ok_0_6 : K2 0 true m4 m0 m4 0 m4 0 t2T_0_6 := by decide +kernel
theorem t2_ok_0_7 : K2 0 true m0 0 m4 0 m4 0 t2T_0_7 := by decide +kernel
theorem t2_ok_1_0 : K2 0 true m7 m4 m7 0 0 P5 t2T_1_0 := by decide +kernel
theorem t2_ok_1_1 : K2 0 true m4 0 m7 m4 0 P5 t2T_1_1 := by decide +kernel
theorem t2_ok_1_2 : K2 0 true m4 0 m4 0 0 P5 t2T_1_2 := by decide +kernel
theorem t2_ok_2_0 : K2 0 true m7 m4 0 P5 m7 0 t2T_2_0 := by decide +kernel
theorem t2_ok_2_1 : K2 0 true m4 0 0 P2 m7 0 t2T_2_1 := by decide +kernel
theorem t2_ok_2_2 : K2 0 true m4 0 P2 P5 m7 0 t2T_2_2 := by decide +kernel
theorem t2_ok_3_0 : K2 0 true m7 m4 0 P5 0 P5 t2T_3_0 := by decide +kernel
theorem t2_ok_3_1 : K2 0 true m4 0 0 P2 0 P2 t2T_3_1 := by decide +kernel
theorem t2_ok_3_2 : K2 0 true m4 0 0 P2 P2 P5 t2T_3_2 := by decide +kernel
theorem t2_ok_3_3 : K2 0 true m4 m0 P2 P5 0 P2 t2T_3_3 := by decide +kernel
theorem t2_ok_3_4 : K2 0 true m0 0 P2 P5 0 P2 t2T_3_4 := by decide +kernel
theorem t2_ok_3_5 : K2 0 true m4 0 P2 P5 P2 P5 t2T_3_5 := by decide +kernel
theorem t2_ok_4_0 : K2 0 true 0 P2 m7 m4 m7 0 t2T_4_0 := by decide +kernel
theorem t2_ok_4_1 : K2 0 true 0 P2 m4 0 m7 0 t2T_4_1 := by decide +kernel
theorem t2_ok_4_2 : K2 0 true P2 P5 m7 0 m7 0 t2T_4_2 := by decide +kernel
theorem t2_ok_5_0 : K2 0 true 0 P0 m7 m2 0 P2 t2T_5_0 := by decide +kernel
theorem t2_ok_5_1 : K2 0 true 0 P0 m2 m4 0 P0 t2T_5_1 := by decide +kernel
theorem t2_ok_5_2 : K2 0 true 0 P0 m2 m4 P0 P2 t2T_5_2 := by decide +kernel
theorem t2_ok_5_3 : K2 0 true P0 P2 m7 m4 0 P2 t2T_5_3 := by decide +kernel
theorem t2_ok_5_4 : K2 0 true 0 P2 m7 m4 P2 P5 t2T_5_4 := by decide +kernel
theorem t2_ok_5_5 : K2 0 true 0 P0 m4 m0 0 P2 t2T_5_5 := by decide +kernel
theorem t2_ok_5_6 : K2 0 true 0 P0 m0 0 0 P2 t2T_5_6 := by decide +kernel
theorem t2_ok_5_7 : K2 0 true P0 P2 m4 0 0 P2 t2T_5_7 := by decide +kernel
theorem t2_ok_5_8 : K2 0 true 0 P2 m4 0 P2 P5 t2T_5_8 := by decide +kernel
theorem t2_ok_5_9 : K2 0 true P2 P5 m7 0 0 P5 t2T_5_9 := by decide +kernel
theorem t2_ok_6_0 : K2 0 true 0 P2 0 P2 m7 m4 t2T_6_0 := by decide +kernel
theorem t2_ok_6_1 : K2 0 true 0 P2 0 P2 m4 0 t2T_6_1 := by decide +kernel
theorem t2_ok_6_2 : K2 0 true 0 P2 P2 P5 m7 m4 t2T_6_2 := by decide +kernel
theorem t2_ok_6_3 : K2 0 true 0 P0 P2 P4 m4 0 t2T_6_3 := by decide +kernel
theorem t2_ok_6_4 : K2 0 true 0 P0 P4 P5 m4 0 t2T_6_4 := by decide +kernel
theorem t2_ok_6_5 : K2 0 true P0 P2 P2 P5 m4 0 t2T_6_5 := by decide +kernel
theorem t2_ok_6_6 : K2 0 true P2 P5 0 P5 m7 0 t2T_6_6 := by decide +kernel
theorem t2_ok_7_0 : K2 0 true 0 P2 0 P2 0 P5 t2T_7_0 := by decide +kernel
theorem t2_ok_7_1 : K2 0 true 0 P2 P2 P5 0 P5 t2T_7_1 := by decide +kernel
theorem t2_ok_7_2 : K2 0 true P2 P5 0 P5 0 P5 t2T_7_2 := by decide +kernel
theorem t2_ok_8_0 : K2 1 false 0 P2 m7 m4 m7 0 t2T_8_0 := by decide +kernel
theorem t2_ok_8_1 : K2 1 false 0 P0 m4 0 m7 m4 t2T_8_1 := by decide +kernel
theorem t2_ok_8_2 : K2 1 false P0 P2 m4 m0 m7 m4 t2T_8_2 := by decide +kernel
theorem t2_ok_8_3 : K2 1 false P0 P2 m0 0 m7 m4 t2T_8_3 := by decide +kernel
theorem t2_ok_8_4 : K2 1 false 0 P0 m4 0 m4 0 t2T_8_4 := by decide +kernel
theorem t2_ok_8_5 : K2 1 false P0 P2 m4 0 m4 0 t2T_8_5 := by decide +kernel
theorem t2_ok_9_0 : K2 1 false 0 P2 m7 m4 0 P5 t2T_9_0 := by decide +kernel
theorem t2_ok_9_1 : K2 1 false 0 P2 m4 0 0 P2 t2T_9_1 := by decide +kernel
theorem t2_ok_9_2 : K2 1 false 0 P2 m4 0 P2 P5 t2T_9_2 := by decide +kernel
theorem t2_ok_10_0 : K2 1 false 0 P2 0 P2 m7 0 t2T_10_0 := by decide +kernel
theorem t2_ok_10_1 : K2 1 false 0 P2 P2 P5 m7 0 t2T_10_1 := by decide +kernel
theorem t2_ok_11_0 : K2 1 false 0 P2 0 P2 0 P2 t2T_11_0 := by decide +kernel
theorem t2_ok_11_1 : K2 1 false 0 P2 0 P2 P2 P5 t2T_11_1 := by decide +kernel
theorem t2_ok_11_2 : K2 1 false 0 P2 P2 P5 0 P5 t2T_11_2 := by decide +kernel
theorem t2_ok_12_0 : K2 1 true 0 P2 m7 m4 m7 0 t2T_12_0 := by decide +kernel
theorem t2_ok_12_1 : K2 1 true 0 P2 m4 0 m7 m4 t2T_12_1 := by decide +kernel
theorem t2_ok_12_2 : K2 1 true 0 P2 m4 0 m4 0 t2T_12_2 := by decide +kernel
theorem t2_ok_13_0 : K2 1 true 0 P2 m7 m4 0 P5 t2T_13_0 := by decide +kernel
theorem t2_ok_13_1 : K2 1 true 0 P0 m4 0 0 P2 t2T_13_1 := by decide +kernel
theorem t2_ok_13_2 : K2 1 true P0 P2 m4 0 0 P2 t2T_13_2 := by decide +kernel
theorem t2_ok_13_3 : K2 1 true 0 P0 m4 0 P2 P5 t2T_13_3 := by decide +kernel
theorem t2_ok_13_4 : K2 1 true P0 P2 m4 0 P2 P5 t2T_13_4 := by decide +kernel
theorem t2_ok_14_0 : K2 1 true 0 P2 0 P2 m7 m4 t2T_14_0 := by decide +kernel
theorem t2_ok_14_1 : K2 1 true 0 P2 0 P2 m4 0 t2T_14_1 := by decide +kernel
theorem t2_ok_14_2 : K2 1 true 0 P2 P2 P5 m7 0 t2T_14_2 := by decide +kernel
theorem t2_ok_15_0 : K2 1 true 0 P0 0 P2 0 P2 t2T_15_0 := by decide +kernel
theorem t2_ok_15_1 : K2 1 true P0 P2 0 P2 0 P2 t2T_15_1 := by decide +kernel
theorem t2_ok_15_2 : K2 1 true 0 P2 0 P2 P2 P5 t2T_15_2 := by decide +kernel
theorem t2_ok_15_3 : K2 1 true 0 P2 P2 P5 0 P5 t2T_15_3 := by decide +kernel
theorem t2_ok_16_0 : K2 2 false 0 P2 m7 m4 m7 0 t2T_16_0 := by decide +kernel
theorem t2_ok_16_1 : K2 2 false 0 P2 m4 0 m7 m4 t2T_16_1 := by decide +kernel
theorem t2_ok_16_2 : K2 2 false 0 P2 m4 0 m4 0 t2T_16_2 := by decide +kernel
theorem t2_ok_17_0 : K2 2 false 0 P2 m7 m4 0 P5 t2T_17_0 := by decide +kernel
theorem t2_ok_17_1 : K2 2 false 0 P2 m4 0 0 P2 t2T_17_1 := by decide +kernel
theorem t2_ok_17_2 : K2 2 false 0 P2 m4 0 P2 P5 t2T_17_2 := by decide +kernel
theorem t2_ok_18_0 : K2 2 false 0 P2 0 P2 m7 m4 t2T_18_0 := by decide +kernel
theorem t2_ok_18_1 : K2 2 false 0 P2 0 P2 m4 0 t2T_18_1 := by decide +kernel
theorem t2_ok_18_2 : K2 2 false 0 P2 P2 P5 m7 0 t2T_18_2 := by decide +kernel
theorem t2_ok_19_0 : K2 2 false 0 P2 0 P2 0 P2 t2T_19_0 := by decide +kernel
theorem t2_ok_19_1 : K2 2 false 0 P2 0 P2 P2 P5 t2T_19_1 := by decide +kernel
theorem t2_ok_19_2 : K2 2 false 0 P2 P2 P5 0 P5 t2T_19_2 := by decide +kernel
theorem t2_ok_20_0 : K2 2 true 0 P2 m7 m4 m7 0 t2T_20_0 := by decide +kernel
theorem t2_ok_20_1 : K2 2 true 0 P2 m4 0 m7 0 t2T_20_1 := by decide +kernel
theorem t2_ok_21_0 : K2 2 true 0 P2 m7 m4 0 P5 t2T_21_0 := by decide +kernel
theorem t2_ok_21_1 : K2 2 true 0 P2 m4 0 0 P5 t2T_21_1 := by decide +kernel
theorem t2_ok_22_0 : K2 2 true 0 P2 0 P2 m7 0 t2T_22_0 := by decide +kernel
theorem t2_ok_22_1 : K2 2 true 0 P2 P2 P5 m7 0 t2T_22_1 := by decide +kernel
theorem t2_ok_23_0 : K2 2 true 0 P2 0 P2 0 P5 t2T_23_0 := by decide +kernel
theorem t2_ok_23_1 : K2 2 true 0 P2 P2 P5 0 P5 t2T_23_1 := by decide +kernel
theorem t2_ok_24_0 : K2 3 false 0 P2 m7 m4 m7 m4 t2T_24_0 := by decide +kernel
theorem t2_ok_24_1 : K2 3 false 0 P0 m7 m4 m4 0 t2T_24_1 := by decide +kernel
theorem t2_ok_24_2 : K2 3 false P0 P2 m7 m2 m4 0 t2T_24_2 := by decide +kernel
theorem t2_ok_24_3 : K2 3 false P0 P2 m2 m4 m4 0 t2T_24_3 := by decide +kernel
theorem t2_ok_24_4 : K2 3 false 0 P2 m4 0 m7 m4 t2T_24_4 := by decide +kernel
theorem t2_ok_24_5 : K2 3 false 0 P2 m4 0 m4 0 t2T_24_5 := by decide +kernel
theorem t2_ok_25_0 : K2 3 false 0 P2 m7 m4 0 P5 t2T_25_0 := by decide +kernel
theorem t2_ok_25_1 : K2 3 false 0 P2 m4 0 0 P5 t2T_25_1 := by decide +kernel
theorem t2_ok_26_0 : K2 3 false 0 P2 0 P2 m7 0 t2T_26_0 := by decide +kernel
theorem t2_ok_26_1 : K2 3 false 0 P2 P2 P5 m7 0 t2T_26_1 := by decide +kernel
theorem t2_ok_27_0 : K2 3 false 0 P0 0 P0 0 P2 t2T_27_0 := by decide +kernel
theorem t2_ok_27_1 : K2 3 false 0 P0 P0 P2 0 P0 t2T_27_1 := by decide +kernel
theorem t2_ok_27_2 : K2 3 false 0 P0 P0 P2 P0 P2 t2T_27_2 := by decide +kernel
theorem t2_ok_27_3 : K2 3 false P0 P2 0 P2 0 P2 t2T_27_3 := by decide +kernel
theorem t2_ok_27_4 : K2 3 false 0 P2 0 P2 P2 P5 t2T_27_4 := by decide +kernel
theorem t2_ok_27_5 : K2 3 false 0 P2 P2 P5 0 P5 t2T_27_5 := by decide +kernel
theorem t2_ok_28_0 : K2 3 true 0 P2 m7 m4 m7 0 t2T_28_0 := by decide +kernel
theorem t2_ok_28_1 : K2 3 true 0 P2 m4 0 m7 0 t2T_28_1 := by decide +kernel
theorem t2_ok_29_0 : K2 3 true 0 P2 m7 m4 0 P5 t2T_29_0 := by decide +kernel
theorem t2_ok_29_1 : K2 3 true 0 P0 m4 0 0 P2 t2T_29_1 := by decide +kernel
theorem t2_ok_29_2 : K2 3 true P0 P2 m4 0 0 P2 t2T_29_2 := by decide +kernel
theorem t2_ok_29_3 : K2 3 true 0 P2 m4 0 P2 P5 t2T_29_3 := by decide +kernel
theorem t2_ok_30_0 : K2 3 true 0 P2 0 P2 m7 m4 t2T_30_0 := by decide +kernel
theorem t2_ok_30_1 : K2 3 true 0 P0 0 P2 m4 0 t2T_30_1 := by decide +kernel
theorem t2_ok_30_2 : K2 3 true P0 P2 0 P2 m4 0 t2T_30_2 := by decide +kernel
theorem t2_ok_30_3 : K2 3 true 0 P2 P2 P5 m7 m4 t2T_30_3 := by decide +kernel
theorem t2_ok_30_4 : K2 3 true 0 P0 P2 P5 m4 0 t2T_30_4 := by decide +kernel
theorem t2_ok_30_5 : K2 3 true P0 P2 P2 P5 m4 0 t2T_30_5 := by decide +kernel
theorem t2_ok_31_0 : K2 3 true 0 P2 0 P2 0 P5 t2T_31_0 := by decide +kernel
theorem t2_ok_31_1 : K2 3 true 0 P2 P2 P5 0 P5 t2T_31_1 := by decide +kernel
/-! ### Part 5: PureNat Bridge, Tree Soundness & Main Proof -/
def PN21.quad (M : PN21) (q : Fin 4 -> RR) : RR :=
  ((M.p00 : RR) - (M.n00 : RR)) * (q 0 * q 0) +
  2 * ((M.p01 : RR) - (M.n01 : RR)) * (q 0 * q 1) +
  2 * ((M.p02 : RR) - (M.n02 : RR)) * (q 0 * q 2) +
  2 * ((M.p03 : RR) - (M.n03 : RR)) * (q 0 * q 3) +
  ((M.p11 : RR) - (M.n11 : RR)) * (q 1 * q 1) +
  2 * ((M.p12 : RR) - (M.n12 : RR)) * (q 1 * q 2) +
  2 * ((M.p13 : RR) - (M.n13 : RR)) * (q 1 * q 3) +
  ((M.p22 : RR) - (M.n22 : RR)) * (q 2 * q 2) +
  2 * ((M.p23 : RR) - (M.n23 : RR)) * (q 2 * q 3) +
  ((M.p33 : RR) - (M.n33 : RR)) * (q 3 * q 3)
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma PN21.quad_add (A B : PN21) (q : Fin 4 -> RR) :
    (A.add B).quad q = A.quad q + B.quad q := by
  simp only [PN21.quad, PN21.add, nat_add_eq]
  push_cast; ring
lemma PN21.quad_sub (A B : PN21) (q : Fin 4 -> RR) :
    (A.sub B).quad q = A.quad q - B.quad q := by
  simp only [PN21.quad, PN21.sub, nat_add_eq]
  push_cast; ring
lemma PN21.quad_scaleN (k : ℕ) (A : PN21) (q : Fin 4 -> RR) :
    (A.scaleN k).quad q = (k : RR) * A.quad q := by
  simp only [PN21.quad, PN21.scaleN, nat_mul_eq]
  push_cast; ring
lemma PN21.quad_lin3N (k0 k1 k2 : ℕ) (A B C : PN21) (q : Fin 4 -> RR) :
    (PN21.lin3N k0 k1 k2 A B C).quad q =
      (k0 : RR) * A.quad q + (k1 : RR) * B.quad q + (k2 : RR) * C.quad q := by
  simp only [PN21.quad, PN21.lin3N, nat_add_eq, nat_mul_eq]
  push_cast; ring
lemma PN21.quad_shiftDiagNeg (c : ℕ) (A : PN21) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (A.shiftDiagNeg c).quad q = A.quad q - (c : RR) := by
  simp only [dotProduct, Fin.sum_univ_four] at hq
  simp only [PN21.quad, PN21.shiftDiagNeg, nat_add_eq]
  push_cast
  linear_combination -(c : RR) * hq
lemma PN21.quad_flipPN (s1 s2 s3 : Bool) (M : PN21) (q : Fin 4 -> RR) :
    (flipPN s1 s2 s3 M).quad q =
      M.quad (fun a => match a.1 with
        | 0 => q 0
        | 1 => (if s1 then -1 else 1) * q 1
        | 2 => (if s2 then -1 else 1) * q 2
        | _ => (if s3 then -1 else 1) * q 3) := by
  have h3 : (3 : Fin 4).1 = 3 := rfl
  cases s1 <;> cases s2 <;> cases s3 <;>
  · simp only [PN21.quad, flipPN, bxor, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Bool.false_eq_true, ↓reduceIte, cond_true, cond_false]
    ring
def make4M (su2 : Fin 3 -> Q5) (L : Fin 3 -> Fin 3 -> ℤ) (v2 : Fin 3 -> Q5) : Fin 4 -> Fin 4 -> Q5 :=
  let basis : Fin 4 -> Fin 4 -> Fin 3 -> Fin 3 -> ℤ := fun a b r c =>
    match a.1, b.1 with
    | 0, 0 => if r == c then 1 else 0
    | 1, 1 => match r.1, c.1 with | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | _, _ => 0
    | 2, 2 => match r.1, c.1 with | 0, 0 => -1 | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0
    | 3, 3 => match r.1, c.1 with | 0, 0 => -1 | 1, 1 => -1 | 2, 2 => 1 | _, _ => 0
    | 0, 1 => match r.1, c.1 with | 2, 1 => 1 | 1, 2 => -1 | _, _ => 0
    | 1, 0 => match r.1, c.1 with | 2, 1 => 1 | 1, 2 => -1 | _, _ => 0
    | 0, 2 => match r.1, c.1 with | 0, 2 => 1 | 2, 0 => -1 | _, _ => 0
    | 2, 0 => match r.1, c.1 with | 0, 2 => 1 | 2, 0 => -1 | _, _ => 0
    | 0, 3 => match r.1, c.1 with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
    | 3, 0 => match r.1, c.1 with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
    | 1, 2 => match r.1, c.1 with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    | 2, 1 => match r.1, c.1 with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    | 1, 3 => match r.1, c.1 with | 0, 2 => 1 | 2, 0 => 1 | _, _ => 0
    | 3, 1 => match r.1, c.1 with | 0, 2 => 1 | 2, 0 => 1 | _, _ => 0
    | 2, 3 => match r.1, c.1 with | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0
    | 3, 2 => match r.1, c.1 with | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0
    | _, _ => 0
  fun a b =>
    let coeff (m c : Fin 3) : Q5 :=
      let s := (su2 0).smulZ (L 0 m) |>.add ((su2 1).smulZ (L 1 m)) |>.add ((su2 2).smulZ (L 2 m))
      s.mul (v2 c)
    let term (m c : Fin 3) := (coeff m c).smulZ (basis a b m c)
    (term 0 0).add (term 0 1) |>.add (term 0 2) |>.add (term 1 0) |>.add (term 1 1)
      |>.add (term 1 2) |>.add (term 2 0) |>.add (term 2 1) |>.add (term 2 2)
lemma make4M_symm (su2 : Fin 3 -> Q5) (L : Fin 3 -> Fin 3 -> ℤ) (v2 : Fin 3 -> Q5) (a b : Fin 4) :
    make4M su2 L v2 a b = make4M su2 L v2 b a := by
  fin_cases a <;> fin_cases b <;> rfl
lemma eval_make4M_eq (su2 : Fin 3 -> Q5) (L : Fin 3 -> Fin 3 -> ℤ) (v2 : Fin 3 -> Q5) (q : Fin 4 -> RR) :
    ∑ a : Fin 4, ∑ b : Fin 4, q a * ((make4M su2 L v2 a b).toReal * q b) =
      (fun r => (su2 r).toReal) ⬝ᵥ
        ((Matrix.of fun r c => (L r c : RR)) *ᵥ ((Q_hom q) *ᵥ (fun c => (v2 c).toReal))) := by
  have hs : ∀ (x : Q5) (k : ℤ), (x.smulZ k).toReal = (k : RR) * x.toReal := fun x k => by
    simp [Q5.smulZ, Q5.toReal]; push_cast; ring
  simp [make4M, Fin.sum_univ_four, Fin.sum_univ_three, Q5.toReal_add, Q5.toReal_mul, hs,
    dotProduct, Matrix.mulVec, Q_hom]
  push_cast
  ring
def I3_int : Fin 3 -> Fin 3 -> ℤ := fun r c => if r == c then 1 else 0
def skew_int (a : Fin 3) : Fin 3 -> Fin 3 -> ℤ := fun r c =>
  match a.1, r.1, c.1 with
  | 0, 1, 2 => -1 | 0, 2, 1 => 1
  | 1, 0, 2 => 1  | 1, 2, 0 => -1
  | 2, 0, 1 => -1 | 2, 1, 0 => 1
  | _, _, _ => 0
lemma skew_int_eq (a : Fin 3) :
    (Matrix.of fun r c => (skew_int a r c : RR)) = skew3 (Pi.single a 1) := by
  fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [skew_int, skew3]
def re_4_Q5 (f : Fin 10) (v : Fin 3) : Fin 4 -> Fin 4 -> Q5 :=
  make4M (su_2 f) I3_int (verts_2 (F_verts f v))
def im_4_Q5 (f : Fin 10) (v a : Fin 3) : Fin 4 -> Fin 4 -> Q5 :=
  make4M (su_2 f) (skew_int a) (verts_2 (F_verts f v))
def nab_4_Q5 (f : Fin 10) (v a b : Fin 3) : Fin 4 -> Fin 4 -> Q5 :=
  let eb : Fin 3 -> Q5 := fun c => if c == b then ⟨1, 0⟩ else ⟨0, 0⟩
  let m := make4M eb I3_int (verts_2 (F_verts f v))
  fun r c => (su_2 f a).mul (m r c)
lemma nab_4_Q5_symm (f : Fin 10) (v a b : Fin 3) (r c : Fin 4) :
    nab_4_Q5 f v a b r c = nab_4_Q5 f v a b c r := by
  simp only [nab_4_Q5, make4M_symm]
def toPN21 (B : Fin 4 -> Fin 4 -> Q5) : PN21 :=
  let pos (a b : Fin 4) : Nat :=
    let v : Int := 305 * (B a b).a + 682 * (B a b).b
    if 0 <= v then v.natAbs else 0
  let neg (a b : Fin 4) : Nat :=
    let v : Int := 305 * (B a b).a + 682 * (B a b).b
    if v < 0 then v.natAbs else 0
  let eb : Nat :=
    (B 0 0).b.natAbs + 2 * (B 0 1).b.natAbs + 2 * (B 0 2).b.natAbs + 2 * (B 0 3).b.natAbs +
    (B 1 1).b.natAbs + 2 * (B 1 2).b.natAbs + 2 * (B 1 3).b.natAbs +
    (B 2 2).b.natAbs + 2 * (B 2 3).b.natAbs + (B 3 3).b.natAbs
  ⟨pos 0 0, pos 0 1, pos 0 2, pos 0 3, pos 1 1, pos 1 2, pos 1 3, pos 2 2, pos 2 3, pos 3 3,
   neg 0 0, neg 0 1, neg 0 2, neg 0 3, neg 1 1, neg 1 2, neg 1 3, neg 2 2, neg 2 3, neg 3 3, eb⟩
lemma re_bridge (f : Fin 10) (v : Fin 3) : toPN21 (re_4_Q5 f v) = getReP f.1 v.1 := by
  have hc : (List.finRange 10).all (fun f => (List.finRange 3).all (fun v =>
      let A := toPN21 (re_4_Q5 f v); let B := getReP f.1 v.1
      A.p00 == B.p00 && A.p01 == B.p01 && A.p02 == B.p02 && A.p03 == B.p03 &&
      A.p11 == B.p11 && A.p12 == B.p12 && A.p13 == B.p13 && A.p22 == B.p22 &&
      A.p23 == B.p23 && A.p33 == B.p33 &&
      A.n00 == B.n00 && A.n01 == B.n01 && A.n02 == B.n02 && A.n03 == B.n03 &&
      A.n11 == B.n11 && A.n12 == B.n12 && A.n13 == B.n13 && A.n22 == B.n22 &&
      A.n23 == B.n23 && A.n33 == B.n33 && A.eb == B.eb)) = true := by decide +kernel
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hc f (List.mem_finRange f)) v (List.mem_finRange v)
  cases hA : toPN21 (re_4_Q5 f v); cases hB : getReP f.1 v.1
  simp only [hA, hB, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩
  congr
lemma im_bridge (f : Fin 10) (v a : Fin 3) : toPN21 (im_4_Q5 f v a) = getImP f.1 v.1 a.1 := by
  have hc : (List.finRange 10).all (fun f => (List.finRange 3).all (fun v => (List.finRange 3).all (fun a =>
      let A := toPN21 (im_4_Q5 f v a); let B := getImP f.1 v.1 a.1
      A.p00 == B.p00 && A.p01 == B.p01 && A.p02 == B.p02 && A.p03 == B.p03 &&
      A.p11 == B.p11 && A.p12 == B.p12 && A.p13 == B.p13 && A.p22 == B.p22 &&
      A.p23 == B.p23 && A.p33 == B.p33 &&
      A.n00 == B.n00 && A.n01 == B.n01 && A.n02 == B.n02 && A.n03 == B.n03 &&
      A.n11 == B.n11 && A.n12 == B.n12 && A.n13 == B.n13 && A.n22 == B.n22 &&
      A.n23 == B.n23 && A.n33 == B.n33 && A.eb == B.eb))) = true := by decide +kernel
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc f (List.mem_finRange f)) v (List.mem_finRange v)) a (List.mem_finRange a)
  cases hA : toPN21 (im_4_Q5 f v a); cases hB : getImP f.1 v.1 a.1
  simp only [hA, hB, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩
  congr
lemma nab_bridge (f : Fin 10) (v a b : Fin 3) : toPN21 (nab_4_Q5 f v a b) = getNabP f.1 v.1 a.1 b.1 := by
  have hc : (List.finRange 10).all (fun f => (List.finRange 3).all (fun v =>
      (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
      let A := toPN21 (nab_4_Q5 f v a b); let B := getNabP f.1 v.1 a.1 b.1
      A.p00 == B.p00 && A.p01 == B.p01 && A.p02 == B.p02 && A.p03 == B.p03 &&
      A.p11 == B.p11 && A.p12 == B.p12 && A.p13 == B.p13 && A.p22 == B.p22 &&
      A.p23 == B.p23 && A.p33 == B.p33 &&
      A.n00 == B.n00 && A.n01 == B.n01 && A.n02 == B.n02 && A.n03 == B.n03 &&
      A.n11 == B.n11 && A.n12 == B.n12 && A.n13 == B.n13 && A.n22 == B.n22 &&
      A.n23 == B.n23 && A.n33 == B.n33 && A.eb == B.eb)))) = true := by decide +kernel
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc f (List.mem_finRange f)) v (List.mem_finRange v)) a (List.mem_finRange a)) b (List.mem_finRange b)
  cases hA : toPN21 (nab_4_Q5 f v a b); cases hB : getNabP f.1 v.1 a.1 b.1
  simp only [hA, hB, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩
  congr
lemma abs_682_sub_305_sqrt5 : |(682 : RR) - 305 * Real.sqrt 5| <= 1 / 1364 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : (682 * 1364 - 1 : RR) < 305 * 1364 * Real.sqrt 5 := by
    have hsq : (682 * 1364 - 1 : RR) ^ 2 < (305 * 1364 * Real.sqrt 5) ^ 2 := by
      have : (305 * 1364 * Real.sqrt 5) ^ 2 = (305 * 1364) ^ 2 * 5 := by linear_combination (305 * 1364) ^ 2 * hs5
      rw [this]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hhi : 305 * 1364 * Real.sqrt 5 < (682 * 1364 + 1 : RR) := by
    have hsq : (305 * 1364 * Real.sqrt 5) ^ 2 < (682 * 1364 + 1 : RR) ^ 2 := by
      have : (305 * 1364 * Real.sqrt 5) ^ 2 = (305 * 1364) ^ 2 * 5 := by linear_combination (305 * 1364) ^ 2 * hs5
      rw [this]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  rw [abs_le]; constructor <;> linarith
lemma unit_quat_abs_le_one (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) (a : Fin 4) : |q a| <= 1 := by
  simp only [dotProduct, Fin.sum_univ_four] at hq
  have h0 : 0 <= q 0 * q 0 := mul_self_nonneg _
  have h1 : 0 <= q 1 * q 1 := mul_self_nonneg _
  have h2 : 0 <= q 2 * q 2 := mul_self_nonneg _
  have h3 : 0 <= q 3 * q 3 := mul_self_nonneg _
  have hsq : q a ^ 2 <= 1 := by
    fin_cases a
    · change q 0 ^ 2 <= 1; rw [sq]; linarith only [hq, h0, h1, h2, h3]
    · change q 1 ^ 2 <= 1; rw [sq]; linarith only [hq, h0, h1, h2, h3]
    · change q 2 ^ 2 <= 1; rw [sq]; linarith only [hq, h0, h1, h2, h3]
    · change q 3 ^ 2 <= 1; rw [sq]; linarith only [hq, h0, h1, h2, h3]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith only [hsq]) (by norm_num))
def PN21.Approxes (A : PN21) (q : Fin 4 -> RR) (val : RR) : Prop :=
  |A.quad q - 305 * val| <= (A.eb : RR) / 1364
lemma toPN21_approx (B : Fin 4 -> Fin 4 -> Q5) (hB : ∀ a b : Fin 4, B a b = B b a)
    (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (toPN21 B).Approxes q (∑ a : Fin 4, ∑ b : Fin 4, q a * ((B a b).toReal * q b)) := by
  have hqabs : ∀ a : Fin 4, |q a| <= 1 := unit_quat_abs_le_one q hq
  have hterm : ∀ x : Q5,
      |(((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
        ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) -
        305 * x.toReal| <= (x.b.natAbs : RR) / 1364 := fun x => by
    have hsplit : (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
        ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) =
        (305 * (x.a : RR) + 682 * (x.b : RR)) := by
      by_cases h : 0 <= 305 * x.a + 682 * x.b
      · have hnot : ¬ (305 * x.a + 682 * x.b < 0) := by omega
        simp only [h, hnot, ↓reduceIte, Nat.cast_zero, sub_zero]
        have hz : ((305 * x.a + 682 * x.b).natAbs : ℤ) = 305 * x.a + 682 * x.b := Int.natAbs_of_nonneg h
        rw [← Int.cast_natCast, hz]; push_cast; ring
      · have hlt : 305 * x.a + 682 * x.b < 0 := by omega
        simp only [h, hlt, ↓reduceIte, Nat.cast_zero, zero_sub]
        have hz : -((305 * x.a + 682 * x.b).natAbs : ℤ) = 305 * x.a + 682 * x.b := by omega
        rw [← Int.cast_natCast, ← Int.cast_neg, hz]; push_cast; ring
    rw [hsplit]
    have heq : (305 * (x.a : RR) + 682 * (x.b : RR)) - 305 * x.toReal =
        (682 - 305 * Real.sqrt 5) * (x.b : RR) := by simp [Q5.toReal]; ring
    rw [heq, abs_mul]
    have hbx : |(x.b : RR)| = (x.b.natAbs : RR) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hbx]
    have hmul' := mul_le_mul_of_nonneg_left abs_682_sub_305_sqrt5 (Nat.cast_nonneg x.b.natAbs)
    linarith
  have hmul : ∀ a b : Fin 4,
      |(let x := B a b
        (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) -
          305 * x.toReal) * (q a * q b)| <= ((B a b).b.natAbs : RR) / 1364 := fun a b => by
    rw [abs_mul]
    have hqab : |q a * q b| <= 1 := by
      rw [abs_mul]; nlinarith [hqabs a, hqabs b, abs_nonneg (q a), abs_nonneg (q b)]
    calc _ <= _ * 1 := mul_le_mul_of_nonneg_left hqab (abs_nonneg _)
      _ <= ((B a b).b.natAbs : RR) / 1364 := by rw [mul_one]; exact hterm (B a b)
  have h10 : (B 1 0).toReal = (B 0 1).toReal /\ (B 2 0).toReal = (B 0 2).toReal ∧
      (B 3 0).toReal = (B 0 3).toReal /\ (B 2 1).toReal = (B 1 2).toReal ∧
      (B 3 1).toReal = (B 1 3).toReal /\ (B 3 2).toReal = (B 2 3).toReal :=
    ⟨congrArg Q5.toReal (hB 1 0), congrArg Q5.toReal (hB 2 0), congrArg Q5.toReal (hB 3 0),
     congrArg Q5.toReal (hB 2 1), congrArg Q5.toReal (hB 3 1), congrArg Q5.toReal (hB 3 2)⟩
  have hsum_eq :
      ((toPN21 B).quad q - 305 * (∑ a : Fin 4, ∑ b : Fin 4, q a * ((B a b).toReal * q b))) =
      ((let x := B 0 0; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 0 * q 0)) +
      2 * ((let x := B 0 1; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 0 * q 1)) +
      2 * ((let x := B 0 2; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 0 * q 2)) +
      2 * ((let x := B 0 3; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 0 * q 3)) +
      ((let x := B 1 1; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 1 * q 1)) +
      2 * ((let x := B 1 2; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 1 * q 2)) +
      2 * ((let x := B 1 3; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 1 * q 3)) +
      ((let x := B 2 2; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 2 * q 2)) +
      2 * ((let x := B 2 3; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 2 * q 3)) +
      ((let x := B 3 3; (((if 0 <= 305 * x.a + 682 * x.b then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR) -
          ((if 305 * x.a + 682 * x.b < 0 then (305 * x.a + 682 * x.b).natAbs else 0 : ℕ) : RR)) - 305 * x.toReal) * (q 3 * q 3)) := by
    simp only [PN21.quad, toPN21, Fin.sum_univ_four, h10.1, h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.1, h10.2.2.2.2.2]
    ring
  dsimp only [PN21.Approxes]
  rw [hsum_eq]
  simp only [toPN21, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have t00 := hmul 0 0; have t01 := hmul 0 1; have t02 := hmul 0 2; have t03 := hmul 0 3
  have t11 := hmul 1 1; have t12 := hmul 1 2; have t13 := hmul 1 3
  have t22 := hmul 2 2; have t23 := hmul 2 3; have t33 := hmul 3 3
  dsimp only at t00 t01 t02 t03 t11 t12 t13 t22 t23 t33 ⊢
  rw [abs_le] at t00 t01 t02 t03 t11 t12 t13 t22 t23 t33 ⊢
  constructor <;> linarith
lemma approx_add {A B : PN21} {q : Fin 4 -> RR} {vA vB : RR}
    (hA : A.Approxes q vA) (hB : B.Approxes q vB) : (A.add B).Approxes q (vA + vB) := by
  dsimp only [PN21.Approxes] at hA hB ⊢
  rw [PN21.quad_add]
  dsimp only [PN21.add]
  simp only [nat_add_eq]
  push_cast
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith
lemma approx_sub {A B : PN21} {q : Fin 4 -> RR} {vA vB : RR}
    (hA : A.Approxes q vA) (hB : B.Approxes q vB) : (A.sub B).Approxes q (vA - vB) := by
  dsimp only [PN21.Approxes] at hA hB ⊢
  rw [PN21.quad_sub]
  dsimp only [PN21.sub]
  simp only [nat_add_eq]
  push_cast
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith
lemma approx_scaleN (k : ℕ) {A : PN21} {q : Fin 4 -> RR} {vA : RR}
    (hA : A.Approxes q vA) : (A.scaleN k).Approxes q ((k : RR) * vA) := by
  dsimp only [PN21.Approxes] at hA ⊢
  rw [PN21.quad_scaleN]
  dsimp only [PN21.scaleN]
  simp only [nat_mul_eq]
  have heq : (k : RR) * A.quad q - 305 * ((k : RR) * vA) = (k : RR) * (A.quad q - 305 * vA) := by ring
  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  push_cast
  calc (k : RR) * |A.quad q - 305 * vA| <= (k : RR) * ((A.eb : RR) / 1364) :=
        mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg k)
    _ = ((k : RR) * (A.eb : RR)) / 1364 := by ring
lemma approx_lin3N (k0 k1 k2 : ℕ) {A B C : PN21} {q : Fin 4 -> RR} {vA vB vC : RR}
    (hA : A.Approxes q vA) (hB : B.Approxes q vB) (hC : C.Approxes q vC) :
    (PN21.lin3N k0 k1 k2 A B C).Approxes q ((k0 : RR) * vA + (k1 : RR) * vB + (k2 : RR) * vC) := by
  dsimp only [PN21.Approxes] at hA hB hC ⊢
  rw [PN21.quad_lin3N]
  dsimp only [PN21.lin3N]
  simp only [nat_add_eq, nat_mul_eq]
  have htri : |(k0 : RR) * A.quad q + (k1 : RR) * B.quad q + (k2 : RR) * C.quad q -
      305 * ((k0 : RR) * vA + (k1 : RR) * vB + (k2 : RR) * vC)| ≤
      (k0 : RR) * |A.quad q - 305 * vA| + (k1 : RR) * |B.quad q - 305 * vB| + (k2 : RR) * |C.quad q - 305 * vC| := by
    have heq : (k0 : RR) * A.quad q + (k1 : RR) * B.quad q + (k2 : RR) * C.quad q -
        305 * ((k0 : RR) * vA + (k1 : RR) * vB + (k2 : RR) * vC) =
        (k0 : RR) * (A.quad q - 305 * vA) + (k1 : RR) * (B.quad q - 305 * vB) + (k2 : RR) * (C.quad q - 305 * vC) := by ring
    rw [heq]
    calc |(k0 : RR) * (A.quad q - 305 * vA) + (k1 : RR) * (B.quad q - 305 * vB) + (k2 : RR) * (C.quad q - 305 * vC)|
        <= |(k0 : RR) * (A.quad q - 305 * vA) + (k1 : RR) * (B.quad q - 305 * vB)| + |(k2 : RR) * (C.quad q - 305 * vC)| := abs_add_le _ _
      _ <= |(k0 : RR) * (A.quad q - 305 * vA)| + |(k1 : RR) * (B.quad q - 305 * vB)| + |(k2 : RR) * (C.quad q - 305 * vC)| := by
          linarith [abs_add_le ((k0 : RR) * (A.quad q - 305 * vA)) ((k1 : RR) * (B.quad q - 305 * vB))]
      _ = _ := by
          have hk0 : |(k0 : RR) * (A.quad q - 305 * vA)| = (k0 : RR) * |A.quad q - 305 * vA| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k0)]
          have hk1 : |(k1 : RR) * (B.quad q - 305 * vB)| = (k1 : RR) * |B.quad q - 305 * vB| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k1)]
          have hk2 : |(k2 : RR) * (C.quad q - 305 * vC)| = (k2 : RR) * |C.quad q - 305 * vC| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k2)]
          rw [hk0, hk1, hk2]
  have hsum_le : (k0 : RR) * |A.quad q - 305 * vA| + (k1 : RR) * |B.quad q - 305 * vB| + (k2 : RR) * |C.quad q - 305 * vC| ≤
      (k0 : RR) * ((A.eb : RR) / 1364) + (k1 : RR) * ((B.eb : RR) / 1364) + (k2 : RR) * ((C.eb : RR) / 1364) := by
    have h0 := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg k0)
    have h1 := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg k1)
    have h2 := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg k2)
    linarith
  push_cast
  calc _ <= _ := le_trans htri hsum_le
    _ = _ := by ring
lemma approx_shiftDiagNeg (c : ℕ) {A : PN21} {q : Fin 4 -> RR} {vA : RR}
    (hq : q ⬝ᵥ q = 1) (hA : A.Approxes q vA) :
    (A.shiftDiagNeg c).Approxes q (vA - (c : RR) / 305) := by
  dsimp only [PN21.Approxes] at hA ⊢
  rw [PN21.quad_shiftDiagNeg c A q hq]
  dsimp only [PN21.shiftDiagNeg]
  have heq : (A.quad q - (c : RR)) - 305 * (vA - (c : RR) / 305) = A.quad q - 305 * vA := by ring
  rwa [heq]
lemma eval_re_Q5 (f : Fin 10) (v : Fin 3) (q : Fin 4 -> RR) :
    ∑ a : Fin 4, ∑ b : Fin 4, q a * ((re_4_Q5 f v a b).toReal * q b) =
      4 * (SU_face f ⬝ᵥ ((Q_hom q) *ᵥ F_vec f v)) := by
  rw [re_4_Q5, eval_make4M_eq]
  have hI : (Matrix.of fun r c : Fin 3 => (I3_int r c : RR)) = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [I3_int]
  rw [hI, Matrix.one_mulVec]
  have hs : (fun r => (su_2 f r).toReal) = (2 : RR) • SU_face f := by
    ext r; simp [SU_face]; ring
  have hv : (fun c => (verts_2 (F_verts f v) c).toReal) = (2 : RR) • F_vec f v := by
    ext c; simp [F_vec, V12_vec]; ring
  rw [hs, hv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring
lemma eval_im_Q5 (f : Fin 10) (v a : Fin 3) (q : Fin 4 -> RR) :
    ∑ r : Fin 4, ∑ c : Fin 4, q r * ((im_4_Q5 f v a r c).toReal * q c) =
      4 * (SU_face f ⬝ᵥ (skew3 (Pi.single a 1) *ᵥ ((Q_hom q) *ᵥ F_vec f v))) := by
  rw [im_4_Q5, eval_make4M_eq, skew_int_eq a]
  have hs : (fun r => (su_2 f r).toReal) = (2 : RR) • SU_face f := by
    ext r; simp [SU_face]; ring
  have hv : (fun c => (verts_2 (F_verts f v) c).toReal) = (2 : RR) • F_vec f v := by
    ext c; simp [F_vec, V12_vec]; ring
  rw [hs, hv, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring
lemma eval_nab_Q5 (f : Fin 10) (v a b : Fin 3) (q : Fin 4 -> RR) :
    ∑ r : Fin 4, ∑ c : Fin 4, q r * ((nab_4_Q5 f v a b r c).toReal * q c) =
      4 * (SU_face f a * ((Q_hom q *ᵥ F_vec f v) b)) := by
  simp only [nab_4_Q5, Q5.toReal_mul]
  have hpull : (∑ r : Fin 4, ∑ c : Fin 4, q r * (((su_2 f a).toReal * (make4M (fun c => if c == b then ⟨1, 0⟩ else ⟨0, 0⟩) I3_int (verts_2 (F_verts f v)) r c).toReal) * q c)) =
      (su_2 f a).toReal * ∑ r : Fin 4, ∑ c : Fin 4, q r * ((make4M (fun c => if c == b then ⟨1, 0⟩ else ⟨0, 0⟩) I3_int (verts_2 (F_verts f v)) r c).toReal * q c) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hpull, eval_make4M_eq]
  have hI : (Matrix.of fun r c : Fin 3 => (I3_int r c : RR)) = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [I3_int]
  rw [hI, Matrix.one_mulVec]
  have heb : (fun c : Fin 3 => ((if c == b then (⟨1, 0⟩ : Q5) else ⟨0, 0⟩).toReal)) = Pi.single b (1 : RR) := by
    ext c; fin_cases b <;> fin_cases c <;> simp [Q5.toReal]
  have hv : (fun c => (verts_2 (F_verts f v) c).toReal) = (2 : RR) • F_vec f v := by
    ext c; simp [F_vec, V12_vec]; ring
  have hsa : (su_2 f a).toReal = 2 * SU_face f a := by simp [SU_face]; ring
  rw [heb, hv, hsa, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hdot : (Pi.single b (1 : RR) : Fin 3 -> RR) ⬝ᵥ (Q_hom q *ᵥ F_vec f v) = (Q_hom q *ᵥ F_vec f v) b := by
    fin_cases b <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]; ring
lemma approx_reP (f : Fin 10) (v : Fin 3) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (getReP f.1 v.1).Approxes q (4 * (SU_face f ⬝ᵥ ((Q_hom q) *ᵥ F_vec f v))) := by
  rw [← re_bridge f v, ← eval_re_Q5 f v q]
  exact toPN21_approx (re_4_Q5 f v) (make4M_symm _ _ _) q hq
lemma approx_imP (f : Fin 10) (v a : Fin 3) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (getImP f.1 v.1 a.1).Approxes q
      (4 * (SU_face f ⬝ᵥ (skew3 (Pi.single a 1) *ᵥ ((Q_hom q) *ᵥ F_vec f v)))) := by
  rw [← im_bridge f v a, ← eval_im_Q5 f v a q]
  exact toPN21_approx (im_4_Q5 f v a) (make4M_symm _ _ _) q hq
lemma approx_nabP (f : Fin 10) (v a b : Fin 3) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (getNabP f.1 v.1 a.1 b.1).Approxes q (4 * (SU_face f a * ((Q_hom q *ᵥ F_vec f v) b))) := by
  rw [← nab_bridge f v a b, ← eval_nab_Q5 f v a b q]
  exact toPN21_approx (nab_4_Q5 f v a b) (nab_4_Q5_symm f v a b) q hq
lemma chkNatSR_sound (M : PN21) (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ) (z : Fin 4 -> RR)
    (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hchk : chkNatSR M.p00 M.p01 M.p02 M.p03 M.p11 M.p12 M.p13 M.p22 M.p23 M.p33
                     M.n00 M.n01 M.n02 M.n03 M.n11 M.n12 M.n13 M.n22 M.n23 M.n33
                     M.eb q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    (3148804 : RR) * (M.eb : RR) < 64 * M.quad z := by
  dsimp only [chkNatSR] at hchk
  simp only [nat_add_eq, nat_mul_eq, nat_sub_eq] at hchk
  set pq0 := M.p00 * q0 + (M.p01 * q1 + (M.p02 * q2 + M.p03 * q3))
  set pq1 := M.p01 * q0 + (M.p11 * q1 + (M.p12 * q2 + M.p13 * q3))
  set pq2 := M.p02 * q0 + (M.p12 * q1 + (M.p22 * q2 + M.p23 * q3))
  set pq3 := M.p03 * q0 + (M.p13 * q1 + (M.p23 * q2 + M.p33 * q3))
  set nq0 := M.n00 * q0 + (M.n01 * q1 + (M.n02 * q2 + M.n03 * q3))
  set nq1 := M.n01 * q0 + (M.n11 * q1 + (M.n12 * q2 + M.n13 * q3))
  set nq2 := M.n02 * q0 + (M.n12 * q1 + (M.n22 * q2 + M.n23 * q3))
  set nq3 := M.n03 * q0 + (M.n13 * q1 + (M.n23 * q2 + M.n33 * q3))
  set vp := pq0 * q0 + (pq1 * q1 + (pq2 * q2 + pq3 * q3))
  set vn := nq0 * q0 + (nq1 * q1 + (nq2 * q2 + nq3 * q3))
  set cp := vp.shiftRight 20
  set cn := vn.shiftRight 20
  set q2N := q0 * q0 + (q1 * q1 + (q2 * q2 + q3 * q3))
  have hble : ∀ a b : ℕ, ((cond (Nat.ble b a) (a - b) (b - a) : ℕ) : RR) = |(a : RR) - (b : RR)| := fun a b => by
    by_cases h : Nat.ble b a
    · have hle : b <= a := Nat.ble_eq.mp h
      simp only [h, cond_true]; rw [Nat.cast_sub hle, abs_of_nonneg (by linarith [show (b : RR) <= a from by exact_mod_cast hle])]
    · have hlt : a < b := Nat.lt_of_not_le (fun hle => h (Nat.ble_eq.mpr hle))
      simp only [h, cond_false]; rw [Nat.cast_sub (le_of_lt hlt), abs_of_neg (by linarith [show (a : RR) < b from by exact_mod_cast hlt])]; ring
  have hble_in := Nat.ble_eq.mp hchk
  have hrineq : (cn : RR) * 67108864 + (cp : RR) * (q2N : RR) + (vn : RR) * 64 +
      2 * (|(pq0 : RR) * 64 + (cn : RR) * (q0 : RR) - ((nq0 : RR) * 64 + (cp : RR) * (q0 : RR))| * (r0 : RR) +
           |(pq1 : RR) * 64 + (cn : RR) * (q1 : RR) - ((nq1 : RR) * 64 + (cp : RR) * (q1 : RR))| * (r1 : RR) +
           |(pq2 : RR) * 64 + (cn : RR) * (q2 : RR) - ((nq2 : RR) * 64 + (cp : RR) * (q2 : RR))| * (r2 : RR) +
           |(pq3 : RR) * 64 + (cn : RR) * (q3 : RR) - ((nq3 : RR) * 64 + (cp : RR) * (q3 : RR))| * (r3 : RR)) +
      (((|(M.p00 : RR) * 64 + (cn : RR) - ((M.n00 : RR) * 64 + (cp : RR))| * (r0 : RR) +
         |(M.p01 : RR) - (M.n01 : RR)| * 64 * (r1 : RR) + |(M.p02 : RR) - (M.n02 : RR)| * 64 * (r2 : RR) +
         |(M.p03 : RR) - (M.n03 : RR)| * 64 * (r3 : RR)) * (r0 : RR)) +
       ((|(M.p01 : RR) - (M.n01 : RR)| * 64 * (r0 : RR) +
         |(M.p11 : RR) * 64 + (cn : RR) - ((M.n11 : RR) * 64 + (cp : RR))| * (r1 : RR) +
         |(M.p12 : RR) - (M.n12 : RR)| * 64 * (r2 : RR) + |(M.p13 : RR) - (M.n13 : RR)| * 64 * (r3 : RR)) * (r1 : RR)) +
       ((|(M.p02 : RR) - (M.n02 : RR)| * 64 * (r0 : RR) + |(M.p12 : RR) - (M.n12 : RR)| * 64 * (r1 : RR) +
         |(M.p22 : RR) * 64 + (cn : RR) - ((M.n22 : RR) * 64 + (cp : RR))| * (r2 : RR) +
         |(M.p23 : RR) - (M.n23 : RR)| * 64 * (r3 : RR)) * (r2 : RR)) +
       ((|(M.p03 : RR) - (M.n03 : RR)| * 64 * (r0 : RR) + |(M.p13 : RR) - (M.n13 : RR)| * 64 * (r1 : RR) +
         |(M.p23 : RR) - (M.n23 : RR)| * 64 * (r2 : RR) +
         |(M.p33 : RR) * 64 + (cn : RR) - ((M.n33 : RR) * 64 + (cp : RR))| * (r3 : RR)) * (r3 : RR))) +
      3148804 * (M.eb : RR) + 1 ≤
      (cp : RR) * 67108864 + (cn : RR) * (q2N : RR) + (vp : RR) * 64 := by
    have hr : ((_ : ℕ) : RR) <= (_ : RR) := Nat.cast_le.mpr hble_in
    simp only [Nat.cast_add, Nat.cast_mul, hble] at hr
    push_cast at hr
    linarith
  set d0 := z 0 - (q0 : RR); set d1 := z 1 - (q1 : RR); set d2 := z 2 - (q2 : RR); set d3 := z 3 - (q3 : RR)
  have linB : ∀ d g r G : RR, |d| <= r -> |g| = G -> -(G * r) <= d * g := fun d g r G hd hg => by
    have : |d * g| <= G * r := by rw [abs_mul, hg, mul_comm]; exact mul_le_mul_of_nonneg_left hd (by rw [← hg]; exact abs_nonneg g)
    exact (abs_le.mp this).1
  have quadB : ∀ x y a b m M : RR, |x| <= a -> |y| <= b -> |m| = M -> -(M * a * b) <= x * (m * y) := fun x y a b m M hx hy hm => by
    have : |x * (m * y)| <= M * a * b := by
      have ha0 : 0 <= a := le_trans (abs_nonneg x) hx
      rw [abs_mul, abs_mul, hm]
      calc |x| * (M * |y|) <= a * (M * b) := mul_le_mul hx (mul_le_mul_of_nonneg_left hy (by rw [← hm]; exact abs_nonneg m)) (mul_nonneg (by rw [← hm]; exact abs_nonneg m) (abs_nonneg _)) ha0
        _ = M * a * b := by ring
    exact (abs_le.mp this).1
  have hl0 := linB d0 ((pq0 : RR) * 64 + (cn : RR) * (q0 : RR) - ((nq0 : RR) * 64 + (cp : RR) * (q0 : RR))) r0 _ hr0 rfl
  have hl1 := linB d1 ((pq1 : RR) * 64 + (cn : RR) * (q1 : RR) - ((nq1 : RR) * 64 + (cp : RR) * (q1 : RR))) r1 _ hr1 rfl
  have hl2 := linB d2 ((pq2 : RR) * 64 + (cn : RR) * (q2 : RR) - ((nq2 : RR) * 64 + (cp : RR) * (q2 : RR))) r2 _ hr2 rfl
  have hl3 := linB d3 ((pq3 : RR) * 64 + (cn : RR) * (q3 : RR) - ((nq3 : RR) * 64 + (cp : RR) * (q3 : RR))) r3 _ hr3 rfl
  have hq00 := quadB d0 d0 r0 r0 ((M.p00 : RR) * 64 + cn - (M.n00 * 64 + cp)) _ hr0 hr0 rfl
  have hq11 := quadB d1 d1 r1 r1 ((M.p11 : RR) * 64 + cn - (M.n11 * 64 + cp)) _ hr1 hr1 rfl
  have hq22 := quadB d2 d2 r2 r2 ((M.p22 : RR) * 64 + cn - (M.n22 * 64 + cp)) _ hr2 hr2 rfl
  have hq33 := quadB d3 d3 r3 r3 ((M.p33 : RR) * 64 + cn - (M.n33 * 64 + cp)) _ hr3 hr3 rfl
  have hab : ∀ a b : RR, |a - b| * 64 = |64 * (a - b)| := fun a b => by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : RR) <= 64), mul_comm]
  have hq01 := quadB d0 d1 r0 r1 (64 * (M.p01 - M.n01 : RR)) _ hr0 hr1 (hab _ _).symm
  have hq10 := quadB d1 d0 r1 r0 (64 * (M.p01 - M.n01 : RR)) _ hr1 hr0 (hab _ _).symm
  have hq02 := quadB d0 d2 r0 r2 (64 * (M.p02 - M.n02 : RR)) _ hr0 hr2 (hab _ _).symm
  have hq20 := quadB d2 d0 r2 r0 (64 * (M.p02 - M.n02 : RR)) _ hr2 hr0 (hab _ _).symm
  have hq03 := quadB d0 d3 r0 r3 (64 * (M.p03 - M.n03 : RR)) _ hr0 hr3 (hab _ _).symm
  have hq30 := quadB d3 d0 r3 r0 (64 * (M.p03 - M.n03 : RR)) _ hr3 hr0 (hab _ _).symm
  have hq12 := quadB d1 d2 r1 r2 (64 * (M.p12 - M.n12 : RR)) _ hr1 hr2 (hab _ _).symm
  have hq21 := quadB d2 d1 r2 r1 (64 * (M.p12 - M.n12 : RR)) _ hr2 hr1 (hab _ _).symm
  have hq13 := quadB d1 d3 r1 r3 (64 * (M.p13 - M.n13 : RR)) _ hr1 hr3 (hab _ _).symm
  have hq31 := quadB d3 d1 r3 r1 (64 * (M.p13 - M.n13 : RR)) _ hr3 hr1 (hab _ _).symm
  have hq23 := quadB d2 d3 r2 r3 (64 * (M.p23 - M.n23 : RR)) _ hr2 hr3 (hab _ _).symm
  have hq32 := quadB d3 d2 r3 r2 (64 * (M.p23 - M.n23 : RR)) _ hr3 hr2 (hab _ _).symm
  have hexp : 64 * M.quad z =
      ((cp : RR) - cn) * 67108864 + (64 * (vp : RR) - 64 * (vn : RR) - ((cp : RR) - cn) * (q2N : RR)) +
      2 * (d0 * ((pq0 : RR) * 64 + cn * q0 - (nq0 * 64 + cp * q0)) +
           d1 * ((pq1 : RR) * 64 + cn * q1 - (nq1 * 64 + cp * q1)) +
           d2 * ((pq2 : RR) * 64 + cn * q2 - (nq2 * 64 + cp * q2)) +
           d3 * ((pq3 : RR) * 64 + cn * q3 - (nq3 * 64 + cp * q3))) +
      (d0 * (((M.p00 : RR) * 64 + cn - (M.n00 * 64 + cp)) * d0) +
       d1 * (((M.p11 : RR) * 64 + cn - (M.n11 * 64 + cp)) * d1) +
       d2 * (((M.p22 : RR) * 64 + cn - (M.n22 * 64 + cp)) * d2) +
       d3 * (((M.p33 : RR) * 64 + cn - (M.n33 * 64 + cp)) * d3) +
       d0 * ((64 * (M.p01 - M.n01 : RR)) * d1) + d1 * ((64 * (M.p01 - M.n01 : RR)) * d0) +
       d0 * ((64 * (M.p02 - M.n02 : RR)) * d2) + d2 * ((64 * (M.p02 - M.n02 : RR)) * d0) +
       d0 * ((64 * (M.p03 - M.n03 : RR)) * d3) + d3 * ((64 * (M.p03 - M.n03 : RR)) * d0) +
       d1 * ((64 * (M.p12 - M.n12 : RR)) * d2) + d2 * ((64 * (M.p12 - M.n12 : RR)) * d1) +
       d1 * ((64 * (M.p13 - M.n13 : RR)) * d3) + d3 * ((64 * (M.p13 - M.n13 : RR)) * d1) +
       d2 * ((64 * (M.p23 - M.n23 : RR)) * d3) + d3 * ((64 * (M.p23 - M.n23 : RR)) * d2)) := by
    have hzd : ((q0 : RR) + d0) ^ 2 + ((q1 : RR) + d1) ^ 2 + ((q2 : RR) + d2) ^ 2 + ((q3 : RR) + d3) ^ 2 - 67108864 = 0 := by
      simp only [dotProduct, Fin.sum_univ_four] at hz
      dsimp only [d0, d1, d2, d3]
      linear_combination hz
    have hz0 : z 0 = q0 + d0 := by dsimp only [d0]; ring
    have hz1 : z 1 = q1 + d1 := by dsimp only [d1]; ring
    have hz2 : z 2 = q2 + d2 := by dsimp only [d2]; ring
    have hz3 : z 3 = q3 + d3 := by dsimp only [d3]; ring
    simp only [PN21.quad, hz0, hz1, hz2, hz3]
    simp only [vp, vn, pq0, pq1, pq2, pq3, nq0, nq1, nq2, nq3, q2N]
    push_cast
    linear_combination ((cp : RR) - cn) * hzd
  linarith
def domCoord (dom : ℕ) (q : Fin 4 -> RR) : RR :=
  match dom with | 0 => q 0 | 1 => q 1 | 2 => q 2 | _ => q 3
def nonDomCoord (dom : ℕ) (k : Fin 3) (q : Fin 4 -> RR) : RR :=
  match dom, k.1 with
  | 0, 0 => q 1 | 0, 1 => q 2 | 0, _ => q 3
  | 1, 0 => q 0 | 1, 1 => q 2 | 1, _ => q 3
  | 2, 0 => q 0 | 2, 1 => q 1 | 2, _ => q 3
  | _, 0 => q 0 | _, 1 => q 1 | _, _ => q 2
def inIntBox (dom : ℕ) (dp : Bool) (lo0 hi0 lo1 hi1 lo2 hi2 : ℤ) (q : Fin 4 -> RR) : Prop :=
  ((lo0 : RR) <= 4096 * nonDomCoord dom 0 q /\ 4096 * nonDomCoord dom 0 q <= (hi0 : RR) /\ (0 <= lo0 \/ hi0 <= 0) /\ lo0 <= hi0) ∧
  ((lo1 : RR) <= 4096 * nonDomCoord dom 1 q /\ 4096 * nonDomCoord dom 1 q <= (hi1 : RR) /\ (0 <= lo1 \/ hi1 <= 0) /\ lo1 <= hi1) ∧
  ((lo2 : RR) <= 4096 * nonDomCoord dom 2 q /\ 4096 * nonDomCoord dom 2 q <= (hi2 : RR) /\ (0 <= lo2 \/ hi2 <= 0) /\ lo2 <= hi2) ∧
  (if dp then 0 <= domCoord dom q else domCoord dom q <= 0) ∧
  (1 / 2 : RR) <= |domCoord dom q|
lemma int_interval_abs (l h : ℤ) (x : RR) (hl : (l : RR) <= x) (hh : x <= (h : RR))
    (hor : 0 <= l \/ h <= 0) (hlh : l <= h) :
    let sg := l < 0 || h < 0
    (if sg then x <= 0 else 0 <= x) ∧
    |2 * ((if sg then -1 else 1) * x) - ((l + h).natAbs : RR)| <= ((h - l).natAbs : RR) := by
  by_cases hsg : l < 0 || h < 0
  · have hle0 : h <= 0 := by
      rcases hor with h0 | h0
      · have : 0 <= h := le_trans h0 hlh
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hsg; omega
      · exact h0
    have hl0 : l <= 0 := le_trans hlh hle0
    have hns : (l + h).natAbs = -(l + h) := by omega
    have hrn : (h - l).natAbs = h - l := by omega
    simp only [hsg, ↓reduceIte]
    refine ⟨by linarith [show (h : RR) <= 0 from by exact_mod_cast hle0], ?_⟩
    rw [abs_le]
    have hcast1 : ((l + h).natAbs : RR) = -((l : RR) + (h : RR)) := by
      rw [← Int.cast_natCast, hns]; push_cast; ring
    have hcast2 : ((h - l).natAbs : RR) = (h : RR) - (l : RR) := by
      rw [← Int.cast_natCast, hrn]; push_cast; ring
    rw [hcast1, hcast2]; constructor <;> linarith
  · have hl0 : 0 <= l := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hsg; exact hsg.1
    have hh0 : 0 <= h := le_trans hl0 hlh
    have hns : ((l + h).natAbs : ℤ) = l + h := by omega
    have hrn : ((h - l).natAbs : ℤ) = h - l := by omega
    simp only [hsg, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by linarith [show (0 : RR) <= (l : RR) from by exact_mod_cast hl0], ?_⟩
    rw [abs_le]
    have hcast1 : ((l + h).natAbs : RR) = (l : RR) + (h : RR) := by
      rw [← Int.cast_natCast, hns]; push_cast; ring
    have hcast2 : ((h - l).natAbs : RR) = (h : RR) - (l : RR) := by
      rw [← Int.cast_natCast, hrn]; push_cast; ring
    rw [hcast1, hcast2]; constructor <;> linarith
lemma min_max_sq_bounds (lo hi : ℤ) (x : RR) (hl : (lo : RR) <= x) (hh : x <= (hi : RR)) :
    (minSq lo hi : RR) <= x ^ 2 /\ x ^ 2 <= (maxSq lo hi : RR) := by
  constructor
  · dsimp only [minSq]
    split_ifs with h1 h2
    · have hlo : (0 : RR) <= lo := by exact_mod_cast le_of_lt h1
      have hcast : ((lo * lo).natAbs : RR) = (lo : RR) * (lo : RR) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_nonneg (le_of_lt h1) (le_of_lt h1))]; push_cast; ring
      rw [hcast]; nlinarith
    · have hhi : (hi : RR) <= 0 := by exact_mod_cast le_of_lt h2
      have hcast : ((hi * hi).natAbs : RR) = (hi : RR) * (hi : RR) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (le_of_lt h2) (le_of_lt h2))]; push_cast; ring
      rw [hcast]; nlinarith
    · simp only [Nat.cast_zero]; exact sq_nonneg x
  · dsimp only [maxSq]
    set a := lo.natAbs; set b := hi.natAbs
    have ha : |(lo : RR)| = (a : RR) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hb : |(hi : RR)| = (b : RR) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hax : |x| <= (cond (Nat.ble b a) a b : ℕ) := by
      by_cases hle : Nat.ble b a
      · have hba : b <= a := Nat.ble_eq.mp hle
        simp only [hle, cond_true]; rw [abs_le]; constructor
        · linarith [neg_abs_le (lo : RR), show (b : RR) <= a from by exact_mod_cast hba]
        · linarith [le_abs_self (hi : RR), show (b : RR) <= a from by exact_mod_cast hba]
      · have hab : a <= b := le_of_lt (Nat.lt_of_not_le fun h => hle (Nat.ble_eq.mpr h))
        simp only [hle, cond_false]; rw [abs_le]; constructor
        · linarith [neg_abs_le (lo : RR), show (a : RR) <= b from by exact_mod_cast hab]
        · linarith [le_abs_self (hi : RR), show (a : RR) <= b from by exact_mod_cast hab]
    push_cast
    have hsq : |x| ^ 2 <= ((cond (Nat.ble b a) a b : ℕ) : RR) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg x) hax 2
    rw [sq_abs] at hsq
    rw [nat_mul_eq]; push_cast; linarith
lemma checkClamp_sound (dom : ℕ) (dp : Bool) (dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 : ℤ)
    (q : Fin 4 -> RR) (hqu : q ⬝ᵥ q = 1) (hbox : inIntBox dom dp lo0 hi0 lo1 hi1 lo2 hi2 q)
    (hdom4 : dom < 4) (hchk : checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 = true) :
    2048 <= dLo /\ dLo <= dHi ∧
    (dLo : RR) <= |4096 * domCoord dom q| /\ |4096 * domCoord dom q| <= (dHi : RR) := by
  dsimp only [checkClamp] at hchk
  have hd_ge : 2048 <= dLo /\ dLo <= dHi := by
    by_cases h1 : dLo < 2048 \/ dHi < dLo
    · have : (dLo < 2048 || dHi < dLo) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h1
      simp [this] at hchk
    · push_neg at h1; exact h1
  have hfalse : (dLo < 2048 || dHi < dLo) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; exact hd_ge
  rw [if_neg (by simp [hfalse])] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨hlo_chk, hhi_chk⟩
  rcases min_max_sq_bounds lo0 hi0 (4096 * nonDomCoord dom 0 q) hbox.1.1 hbox.1.2.1 with ⟨hs0_lo, hs0_hi⟩
  rcases min_max_sq_bounds lo1 hi1 (4096 * nonDomCoord dom 1 q) hbox.2.1.1 hbox.2.1.2.1 with ⟨hs1_lo, hs1_hi⟩
  rcases min_max_sq_bounds lo2 hi2 (4096 * nonDomCoord dom 2 q) hbox.2.2.1.1 hbox.2.2.1.2.1 with ⟨hs2_lo, hs2_hi⟩
  have hsum4 : (4096 * domCoord dom q) ^ 2 +
      ((4096 * nonDomCoord dom 0 q) ^ 2 + (4096 * nonDomCoord dom 1 q) ^ 2 + (4096 * nonDomCoord dom 2 q) ^ 2) = 16777216 := by
    simp only [dotProduct, Fin.sum_univ_four] at hqu
    interval_cases dom <;> simp only [domCoord, nonDomCoord] <;> linear_combination 16777216 * hqu
  have hd_lo_real : (dLo : RR) <= |4096 * domCoord dom q| := by
    rcases hlo_chk with h2048 | hs2
    · have hdl : dLo = 2048 := by omega
      rw [hdl]; have hh := hbox.2.2.2.2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : RR) <= 4096)]; norm_num; linarith
    · have hs2r : (dLo.natAbs : RR) * (dLo.natAbs : RR) + ((maxSq lo0 hi0 : RR) + (maxSq lo1 hi1 : RR) + (maxSq lo2 hi2 : RR)) <= 16777216 := by
        have h : (((dLo.natAbs * dLo.natAbs + (maxSq lo0 hi0 + (maxSq lo1 hi1 + maxSq lo2 hi2)) : ℕ) : RR)) <= ((16777216 : ℕ) : RR) :=
          Nat.cast_le.mpr hs2
        push_cast at h; linarith
      have hsq : (dLo : RR) ^ 2 <= (4096 * domCoord dom q) ^ 2 := by
        have hnat : (dLo.natAbs : RR) = (dLo : RR) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
        rw [hnat] at hs2r; nlinarith
      have h0 : (0 : RR) <= dLo := by exact_mod_cast (by omega : 0 <= dLo)
      nlinarith [abs_nonneg (4096 * domCoord dom q), sq_abs (4096 * domCoord dom q)]
  have hd_hi_real : |4096 * domCoord dom q| <= (dHi : RR) := by
    have hs2r : 16777216 <= (dHi.natAbs : RR) * (dHi.natAbs : RR) + ((minSq lo0 hi0 : RR) + (minSq lo1 hi1 : RR) + (minSq lo2 hi2 : RR)) := by
      have h : ((16777216 : ℕ) : RR) <= (((dHi.natAbs * dHi.natAbs + (minSq lo0 hi0 + (minSq lo1 hi1 + minSq lo2 hi2)) : ℕ) : RR)) :=
        Nat.cast_le.mpr hhi_chk
      push_cast at h; linarith
    have hsq : (4096 * domCoord dom q) ^ 2 <= (dHi : RR) ^ 2 := by
      have hnat : (dHi.natAbs : RR) = (dHi : RR) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
      rw [hnat] at hs2r; nlinarith
    have h0 : (0 : RR) <= dHi := by exact_mod_cast (by omega : 0 <= dHi)
    nlinarith [abs_nonneg (4096 * domCoord dom q), sq_abs (4096 * domCoord dom q)]
  exact ⟨hd_ge.1, hd_ge.2, hd_lo_real, hd_hi_real⟩
lemma mkQR_PN_sound (dom : ℕ) (dp : Bool) (dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 : ℤ)
    (q : Fin 4 -> RR) (hqu : q ⬝ᵥ q = 1) (hbox : inIntBox dom dp lo0 hi0 lo1 hi1 lo2 hi2 q)
    (hdom4 : dom < 4) (hclamp : checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 = true) :
    let (s1, s2, s3, q0, q1, q2, q3, r0, r1, r2, r3) := mkQR_PN dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2
    ∃ z : Fin 4 -> RR, z ⬝ᵥ z = 67108864 ∧
      |z 0 - (q0 : RR)| <= (r0 : RR) /\ |z 1 - (q1 : RR)| <= (r1 : RR) ∧
      |z 2 - (q2 : RR)| <= (r2 : RR) /\ |z 3 - (q3 : RR)| <= (r3 : RR) ∧
      (∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q) := by
  rcases checkClamp_sound dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 q hqu hbox hdom4 hclamp with
    ⟨hd2048, hdlh, hdlo, hdhi⟩
  dsimp only [mkQR_PN]
  set dl := cond dp dLo (-dHi)
  set dh := cond dp dHi (-dLo)
  have hdl_box : (dl : RR) <= 4096 * domCoord dom q /\ 4096 * domCoord dom q <= (dh : RR) /\ (0 <= dl \/ dh <= 0) /\ dl <= dh := by
    cases dp
    · simp only [dl, dh, cond_false]; push_cast
      have hle0 : domCoord dom q <= 0 := by simpa using hbox.2.2.2.1
      have habs : |4096 * domCoord dom q| = -(4096 * domCoord dom q) := abs_of_nonpos (by linarith)
      rw [habs] at hdlo hdhi
      exact ⟨by linarith, by linarith, Or.inr (by omega), by omega⟩
    · simp only [dl, dh, cond_true]
      have hge0 : 0 <= domCoord dom q := by simpa using hbox.2.2.2.1
      have habs : |4096 * domCoord dom q| = 4096 * domCoord dom q := abs_of_nonneg (by linarith)
      rw [habs] at hdlo hdhi
      exact ⟨hdlo, hdhi, Or.inl (by omega), by omega⟩
  have finish : ∀ l0 h0 l1 h1 l2 h2 l3 h3 : ℤ,
      ((l0 : RR) <= 4096 * q 0 /\ 4096 * q 0 <= (h0 : RR) /\ (0 <= l0 \/ h0 <= 0) /\ l0 <= h0) →
      ((l1 : RR) <= 4096 * q 1 /\ 4096 * q 1 <= (h1 : RR) /\ (0 <= l1 \/ h1 <= 0) /\ l1 <= h1) →
      ((l2 : RR) <= 4096 * q 2 /\ 4096 * q 2 <= (h2 : RR) /\ (0 <= l2 \/ h2 <= 0) /\ l2 <= h2) →
      ((l3 : RR) <= 4096 * q 3 /\ 4096 * q 3 <= (h3 : RR) /\ (0 <= l3 \/ h3 <= 0) /\ l3 <= h3) →
      let s0 := l0 < 0 || h0 < 0
      let s1 := bxor (l1 < 0 || h1 < 0) s0
      let s2 := bxor (l2 < 0 || h2 < 0) s0
      let s3 := bxor (l3 < 0 || h3 < 0) s0
      ∃ z : Fin 4 -> RR, z ⬝ᵥ z = 67108864 ∧
        |z 0 - ((l0 + h0).natAbs : RR)| <= ((h0 - l0).natAbs : RR) ∧
        |z 1 - ((l1 + h1).natAbs : RR)| <= ((h1 - l1).natAbs : RR) ∧
        |z 2 - ((l2 + h2).natAbs : RR)| <= ((h2 - l2).natAbs : RR) ∧
        |z 3 - ((l3 + h3).natAbs : RR)| <= ((h3 - l3).natAbs : RR) ∧
        (∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q) := by
    intro l0 h0 l1 h1 l2 h2 l3 h3 b0 b1 b2 b3
    have i0 := int_interval_abs l0 h0 (4096 * q 0) b0.1 b0.2.1 b0.2.2.1 b0.2.2.2
    have i1 := int_interval_abs l1 h1 (4096 * q 1) b1.1 b1.2.1 b1.2.2.1 b1.2.2.2
    have i2 := int_interval_abs l2 h2 (4096 * q 2) b2.1 b2.2.1 b2.2.2.1 b2.2.2.2
    have i3 := int_interval_abs l3 h3 (4096 * q 3) b3.1 b3.2.1 b3.2.2.1 b3.2.2.2
    let sg0 := l0 < 0 || h0 < 0
    let sg1 := l1 < 0 || h1 < 0
    let sg2 := l2 < 0 || h2 < 0
    let sg3 := l3 < 0 || h3 < 0
    let z : Fin 4 -> RR := fun a => match a.1 with
      | 0 => 2 * ((if sg0 then -1 else 1) * (4096 * q 0))
      | 1 => 2 * ((if sg1 then -1 else 1) * (4096 * q 1))
      | 2 => 2 * ((if sg2 then -1 else 1) * (4096 * q 2))
      | _ => 2 * ((if sg3 then -1 else 1) * (4096 * q 3))
    refine ⟨z, ?_, i0.2, i1.2, i2.2, i3.2, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_four] at hqu ⊢
      have hz0 : z 0 = 2 * ((if sg0 then -1 else 1) * (4096 * q 0)) := rfl
      have hz1 : z 1 = 2 * ((if sg1 then -1 else 1) * (4096 * q 1)) := rfl
      have hz2 : z 2 = 2 * ((if sg2 then -1 else 1) * (4096 * q 2)) := rfl
      have hz3 : z 3 = 2 * ((if sg3 then -1 else 1) * (4096 * q 3)) := rfl
      have hsq : ∀ b : Bool, (if b = true then (-1 : RR) else 1) * (if b = true then (-1 : RR) else 1) = 1 :=
        fun b => by cases b <;> norm_num
      have e0 := hsq sg0; have e1 := hsq sg1; have e2 := hsq sg2; have e3 := hsq sg3
      rw [hz0, hz1, hz2, hz3]
      calc (2 * ((if sg0 then -1 else 1) * (4096 * q 0))) * (2 * ((if sg0 then -1 else 1) * (4096 * q 0))) +
           (2 * ((if sg1 then -1 else 1) * (4096 * q 1))) * (2 * ((if sg1 then -1 else 1) * (4096 * q 1))) +
           (2 * ((if sg2 then -1 else 1) * (4096 * q 2))) * (2 * ((if sg2 then -1 else 1) * (4096 * q 2))) +
           (2 * ((if sg3 then -1 else 1) * (4096 * q 3))) * (2 * ((if sg3 then -1 else 1) * (4096 * q 3)))
          = 67108864 * ((((if sg0 then -1 else 1) * (if sg0 then -1 else 1)) * (q 0 * q 0)) +
                        (((if sg1 then -1 else 1) * (if sg1 then -1 else 1)) * (q 1 * q 1)) +
                        (((if sg2 then -1 else 1) * (if sg2 then -1 else 1)) * (q 2 * q 2)) +
                        (((if sg3 then -1 else 1) * (if sg3 then -1 else 1)) * (q 3 * q 3))) := by ring
        _ = 67108864 := by rw [e0, e1, e2, e3]; linear_combination 67108864 * hqu
    · intro M
      rw [PN21.quad_flipPN]
      have hz0 : z 0 = 2 * ((if sg0 then -1 else 1) * (4096 * q 0)) := rfl
      have hz1 : z 1 = 2 * ((if sg1 then -1 else 1) * (4096 * q 1)) := rfl
      have hz2 : z 2 = 2 * ((if sg2 then -1 else 1) * (4096 * q 2)) := rfl
      have hz3 : z 3 = 2 * ((if sg3 then -1 else 1) * (4096 * q 3)) := rfl
      have hfin3 : (3 : Fin 4).1 = 3 := rfl
      rcases Bool.eq_false_or_eq_true (l0 < 0 || h0 < 0) with hs0 | hs0 <;>
      rcases Bool.eq_false_or_eq_true (l1 < 0 || h1 < 0) with hs1 | hs1 <;>
      rcases Bool.eq_false_or_eq_true (l2 < 0 || h2 < 0) with hs2 | hs2 <;>
      rcases Bool.eq_false_or_eq_true (l3 < 0 || h3 < 0) with hs3 | hs3 <;>
      · dsimp only [sg0, sg1, sg2, sg3, bxor] at *
        simp only [PN21.quad, Fin.val_zero, Fin.val_one, Fin.val_two, hfin3, hz0, hz1, hz2, hz3,
          hs0, hs1, hs2, hs3, Bool.false_eq_true, ↓reduceIte, cond_true, cond_false,
          Bool.not_true, Bool.not_false]
        ring
  rcases hbox with ⟨hb0, hb1, hb2, _, _⟩
  interval_cases dom
  · simp only [Nat.beq_eq, ↓reduceIte, domCoord, nonDomCoord] at hdl_box hb0 hb1 hb2 ⊢
    exact finish dl dh lo0 hi0 lo1 hi1 lo2 hi2 hdl_box hb0 hb1 hb2
  · simp only [Nat.beq_eq, Nat.one_ne_zero, ↓reduceIte, domCoord, nonDomCoord] at hdl_box hb0 hb1 hb2 ⊢
    exact finish lo0 hi0 dl dh lo1 hi1 lo2 hi2 hb0 hdl_box hb1 hb2
  · simp only [Nat.beq_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, domCoord, nonDomCoord] at hdl_box hb0 hb1 hb2 ⊢
    exact finish lo0 hi0 lo1 hi1 dl dh lo2 hi2 hb0 hb1 hdl_box hb2
  · simp only [Nat.beq_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, domCoord, nonDomCoord] at hdl_box hb0 hb1 hb2 ⊢
    exact finish lo0 hi0 lo1 hi1 lo2 hi2 dl dh hb0 hb1 hb2 hdl_box
lemma runDiff_approx_pos (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ)
    (q z : Fin 4 -> RR) (A B : PN21) (vA vB : RR)
    (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hflip : ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q)
    (hA : A.Approxes q vA) (hB : B.Approxes q vB)
    (hrun : runDiffPN (flipPN s1 s2 s3 A) (flipPN s1 s2 s3 B) q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    0 < vA - vB := by
  have hsub_chk := chkNatSR_sound ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B))
    q0 q1 q2 q3 r0 r1 r2 r3 z hz hr0 hr1 hr2 hr3 (by simpa [runDiffPN, PN21.sub] using hrun)
  have heb_eq : ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).eb = (A.sub B).eb := by
    simp [PN21.sub, flipPN]
  rw [heb_eq, hflip] at hsub_chk
  have hsub_ap := approx_sub hA hB
  simp only [PN21.Approxes] at hsub_ap
  have hmul_c : (4294967296 : RR) / 1364 * ((A.sub B).eb : RR) <= 3148804 * ((A.sub B).eb : RR) := by
    have he0 : (0 : RR) <= ((A.sub B).eb : RR) := Nat.cast_nonneg _
    nlinarith
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hsub_ap).2 (by norm_num : (0 : RR) <= 4294967296)
  have h1' : (4294967296 : RR) * ((A.sub B).quad q - 305 * (vA - vB)) =
      64 * (67108864 * (A.sub B).quad q) - 1309965025280 * (vA - vB) := by ring
  have h2' : (4294967296 : RR) * (((A.sub B).eb : RR) / 1364) =
      (4294967296 : RR) / 1364 * ((A.sub B).eb : RR) := by ring
  rw [h1', h2'] at hm
  linarith
lemma convexHull_F_vec_combo (f : Fin 10) (y : Fin 3 -> RR)
    (hy : WithLp.toLp 2 y ∈ convexHull RR (Set.range (F_point f))) :
    ∃ t0 t1 t2 : RR, 0 <= t0 /\ 0 <= t1 /\ 0 <= t2 /\ t0 + t1 + t2 = 1 ∧
      y = t0 • F_vec f 0 + t1 • F_vec f 1 + t2 • F_vec f 2 := by
  let S : Set OMA.S_mo_452847.Point :=
    {p | ∃ t0 t1 t2 : RR, 0 <= t0 /\ 0 <= t1 /\ 0 <= t2 /\ t0 + t1 + t2 = 1 ∧
      (fun c => p c) = t0 • F_vec f 0 + t1 • F_vec f 1 + t2 • F_vec f 2}
  have hconv : Convex RR S := by
    rintro a ⟨a0,a1,a2,ha0,ha1,ha2,has,ha⟩ b ⟨b0,b1,b2,hb0,hb1,hb2,hbs,hb⟩ x y hx hy hxy
    refine ⟨x * a0 + y * b0, x * a1 + y * b1, x * a2 + y * b2,
      by nlinarith, by nlinarith, by nlinarith, by linear_combination x * has + y * hbs + hxy, ?_⟩
    ext c
    have hac := congrFun ha c; have hbc := congrFun hb c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hac hbc ⊢
    change x * a c + y * b c = _
    rw [hac, hbc]; ring
  have hsub : Set.range (F_point f) ⊆ S := by
    rintro p ⟨v, rfl⟩
    fin_cases v
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by ext c; simp [F_point, V12_pt, F_vec, V12_vec]⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by ext c; simp [F_point, V12_pt, F_vec, V12_vec]⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by ext c; simp [F_point, V12_pt, F_vec, V12_vec]⟩
  exact convexHull_min hsub hconv hy
lemma convex_bilinear_pos {a0 a1 a2 b0 b1 b2 : RR} (ha0 : 0 <= a0) (ha1 : 0 <= a1) (ha2 : 0 <= a2)
    (hb0 : 0 <= b0) (hb1 : 0 <= b1) (hb2 : 0 <= b2) (has : a0 + a1 + a2 = 1) (hbs : b0 + b1 + b2 = 1)
    {c : RR} {f : Fin 3 -> RR} {g : Fin 3 -> RR}
    (hpos : ∀ i l : Fin 3, c < f i - g l) :
    c < (a0 * f 0 + a1 * f 1 + a2 * f 2) - (b0 * g 0 + b1 * g 1 + b2 * g 2) := by
  have hsum : (a0 * f 0 + a1 * f 1 + a2 * f 2) - (b0 * g 0 + b1 * g 1 + b2 * g 2) - c =
      a0 * b0 * (f 0 - g 0 - c) + a0 * b1 * (f 0 - g 1 - c) + a0 * b2 * (f 0 - g 2 - c) +
      a1 * b0 * (f 1 - g 0 - c) + a1 * b1 * (f 1 - g 1 - c) + a1 * b2 * (f 1 - g 2 - c) +
      a2 * b0 * (f 2 - g 0 - c) + a2 * b1 * (f 2 - g 1 - c) + a2 * b2 * (f 2 - g 2 - c) := by
    calc (a0 * f 0 + a1 * f 1 + a2 * f 2) - (b0 * g 0 + b1 * g 1 + b2 * g 2) - c
        = (a0 * f 0 + a1 * f 1 + a2 * f 2) * (b0 + b1 + b2) - (a0 + a1 + a2) * (b0 * g 0 + b1 * g 1 + b2 * g 2) - (a0 + a1 + a2) * (b0 + b1 + b2) * c := by
          rw [has, hbs]; ring
      _ = _ := by ring
  have hgt : 0 < a0 * b0 * (f 0 - g 0 - c) + a0 * b1 * (f 0 - g 1 - c) + a0 * b2 * (f 0 - g 2 - c) +
      a1 * b0 * (f 1 - g 0 - c) + a1 * b1 * (f 1 - g 1 - c) + a1 * b2 * (f 1 - g 2 - c) +
      a2 * b0 * (f 2 - g 0 - c) + a2 * b1 * (f 2 - g 1 - c) + a2 * b2 * (f 2 - g 2 - c) := by
    have p00 := sub_pos.mpr (hpos 0 0); have p01 := sub_pos.mpr (hpos 0 1); have p02 := sub_pos.mpr (hpos 0 2)
    have p10 := sub_pos.mpr (hpos 1 0); have p11 := sub_pos.mpr (hpos 1 1); have p12 := sub_pos.mpr (hpos 1 2)
    have p20 := sub_pos.mpr (hpos 2 0); have p21 := sub_pos.mpr (hpos 2 1); have p22 := sub_pos.mpr (hpos 2 2)
    have nn00 : 0 <= a0 * b0 * (f 0 - g 0 - c) := mul_nonneg (mul_nonneg ha0 hb0) (le_of_lt p00)
    have nn01 : 0 <= a0 * b1 * (f 0 - g 1 - c) := mul_nonneg (mul_nonneg ha0 hb1) (le_of_lt p01)
    have nn02 : 0 <= a0 * b2 * (f 0 - g 2 - c) := mul_nonneg (mul_nonneg ha0 hb2) (le_of_lt p02)
    have nn10 : 0 <= a1 * b0 * (f 1 - g 0 - c) := mul_nonneg (mul_nonneg ha1 hb0) (le_of_lt p10)
    have nn11 : 0 <= a1 * b1 * (f 1 - g 1 - c) := mul_nonneg (mul_nonneg ha1 hb1) (le_of_lt p11)
    have nn12 : 0 <= a1 * b2 * (f 1 - g 2 - c) := mul_nonneg (mul_nonneg ha1 hb2) (le_of_lt p12)
    have nn20 : 0 <= a2 * b0 * (f 2 - g 0 - c) := mul_nonneg (mul_nonneg ha2 hb0) (le_of_lt p20)
    have nn21 : 0 <= a2 * b1 * (f 2 - g 1 - c) := mul_nonneg (mul_nonneg ha2 hb1) (le_of_lt p21)
    have nn22 : 0 <= a2 * b2 * (f 2 - g 2 - c) := mul_nonneg (mul_nonneg ha2 hb2) (le_of_lt p22)
    have ha_ex : a0 > 0 \/ a1 > 0 \/ a2 > 0 := by by_contra! h; linarith
    have hb_ex : b0 > 0 \/ b1 > 0 \/ b2 > 0 := by by_contra! h; linarith
    rcases ha_ex with h0 | h1 | h2 <;> rcases hb_ex with k0 | k1 | k2
    · have _ := mul_pos (mul_pos h0 k0) p00; linarith
    · have _ := mul_pos (mul_pos h0 k1) p01; linarith
    · have _ := mul_pos (mul_pos h0 k2) p02; linarith
    · have _ := mul_pos (mul_pos h1 k0) p10; linarith
    · have _ := mul_pos (mul_pos h1 k1) p11; linarith
    · have _ := mul_pos (mul_pos h1 k2) p12; linarith
    · have _ := mul_pos (mul_pos h2 k0) p20; linarith
    · have _ := mul_pos (mul_pos h2 k1) p21; linarith
    · have _ := mul_pos (mul_pos h2 k2) p22; linarith
  linarith
lemma run9PN_convex_pos {j0 j1 j2 k0 k1 k2 : PN21} {s1 s2 s3 : Bool}
    {q0 q1 q2 q3 r0 r1 r2 r3 : ℕ} {q z : Fin 4 -> RR}
    {v0 v1 v2 w0 w1 w2 : RR}
    (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hflip : ∀ A B : PN21, ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q)
    (hj0 : j0.Approxes q v0) (hj1 : j1.Approxes q v1) (hj2 : j2.Approxes q v2)
    (hk0 : k0.Approxes q w0) (hk1 : k1.Approxes q w1) (hk2 : k2.Approxes q w2)
    (hrun : run9PN (flipPN s1 s2 s3 j0) (flipPN s1 s2 s3 j1) (flipPN s1 s2 s3 j2)
                   (flipPN s1 s2 s3 k0) (flipPN s1 s2 s3 k1) (flipPN s1 s2 s3 k2)
                   q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    (0 < v0 - w0 /\ 0 < v0 - w1 /\ 0 < v0 - w2 ∧
     0 < v1 - w0 /\ 0 < v1 - w1 /\ 0 < v1 - w2 ∧
     0 < v2 - w0 /\ 0 < v2 - w1 /\ 0 < v2 - w2) := by
  dsimp only [run9PN] at hrun
  simp only [Bool.and_eq_true] at hrun
  rcases hrun with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h10⟩,h11⟩,h12⟩,h20⟩,h21⟩,h22⟩
  refine ⟨runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j0 k0 v0 w0 hz hr0 hr1 hr2 hr3 (hflip j0 k0) hj0 hk0 h00,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j0 k1 v0 w1 hz hr0 hr1 hr2 hr3 (hflip j0 k1) hj0 hk1 h01,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j0 k2 v0 w2 hz hr0 hr1 hr2 hr3 (hflip j0 k2) hj0 hk2 h02,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j1 k0 v1 w0 hz hr0 hr1 hr2 hr3 (hflip j1 k0) hj1 hk0 h10,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j1 k1 v1 w1 hz hr0 hr1 hr2 hr3 (hflip j1 k1) hj1 hk1 h11,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j1 k2 v1 w2 hz hr0 hr1 hr2 hr3 (hflip j1 k2) hj1 hk2 h12,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j2 k0 v2 w0 hz hr0 hr1 hr2 hr3 (hflip j2 k0) hj2 hk0 h20,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j2 k1 v2 w1 hz hr0 hr1 hr2 hr3 (hflip j2 k1) hj2 hk1 h21,
    runDiff_approx_pos s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z j2 k2 v2 w2 hz hr0 hr1 hr2 hr3 (hflip j2 k2) hj2 hk2 h22⟩
lemma checkT1Leaf_sound (dom : ℕ) (dp : Bool) (dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 : ℤ) (j k : ℕ)
    (q : Fin 4 -> RR) (hqu : q ⬝ᵥ q = 1) (hbox : inIntBox dom dp lo0 hi0 lo1 hi1 lo2 hi2 q) (hdom4 : dom < 4)
    (hchk : checkT1Leaf dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 j k = true) :
    ∃ jf kf : Fin 10, jf ≠ kf /\ ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      (6 / 100 : RR) < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk) := by
  dsimp only [checkT1Leaf] at hchk
  by_cases hpre : checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)
  · rw [if_neg (by simp [hpre])] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hpre
    rcases hpre with ⟨⟨⟨hclamp, hj9⟩, hk9⟩, hne⟩
    let jf : Fin 10 := ⟨j, by omega⟩
    let kf : Fin 10 := ⟨k, by omega⟩
    have hjkf : jf ≠ kf := by
      intro h; have hv := congrArg Fin.val h; dsimp [jf, kf] at hv; rw [hv] at hne; simp at hne
    have hmq := mkQR_PN_sound dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 q hqu hbox hdom4 hclamp
    rcases hmq with ⟨z, hz, hr0, hr1, hr2, hr3, hflip⟩
    have hfl_sub : ∀ (s1 s2 s3 : Bool) (_hfl : ∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q)
        (A B : PN21), ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q :=
      fun _ _ _ hfl A B => by rw [PN21.quad_sub, hfl A, hfl B, PN21.quad_sub]; ring
    have apj := fun v : Fin 3 => approx_shiftDiagNeg 1830 hqu (approx_scaleN 25 (approx_reP jf v q hqu))
    have apk := fun v : Fin 3 => approx_scaleN 25 (approx_reP kf v q hqu)
    have h9 := run9PN_convex_pos hz hr0 hr1 hr2 hr3 (hfl_sub _ _ _ hflip) (apj 0) (apj 1) (apj 2) (apk 0) (apk 1) (apk 2) hchk
    refine ⟨jf, kf, hjkf, fun yj yk hyj hyk => ?_⟩
    rcases convexHull_F_vec_combo jf yj hyj with ⟨a0, a1, a2, ha0, ha1, ha2, has, rfl⟩
    rcases convexHull_F_vec_combo kf yk hyk with ⟨b0, b1, b2, hb0, hb1, hb2, hbs, rfl⟩
    have hcb := convex_bilinear_pos ha0 ha1 ha2 hb0 hb1 hb2 has hbs (c := (6 / 100 : RR))
      (f := fun v => SU_face jf ⬝ᵥ (Q_hom q *ᵥ F_vec jf v))
      (g := fun v => SU_face kf ⬝ᵥ (Q_hom q *ᵥ F_vec kf v)) (fun vj vk => by
        have hv : 0 < ((25 : RR) * (4 * (SU_face jf ⬝ᵥ (Q_hom q *ᵥ F_vec jf vj))) - (1830 : RR) / 305) -
            (25 : RR) * (4 * (SU_face kf ⬝ᵥ (Q_hom q *ᵥ F_vec kf vk))) := by
          fin_cases vj <;> fin_cases vk <;> simp only [jf, kf] at h9 ⊢
          · exact h9.1
          · exact h9.2.1
          · exact h9.2.2.1
          · exact h9.2.2.2.1
          · exact h9.2.2.2.2.1
          · exact h9.2.2.2.2.2.1
          · exact h9.2.2.2.2.2.2.1
          · exact h9.2.2.2.2.2.2.2.1
          · exact h9.2.2.2.2.2.2.2.2
        linarith)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at hcb ⊢
    exact hcb
  · simp [hpre] at hchk
lemma checkT1_sound (dom : ℕ) (dp : Bool) (lo0 hi0 lo1 hi1 lo2 hi2 : ℤ) (tree : T1Tree)
    (q : Fin 4 -> RR) (hqu : q ⬝ᵥ q = 1)
    (hq13 : 0 <= q 1 /\ 0 <= q 2 /\ q 1 <= |q 3| /\ q 2 <= |q 3|)
    (hbox : inIntBox dom dp lo0 hi0 lo1 hi1 lo2 hi2 q)
    (hdom03 : dom = 0 \/ dom = 3)
    (hdom_half : (1 / 2 : RR) <= |domCoord dom q|)
    (htree : checkT1 dom dp lo0 hi0 lo1 hi1 lo2 hi2 tree = true) :
    ∃ jf kf : Fin 10, jf ≠ kf /\ ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      (6 / 100 : RR) < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk) := by
  induction tree generalizing lo0 hi0 lo1 hi1 lo2 hi2 with
  | e =>
    dsimp only [checkT1] at htree
    simp only [Bool.or_eq_true, Nat.ble_eq, nat_add_eq, nat_mul_eq] at htree
    have hdom4 : dom < 4 := by rcases hdom03 with rfl | rfl <;> omega
    rcases min_max_sq_bounds lo0 hi0 (4096 * nonDomCoord dom 0 q) hbox.1.1 hbox.1.2.1 with ⟨hs0_lo, _⟩
    rcases min_max_sq_bounds lo1 hi1 (4096 * nonDomCoord dom 1 q) hbox.2.1.1 hbox.2.1.2.1 with ⟨hs1_lo, _⟩
    rcases min_max_sq_bounds lo2 hi2 (4096 * nonDomCoord dom 2 q) hbox.2.2.1.1 hbox.2.2.1.2.1 with ⟨hs2_lo, _⟩
    have hsum4 : (4096 * domCoord dom q) ^ 2 +
        ((4096 * nonDomCoord dom 0 q) ^ 2 + (4096 * nonDomCoord dom 1 q) ^ 2 + (4096 * nonDomCoord dom 2 q) ^ 2) = 16777216 := by
      simp only [dotProduct, Fin.sum_univ_four] at hqu
      rcases hdom03 with rfl | rfl <;> simp only [domCoord, nonDomCoord] <;> linear_combination 16777216 * hqu
    rcases htree with h_rad | h_ord
    · have hrad_r : (50331649 : RR) <= 4 * ((minSq lo0 hi0 : RR) + (minSq lo1 hi1 : RR) + (minSq lo2 hi2 : RR)) := by
        have h : ((50331649 : ℕ) : RR) <= (((4 * (minSq lo0 hi0 + (minSq lo1 hi1 + minSq lo2 hi2)) : ℕ) : RR)) :=
          Nat.cast_le.mpr h_rad
        push_cast at h; linarith
      have hdom_sq : (4194304 : RR) <= (4096 * domCoord dom q) ^ 2 := by
        have h1 : (2048 : RR) <= |4096 * domCoord dom q| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : RR) <= 4096)]; linarith
        nlinarith [sq_abs (4096 * domCoord dom q)]
      linarith
    · rcases hdom03 with rfl | rfl
      · simp only [Nat.beq_eq, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, nat_add_eq] at h_ord
        have hq3_le : |4096 * nonDomCoord 0 2 q| <= (cond (Nat.ble hi2.natAbs lo2.natAbs) lo2.natAbs hi2.natAbs : ℕ) := by
          have hb := hbox.2.2.1
          have hla : |(lo2 : RR)| = (lo2.natAbs : RR) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hha : |(hi2 : RR)| = (hi2.natAbs : RR) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          by_cases hle : Nat.ble hi2.natAbs lo2.natAbs
          · have hba : hi2.natAbs <= lo2.natAbs := Nat.ble_eq.mp hle
            simp only [hle, cond_true]; rw [abs_le]; constructor
            · linarith [neg_abs_le (lo2 : RR), show (hi2.natAbs : RR) <= lo2.natAbs from by exact_mod_cast hba, hla]
            · linarith [le_abs_self (hi2 : RR), show (hi2.natAbs : RR) <= lo2.natAbs from by exact_mod_cast hba, hha]
          · have hab : lo2.natAbs <= hi2.natAbs := le_of_lt (Nat.lt_of_not_le fun h => hle (Nat.ble_eq.mpr h))
            simp only [hle, cond_false]; rw [abs_le]; constructor
            · linarith [neg_abs_le (lo2 : RR), show (lo2.natAbs : RR) <= hi2.natAbs from by exact_mod_cast hab, hla]
            · linarith [le_abs_self (hi2 : RR), show (lo2.natAbs : RR) <= hi2.natAbs from by exact_mod_cast hab, hha]
        rcases h_ord with ⟨hpos, hlt⟩ | ⟨hpos, hlt⟩
        · have hl_cast : (lo0.natAbs : RR) = (lo0 : RR) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hpos)]
          have hlt_r : ((cond (Nat.ble hi2.natAbs lo2.natAbs) lo2.natAbs hi2.natAbs : ℕ) : RR) + 1 <= (lo0 : RR) := by
            have h : (((cond (Nat.ble hi2.natAbs lo2.natAbs) lo2.natAbs hi2.natAbs + 1 : ℕ) : RR)) <= (lo0.natAbs : RR) :=
              Nat.cast_le.mpr hlt
            rw [hl_cast, Nat.cast_add, Nat.cast_one] at h; exact h
          have h13 : |4096 * q 3| < 4096 * q 1 := by
            have hb0 := hbox.1.1; simp only [nonDomCoord, Fin.val_zero, Fin.val_one] at hq3_le hb0; linarith
          have h13' : |q 3| < q 1 := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : RR) <= 4096)] at h13; linarith
          linarith [hq13.2.2.1]
        · have hl_cast : (lo1.natAbs : RR) = (lo1 : RR) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hpos)]
          have hlt_r : ((cond (Nat.ble hi2.natAbs lo2.natAbs) lo2.natAbs hi2.natAbs : ℕ) : RR) + 1 <= (lo1 : RR) := by
            have h : (((cond (Nat.ble hi2.natAbs lo2.natAbs) lo2.natAbs hi2.natAbs + 1 : ℕ) : RR)) <= (lo1.natAbs : RR) :=
              Nat.cast_le.mpr hlt
            rw [hl_cast, Nat.cast_add, Nat.cast_one] at h; exact h
          have h23 : |4096 * q 3| < 4096 * q 2 := by
            have hb1 := hbox.2.1.1; simp only [nonDomCoord, Fin.val_zero, Fin.val_one] at hq3_le hb1; linarith
          have h23' : |q 3| < q 2 := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : RR) <= 4096)] at h23; linarith
          linarith [hq13.2.2.2]
      · simp only [Nat.beq_eq, OfNat.ofNat_ne_zero, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq, nat_sub_eq] at h_ord
        have hq3_sq : (4096 * q 3) ^ 2 <= 16777216 - ((minSq lo0 hi0 : RR) + (minSq lo1 hi1 : RR) + (minSq lo2 hi2 : RR)) := by
          simp only [domCoord] at hsum4; linarith
        rcases h_ord with ⟨hpos, hlt⟩ | ⟨hpos, hlt⟩
        · have hl_cast : (lo1.natAbs : RR) = (lo1 : RR) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hpos)]
          have hsq1 : (16777216 - (minSq lo0 hi0 + minSq lo1 hi1 + minSq lo2 hi2) : ℕ) + 1 <= lo1.natAbs * lo1.natAbs := by
            simpa [add_assoc] using hlt
          have hle_s : (minSq lo0 hi0 + minSq lo1 hi1 + minSq lo2 hi2 : ℕ) <= 16777216 := by
            have : (minSq lo0 hi0 : RR) + minSq lo1 hi1 + minSq lo2 hi2 <= 16777216 := by linarith [hq3_sq, sq_nonneg (4096 * q 3)]
            exact_mod_cast this
          have hlt_r : (16777216 - ((minSq lo0 hi0 : RR) + minSq lo1 hi1 + minSq lo2 hi2)) + 1 <= (lo1 : RR) ^ 2 := by
            have hr' := show (((16777216 - (minSq lo0 hi0 + minSq lo1 hi1 + minSq lo2 hi2) + 1 : ℕ) : RR)) <= (lo1.natAbs * lo1.natAbs : ℕ) from by exact_mod_cast hsq1
            rw [Nat.cast_add, Nat.cast_sub hle_s, Nat.cast_mul, hl_cast] at hr'
            push_cast at hr' ⊢; linarith
          have hq1_lo : (lo1 : RR) <= 4096 * q 1 := by simpa [nonDomCoord] using hbox.2.1.1
          have hl0 : (0 : RR) <= lo1 := by exact_mod_cast le_of_lt hpos
          have hlo_sq : (lo1 : RR) ^ 2 <= (4096 * q 1) ^ 2 := by nlinarith only [hq1_lo, hl0]
          have hsq_lt : (4096 * q 3) ^ 2 < (4096 * q 1) ^ 2 := by linarith
          have he3 : (4096 * q 3) ^ 2 = 16777216 * q 3 ^ 2 := by ring
          have he1 : (4096 * q 1) ^ 2 = 16777216 * q 1 ^ 2 := by ring
          have hsq' : (q 3) ^ 2 < (q 1) ^ 2 := by linarith
          nlinarith only [hsq', sq_abs (q 3), hq13.1, hq13.2.2.1]
        · have hl_cast : (lo2.natAbs : RR) = (lo2 : RR) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hpos)]
          have hsq2 : (16777216 - (minSq lo0 hi0 + minSq lo1 hi1 + minSq lo2 hi2) : ℕ) + 1 <= lo2.natAbs * lo2.natAbs := by
            simpa [add_assoc] using hlt
          have hle_s : (minSq lo0 hi0 + minSq lo1 hi1 + minSq lo2 hi2 : ℕ) <= 16777216 := by
            have : (minSq lo0 hi0 : RR) + minSq lo1 hi1 + minSq lo2 hi2 <= 16777216 := by linarith [hq3_sq, sq_nonneg (4096 * q 3)]
            exact_mod_cast this
          have hlt_r : (16777216 - ((minSq lo0 hi0 : RR) + minSq lo1 hi1 + minSq lo2 hi2)) + 1 <= (lo2 : RR) ^ 2 := by
            have hr' := show (((16777216 - (minSq lo0 hi0 + minSq lo1 hi1 + minSq lo2 hi2) + 1 : ℕ) : RR)) <= (lo2.natAbs * lo2.natAbs : ℕ) from by exact_mod_cast hsq2
            rw [Nat.cast_add, Nat.cast_sub hle_s, Nat.cast_mul, hl_cast] at hr'
            push_cast at hr' ⊢; linarith
          have hq2_lo : (lo2 : RR) <= 4096 * q 2 := by simpa [nonDomCoord] using hbox.2.2.1.1
          have hl0 : (0 : RR) <= lo2 := by exact_mod_cast le_of_lt hpos
          have hlo_sq : (lo2 : RR) ^ 2 <= (4096 * q 2) ^ 2 := by nlinarith only [hq2_lo, hl0]
          have hsq_lt : (4096 * q 3) ^ 2 < (4096 * q 2) ^ 2 := by linarith
          have he3 : (4096 * q 3) ^ 2 = 16777216 * q 3 ^ 2 := by ring
          have he2 : (4096 * q 2) ^ 2 = 16777216 * q 2 ^ 2 := by ring
          have hsq' : (q 3) ^ 2 < (q 2) ^ 2 := by linarith
          nlinarith only [hsq', sq_abs (q 3), hq13.2.1, hq13.2.2.2]
  | l dLo dHi j k =>
    exact checkT1Leaf_sound dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 j k q hqu hbox (by rcases hdom03 with rfl | rfl <;> omega) htree
  | s ax mid l r ihl ihr =>
    have ssi : ∀ {lo mid hi : ℤ}, (0 <= lo \/ hi <= 0) -> lo <= mid -> mid <= hi →
        (0 <= lo \/ mid <= 0) /\ (0 <= mid \/ hi <= 0) := fun h1 h2 h3 => by omega
    dsimp only [checkT1] at htree
    split_ifs at htree with hax0 hax1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨hlm, hmh⟩, hl⟩, hr⟩
      have hs := ssi hbox.1.2.2.1 hlm hmh
      rcases le_total (4096 * nonDomCoord dom 0 q) (mid : RR) with hle | hge
      · exact ihl lo0 mid lo1 hi1 lo2 hi2 ⟨⟨hbox.1.1, hle, hs.1, hlm⟩, hbox.2⟩ hl
      · exact ihr mid hi0 lo1 hi1 lo2 hi2 ⟨⟨hge, hbox.1.2.1, hs.2, hmh⟩, hbox.2⟩ hr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨hlm, hmh⟩, hl⟩, hr⟩
      have hs := ssi hbox.2.1.2.2.1 hlm hmh
      rcases le_total (4096 * nonDomCoord dom 1 q) (mid : RR) with hle | hge
      · exact ihl lo0 hi0 lo1 mid lo2 hi2 ⟨hbox.1, ⟨hbox.2.1.1, hle, hs.1, hlm⟩, hbox.2.2⟩ hl
      · exact ihr lo0 hi0 mid hi1 lo2 hi2 ⟨hbox.1, ⟨hge, hbox.2.1.2.1, hs.2, hmh⟩, hbox.2.2⟩ hr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨hlm, hmh⟩, hl⟩, hr⟩
      have hs := ssi hbox.2.2.1.2.2.1 hlm hmh
      rcases le_total (4096 * nonDomCoord dom 2 q) (mid : RR) with hle | hge
      · exact ihl lo0 hi0 lo1 hi1 lo2 mid ⟨hbox.1, hbox.2.1, ⟨hbox.2.2.1.1, hle, hs.1, hlm⟩, hbox.2.2.2⟩ hl
      · exact ihr lo0 hi0 lo1 hi1 mid hi2 ⟨hbox.1, hbox.2.1, ⟨hge, hbox.2.2.1.2.1, hs.2, hmh⟩, hbox.2.2.2⟩ hr
def V3N.toVec (v : V3N) : Fin 3 -> RR :=
  fun i => match i.1 with | 0 => (v.x : RR) | 1 => (v.y : RR) | _ => (v.z : RR)
def V3N.normSq (v : V3N) : ℕ := v.x * v.x + v.y * v.y + v.z * v.z
lemma V3N.normSq_eq (v : V3N) : v.toVec ⬝ᵥ v.toVec = (v.normSq : RR) := by
  simp only [dotProduct, Fin.sum_univ_three, V3N.toVec, V3N.normSq, Fin.val_zero, Fin.val_one]
  push_cast; ring
def inV3NCone (u0 u1 u2 : V3N) (u : Fin 3 -> RR) : Prop :=
  0 < u0.normSq /\ 0 < u1.normSq /\ 0 < u2.normSq ∧
  ∃ c0 c1 c2 : RR, 0 <= c0 /\ 0 <= c1 /\ 0 <= c2 ∧
    u = c0 • u0.toVec + c1 • u1.toVec + c2 • u2.toVec
lemma skew3_basis_sum (u : Fin 3 -> RR) :
    u 0 • skew3 (Pi.single 0 1) + u 1 • skew3 (Pi.single 1 1) + u 2 • skew3 (Pi.single 2 1) = skew3 u := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [skew3] <;> ring
private lemma pos_of_four_mul_pos {a b : RR} (h : 0 < 4 * a - 4 * b) : 0 < a - b := by linarith
private lemma pos_of_hi9_pos {a b : RR} (h : 0 < 200 * (4 * a) - 24117 / 305 - 200 * (4 * b)) : 0 < a - b := by linarith
private lemma pos_of_lag_pos {c a b : RR} (h : 0 < 12000 * a - c / 305 - 12000 * b) : c / (12000 * 305) < a - b := by linarith
lemma checkImLeaf_sound (jf kf : Fin 10) (_hne : jf ≠ kf) (u0 u1 u2 : V3N)
    (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ) (q z : Fin 4 -> RR)
    (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1) (hcone : inV3NCone u0 u1 u2 u)
    (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hflip : ∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q)
    (hchk : checkImLeaf jf.1 kf.1 u0 u1 u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      0 < SU_face jf ⬝ᵥ (skew3 u *ᵥ (Q_hom q *ᵥ yj)) - SU_face kf ⬝ᵥ (skew3 u *ᵥ (Q_hom q *ᵥ yk)) := by
  have hfl_sub : ∀ A B : PN21, ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q :=
    fun A B => by rw [PN21.quad_sub, hflip A, hflip B, PN21.quad_sub]; ring
  dsimp only [checkImLeaf] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨h_u0, h_u1⟩, h_u2⟩
  have hray : ∀ uv : V3N, 0 < uv.normSq →
      (let fj (v : ℕ) := flipPN s1 s2 s3 (PN21.lin3N uv.x uv.y uv.z (getImP jf.1 v 0) (getImP jf.1 v 1) (getImP jf.1 v 2))
       let fk (v : ℕ) := flipPN s1 s2 s3 (PN21.lin3N uv.x uv.y uv.z (getImP kf.1 v 0) (getImP kf.1 v 1) (getImP kf.1 v 2))
       run9PN (fj 0) (fj 1) (fj 2) (fk 0) (fk 1) (fk 2) q0 q1 q2 q3 r0 r1 r2 r3 = true) →
      ∀ yj yk : Fin 3 -> RR,
        WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
        WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
        0 < SU_face jf ⬝ᵥ (skew3 uv.toVec *ᵥ (Q_hom q *ᵥ yj)) -
            SU_face kf ⬝ᵥ (skew3 uv.toVec *ᵥ (Q_hom q *ᵥ yk)) := by
    intro uv _ hrun yj yk hyj hyk
    have ap : ∀ f : Fin 10, ∀ v : Fin 3,
        (PN21.lin3N uv.x uv.y uv.z (getImP f.1 v.1 0) (getImP f.1 v.1 1) (getImP f.1 v.1 2)).Approxes q
          (4 * (SU_face f ⬝ᵥ (skew3 uv.toVec *ᵥ (Q_hom q *ᵥ F_vec f v)))) := fun f v => by
      have ha := approx_lin3N uv.x uv.y uv.z
        (approx_imP f v 0 q hqu) (approx_imP f v 1 q hqu) (approx_imP f v 2 q hqu)
      have heq : (uv.x : RR) * (4 * (SU_face f ⬝ᵥ (skew3 (Pi.single 0 1) *ᵥ (Q_hom q *ᵥ F_vec f v)))) +
          (uv.y : RR) * (4 * (SU_face f ⬝ᵥ (skew3 (Pi.single 1 1) *ᵥ (Q_hom q *ᵥ F_vec f v)))) +
          (uv.z : RR) * (4 * (SU_face f ⬝ᵥ (skew3 (Pi.single 2 1) *ᵥ (Q_hom q *ᵥ F_vec f v)))) =
          4 * (SU_face f ⬝ᵥ (skew3 uv.toVec *ᵥ (Q_hom q *ᵥ F_vec f v))) := by
        have hs3 : skew3 uv.toVec = (uv.x : RR) • skew3 (Pi.single 0 1) +
            (uv.y : RR) • skew3 (Pi.single 1 1) + (uv.z : RR) • skew3 (Pi.single 2 1) := by
          simpa only [V3N.toVec, Fin.val_zero, Fin.val_one] using (skew3_basis_sum uv.toVec).symm
        rw [hs3, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rwa [heq] at ha
    have h9 := run9PN_convex_pos hz hr0 hr1 hr2 hr3 hfl_sub (ap jf 0) (ap jf 1) (ap jf 2) (ap kf 0) (ap kf 1) (ap kf 2) hrun
    rcases convexHull_F_vec_combo jf yj hyj with ⟨a0, a1, a2, ha0, ha1, ha2, has, rfl⟩
    rcases convexHull_F_vec_combo kf yk hyk with ⟨b0, b1, b2, hb0, hb1, hb2, hbs, rfl⟩
    have hcb := convex_bilinear_pos ha0 ha1 ha2 hb0 hb1 hb2 has hbs (c := (0 : RR))
      (f := fun v => SU_face jf ⬝ᵥ (skew3 uv.toVec *ᵥ (Q_hom q *ᵥ F_vec jf v)))
      (g := fun v => SU_face kf ⬝ᵥ (skew3 uv.toVec *ᵥ (Q_hom q *ᵥ F_vec kf v))) (fun vj vk => by
        fin_cases vj <;> fin_cases vk
        · exact pos_of_four_mul_pos h9.1
        · exact pos_of_four_mul_pos h9.2.1
        · exact pos_of_four_mul_pos h9.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.2.2)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at hcb ⊢
    exact hcb
  rcases hcone with ⟨hn0, hn1, hn2, c0, c1, c2, hc0, hc1, hc2, rfl⟩
  have hr_0 := hray u0 hn0 h_u0
  have hr_1 := hray u1 hn1 h_u1
  have hr_2 := hray u2 hn2 h_u2
  intro yj yk hyj hyk
  have p0 := hr_0 yj yk hyj hyk
  have p1 := hr_1 yj yk hyj hyk
  have p2 := hr_2 yj yk hyj hyk
  have hc_pos : 0 < c0 \/ 0 < c1 \/ 0 < c2 := by
    by_contra! hle
    have h0 : c0 = 0 := le_antisymm hle.1 hc0
    have h1 : c1 = 0 := le_antisymm hle.2.1 hc1
    have h2 : c2 = 0 := le_antisymm hle.2.2 hc2
    simp [h0, h1, h2] at hu
  have hsk : skew3 (c0 • u0.toVec + c1 • u1.toVec + c2 • u2.toVec) =
      c0 • skew3 u0.toVec + c1 • skew3 u1.toVec + c2 • skew3 u2.toVec := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [skew3] <;> ring
  rw [hsk]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have heq :
      ((c0 * (SU_face jf ⬝ᵥ (skew3 u0.toVec *ᵥ (Q_hom q *ᵥ yj))) +
        c1 * (SU_face jf ⬝ᵥ (skew3 u1.toVec *ᵥ (Q_hom q *ᵥ yj))) +
        c2 * (SU_face jf ⬝ᵥ (skew3 u2.toVec *ᵥ (Q_hom q *ᵥ yj)))) -
       (c0 * (SU_face kf ⬝ᵥ (skew3 u0.toVec *ᵥ (Q_hom q *ᵥ yk))) +
        c1 * (SU_face kf ⬝ᵥ (skew3 u1.toVec *ᵥ (Q_hom q *ᵥ yk))) +
        c2 * (SU_face kf ⬝ᵥ (skew3 u2.toVec *ᵥ (Q_hom q *ᵥ yk))))) =
      c0 * (SU_face jf ⬝ᵥ (skew3 u0.toVec *ᵥ (Q_hom q *ᵥ yj)) - SU_face kf ⬝ᵥ (skew3 u0.toVec *ᵥ (Q_hom q *ᵥ yk))) +
      c1 * (SU_face jf ⬝ᵥ (skew3 u1.toVec *ᵥ (Q_hom q *ᵥ yj)) - SU_face kf ⬝ᵥ (skew3 u1.toVec *ᵥ (Q_hom q *ᵥ yk))) +
      c2 * (SU_face jf ⬝ᵥ (skew3 u2.toVec *ᵥ (Q_hom q *ᵥ yj)) - SU_face kf ⬝ᵥ (skew3 u2.toVec *ᵥ (Q_hom q *ᵥ yk))) := by ring
  rw [heq]
  rcases hc_pos with h0 | h1 | h2 <;> nlinarith
lemma checkReHi9_sound (jf kf : Fin 10) (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ)
    (q z : Fin 4 -> RR) (hqu : q ⬝ᵥ q = 1) (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hflip : ∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q)
    (hchk : checkReHi9 jf.1 kf.1 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      0 < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk) := by
  have hfl_sub : ∀ A B : PN21, ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q :=
    fun A B => by rw [PN21.quad_sub, hflip A, hflip B, PN21.quad_sub]; ring
  dsimp only [checkReHi9] at hchk
  have apj := fun v : Fin 3 => approx_shiftDiagNeg 24117 hqu (approx_scaleN 200 (approx_reP jf v q hqu))
  have apk := fun v : Fin 3 => approx_scaleN 200 (approx_reP kf v q hqu)
  have h9 := run9PN_convex_pos hz hr0 hr1 hr2 hr3 hfl_sub (apj 0) (apj 1) (apj 2) (apk 0) (apk 1) (apk 2) hchk
  intro yj yk hyj hyk
  rcases convexHull_F_vec_combo jf yj hyj with ⟨a0, a1, a2, ha0, ha1, ha2, has, rfl⟩
  rcases convexHull_F_vec_combo kf yk hyk with ⟨b0, b1, b2, hb0, hb1, hb2, hbs, rfl⟩
  have hcb := convex_bilinear_pos ha0 ha1 ha2 hb0 hb1 hb2 has hbs (c := (0 : RR))
    (f := fun v => SU_face jf ⬝ᵥ (Q_hom q *ᵥ F_vec jf v))
    (g := fun v => SU_face kf ⬝ᵥ (Q_hom q *ᵥ F_vec kf v)) (fun vj vk => by
      fin_cases vj <;> fin_cases vk
      · exact pos_of_hi9_pos h9.1
      · exact pos_of_hi9_pos h9.2.1
      · exact pos_of_hi9_pos h9.2.2.1
      · exact pos_of_hi9_pos h9.2.2.2.1
      · exact pos_of_hi9_pos h9.2.2.2.2.1
      · exact pos_of_hi9_pos h9.2.2.2.2.2.1
      · exact pos_of_hi9_pos h9.2.2.2.2.2.2.1
      · exact pos_of_hi9_pos h9.2.2.2.2.2.2.2.1
      · exact pos_of_hi9_pos h9.2.2.2.2.2.2.2.2)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at hcb ⊢
  exact hcb
noncomputable def B_single (f : Fin 10) (q : Fin 4 -> RR) (y d1 d2 : Fin 3 -> RR) : RR :=
  (d1 ⬝ᵥ d2) * (SU_face f ⬝ᵥ (Q_hom q *ᵥ y)) - (SU_face f ⬝ᵥ d1) * (d2 ⬝ᵥ (Q_hom q *ᵥ y))
noncomputable def B_form (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk d1 d2 : Fin 3 -> RR) : RR :=
  (d1 ⬝ᵥ d2) * (SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk)) -
  ((SU_face jf ⬝ᵥ d1) * (d2 ⬝ᵥ (Q_hom q *ᵥ yj)) - (SU_face kf ⬝ᵥ d1) * (d2 ⬝ᵥ (Q_hom q *ᵥ yk)))
lemma B_form_eq_sub (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk d1 d2 : Fin 3 -> RR) :
    B_form jf kf q yj yk d1 d2 = B_single jf q yj d1 d2 - B_single kf q yk d1 d2 := by
  simp only [B_form, B_single]; ring
lemma B_single_convex (f : Fin 10) (q : Fin 4 -> RR) (y0 y1 y2 d1 d2 : Fin 3 -> RR) (a0 a1 a2 : RR) :
    B_single f q (a0 • y0 + a1 • y1 + a2 • y2) d1 d2 =
      a0 * B_single f q y0 d1 d2 + a1 * B_single f q y1 d1 d2 + a2 * B_single f q y2 d1 d2 := by
  simp only [B_single, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring
lemma B_form_smul_left (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk : Fin 3 -> RR) (r : RR) (d1 d2 : Fin 3 -> RR) :
    B_form jf kf q yj yk (r • d1) d2 = r * B_form jf kf q yj yk d1 d2 := by
  simp only [B_form, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
lemma B_form_smul_right (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk : Fin 3 -> RR) (r : RR) (d1 d2 : Fin 3 -> RR) :
    B_form jf kf q yj yk d1 (r • d2) = r * B_form jf kf q yj yk d1 d2 := by
  simp only [B_form, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
lemma B_form_add_left (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk a b d2 : Fin 3 -> RR) :
    B_form jf kf q yj yk (a + b) d2 = B_form jf kf q yj yk a d2 + B_form jf kf q yj yk b d2 := by
  simp only [B_form, add_dotProduct, dotProduct_add]; ring
lemma B_form_add_right (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk d1 a b : Fin 3 -> RR) :
    B_form jf kf q yj yk d1 (a + b) = B_form jf kf q yj yk d1 a + B_form jf kf q yj yk d1 b := by
  simp only [B_form, add_dotProduct, dotProduct_add]; ring
lemma B_form_sub_left (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk a b d2 : Fin 3 -> RR) :
    B_form jf kf q yj yk (a - b) d2 = B_form jf kf q yj yk a d2 - B_form jf kf q yj yk b d2 := by
  simp only [B_form, sub_dotProduct, dotProduct_sub]; ring
lemma B_form_sub_right (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk d1 a b : Fin 3 -> RR) :
    B_form jf kf q yj yk d1 (a - b) = B_form jf kf q yj yk d1 a - B_form jf kf q yj yk d1 b := by
  simp only [B_form, sub_dotProduct, dotProduct_sub]; ring
lemma B_form_zero_diag (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk : Fin 3 -> RR) :
    B_form jf kf q yj yk 0 0 = 0 := by
  simp only [B_form, zero_dotProduct, dotProduct_zero]; ring
lemma B_form_expand3 (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk u0 u1 u2 : Fin 3 -> RR) (c0 c1 c2 : RR) :
    let u := c0 • u0 + c1 • u1 + c2 • u2
    B_form jf kf q yj yk u u =
      c0 ^ 2 * B_form jf kf q yj yk u0 u0 +
      c1 ^ 2 * B_form jf kf q yj yk u1 u1 +
      c2 ^ 2 * B_form jf kf q yj yk u2 u2 +
      c0 * c1 * (B_form jf kf q yj yk u0 u1 + B_form jf kf q yj yk u1 u0) +
      c0 * c2 * (B_form jf kf q yj yk u0 u2 + B_form jf kf q yj yk u2 u0) +
      c1 * c2 * (B_form jf kf q yj yk u1 u2 + B_form jf kf q yj yk u2 u1) := by
  simp only [B_form_add_left, B_form_add_right, B_form_smul_left, B_form_smul_right]
  ring
lemma B_form_lag_identity (jf kf : Fin 10) (q : Fin 4 -> RR) (yj yk v0 v1 v2 : Fin 3 -> RR) (w0 w1 w2 : RR) :
    (w0 + w1 + w2) * (w0 * B_form jf kf q yj yk v0 v0 + w1 * B_form jf kf q yj yk v1 v1 + w2 * B_form jf kf q yj yk v2 v2) -
      B_form jf kf q yj yk (w0 • v0 + w1 • v1 + w2 • v2) (w0 • v0 + w1 • v1 + w2 • v2) =
    w0 * w1 * B_form jf kf q yj yk (v0 - v1) (v0 - v1) +
    w0 * w2 * B_form jf kf q yj yk (v0 - v2) (v0 - v2) +
    w1 * w2 * B_form jf kf q yj yk (v1 - v2) (v1 - v2) := by
  rw [B_form_expand3]
  simp only [B_form_sub_left, B_form_sub_right]
  ring
lemma Q_hom_orth (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) : (Q_hom q)ᵀ * Q_hom q = 1 := by
  simp only [dotProduct, Fin.sum_univ_four] at hq
  ext r c; fin_cases r <;> fin_cases c <;>
  · simp [Q_hom, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    try (linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + 1) * hq)
    try ring
lemma B_form_bound (jf kf : Fin 10) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1)
    (yj yk d : Fin 3 -> RR)
    (hyj : WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)))
    (hyk : WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf))) :
    |B_form jf kf q yj yk d d| <= (d ⬝ᵥ d) * (8039 / 1220) := by
  by_cases hd0 : d ⬝ᵥ d = 0
  · have hz : d = 0 := dot_self_eq_zero d hd0
    rw [hz, B_form_zero_diag]; simp
  · have hdpos : 0 < d ⬝ᵥ d := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)) (Ne.symm hd0)
    let n := Real.sqrt (d ⬝ᵥ d)
    have hn2 : n ^ 2 = d ⬝ᵥ d := Real.sq_sqrt (le_of_lt hdpos)
    have hn_pos : 0 < n := Real.sqrt_pos.mpr hdpos
    have hn_ne : n ≠ 0 := ne_of_gt hn_pos
    let e : Fin 3 -> RR := n⁻¹ • d
    have heu : e ⬝ᵥ e = 1 := by
      simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hn2]; field_simp [hn_ne]
    have hde : d = n • e := by ext c; simp [e]; field_simp [hn_ne]
    have hscale : B_form jf kf q yj yk d d = (d ⬝ᵥ d) * B_form jf kf q yj yk e e := by
      conv_lhs => rw [hde, B_form_smul_left, B_form_smul_right]
      rw [← mul_assoc, ← sq, hn2]
    have hQ := Q_hom_orth q hq
    have hQnorm : ∀ y : Fin 3 -> RR, (Q_hom q *ᵥ y) ⬝ᵥ (Q_hom q *ᵥ y) = y ⬝ᵥ y := fun y => by
      rw [dot_mulVec_mulVec, hQ, Matrix.one_mulVec]
    have hunit : ∀ f : Fin 10, ∀ y : Fin 3 -> RR,
        WithLp.toLp 2 y ∈ convexHull RR (Set.range (F_point f)) →
        |SU_face f ⬝ᵥ ((Q_hom q *ᵥ y) - (e ⬝ᵥ (Q_hom q *ᵥ y)) • e)| <= 8039 / 2440 := fun f y hy => by
      let w := Q_hom q *ᵥ y
      let p := w - (e ⬝ᵥ w) • e
      have hp_le : p ⬝ᵥ p <= 2 + (1 + Real.sqrt 5) / 2 := by
        have hpeq : p ⬝ᵥ p = w ⬝ᵥ w - (e ⬝ᵥ w) ^ 2 := by
          simp only [p, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, heu]
          rw [dotProduct_comm w e]; ring
        have hwle : w ⬝ᵥ w <= 2 + (1 + Real.sqrt 5) / 2 := by
          dsimp only [w]; rw [hQnorm]; exact convexHull_norm_le f y hy
        nlinarith [sq_nonneg (e ⬝ᵥ w)]
      have hcs := dot_le_sqrt_norm (SU_face f) p
      rw [SU_norm_sq] at hcs
      have hs5 : Real.sqrt 5 < 223607 / 100000 := by
        have : (Real.sqrt 5) ^ 2 < (223607 / 100000 : RR) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      have hsq : (SU_face f ⬝ᵥ p) ^ 2 <= (8039 / 2440 : RR) ^ 2 := by linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
    have hBe : B_form jf kf q yj yk e e =
        SU_face jf ⬝ᵥ ((Q_hom q *ᵥ yj) - (e ⬝ᵥ (Q_hom q *ᵥ yj)) • e) -
        SU_face kf ⬝ᵥ ((Q_hom q *ᵥ yk) - (e ⬝ᵥ (Q_hom q *ᵥ yk)) • e) := by
      simp only [B_form, heu, one_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have hj := hunit jf yj hyj
    have hk := hunit kf yk hyk
    have hBe_abs : |B_form jf kf q yj yk e e| <= 8039 / 1220 := by
      rw [hBe]; rw [abs_le] at hj hk ⊢; constructor <;> linarith
    rw [hscale, abs_mul, abs_of_pos hdpos]
    exact mul_le_mul_of_nonneg_left hBe_abs (le_of_lt hdpos)
lemma approx_evalN_nab (f : Fin 10) (v : Fin 3) (u : V3N) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (let t0 := PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 0 0) (getNabP f.1 v.1 0 1) (getNabP f.1 v.1 0 2)
     let t1 := PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 1 0) (getNabP f.1 v.1 1 1) (getNabP f.1 v.1 1 2)
     let t2 := PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 2 0) (getNabP f.1 v.1 2 1) (getNabP f.1 v.1 2 2)
     PN21.lin3N u.x u.y u.z t0 t1 t2).Approxes q
      (4 * ((SU_face f ⬝ᵥ u.toVec) * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) := by
  have ht : ∀ a : Fin 3,
      (PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 a.1 0) (getNabP f.1 v.1 a.1 1) (getNabP f.1 v.1 a.1 2)).Approxes q
        (4 * (SU_face f a * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) := fun a => by
    have ha := approx_lin3N u.x u.y u.z
      (approx_nabP f v a 0 q hq) (approx_nabP f v a 1 q hq) (approx_nabP f v a 2 q hq)
    have heq : (u.x : RR) * (4 * (SU_face f a * (Q_hom q *ᵥ F_vec f v) 0)) +
        (u.y : RR) * (4 * (SU_face f a * (Q_hom q *ᵥ F_vec f v) 1)) +
        (u.z : RR) * (4 * (SU_face f a * (Q_hom q *ᵥ F_vec f v) 2)) =
        4 * (SU_face f a * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) := by
      simp only [dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one]; ring
    rwa [heq] at ha
  have hall := approx_lin3N u.x u.y u.z (ht 0) (ht 1) (ht 2)
  have heq : (u.x : RR) * (4 * (SU_face f 0 * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) +
      (u.y : RR) * (4 * (SU_face f 1 * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) +
      (u.z : RR) * (4 * (SU_face f 2 * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) =
      4 * ((SU_face f ⬝ᵥ u.toVec) * (u.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) := by
    simp only [dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one]; ring
  rwa [heq] at hall
lemma approx_evalN_cross (f : Fin 10) (v : Fin 3) (ua ub : V3N) (q : Fin 4 -> RR) (hq : q ⬝ᵥ q = 1) :
    (let tb := (PN21.lin3N ub.x ub.y ub.z (getNabP f.1 v.1 0 0) (getNabP f.1 v.1 0 1) (getNabP f.1 v.1 0 2),
                PN21.lin3N ub.x ub.y ub.z (getNabP f.1 v.1 1 0) (getNabP f.1 v.1 1 1) (getNabP f.1 v.1 1 2),
                PN21.lin3N ub.x ub.y ub.z (getNabP f.1 v.1 2 0) (getNabP f.1 v.1 2 1) (getNabP f.1 v.1 2 2))
     PN21.lin3N ua.x ua.y ua.z tb.1 tb.2.1 tb.2.2).Approxes q
      (4 * ((SU_face f ⬝ᵥ ua.toVec) * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) := by
  have ht : ∀ a : Fin 3,
      (PN21.lin3N ub.x ub.y ub.z (getNabP f.1 v.1 a.1 0) (getNabP f.1 v.1 a.1 1) (getNabP f.1 v.1 a.1 2)).Approxes q
        (4 * (SU_face f a * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) := fun a => by
    have ha := approx_lin3N ub.x ub.y ub.z
      (approx_nabP f v a 0 q hq) (approx_nabP f v a 1 q hq) (approx_nabP f v a 2 q hq)
    have heq : (ub.x : RR) * (4 * (SU_face f a * (Q_hom q *ᵥ F_vec f v) 0)) +
        (ub.y : RR) * (4 * (SU_face f a * (Q_hom q *ᵥ F_vec f v) 1)) +
        (ub.z : RR) * (4 * (SU_face f a * (Q_hom q *ᵥ F_vec f v) 2)) =
        4 * (SU_face f a * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) := by
      simp only [dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one]; ring
    rwa [heq] at ha
  have hall := approx_lin3N ua.x ua.y ua.z (ht 0) (ht 1) (ht 2)
  have heq : (ua.x : RR) * (4 * (SU_face f 0 * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) +
      (ua.y : RR) * (4 * (SU_face f 1 * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) +
      (ua.z : RR) * (4 * (SU_face f 2 * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) =
      4 * ((SU_face f ⬝ᵥ ua.toVec) * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) := by
    simp only [dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one]; ring
  rwa [heq] at hall
lemma checkLagLeaf_sound (jf kf : Fin 10) (_hne : jf ≠ kf) (e2n : ℕ) (u0 u1 u2 : V3N)
    (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ) (q z : Fin 4 -> RR)
    (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1) (hcone : inV3NCone u0 u1 u2 u)
    (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hflip : ∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q)
    (hchk : checkLagLeaf jf.1 kf.1 e2n u0 u1 u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      (0 < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk)) ∧
      (0 < B_form jf kf q yj yk u u) := by
  have hfl_sub : ∀ A B : PN21, ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q :=
    fun A B => by rw [PN21.quad_sub, hflip A, hflip B, PN21.quad_sub]; ring
  dsimp only [checkLagLeaf] at hchk
  split_ifs at hchk with hnot
  have hpre : (Nat.ble e2n 2000 &&
      (let okPair := fun a b : V3N =>
        let n2a := Nat.add (Nat.mul a.x a.x) (Nat.add (Nat.mul a.y a.y) (Nat.mul a.z a.z))
        let n2b := Nat.add (Nat.mul b.x b.x) (Nat.add (Nat.mul b.y b.y) (Nat.mul b.z b.z))
        let dab := Nat.add (Nat.mul a.x b.x) (Nat.add (Nat.mul a.y b.y) (Nat.mul a.z b.z))
        let c := Nat.sub 2000 e2n
        Nat.ble (Nat.mul (Nat.mul c c) (Nat.mul n2a n2b)) (Nat.mul (Nat.mul 2000 dab) (Nat.mul 2000 dab))
       okPair u0 u1 && okPair u0 u2 && okPair u1 u2)) = true := by simpa [Bool.and_assoc] using hnot
  simp only [Bool.and_assoc, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, nat_mul_eq, nat_sub_eq] at hpre
  simp only [Bool.and_eq_true] at hchk
  rcases hpre with ⟨he2n, hok01, hok02, hok12⟩
  rcases hchk with ⟨⟨⟨hu0_chk, hu1_chk⟩, hu2_chk⟩, hrehi⟩
  have hre := checkReHi9_sound jf kf s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z hqu hz hr0 hr1 hr2 hr3 hflip hrehi
  have hdiag : ∀ uv : V3N, 0 < uv.normSq →
      checkLagDiag jf.1 kf.1 e2n uv s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 = true →
      ∀ yj yk : Fin 3 -> RR,
        WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
        WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
        ((e2n : RR) * 8039 / (12000 * 305)) <
          B_form jf kf q yj yk ((Real.sqrt (uv.normSq : RR))⁻¹ • uv.toVec) ((Real.sqrt (uv.normSq : RR))⁻¹ • uv.toVec) := by
    intro uv huv hrun yj yk hyj hyk
    dsimp only [checkLagDiag] at hrun
    have hn2_eq : Nat.add (Nat.mul uv.x uv.x) (Nat.add (Nat.mul uv.y uv.y) (Nat.mul uv.z uv.z)) = uv.normSq := by
      simp [V3N.normSq, nat_add_eq, nat_mul_eq, Nat.add_assoc]
    have ap_diff : ∀ (f : Fin 10) (v : Fin 3),
        (((getReP f.1 v.1).scaleN uv.normSq).sub
          (let t0 := PN21.lin3N uv.x uv.y uv.z (getNabP f.1 v.1 0 0) (getNabP f.1 v.1 0 1) (getNabP f.1 v.1 0 2)
           let t1 := PN21.lin3N uv.x uv.y uv.z (getNabP f.1 v.1 1 0) (getNabP f.1 v.1 1 1) (getNabP f.1 v.1 1 2)
           let t2 := PN21.lin3N uv.x uv.y uv.z (getNabP f.1 v.1 2 0) (getNabP f.1 v.1 2 1) (getNabP f.1 v.1 2 2)
           PN21.lin3N uv.x uv.y uv.z t0 t1 t2)).scaleN 3000 |>.Approxes q
          (12000 * B_single f q (F_vec f v) uv.toVec uv.toVec) := fun f v => by
      have ha := approx_scaleN 3000 (approx_sub (approx_scaleN uv.normSq (approx_reP f v q hqu))
        (approx_evalN_nab f v uv q hqu))
      have heq : (3000 : RR) * ((uv.normSq : RR) * (4 * (SU_face f ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) -
          4 * ((SU_face f ⬝ᵥ uv.toVec) * (uv.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) =
          12000 * B_single f q (F_vec f v) uv.toVec uv.toVec := by
        simp only [B_single, V3N.normSq_eq]; ring
      push_cast at ha
      rwa [heq] at ha
    have apj := fun v : Fin 3 => approx_shiftDiagNeg (e2n * uv.normSq * 8039) hqu (ap_diff jf v)
    have apk := fun v : Fin 3 => ap_diff kf v
    rw [hn2_eq] at hrun
    have h9 := run9PN_convex_pos hz hr0 hr1 hr2 hr3 hfl_sub (apj 0) (apj 1) (apj 2) (apk 0) (apk 1) (apk 2) hrun
    rcases convexHull_F_vec_combo jf yj hyj with ⟨a0, a1, a2, ha0, ha1, ha2, has, rfl⟩
    rcases convexHull_F_vec_combo kf yk hyk with ⟨b0, b1, b2, hb0, hb1, hb2, hbs, rfl⟩
    have hcb := convex_bilinear_pos ha0 ha1 ha2 hb0 hb1 hb2 has hbs
      (c := ((e2n * uv.normSq * 8039 : ℕ) : RR) / (12000 * 305))
      (f := fun v => B_single jf q (F_vec jf v) uv.toVec uv.toVec)
      (g := fun v => B_single kf q (F_vec kf v) uv.toVec uv.toVec) (fun vj vk => by
        fin_cases vj <;> fin_cases vk
        · exact pos_of_lag_pos h9.1
        · exact pos_of_lag_pos h9.2.1
        · exact pos_of_lag_pos h9.2.2.1
        · exact pos_of_lag_pos h9.2.2.2.1
        · exact pos_of_lag_pos h9.2.2.2.2.1
        · exact pos_of_lag_pos h9.2.2.2.2.2.1
        · exact pos_of_lag_pos h9.2.2.2.2.2.2.1
        · exact pos_of_lag_pos h9.2.2.2.2.2.2.2.1
        · exact pos_of_lag_pos h9.2.2.2.2.2.2.2.2)
    rw [← B_single_convex, ← B_single_convex, ← B_form_eq_sub] at hcb
    have hn_pos : (0 : RR) < uv.normSq := Nat.cast_pos.mpr huv
    have hmul_inv : (Real.sqrt (uv.normSq : RR))⁻¹ * (Real.sqrt (uv.normSq : RR))⁻¹ = (uv.normSq : RR)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hn_pos)]
    rw [B_form_smul_left, B_form_smul_right, ← mul_assoc, hmul_inv]
    rw [mul_comm ((uv.normSq : RR)⁻¹), ← div_eq_mul_inv, lt_div_iff₀ hn_pos]
    push_cast at hcb
    linarith only [hcb]
  have hdist : ∀ a b : V3N, 0 < a.normSq -> 0 < b.normSq →
      let n2a := a.x * a.x + (a.y * a.y + a.z * a.z)
      let n2b := b.x * b.x + (b.y * b.y + b.z * b.z)
      let dab := a.x * b.x + (a.y * b.y + a.z * b.z)
      (2000 - e2n) * (2000 - e2n) * (n2a * n2b) <= 2000 * dab * (2000 * dab) →
      (((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec - (Real.sqrt (b.normSq : RR))⁻¹ • b.toVec) ⬝ᵥ
       ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec - (Real.sqrt (b.normSq : RR))⁻¹ • b.toVec)) <= (e2n : RR) / 1000 := by
    intro a b ha hb n2a n2b dab hok
    have har : (0 : RR) < a.normSq := Nat.cast_pos.mpr ha
    have hbr : (0 : RR) < b.normSq := Nat.cast_pos.mpr hb
    have hsa : 0 < Real.sqrt (a.normSq : RR) := Real.sqrt_pos.mpr har
    have hsb : 0 < Real.sqrt (b.normSq : RR) := Real.sqrt_pos.mpr hbr
    have hsa2 : Real.sqrt (a.normSq : RR) ^ 2 = (a.normSq : RR) := Real.sq_sqrt (le_of_lt har)
    have hsb2 : Real.sqrt (b.normSq : RR) ^ 2 = (b.normSq : RR) := Real.sq_sqrt (le_of_lt hbr)
    have hcast : ((2000 - (e2n : RR)) ^ 2) * ((a.normSq : RR) * (b.normSq : RR)) ≤
        (2000 * (a.toVec ⬝ᵥ b.toVec)) ^ 2 := by
      have hr := show (((((2000 - e2n) * (2000 - e2n) * (n2a * n2b) : ℕ) : RR)) <= ((2000 * dab * (2000 * dab) : ℕ) : RR))
        from by exact_mod_cast hok
      have hn2a : (n2a : RR) = (a.normSq : RR) := by simp [n2a, V3N.normSq]; ring
      have hn2b : (n2b : RR) = (b.normSq : RR) := by simp [n2b, V3N.normSq]; ring
      have hd_eq : (dab : RR) = a.toVec ⬝ᵥ b.toVec := by
        simp only [dab, dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one]; push_cast; ring
      have hsub : ((2000 - e2n : ℕ) : RR) = 2000 - (e2n : RR) := by rw [Nat.cast_sub he2n]; norm_num
      simp only [Nat.cast_mul] at hr
      rw [hsub, hn2a, hn2b, hd_eq] at hr
      push_cast at hr
      linarith
    have hdab_nn : 0 <= a.toVec ⬝ᵥ b.toVec := by
      simp only [dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one]; positivity
    have hc_nn : 0 <= 2000 - (e2n : RR) := by
      have : (e2n : RR) <= 2000 := by exact_mod_cast he2n
      linarith
    have hprod_sq : ((2000 - (e2n : RR)) * (Real.sqrt (a.normSq : RR) * Real.sqrt (b.normSq : RR))) ^ 2 ≤
        (2000 * (a.toVec ⬝ᵥ b.toVec)) ^ 2 := by
      calc ((2000 - (e2n : RR)) * (Real.sqrt (a.normSq : RR) * Real.sqrt (b.normSq : RR))) ^ 2
          = (2000 - (e2n : RR)) ^ 2 * ((Real.sqrt (a.normSq : RR) ^ 2) * (Real.sqrt (b.normSq : RR) ^ 2)) := by ring
        _ = (2000 - (e2n : RR)) ^ 2 * ((a.normSq : RR) * (b.normSq : RR)) := by rw [hsa2, hsb2]
        _ <= (2000 * (a.toVec ⬝ᵥ b.toVec)) ^ 2 := hcast
    have hlin : (2000 - (e2n : RR)) * (Real.sqrt (a.normSq : RR) * Real.sqrt (b.normSq : RR)) ≤
        2000 * (a.toVec ⬝ᵥ b.toVec) :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hprod_sq
    have hva : ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec) ⬝ᵥ ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec) = 1 := by
      have hmul : (Real.sqrt (a.normSq : RR))⁻¹ * (Real.sqrt (a.normSq : RR))⁻¹ = (a.normSq : RR)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt har)]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [V3N.normSq_eq, ← mul_assoc, hmul, inv_mul_cancel₀ (ne_of_gt har)]
    have hvb : ((Real.sqrt (b.normSq : RR))⁻¹ • b.toVec) ⬝ᵥ ((Real.sqrt (b.normSq : RR))⁻¹ • b.toVec) = 1 := by
      have hmul : (Real.sqrt (b.normSq : RR))⁻¹ * (Real.sqrt (b.normSq : RR))⁻¹ = (b.normSq : RR)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hbr)]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [V3N.normSq_eq, ← mul_assoc, hmul, inv_mul_cancel₀ (ne_of_gt hbr)]
    have hvab : 1 - (e2n : RR) / 2000 ≤
        ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec) ⬝ᵥ ((Real.sqrt (b.normSq : RR))⁻¹ • b.toVec) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsab : 0 < Real.sqrt (a.normSq : RR) * Real.sqrt (b.normSq : RR) := mul_pos hsa hsb
      have : (2000 - (e2n : RR)) / 2000 <= (a.toVec ⬝ᵥ b.toVec) / (Real.sqrt (a.normSq : RR) * Real.sqrt (b.normSq : RR)) := by
        rw [div_le_div_iff₀ (by norm_num) hsab]; linarith
      calc 1 - (e2n : RR) / 2000 = (2000 - (e2n : RR)) / 2000 := by ring
        _ <= (a.toVec ⬝ᵥ b.toVec) / (Real.sqrt (a.normSq : RR) * Real.sqrt (b.normSq : RR)) := this
        _ = (Real.sqrt (a.normSq : RR))⁻¹ * ((Real.sqrt (b.normSq : RR))⁻¹ * (a.toVec ⬝ᵥ b.toVec)) := by
          field_simp [ne_of_gt hsa, ne_of_gt hsb]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hva, hvb,
      dotProduct_comm ((Real.sqrt (b.normSq : RR))⁻¹ • b.toVec) ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec)]
    linarith
  rcases hcone with ⟨hn0, hn1, hn2, c0, c1, c2, hc0, hc1, hc2, rfl⟩
  let v0 : Fin 3 -> RR := (Real.sqrt (u0.normSq : RR))⁻¹ • u0.toVec
  let v1 : Fin 3 -> RR := (Real.sqrt (u1.normSq : RR))⁻¹ • u1.toVec
  let v2 : Fin 3 -> RR := (Real.sqrt (u2.normSq : RR))⁻¹ • u2.toVec
  let w0 : RR := c0 * Real.sqrt (u0.normSq : RR)
  let w1 : RR := c1 * Real.sqrt (u1.normSq : RR)
  let w2 : RR := c2 * Real.sqrt (u2.normSq : RR)
  have hw0 : 0 <= w0 := mul_nonneg hc0 (Real.sqrt_nonneg _)
  have hw1 : 0 <= w1 := mul_nonneg hc1 (Real.sqrt_nonneg _)
  have hw2 : 0 <= w2 := mul_nonneg hc2 (Real.sqrt_nonneg _)
  have hu_eq : c0 • u0.toVec + c1 • u1.toVec + c2 • u2.toVec = w0 • v0 + w1 • v1 + w2 • v2 := by
    have h0 : u0.toVec = Real.sqrt (u0.normSq : RR) • v0 := by
      dsimp only [v0]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0))), one_smul]
    have h1 : u1.toVec = Real.sqrt (u1.normSq : RR) • v1 := by
      dsimp only [v1]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))), one_smul]
    have h2 : u2.toVec = Real.sqrt (u2.normSq : RR) • v2 := by
      dsimp only [v2]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn2))), one_smul]
    conv_lhs => rw [h0, h1, h2]
    simp only [smul_smul]; rfl
  have hv_unit : ∀ a : V3N, 0 < a.normSq →
      ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec) ⬝ᵥ ((Real.sqrt (a.normSq : RR))⁻¹ • a.toVec) = 1 := fun a ha => by
    have har : (0 : RR) < a.normSq := Nat.cast_pos.mpr ha
    have hmul : (Real.sqrt (a.normSq : RR))⁻¹ * (Real.sqrt (a.normSq : RR))⁻¹ = (a.normSq : RR)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt har)]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [V3N.normSq_eq, ← mul_assoc, hmul, inv_mul_cancel₀ (ne_of_gt har)]
  have hv01_le : v0 ⬝ᵥ v1 <= 1 := by
    have := dot_le_sqrt_norm v0 v1
    rw [hv_unit u0 hn0, hv_unit u1 hn1, mul_one] at this
    exact (abs_le_of_sq_le_sq' (by linarith only [this] : (v0 ⬝ᵥ v1) ^ 2 <= (1 : RR) ^ 2) (by norm_num)).2
  have hv02_le : v0 ⬝ᵥ v2 <= 1 := by
    have := dot_le_sqrt_norm v0 v2
    rw [hv_unit u0 hn0, hv_unit u2 hn2, mul_one] at this
    exact (abs_le_of_sq_le_sq' (by linarith only [this] : (v0 ⬝ᵥ v2) ^ 2 <= (1 : RR) ^ 2) (by norm_num)).2
  have hv12_le : v1 ⬝ᵥ v2 <= 1 := by
    have := dot_le_sqrt_norm v1 v2
    rw [hv_unit u1 hn1, hv_unit u2 hn2, mul_one] at this
    exact (abs_le_of_sq_le_sq' (by linarith only [this] : (v1 ⬝ᵥ v2) ^ 2 <= (1 : RR) ^ 2) (by norm_num)).2
  have hS_sq : 1 <= (w0 + w1 + w2) ^ 2 := by
    rw [hu_eq] at hu
    have hexp : (w0 • v0 + w1 • v1 + w2 • v2) ⬝ᵥ (w0 • v0 + w1 • v1 + w2 • v2) =
        w0 ^ 2 * (v0 ⬝ᵥ v0) + w1 ^ 2 * (v1 ⬝ᵥ v1) + w2 ^ 2 * (v2 ⬝ᵥ v2) +
        2 * w0 * w1 * (v0 ⬝ᵥ v1) + 2 * w0 * w2 * (v0 ⬝ᵥ v2) + 2 * w1 * w2 * (v1 ⬝ᵥ v2) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm v1 v0, dotProduct_comm v2 v0, dotProduct_comm v2 v1]; ring
    rw [hu, hv_unit u0 hn0, hv_unit u1 hn1, hv_unit u2 hn2] at hexp
    nlinarith only [hexp, mul_nonneg hw0 hw1, mul_nonneg hw0 hw2, mul_nonneg hw1 hw2, hv01_le, hv02_le, hv12_le]
  have hS1 : 1 <= w0 + w1 + w2 :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith only [hw0, hw1, hw2]) (by linarith only [hS_sq])
  have h3prod : 3 * (w0 * w1 + w0 * w2 + w1 * w2) <= (w0 + w1 + w2) ^ 2 := by
    nlinarith only [sq_nonneg (w0 - w1), sq_nonneg (w0 - w2), sq_nonneg (w1 - w2)]
  have hd01 := hdist u0 u1 hn0 hn1 hok01
  have hd02 := hdist u0 u2 hn0 hn2 hok02
  have hd12 := hdist u1 u2 hn1 hn2 hok12
  intro yj yk hyj hyk
  refine ⟨hre yj yk hyj hyk, ?_⟩
  have hb0 := hdiag u0 hn0 hu0_chk yj yk hyj hyk
  have hb1 := hdiag u1 hn1 hu1_chk yj yk hyj hyk
  have hb2 := hdiag u2 hn2 hu2_chk yj yk hyj hyk
  have hid := B_form_lag_identity jf kf q yj yk v0 v1 v2 w0 w1 w2
  have herr01 : |B_form jf kf q yj yk (v0 - v1) (v0 - v1)| <= ((e2n : RR) / 1000) * (8039 / 1220) :=
    le_trans (B_form_bound jf kf q hqu yj yk (v0 - v1) hyj hyk) (mul_le_mul_of_nonneg_right hd01 (by norm_num))
  have herr02 : |B_form jf kf q yj yk (v0 - v2) (v0 - v2)| <= ((e2n : RR) / 1000) * (8039 / 1220) :=
    le_trans (B_form_bound jf kf q hqu yj yk (v0 - v2) hyj hyk) (mul_le_mul_of_nonneg_right hd02 (by norm_num))
  have herr12 : |B_form jf kf q yj yk (v1 - v2) (v1 - v2)| <= ((e2n : RR) / 1000) * (8039 / 1220) :=
    le_trans (B_form_bound jf kf q hqu yj yk (v1 - v2) hyj hyk) (mul_le_mul_of_nonneg_right hd12 (by norm_num))
  have hsum_gt : (w0 + w1 + w2) ^ 2 * ((e2n : RR) * 8039 / (12000 * 305)) <
      (w0 + w1 + w2) * (w0 * B_form jf kf q yj yk v0 v0 + w1 * B_form jf kf q yj yk v1 v1 + w2 * B_form jf kf q yj yk v2 v2) := by
    have hlin : (w0 + w1 + w2) * ((e2n : RR) * 8039 / (12000 * 305)) <
        w0 * B_form jf kf q yj yk v0 v0 + w1 * B_form jf kf q yj yk v1 v1 + w2 * B_form jf kf q yj yk v2 v2 := by
      have hw_pos : 0 < w0 \/ 0 < w1 \/ 0 < w2 := by by_contra! h; linarith only [h.1, h.2.1, h.2.2, hS1]
      rcases hw_pos with h0 | h1 | h2
      · have a0 := mul_lt_mul_of_pos_left hb0 h0
        have a1 := mul_le_mul_of_nonneg_left (le_of_lt hb1) hw1
        have a2 := mul_le_mul_of_nonneg_left (le_of_lt hb2) hw2
        linarith only [a0, a1, a2]
      · have a0 := mul_le_mul_of_nonneg_left (le_of_lt hb0) hw0
        have a1 := mul_lt_mul_of_pos_left hb1 h1
        have a2 := mul_le_mul_of_nonneg_left (le_of_lt hb2) hw2
        linarith only [a0, a1, a2]
      · have a0 := mul_le_mul_of_nonneg_left (le_of_lt hb0) hw0
        have a1 := mul_le_mul_of_nonneg_left (le_of_lt hb1) hw1
        have a2 := mul_lt_mul_of_pos_left hb2 h2
        linarith only [a0, a1, a2]
    have hS_pos : 0 < w0 + w1 + w2 := by linarith only [hS1]
    have hm := mul_lt_mul_of_pos_left hlin hS_pos
    linarith only [hm]
  have herr_le :
      w0 * w1 * B_form jf kf q yj yk (v0 - v1) (v0 - v1) +
      w0 * w2 * B_form jf kf q yj yk (v0 - v2) (v0 - v2) +
      w1 * w2 * B_form jf kf q yj yk (v1 - v2) (v1 - v2) ≤
      (w0 + w1 + w2) ^ 2 * ((e2n : RR) * 8039 / (12000 * 305)) := by
    have h01 := (abs_le.mp herr01).2
    have h02 := (abs_le.mp herr02).2
    have h12 := (abs_le.mp herr12).2
    have m01 := mul_le_mul_of_nonneg_left h01 (mul_nonneg hw0 hw1)
    have m02 := mul_le_mul_of_nonneg_left h02 (mul_nonneg hw0 hw2)
    have m12 := mul_le_mul_of_nonneg_left h12 (mul_nonneg hw1 hw2)
    have he2nn : (0 : RR) <= e2n := Nat.cast_nonneg _
    have hs3 : (w0 * w1 + w0 * w2 + w1 * w2) * (((e2n : RR) / 1000) * (8039 / 1220)) ≤
        ((w0 + w1 + w2) ^ 2 / 3) * (((e2n : RR) / 1000) * (8039 / 1220)) :=
      mul_le_mul_of_nonneg_right (by linarith only [h3prod]) (by positivity)
    linarith only [m01, m02, m12, hs3]
  rw [hu_eq]
  linarith only [hid, hsum_gt, herr_le]
lemma checkRecLeaf_sound (jf kf : Fin 10) (_hne : jf ≠ kf) (u0 u1 u2 : V3N)
    (s1 s2 s3 : Bool) (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ) (q z : Fin 4 -> RR)
    (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1) (hcone : inV3NCone u0 u1 u2 u)
    (hz : z ⬝ᵥ z = 67108864)
    (hr0 : |z 0 - (q0 : RR)| <= (r0 : RR)) (hr1 : |z 1 - (q1 : RR)| <= (r1 : RR))
    (hr2 : |z 2 - (q2 : RR)| <= (r2 : RR)) (hr3 : |z 3 - (q3 : RR)| <= (r3 : RR))
    (hflip : ∀ M : PN21, (flipPN s1 s2 s3 M).quad z = 67108864 * M.quad q)
    (hchk : checkRecLeaf jf.1 kf.1 u0 u1 u2 s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 = true) :
    ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      (0 < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk)) ∧
      (0 < B_form jf kf q yj yk u u) := by
  have hfl_sub : ∀ A B : PN21, ((flipPN s1 s2 s3 A).sub (flipPN s1 s2 s3 B)).quad z = 67108864 * (A.sub B).quad q :=
    fun A B => by rw [PN21.quad_sub, hflip A, hflip B, PN21.quad_sub]; ring
  dsimp only [checkRecLeaf] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hc01⟩, hc02⟩, hc12⟩, hrehi⟩
  have hre := checkReHi9_sound jf kf s1 s2 s3 q0 q1 q2 q3 r0 r1 r2 r3 q z hqu hz hr0 hr1 hr2 hr3 hflip hrehi
  have hdiag : ∀ uv : V3N,
      (let n2 := Nat.add (Nat.mul uv.x uv.x) (Nat.add (Nat.mul uv.y uv.y) (Nat.mul uv.z uv.z))
       let mkTb (f v : ℕ) :=
         (PN21.lin3N uv.x uv.y uv.z (getNabP f v 0 0) (getNabP f v 0 1) (getNabP f v 0 2),
          PN21.lin3N uv.x uv.y uv.z (getNabP f v 1 0) (getNabP f v 1 1) (getNabP f v 1 2),
          PN21.lin3N uv.x uv.y uv.z (getNabP f v 2 0) (getNabP f v 2 1) (getNabP f v 2 2))
       let tj0 := mkTb jf.1 0; let tj1 := mkTb jf.1 1; let tj2 := mkTb jf.1 2
       let tk0 := mkTb kf.1 0; let tk1 := mkTb kf.1 1; let tk2 := mkTb kf.1 2
       let fj0 := flipPN s1 s2 s3 (((getReP jf.1 0).scaleN n2).sub (PN21.lin3N uv.x uv.y uv.z tj0.1 tj0.2.1 tj0.2.2))
       let fj1 := flipPN s1 s2 s3 (((getReP jf.1 1).scaleN n2).sub (PN21.lin3N uv.x uv.y uv.z tj1.1 tj1.2.1 tj1.2.2))
       let fj2 := flipPN s1 s2 s3 (((getReP jf.1 2).scaleN n2).sub (PN21.lin3N uv.x uv.y uv.z tj2.1 tj2.2.1 tj2.2.2))
       let fk0 := flipPN s1 s2 s3 (((getReP kf.1 0).scaleN n2).sub (PN21.lin3N uv.x uv.y uv.z tk0.1 tk0.2.1 tk0.2.2))
       let fk1 := flipPN s1 s2 s3 (((getReP kf.1 1).scaleN n2).sub (PN21.lin3N uv.x uv.y uv.z tk1.1 tk1.2.1 tk1.2.2))
       let fk2 := flipPN s1 s2 s3 (((getReP kf.1 2).scaleN n2).sub (PN21.lin3N uv.x uv.y uv.z tk2.1 tk2.2.1 tk2.2.2))
       run9PN fj0 fj1 fj2 fk0 fk1 fk2 q0 q1 q2 q3 r0 r1 r2 r3 = true) →
      ∀ yj yk : Fin 3 -> RR,
        WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
        WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
        0 < B_form jf kf q yj yk uv.toVec uv.toVec := by
    intro uv hrun yj yk hyj hyk
    have ap : ∀ (f : Fin 10) (v : Fin 3),
        (((getReP f.1 v.1).scaleN (Nat.add (Nat.mul uv.x uv.x) (Nat.add (Nat.mul uv.y uv.y) (Nat.mul uv.z uv.z)))).sub
          (PN21.lin3N uv.x uv.y uv.z
            (PN21.lin3N uv.x uv.y uv.z (getNabP f.1 v.1 0 0) (getNabP f.1 v.1 0 1) (getNabP f.1 v.1 0 2))
            (PN21.lin3N uv.x uv.y uv.z (getNabP f.1 v.1 1 0) (getNabP f.1 v.1 1 1) (getNabP f.1 v.1 1 2))
            (PN21.lin3N uv.x uv.y uv.z (getNabP f.1 v.1 2 0) (getNabP f.1 v.1 2 1) (getNabP f.1 v.1 2 2)))).Approxes q
          (4 * B_single f q (F_vec f v) uv.toVec uv.toVec) := fun f v => by
      have hn2_eq : Nat.add (Nat.mul uv.x uv.x) (Nat.add (Nat.mul uv.y uv.y) (Nat.mul uv.z uv.z)) = uv.normSq := by
        simp [V3N.normSq, nat_add_eq, nat_mul_eq, Nat.add_assoc]
      have ha := approx_sub (approx_scaleN uv.normSq (approx_reP f v q hqu)) (approx_evalN_nab f v uv q hqu)
      have heq : (uv.normSq : RR) * (4 * (SU_face f ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) -
          4 * ((SU_face f ⬝ᵥ uv.toVec) * (uv.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) =
          4 * B_single f q (F_vec f v) uv.toVec uv.toVec := by
        simp only [B_single, V3N.normSq_eq]; ring
      rw [hn2_eq]
      exact (heq ▸ ha)
    have h9 := run9PN_convex_pos hz hr0 hr1 hr2 hr3 hfl_sub (ap jf 0) (ap jf 1) (ap jf 2) (ap kf 0) (ap kf 1) (ap kf 2) hrun
    rcases convexHull_F_vec_combo jf yj hyj with ⟨a0, a1, a2, ha0, ha1, ha2, has, rfl⟩
    rcases convexHull_F_vec_combo kf yk hyk with ⟨b0, b1, b2, hb0, hb1, hb2, hbs, rfl⟩
    have hcb := convex_bilinear_pos ha0 ha1 ha2 hb0 hb1 hb2 has hbs (c := (0 : RR))
      (f := fun v => B_single jf q (F_vec jf v) uv.toVec uv.toVec)
      (g := fun v => B_single kf q (F_vec kf v) uv.toVec uv.toVec) (fun vj vk => by
        fin_cases vj <;> fin_cases vk
        · exact pos_of_four_mul_pos h9.1
        · exact pos_of_four_mul_pos h9.2.1
        · exact pos_of_four_mul_pos h9.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.2.2)
    rw [← B_single_convex, ← B_single_convex, ← B_form_eq_sub] at hcb
    exact hcb
  have hcross : ∀ ua ub : V3N,
      (let d2 := Nat.mul 2 (Nat.add (Nat.mul ua.x ub.x) (Nat.add (Nat.mul ua.y ub.y) (Nat.mul ua.z ub.z)))
       let mkTb (f v : ℕ) (u : V3N) :=
         (PN21.lin3N u.x u.y u.z (getNabP f v 0 0) (getNabP f v 0 1) (getNabP f v 0 2),
          PN21.lin3N u.x u.y u.z (getNabP f v 1 0) (getNabP f v 1 1) (getNabP f v 1 2),
          PN21.lin3N u.x u.y u.z (getNabP f v 2 0) (getNabP f v 2 1) (getNabP f v 2 2))
       let mkC (rj : PN21) (ta tb : PN21 × PN21 × PN21) :=
         flipPN s1 s2 s3 ((rj.scaleN d2).sub ((PN21.lin3N ua.x ua.y ua.z tb.1 tb.2.1 tb.2.2).add (PN21.lin3N ub.x ub.y ub.z ta.1 ta.2.1 ta.2.2)))
       run9PN (mkC (getReP jf.1 0) (mkTb jf.1 0 ua) (mkTb jf.1 0 ub))
              (mkC (getReP jf.1 1) (mkTb jf.1 1 ua) (mkTb jf.1 1 ub))
              (mkC (getReP jf.1 2) (mkTb jf.1 2 ua) (mkTb jf.1 2 ub))
              (mkC (getReP kf.1 0) (mkTb kf.1 0 ua) (mkTb kf.1 0 ub))
              (mkC (getReP kf.1 1) (mkTb kf.1 1 ua) (mkTb kf.1 1 ub))
              (mkC (getReP kf.1 2) (mkTb kf.1 2 ua) (mkTb kf.1 2 ub)) q0 q1 q2 q3 r0 r1 r2 r3 = true) →
      ∀ yj yk : Fin 3 -> RR,
        WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
        WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
        0 < B_form jf kf q yj yk ua.toVec ub.toVec + B_form jf kf q yj yk ub.toVec ua.toVec := by
    intro ua ub hrun yj yk hyj hyk
    have ap : ∀ (f : Fin 10) (v : Fin 3),
        let d2 := Nat.mul 2 (Nat.add (Nat.mul ua.x ub.x) (Nat.add (Nat.mul ua.y ub.y) (Nat.mul ua.z ub.z)))
        let mkTb (u : V3N) :=
          (PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 0 0) (getNabP f.1 v.1 0 1) (getNabP f.1 v.1 0 2),
           PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 1 0) (getNabP f.1 v.1 1 1) (getNabP f.1 v.1 1 2),
           PN21.lin3N u.x u.y u.z (getNabP f.1 v.1 2 0) (getNabP f.1 v.1 2 1) (getNabP f.1 v.1 2 2))
        let ta := mkTb ua; let tb := mkTb ub
        (((getReP f.1 v.1).scaleN d2).sub
          ((PN21.lin3N ua.x ua.y ua.z tb.1 tb.2.1 tb.2.2).add (PN21.lin3N ub.x ub.y ub.z ta.1 ta.2.1 ta.2.2))).Approxes q
          (4 * (B_single f q (F_vec f v) ua.toVec ub.toVec + B_single f q (F_vec f v) ub.toVec ua.toVec)) := fun f v => by
      have ha := approx_sub
        (approx_scaleN (Nat.mul 2 (Nat.add (Nat.mul ua.x ub.x) (Nat.add (Nat.mul ua.y ub.y) (Nat.mul ua.z ub.z)))) (approx_reP f v q hqu))
        (approx_add (approx_evalN_cross f v ua ub q hqu) (approx_evalN_cross f v ub ua q hqu))
      have heq : ((Nat.mul 2 (Nat.add (Nat.mul ua.x ub.x) (Nat.add (Nat.mul ua.y ub.y) (Nat.mul ua.z ub.z))) : ℕ) : RR) *
          (4 * (SU_face f ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) -
          (4 * ((SU_face f ⬝ᵥ ua.toVec) * (ub.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v))) +
           4 * ((SU_face f ⬝ᵥ ub.toVec) * (ua.toVec ⬝ᵥ (Q_hom q *ᵥ F_vec f v)))) =
          4 * (B_single f q (F_vec f v) ua.toVec ub.toVec + B_single f q (F_vec f v) ub.toVec ua.toVec) := by
        simp only [B_single, dotProduct, Fin.sum_univ_three, V3N.toVec, Fin.val_zero, Fin.val_one, nat_add_eq, nat_mul_eq]
        push_cast; ring
      rwa [heq] at ha
    have h9 := run9PN_convex_pos hz hr0 hr1 hr2 hr3 hfl_sub (ap jf 0) (ap jf 1) (ap jf 2) (ap kf 0) (ap kf 1) (ap kf 2) hrun
    rcases convexHull_F_vec_combo jf yj hyj with ⟨a0, a1, a2, ha0, ha1, ha2, has, rfl⟩
    rcases convexHull_F_vec_combo kf yk hyk with ⟨b0, b1, b2, hb0, hb1, hb2, hbs, rfl⟩
    have hcb := convex_bilinear_pos ha0 ha1 ha2 hb0 hb1 hb2 has hbs (c := (0 : RR))
      (f := fun v => B_single jf q (F_vec jf v) ua.toVec ub.toVec + B_single jf q (F_vec jf v) ub.toVec ua.toVec)
      (g := fun v => B_single kf q (F_vec kf v) ua.toVec ub.toVec + B_single kf q (F_vec kf v) ub.toVec ua.toVec)
      (fun vj vk => by
        fin_cases vj <;> fin_cases vk
        · exact pos_of_four_mul_pos h9.1
        · exact pos_of_four_mul_pos h9.2.1
        · exact pos_of_four_mul_pos h9.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.2.1
        · exact pos_of_four_mul_pos h9.2.2.2.2.2.2.2.2)
    have heq :
        ((a0 * (B_single jf q (F_vec jf 0) ua.toVec ub.toVec + B_single jf q (F_vec jf 0) ub.toVec ua.toVec) +
          a1 * (B_single jf q (F_vec jf 1) ua.toVec ub.toVec + B_single jf q (F_vec jf 1) ub.toVec ua.toVec) +
          a2 * (B_single jf q (F_vec jf 2) ua.toVec ub.toVec + B_single jf q (F_vec jf 2) ub.toVec ua.toVec)) -
         (b0 * (B_single kf q (F_vec kf 0) ua.toVec ub.toVec + B_single kf q (F_vec kf 0) ub.toVec ua.toVec) +
          b1 * (B_single kf q (F_vec kf 1) ua.toVec ub.toVec + B_single kf q (F_vec kf 1) ub.toVec ua.toVec) +
          b2 * (B_single kf q (F_vec kf 2) ua.toVec ub.toVec + B_single kf q (F_vec kf 2) ub.toVec ua.toVec))) =
        B_form jf kf q (a0 • F_vec jf 0 + a1 • F_vec jf 1 + a2 • F_vec jf 2)
                       (b0 • F_vec kf 0 + b1 • F_vec kf 1 + b2 • F_vec kf 2) ua.toVec ub.toVec +
        B_form jf kf q (a0 • F_vec jf 0 + a1 • F_vec jf 1 + a2 • F_vec jf 2)
                       (b0 • F_vec kf 0 + b1 • F_vec kf 1 + b2 • F_vec kf 2) ub.toVec ua.toVec := by
      rw [B_form_eq_sub, B_form_eq_sub, B_single_convex, B_single_convex, B_single_convex, B_single_convex]
      ring
    rwa [heq] at hcb
  rcases hcone with ⟨_, _, _, c0, c1, c2, hc0, hc1, hc2, rfl⟩
  have p00 := hdiag u0 hd0
  have p11 := hdiag u1 hd1
  have p22 := hdiag u2 hd2
  have p01 := hcross u0 u1 hc01
  have p02 := hcross u0 u2 hc02
  have p12 := hcross u1 u2 hc12
  have hc_pos : 0 < c0 \/ 0 < c1 \/ 0 < c2 := by
    by_contra! hle
    have h0 : c0 = 0 := le_antisymm hle.1 hc0
    have h1 : c1 = 0 := le_antisymm hle.2.1 hc1
    have h2 : c2 = 0 := le_antisymm hle.2.2 hc2
    simp [h0, h1, h2] at hu
  intro yj yk hyj hyk
  refine ⟨hre yj yk hyj hyk, ?_⟩
  rw [B_form_expand3]
  have a00 := p00 yj yk hyj hyk
  have a11 := p11 yj yk hyj hyk
  have a22 := p22 yj yk hyj hyk
  have a01 := p01 yj yk hyj hyk
  have a02 := p02 yj yk hyj hyk
  have a12 := p12 yj yk hyj hyk
  rcases hc_pos with h0 | h1 | h2
  · linarith only [mul_pos (sq_pos_of_pos h0) a00, mul_nonneg (sq_nonneg c1) (le_of_lt a11),
      mul_nonneg (sq_nonneg c2) (le_of_lt a22), mul_nonneg (mul_nonneg hc0 hc1) (le_of_lt a01),
      mul_nonneg (mul_nonneg hc0 hc2) (le_of_lt a02), mul_nonneg (mul_nonneg hc1 hc2) (le_of_lt a12)]
  · linarith only [mul_nonneg (sq_nonneg c0) (le_of_lt a00), mul_pos (sq_pos_of_pos h1) a11,
      mul_nonneg (sq_nonneg c2) (le_of_lt a22), mul_nonneg (mul_nonneg hc0 hc1) (le_of_lt a01),
      mul_nonneg (mul_nonneg hc0 hc2) (le_of_lt a02), mul_nonneg (mul_nonneg hc1 hc2) (le_of_lt a12)]
  · linarith only [mul_nonneg (sq_nonneg c0) (le_of_lt a00), mul_nonneg (sq_nonneg c1) (le_of_lt a11),
      mul_pos (sq_pos_of_pos h2) a22, mul_nonneg (mul_nonneg hc0 hc1) (le_of_lt a01),
      mul_nonneg (mul_nonneg hc0 hc2) (le_of_lt a02), mul_nonneg (mul_nonneg hc1 hc2) (le_of_lt a12)]
lemma splitU_cone_pair (a b m : V3N) (ha : 0 < a.normSq) (_hb : 0 < b.normSq)
    (gm k1 k2 : ℕ) (hgm : 1 <= gm) (hk1 : 1 <= k1) (hk2 : 1 <= k2)
    (hx : gm * m.x = k1 * a.x + k2 * b.x)
    (hy : gm * m.y = k1 * a.y + k2 * b.y)
    (hz : gm * m.z = k1 * a.z + k2 * b.z)
    (ca cb : RR) (hca : 0 <= ca) (hcb : 0 <= cb) :
    0 < m.normSq ∧
    ((∃ x y : RR, 0 <= x /\ 0 <= y /\ ca • a.toVec + cb • b.toVec = x • a.toVec + y • m.toVec) ∨
     (∃ x y : RR, 0 <= x /\ 0 <= y /\ ca • a.toVec + cb • b.toVec = x • m.toVec + y • b.toVec)) := by
  have hm_pos : 0 < m.normSq := by
    by_contra! hm0
    dsimp only [V3N.normSq] at hm0
    have hm0' : m.x * m.x + m.y * m.y + m.z * m.z = 0 := Nat.eq_zero_of_le_zero hm0
    have hmx : m.x = 0 := (Nat.mul_eq_zero.mp (by omega : m.x * m.x = 0)).elim id id
    have hmy : m.y = 0 := (Nat.mul_eq_zero.mp (by omega : m.y * m.y = 0)).elim id id
    have hmz : m.z = 0 := (Nat.mul_eq_zero.mp (by omega : m.z * m.z = 0)).elim id id
    rw [hmx] at hx; rw [hmy] at hy; rw [hmz] at hz
    have hax : a.x = 0 := (Nat.mul_eq_zero.mp (by omega : k1 * a.x = 0)).resolve_left (by omega)
    have hay : a.y = 0 := (Nat.mul_eq_zero.mp (by omega : k1 * a.y = 0)).resolve_left (by omega)
    have haz : a.z = 0 := (Nat.mul_eq_zero.mp (by omega : k1 * a.z = 0)).resolve_left (by omega)
    dsimp only [V3N.normSq] at ha
    rw [hax, hay, haz] at ha
    omega
  refine ⟨hm_pos, ?_⟩
  have hm_vec : (gm : RR) • m.toVec = (k1 : RR) • a.toVec + (k2 : RR) • b.toVec := by
    ext i; fin_cases i <;> simp only [V3N.toVec, Fin.val_zero, Fin.val_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    · exact_mod_cast hx
    · exact_mod_cast hy
    · exact_mod_cast hz
  have hk1_pos : (0 : RR) < k1 := Nat.cast_pos.mpr hk1
  have hk2_pos : (0 : RR) < k2 := Nat.cast_pos.mpr hk2
  have hgm_nn : (0 : RR) <= gm := Nat.cast_nonneg gm
  rcases le_total ((k1 : RR) * cb) ((k2 : RR) * ca) with hle | hge
  · refine Or.inl ⟨ca - ((k1 : RR) / k2) * cb, ((gm : RR) / k2) * cb, ?_, by positivity, ?_⟩
    · rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hk2_pos]; linarith
    · ext i
      have hmi := congrFun hm_vec i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hmi ⊢
      have hk2ne : (k2 : RR) ≠ 0 := ne_of_gt hk2_pos
      calc ca * a.toVec i + cb * b.toVec i
          = (ca - (k1 : RR) / k2 * cb) * a.toVec i + cb / k2 * (k1 * a.toVec i + k2 * b.toVec i) := by
            field_simp [hk2ne]; ring
        _ = (ca - (k1 : RR) / k2 * cb) * a.toVec i + cb / k2 * (gm * m.toVec i) := by rw [← hmi]
        _ = (ca - (k1 : RR) / k2 * cb) * a.toVec i + ((gm : RR) / k2 * cb) * m.toVec i := by ring
  · refine Or.inr ⟨((gm : RR) / k1) * ca, cb - ((k2 : RR) / k1) * ca, by positivity, ?_, ?_⟩
    · rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hk1_pos]; linarith
    · ext i
      have hmi := congrFun hm_vec i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hmi ⊢
      have hk1ne : (k1 : RR) ≠ 0 := ne_of_gt hk1_pos
      calc ca * a.toVec i + cb * b.toVec i
          = ca / k1 * (k1 * a.toVec i + k2 * b.toVec i) + (cb - (k2 : RR) / k1 * ca) * b.toVec i := by
            field_simp [hk1ne]; ring
        _ = ca / k1 * (gm * m.toVec i) + (cb - (k2 : RR) / k1 * ca) * b.toVec i := by rw [← hmi]
        _ = ((gm : RR) / k1 * ca) * m.toVec i + (cb - (k2 : RR) / k1 * ca) * b.toVec i := by ring
lemma checkT2_sound (dom : ℕ) (dp : Bool) (lo0 hi0 lo1 hi1 lo2 hi2 : ℤ) (u0 u1 u2 : V3N) (tree : T2Tree)
    (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (hbox : inIntBox dom dp lo0 hi0 lo1 hi1 lo2 hi2 q) (hdom4 : dom < 4)
    (hcone : inV3NCone u0 u1 u2 u)
    (htree : checkT2 dom dp lo0 hi0 lo1 hi1 lo2 hi2 u0 u1 u2 tree = true) :
    ∃ jf kf : Fin 10, jf ≠ kf /\ ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      (0 < SU_face jf ⬝ᵥ (skew3 u *ᵥ (Q_hom q *ᵥ yj)) - SU_face kf ⬝ᵥ (skew3 u *ᵥ (Q_hom q *ᵥ yk))) ∨
      (0 < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk) ∧
       0 < B_form jf kf q yj yk u u) := by
  induction tree generalizing lo0 hi0 lo1 hi1 lo2 hi2 u0 u1 u2 with
  | e =>
    dsimp only [checkT2] at htree
    rw [Nat.ble_eq] at htree
    simp only [nat_add_eq, nat_mul_eq] at htree
    rcases min_max_sq_bounds lo0 hi0 (4096 * nonDomCoord dom 0 q) hbox.1.1 hbox.1.2.1 with ⟨hs0_lo, _⟩
    rcases min_max_sq_bounds lo1 hi1 (4096 * nonDomCoord dom 1 q) hbox.2.1.1 hbox.2.1.2.1 with ⟨hs1_lo, _⟩
    rcases min_max_sq_bounds lo2 hi2 (4096 * nonDomCoord dom 2 q) hbox.2.2.1.1 hbox.2.2.1.2.1 with ⟨hs2_lo, _⟩
    have hsum4 : (4096 * domCoord dom q) ^ 2 +
        ((4096 * nonDomCoord dom 0 q) ^ 2 + (4096 * nonDomCoord dom 1 q) ^ 2 + (4096 * nonDomCoord dom 2 q) ^ 2) = 16777216 := by
      simp only [dotProduct, Fin.sum_univ_four] at hqu
      interval_cases dom <;> simp only [domCoord, nonDomCoord] <;> linear_combination 16777216 * hqu
    have hrad_r : (50331649 : RR) <= 4 * ((minSq lo0 hi0 : RR) + (minSq lo1 hi1 : RR) + (minSq lo2 hi2 : RR)) := by
      have h : ((50331649 : ℕ) : RR) <= (((4 * (minSq lo0 hi0 + (minSq lo1 hi1 + minSq lo2 hi2)) : ℕ) : RR)) :=
        Nat.cast_le.mpr htree
      push_cast at h; linarith
    have hdom_sq : (4194304 : RR) <= (4096 * domCoord dom q) ^ 2 := by
      have h1 : (2048 : RR) <= |4096 * domCoord dom q| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : RR) <= 4096)]; linarith [hbox.2.2.2.2]
      nlinarith [sq_abs (4096 * domCoord dom q)]
    linarith
  | i dLo dHi j k =>
    dsimp only [checkT2] at htree
    by_cases hpre : checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)
    · rw [if_neg (by simp [hpre])] at htree
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hpre
      rcases hpre with ⟨⟨⟨hclamp, hj9⟩, hk9⟩, hne⟩
      let jf : Fin 10 := ⟨j, by omega⟩
      let kf : Fin 10 := ⟨k, by omega⟩
      have hjkf : jf ≠ kf := by
        intro h; have hv := congrArg Fin.val h; dsimp [jf, kf] at hv; rw [hv] at hne; simp at hne
      rcases mkQR_PN_sound dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 q hqu hbox hdom4 hclamp with
        ⟨z, hz, hr0, hr1, hr2, hr3, hflip⟩
      refine ⟨jf, kf, hjkf, fun yj yk hyj hyk => Or.inl ?_⟩
      exact checkImLeaf_sound jf kf hjkf u0 u1 u2 _ _ _ _ _ _ _ _ _ _ _ q z u hqu hu hcone hz hr0 hr1 hr2 hr3 hflip htree yj yk hyj hyk
    · simp [hpre] at htree
  | g dLo dHi e2n j k =>
    dsimp only [checkT2] at htree
    by_cases hpre : checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)
    · rw [if_neg (by simp [hpre])] at htree
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hpre
      rcases hpre with ⟨⟨⟨hclamp, hj9⟩, hk9⟩, hne⟩
      let jf : Fin 10 := ⟨j, by omega⟩
      let kf : Fin 10 := ⟨k, by omega⟩
      have hjkf : jf ≠ kf := by
        intro h; have hv := congrArg Fin.val h; dsimp [jf, kf] at hv; rw [hv] at hne; simp at hne
      rcases mkQR_PN_sound dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 q hqu hbox hdom4 hclamp with
        ⟨z, hz, hr0, hr1, hr2, hr3, hflip⟩
      refine ⟨jf, kf, hjkf, fun yj yk hyj hyk => Or.inr ?_⟩
      exact checkLagLeaf_sound jf kf hjkf e2n u0 u1 u2 _ _ _ _ _ _ _ _ _ _ _ q z u hqu hu hcone hz hr0 hr1 hr2 hr3 hflip htree yj yk hyj hyk
    · simp [hpre] at htree
  | r dLo dHi j k =>
    dsimp only [checkT2] at htree
    by_cases hpre : checkClamp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 && Nat.ble j 9 && Nat.ble k 9 && !(Nat.beq j k)
    · rw [if_neg (by simp [hpre])] at htree
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hpre
      rcases hpre with ⟨⟨⟨hclamp, hj9⟩, hk9⟩, hne⟩
      let jf : Fin 10 := ⟨j, by omega⟩
      let kf : Fin 10 := ⟨k, by omega⟩
      have hjkf : jf ≠ kf := by
        intro h; have hv := congrArg Fin.val h; dsimp [jf, kf] at hv; rw [hv] at hne; simp at hne
      rcases mkQR_PN_sound dom dp dLo dHi lo0 hi0 lo1 hi1 lo2 hi2 q hqu hbox hdom4 hclamp with
        ⟨z, hz, hr0, hr1, hr2, hr3, hflip⟩
      refine ⟨jf, kf, hjkf, fun yj yk hyj hyk => Or.inr ?_⟩
      exact checkRecLeaf_sound jf kf hjkf u0 u1 u2 _ _ _ _ _ _ _ _ _ _ _ q z u hqu hu hcone hz hr0 hr1 hr2 hr3 hflip htree yj yk hyj hyk
    · simp [hpre] at htree
  | q ax mid l r ihl ihr =>
    have ssi : ∀ {lo mid hi : ℤ}, (0 <= lo \/ hi <= 0) -> lo <= mid -> mid <= hi →
        (0 <= lo \/ mid <= 0) /\ (0 <= mid \/ hi <= 0) := fun h1 h2 h3 => by omega
    dsimp only [checkT2] at htree
    split_ifs at htree with hax0 hax1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨hlm, hmh⟩, hl⟩, hr⟩
      have hs := ssi hbox.1.2.2.1 hlm hmh
      rcases le_total (4096 * nonDomCoord dom 0 q) (mid : RR) with hle | hge
      · exact ihl lo0 mid lo1 hi1 lo2 hi2 u0 u1 u2 ⟨⟨hbox.1.1, hle, hs.1, hlm⟩, hbox.2⟩ hcone hl
      · exact ihr mid hi0 lo1 hi1 lo2 hi2 u0 u1 u2 ⟨⟨hge, hbox.1.2.1, hs.2, hmh⟩, hbox.2⟩ hcone hr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨hlm, hmh⟩, hl⟩, hr⟩
      have hs := ssi hbox.2.1.2.2.1 hlm hmh
      rcases le_total (4096 * nonDomCoord dom 1 q) (mid : RR) with hle | hge
      · exact ihl lo0 hi0 lo1 mid lo2 hi2 u0 u1 u2 ⟨hbox.1, ⟨hbox.2.1.1, hle, hs.1, hlm⟩, hbox.2.2⟩ hcone hl
      · exact ihr lo0 hi0 mid hi1 lo2 hi2 u0 u1 u2 ⟨hbox.1, ⟨hge, hbox.2.1.2.1, hs.2, hmh⟩, hbox.2.2⟩ hcone hr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨hlm, hmh⟩, hl⟩, hr⟩
      have hs := ssi hbox.2.2.1.2.2.1 hlm hmh
      rcases le_total (4096 * nonDomCoord dom 2 q) (mid : RR) with hle | hge
      · exact ihl lo0 hi0 lo1 hi1 lo2 mid u0 u1 u2 ⟨hbox.1, hbox.2.1, ⟨hbox.2.2.1.1, hle, hs.1, hlm⟩, hbox.2.2.2⟩ hcone hl
      · exact ihr lo0 hi0 lo1 hi1 mid hi2 u0 u1 u2 ⟨hbox.1, hbox.2.1, ⟨hge, hbox.2.2.1.2.1, hs.2, hmh⟩, hbox.2.2.2⟩ hcone hr
  | u edge k1 k2 gm m l r ihl ihr =>
    dsimp only [checkT2] at htree
    rcases hcone with ⟨hn0, hn1, hn2, c0, c1, c2, hc0, hc1, hc2, hueq⟩
    by_cases he0 : (Nat.beq edge 0 = true)
    · simp only [he0, ↓reduceIte] at htree
      split_ifs at htree with hnot
      have hokM : (Nat.ble 1 gm && Nat.ble 1 k1 && Nat.ble 1 k2 &&
          Nat.beq (Nat.mul gm m.x) (Nat.add (Nat.mul k1 u1.x) (Nat.mul k2 u2.x)) &&
          Nat.beq (Nat.mul gm m.y) (Nat.add (Nat.mul k1 u1.y) (Nat.mul k2 u2.y)) &&
          Nat.beq (Nat.mul gm m.z) (Nat.add (Nat.mul k1 u1.z) (Nat.mul k2 u2.z))) = true := by simpa using hnot
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq] at hokM
      simp only [Bool.and_eq_true] at htree
      rcases hokM with ⟨⟨⟨⟨⟨hgm, hk1⟩, hk2⟩, hx⟩, hy⟩, hz⟩
      rcases htree with ⟨hl, hr⟩
      rcases splitU_cone_pair u1 u2 m hn1 hn2 gm k1 k2 hgm hk1 hk2 hx hy hz c1 c2 hc1 hc2 with
        ⟨hmn, ⟨x, y, hxn, hyn, hpair⟩ | ⟨x, y, hxn, hyn, hpair⟩⟩
      · have hcL : inV3NCone u0 u1 m u := ⟨hn0, hn1, hmn, c0, x, y, hc0, hxn, hyn, by
          rw [hueq, add_assoc, hpair, ← add_assoc]⟩
        exact ihl lo0 hi0 lo1 hi1 lo2 hi2 u0 u1 m hbox hcL hl
      · have hcR : inV3NCone u0 m u2 u := ⟨hn0, hmn, hn2, c0, x, y, hc0, hxn, hyn, by
          rw [hueq, add_assoc, hpair, ← add_assoc]⟩
        exact ihr lo0 hi0 lo1 hi1 lo2 hi2 u0 m u2 hbox hcR hr
    · simp only [he0, Bool.false_eq_true, ↓reduceIte] at htree
      by_cases he1 : (Nat.beq edge 1 = true)
      · simp only [he1, ↓reduceIte] at htree
        split_ifs at htree with hnot
        have hokM : (Nat.ble 1 gm && Nat.ble 1 k1 && Nat.ble 1 k2 &&
            Nat.beq (Nat.mul gm m.x) (Nat.add (Nat.mul k1 u2.x) (Nat.mul k2 u0.x)) &&
            Nat.beq (Nat.mul gm m.y) (Nat.add (Nat.mul k1 u2.y) (Nat.mul k2 u0.y)) &&
            Nat.beq (Nat.mul gm m.z) (Nat.add (Nat.mul k1 u2.z) (Nat.mul k2 u0.z))) = true := by simpa using hnot
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq] at hokM
        simp only [Bool.and_eq_true] at htree
        rcases hokM with ⟨⟨⟨⟨⟨hgm, hk1⟩, hk2⟩, hx⟩, hy⟩, hz⟩
        rcases htree with ⟨hl, hr⟩
        rcases splitU_cone_pair u2 u0 m hn2 hn0 gm k1 k2 hgm hk1 hk2 hx hy hz c2 c0 hc2 hc0 with
          ⟨hmn, ⟨x, y, hxn, hyn, hpair⟩ | ⟨x, y, hxn, hyn, hpair⟩⟩
        · have hcL : inV3NCone m u1 u2 u := ⟨hmn, hn1, hn2, y, c1, x, hyn, hc1, hxn, by
            rw [hueq]; ext i; have hi := congrFun hpair i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith⟩
          exact ihl lo0 hi0 lo1 hi1 lo2 hi2 m u1 u2 hbox hcL hl
        · have hcR : inV3NCone u0 u1 m u := ⟨hn0, hn1, hmn, y, c1, x, hyn, hc1, hxn, by
            rw [hueq]; ext i; have hi := congrFun hpair i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith⟩
          exact ihr lo0 hi0 lo1 hi1 lo2 hi2 u0 u1 m hbox hcR hr
      · simp only [he1, Bool.false_eq_true, ↓reduceIte] at htree
        split_ifs at htree with hnot
        have hokM : (Nat.ble 1 gm && Nat.ble 1 k1 && Nat.ble 1 k2 &&
            Nat.beq (Nat.mul gm m.x) (Nat.add (Nat.mul k1 u0.x) (Nat.mul k2 u1.x)) &&
            Nat.beq (Nat.mul gm m.y) (Nat.add (Nat.mul k1 u0.y) (Nat.mul k2 u1.y)) &&
            Nat.beq (Nat.mul gm m.z) (Nat.add (Nat.mul k1 u0.z) (Nat.mul k2 u1.z))) = true := by simpa using hnot
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq] at hokM
        simp only [Bool.and_eq_true] at htree
        rcases hokM with ⟨⟨⟨⟨⟨hgm, hk1⟩, hk2⟩, hx⟩, hy⟩, hz⟩
        rcases htree with ⟨hl, hr⟩
        rcases splitU_cone_pair u0 u1 m hn0 hn1 gm k1 k2 hgm hk1 hk2 hx hy hz c0 c1 hc0 hc1 with
          ⟨hmn, ⟨x, y, hxn, hyn, hpair⟩ | ⟨x, y, hxn, hyn, hpair⟩⟩
        · have hcL : inV3NCone u0 m u2 u := ⟨hn0, hmn, hn2, x, y, c2, hxn, hyn, hc2, by
            rw [hueq, hpair]⟩
          exact ihl lo0 hi0 lo1 hi1 lo2 hi2 u0 m u2 hbox hcL hl
        · have hcR : inV3NCone m u1 u2 u := ⟨hmn, hn1, hn2, x, y, c2, hxn, hyn, hc2, by
            rw [hueq, hpair]⟩
          exact ihr lo0 hi0 lo1 hi1 lo2 hi2 m u1 u2 hbox hcR hr
lemma t1_caps_cover (q : Fin 4 -> RR) (hq0 : 0 <= q 0) (hqu : q ⬝ᵥ q = 1)
    (hq13 : 0 <= q 1 /\ 0 <= q 2 /\ q 1 <= |q 3| /\ q 2 <= |q 3|) :
    ∃ jf kf : Fin 10, jf ≠ kf /\ ∀ yj yk : Fin 3 -> RR,
      WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
      WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
      (6 / 100 : RR) < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk) := by
  have hqabs : ∀ a : Fin 4, -1 <= q a /\ q a <= 1 := fun a => abs_le.mp (unit_quat_abs_le_one q hqu a)
  rcases le_total (q 0) (1 / 2) with hq0_le | hq0_ge
  · have hq3_sq : (1 / 4 : RR) <= q 3 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_four] at hqu
      have h13 : q 1 ^ 2 <= q 3 ^ 2 := by nlinarith [hq13.1, hq13.2.2.1, sq_abs (q 3)]
      have h23 : q 2 ^ 2 <= q 3 ^ 2 := by nlinarith [hq13.2.1, hq13.2.2.2, sq_abs (q 3)]
      have h0_sq : q 0 ^ 2 <= 1 / 4 := by nlinarith
      nlinarith
    have hq3_abs : (1 / 2 : RR) <= |q 3| := by nlinarith [sq_abs (q 3), abs_nonneg (q 3)]
    rcases le_total 0 (q 3) with h3p | h3n
    · refine checkT1_sound 3 true 0 2048 0 4096 0 4096 t1T_2 q hqu hq13 ?_ (Or.inr rfl) ?_ t1_ok_2
      · exact ⟨⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith,
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith, Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 1).2], Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.2.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 2).2], Or.inl (by omega), by omega⟩,
               by simpa [domCoord] using h3p, by simpa [domCoord] using hq3_abs⟩
      · simpa [domCoord] using hq3_abs
    · refine checkT1_sound 3 false 0 2048 0 4096 0 4096 t1T_3 q hqu hq13 ?_ (Or.inr rfl) ?_ t1_ok_3
      · exact ⟨⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith,
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith, Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 1).2], Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.2.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 2).2], Or.inl (by omega), by omega⟩,
               by simpa [domCoord] using h3n, by simpa [domCoord] using hq3_abs⟩
      · simpa [domCoord] using hq3_abs
  · have hq0_abs : (1 / 2 : RR) <= |q 0| := by rw [abs_of_nonneg hq0]; exact hq0_ge
    rcases le_total (q 3) 0 with h3n | h3p
    · refine checkT1_sound 0 true 0 4096 0 4096 (-4096) 0 t1T_0 q hqu hq13 ?_ (Or.inl rfl) ?_ t1_ok_0
      · exact ⟨⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 1).2], Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.2.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 2).2], Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 3).1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith, Or.inr (by omega), by omega⟩,
               by simpa [domCoord] using hq0, by simpa [domCoord] using hq0_abs⟩
      · simpa [domCoord] using hq0_abs
    · refine checkT1_sound 0 true 0 4096 0 4096 0 4096 t1T_1 q hqu hq13 ?_ (Or.inl rfl) ?_ t1_ok_1
      · exact ⟨⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 1).2], Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [hq13.2.1],
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 2).2], Or.inl (by omega), by omega⟩,
               ⟨by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith,
                 by simp only [nonDomCoord, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; linarith [(hqabs 3).2], Or.inl (by omega), by omega⟩,
               by simpa [domCoord] using hq0, by simpa [domCoord] using hq0_abs⟩
      · simpa [domCoord] using hq0_abs
private abbrev B3 (l0 h0 l1 h1 l2 h2 : ℤ) : Prop := ((0 <= l0 \/ h0 <= 0) /\ l0 <= h0) /\ ((0 <= l1 \/ h1 <= 0) /\ l1 <= h1) /\ ((0 <= l2 \/ h2 <= 0) /\ l2 <= h2)
def T2Goal (q : Fin 4 -> RR) (u : Fin 3 -> RR) : Prop :=
  ∃ jf kf : Fin 10, jf ≠ kf /\ ∀ yj yk : Fin 3 -> RR,
    WithLp.toLp 2 yj ∈ convexHull RR (Set.range (F_point jf)) →
    WithLp.toLp 2 yk ∈ convexHull RR (Set.range (F_point kf)) →
    (0 < SU_face jf ⬝ᵥ (skew3 u *ᵥ (Q_hom q *ᵥ yj)) - SU_face kf ⬝ᵥ (skew3 u *ᵥ (Q_hom q *ᵥ yk))) ∨
    (0 < SU_face jf ⬝ᵥ (Q_hom q *ᵥ yj) - SU_face kf ⬝ᵥ (Q_hom q *ᵥ yk) ∧
     0 < B_form jf kf q yj yk u u)
lemma t2_call (dom : ℕ) (dp : Bool) (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree)
    (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (a0 : (l0 : RR) <= 4096 * nonDomCoord dom 0 q) (b0 : 4096 * nonDomCoord dom 0 q <= (h0 : RR))
    (a1 : (l1 : RR) <= 4096 * nonDomCoord dom 1 q) (b1 : 4096 * nonDomCoord dom 1 q <= (h1 : RR))
    (a2 : (l2 : RR) <= 4096 * nonDomCoord dom 2 q) (b2 : 4096 * nonDomCoord dom 2 q <= (h2 : RR))
    (hs : B3 l0 h0 l1 h1 l2 h2)
    (hdp : if dp then 0 <= domCoord dom q else domCoord dom q <= 0)
    (hhf : (1 / 2 : RR) <= |domCoord dom q|) (hdom4 : dom < 4)
    (hchk : checkT2 dom dp l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true) :
    T2Goal q u :=
  checkT2_sound dom dp l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t q u hqu hu
    ⟨⟨a0, b0, hs.1.1, hs.1.2⟩, ⟨a1, b1, hs.2.1.1, hs.2.1.2⟩, ⟨a2, b2, hs.2.2.1, hs.2.2.2⟩, hdp, hhf⟩ hdom4 huc hchk
lemma t2_case_1_0 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hq0 : 0 <= q 0) (hq0_hi : (4096 : RR) * q 0 <= 2048)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hd : q 1 <= 0) (h_half : (1 / 2 : RR) <= |q 1|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 0 -> 4096 * q 0 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 2 -> 4096 * q 2 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 3 -> 4096 * q 3 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 1 false l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 1 false l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hd) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 2) 0 with ha1n | ha1p <;> rcases le_total (q 3) 0 with ha2n | ha2p
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL0 | hR0
    · exact hc 0 P2 m7 m4 m7 0 t2T_8_0 b0l b0h b1l hL0 b2l b2h (by decide) t2_ok_8_0
    · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL1 | hR1
      · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL2 | hR2
        · exact hc 0 P0 m4 0 m7 m4 t2T_8_1 b0l hL1 hR0 b1h b2l hL2 (by decide) t2_ok_8_1
        · exact hc 0 P0 m4 0 m4 0 t2T_8_4 b0l hL1 hR0 b1h hR2 b2h (by decide) t2_ok_8_4
      · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL3 | hR3
        · rcases le_total (4096 * q 2) ((-1024 : ℤ) : RR) with hL4 | hR4
          · exact hc P0 P2 m4 m0 m7 m4 t2T_8_2 hR1 b0h hR0 hL4 b2l hL3 (by decide) t2_ok_8_2
          · exact hc P0 P2 m0 0 m7 m4 t2T_8_3 hR1 b0h hR4 b1h b2l hL3 (by decide) t2_ok_8_3
        · exact hc P0 P2 m4 0 m4 0 t2T_8_5 hR1 b0h hR0 b1h hR3 b2h (by decide) t2_ok_8_5
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL5 | hR5
    · exact hc 0 P2 m7 m4 0 P5 t2T_9_0 b0l b0h b1l hL5 b2l b2h (by decide) t2_ok_9_0
    · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL6 | hR6
      · exact hc 0 P2 m4 0 0 P2 t2T_9_1 b0l b0h hR5 b1h b2l hL6 (by decide) t2_ok_9_1
      · exact hc 0 P2 m4 0 P2 P5 t2T_9_2 b0l b0h hR5 b1h hR6 b2h (by decide) t2_ok_9_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL7 | hR7
    · exact hc 0 P2 0 P2 m7 0 t2T_10_0 b0l b0h b1l hL7 b2l b2h (by decide) t2_ok_10_0
    · exact hc 0 P2 P2 P5 m7 0 t2T_10_1 b0l b0h hR7 b1h b2l b2h (by decide) t2_ok_10_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL8 | hR8
    · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL9 | hR9
      · exact hc 0 P2 0 P2 0 P2 t2T_11_0 b0l b0h b1l hL8 b2l hL9 (by decide) t2_ok_11_0
      · exact hc 0 P2 0 P2 P2 P5 t2T_11_1 b0l b0h b1l hL8 hR9 b2h (by decide) t2_ok_11_1
    · exact hc 0 P2 P2 P5 0 P5 t2T_11_2 b0l b0h hR8 b1h b2l b2h (by decide) t2_ok_11_2
lemma t2_case_1_1 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hq0 : 0 <= q 0) (hq0_hi : (4096 : RR) * q 0 <= 2048)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hd : 0 <= q 1) (h_half : (1 / 2 : RR) <= |q 1|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 0 -> 4096 * q 0 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 2 -> 4096 * q 2 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 3 -> 4096 * q 3 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 1 true l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 1 true l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hd) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 2) 0 with ha1n | ha1p <;> rcases le_total (q 3) 0 with ha2n | ha2p
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL10 | hR10
    · exact hc 0 P2 m7 m4 m7 0 t2T_12_0 b0l b0h b1l hL10 b2l b2h (by decide) t2_ok_12_0
    · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL11 | hR11
      · exact hc 0 P2 m4 0 m7 m4 t2T_12_1 b0l b0h hR10 b1h b2l hL11 (by decide) t2_ok_12_1
      · exact hc 0 P2 m4 0 m4 0 t2T_12_2 b0l b0h hR10 b1h hR11 b2h (by decide) t2_ok_12_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL12 | hR12
    · exact hc 0 P2 m7 m4 0 P5 t2T_13_0 b0l b0h b1l hL12 b2l b2h (by decide) t2_ok_13_0
    · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL13 | hR13
      · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL14 | hR14
        · exact hc 0 P0 m4 0 0 P2 t2T_13_1 b0l hL13 hR12 b1h b2l hL14 (by decide) t2_ok_13_1
        · exact hc 0 P0 m4 0 P2 P5 t2T_13_3 b0l hL13 hR12 b1h hR14 b2h (by decide) t2_ok_13_3
      · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL15 | hR15
        · exact hc P0 P2 m4 0 0 P2 t2T_13_2 hR13 b0h hR12 b1h b2l hL15 (by decide) t2_ok_13_2
        · exact hc P0 P2 m4 0 P2 P5 t2T_13_4 hR13 b0h hR12 b1h hR15 b2h (by decide) t2_ok_13_4
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL16 | hR16
    · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL17 | hR17
      · exact hc 0 P2 0 P2 m7 m4 t2T_14_0 b0l b0h b1l hL16 b2l hL17 (by decide) t2_ok_14_0
      · exact hc 0 P2 0 P2 m4 0 t2T_14_1 b0l b0h b1l hL16 hR17 b2h (by decide) t2_ok_14_1
    · exact hc 0 P2 P2 P5 m7 0 t2T_14_2 b0l b0h hR16 b1h b2l b2h (by decide) t2_ok_14_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL18 | hR18
    · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL19 | hR19
      · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL20 | hR20
        · exact hc 0 P0 0 P2 0 P2 t2T_15_0 b0l hL20 b1l hL18 b2l hL19 (by decide) t2_ok_15_0
        · exact hc P0 P2 0 P2 0 P2 t2T_15_1 hR20 b0h b1l hL18 b2l hL19 (by decide) t2_ok_15_1
      · exact hc 0 P2 0 P2 P2 P5 t2T_15_2 b0l b0h b1l hL18 hR19 b2h (by decide) t2_ok_15_2
    · exact hc 0 P2 P2 P5 0 P5 t2T_15_3 b0l b0h hR18 b1h b2l b2h (by decide) t2_ok_15_3
lemma t2_case_2_0 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hq0 : 0 <= q 0) (hq0_hi : (4096 : RR) * q 0 <= 2048)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hd : q 2 <= 0) (h_half : (1 / 2 : RR) <= |q 2|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 0 -> 4096 * q 0 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 1 -> 4096 * q 1 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 3 -> 4096 * q 3 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 2 false l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 2 false l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hd) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 1) 0 with ha1n | ha1p <;> rcases le_total (q 3) 0 with ha2n | ha2p
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL21 | hR21
    · exact hc 0 P2 m7 m4 m7 0 t2T_16_0 b0l b0h b1l hL21 b2l b2h (by decide) t2_ok_16_0
    · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL22 | hR22
      · exact hc 0 P2 m4 0 m7 m4 t2T_16_1 b0l b0h hR21 b1h b2l hL22 (by decide) t2_ok_16_1
      · exact hc 0 P2 m4 0 m4 0 t2T_16_2 b0l b0h hR21 b1h hR22 b2h (by decide) t2_ok_16_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL23 | hR23
    · exact hc 0 P2 m7 m4 0 P5 t2T_17_0 b0l b0h b1l hL23 b2l b2h (by decide) t2_ok_17_0
    · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL24 | hR24
      · exact hc 0 P2 m4 0 0 P2 t2T_17_1 b0l b0h hR23 b1h b2l hL24 (by decide) t2_ok_17_1
      · exact hc 0 P2 m4 0 P2 P5 t2T_17_2 b0l b0h hR23 b1h hR24 b2h (by decide) t2_ok_17_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL25 | hR25
    · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL26 | hR26
      · exact hc 0 P2 0 P2 m7 m4 t2T_18_0 b0l b0h b1l hL25 b2l hL26 (by decide) t2_ok_18_0
      · exact hc 0 P2 0 P2 m4 0 t2T_18_1 b0l b0h b1l hL25 hR26 b2h (by decide) t2_ok_18_1
    · exact hc 0 P2 P2 P5 m7 0 t2T_18_2 b0l b0h hR25 b1h b2l b2h (by decide) t2_ok_18_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL27 | hR27
    · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL28 | hR28
      · exact hc 0 P2 0 P2 0 P2 t2T_19_0 b0l b0h b1l hL27 b2l hL28 (by decide) t2_ok_19_0
      · exact hc 0 P2 0 P2 P2 P5 t2T_19_1 b0l b0h b1l hL27 hR28 b2h (by decide) t2_ok_19_1
    · exact hc 0 P2 P2 P5 0 P5 t2T_19_2 b0l b0h hR27 b1h b2l b2h (by decide) t2_ok_19_2
lemma t2_case_2_1 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hq0 : 0 <= q 0) (hq0_hi : (4096 : RR) * q 0 <= 2048)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hd : 0 <= q 2) (h_half : (1 / 2 : RR) <= |q 2|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 0 -> 4096 * q 0 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 1 -> 4096 * q 1 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 3 -> 4096 * q 3 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 2 true l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 2 true l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hd) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 1) 0 with ha1n | ha1p <;> rcases le_total (q 3) 0 with ha2n | ha2p
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL29 | hR29
    · exact hc 0 P2 m7 m4 m7 0 t2T_20_0 b0l b0h b1l hL29 b2l b2h (by decide) t2_ok_20_0
    · exact hc 0 P2 m4 0 m7 0 t2T_20_1 b0l b0h hR29 b1h b2l b2h (by decide) t2_ok_20_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL30 | hR30
    · exact hc 0 P2 m7 m4 0 P5 t2T_21_0 b0l b0h b1l hL30 b2l b2h (by decide) t2_ok_21_0
    · exact hc 0 P2 m4 0 0 P5 t2T_21_1 b0l b0h hR30 b1h b2l b2h (by decide) t2_ok_21_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL31 | hR31
    · exact hc 0 P2 0 P2 m7 0 t2T_22_0 b0l b0h b1l hL31 b2l b2h (by decide) t2_ok_22_0
    · exact hc 0 P2 P2 P5 m7 0 t2T_22_1 b0l b0h hR31 b1h b2l b2h (by decide) t2_ok_22_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL32 | hR32
    · exact hc 0 P2 0 P2 0 P5 t2T_23_0 b0l b0h b1l hL32 b2l b2h (by decide) t2_ok_23_0
    · exact hc 0 P2 P2 P5 0 P5 t2T_23_1 b0l b0h hR32 b1h b2l b2h (by decide) t2_ok_23_1
lemma t2_case_3_0 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hq0 : 0 <= q 0) (hq0_hi : (4096 : RR) * q 0 <= 2048)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hd : q 3 <= 0) (h_half : (1 / 2 : RR) <= |q 3|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 0 -> 4096 * q 0 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 1 -> 4096 * q 1 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 2 -> 4096 * q 2 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 3 false l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 3 false l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hd) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 1) 0 with ha1n | ha1p <;> rcases le_total (q 2) 0 with ha2n | ha2p
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL33 | hR33
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL34 | hR34
      · exact hc 0 P2 m7 m4 m7 m4 t2T_24_0 b0l b0h b1l hL33 b2l hL34 (by decide) t2_ok_24_0
      · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL35 | hR35
        · exact hc 0 P0 m7 m4 m4 0 t2T_24_1 b0l hL35 b1l hL33 hR34 b2h (by decide) t2_ok_24_1
        · rcases le_total (4096 * q 1) ((-3072 : ℤ) : RR) with hL36 | hR36
          · exact hc P0 P2 m7 m2 m4 0 t2T_24_2 hR35 b0h b1l hL36 hR34 b2h (by decide) t2_ok_24_2
          · exact hc P0 P2 m2 m4 m4 0 t2T_24_3 hR35 b0h hR36 hL33 hR34 b2h (by decide) t2_ok_24_3
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL37 | hR37
      · exact hc 0 P2 m4 0 m7 m4 t2T_24_4 b0l b0h hR33 b1h b2l hL37 (by decide) t2_ok_24_4
      · exact hc 0 P2 m4 0 m4 0 t2T_24_5 b0l b0h hR33 b1h hR37 b2h (by decide) t2_ok_24_5
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL38 | hR38
    · exact hc 0 P2 m7 m4 0 P5 t2T_25_0 b0l b0h b1l hL38 b2l b2h (by decide) t2_ok_25_0
    · exact hc 0 P2 m4 0 0 P5 t2T_25_1 b0l b0h hR38 b1h b2l b2h (by decide) t2_ok_25_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL39 | hR39
    · exact hc 0 P2 0 P2 m7 0 t2T_26_0 b0l b0h b1l hL39 b2l b2h (by decide) t2_ok_26_0
    · exact hc 0 P2 P2 P5 m7 0 t2T_26_1 b0l b0h hR39 b1h b2l b2h (by decide) t2_ok_26_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL40 | hR40
    · rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL41 | hR41
      · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL42 | hR42
        · rcases le_total (4096 * q 1) ((1024 : ℤ) : RR) with hL43 | hR43
          · exact hc 0 P0 0 P0 0 P2 t2T_27_0 b0l hL42 b1l hL43 b2l hL41 (by decide) t2_ok_27_0
          · rcases le_total (4096 * q 2) ((1024 : ℤ) : RR) with hL44 | hR44
            · exact hc 0 P0 P0 P2 0 P0 t2T_27_1 b0l hL42 hR43 hL40 b2l hL44 (by decide) t2_ok_27_1
            · exact hc 0 P0 P0 P2 P0 P2 t2T_27_2 b0l hL42 hR43 hL40 hR44 hL41 (by decide) t2_ok_27_2
        · exact hc P0 P2 0 P2 0 P2 t2T_27_3 hR42 b0h b1l hL40 b2l hL41 (by decide) t2_ok_27_3
      · exact hc 0 P2 0 P2 P2 P5 t2T_27_4 b0l b0h b1l hL40 hR41 b2h (by decide) t2_ok_27_4
    · exact hc 0 P2 P2 P5 0 P5 t2T_27_5 b0l b0h hR40 b1h b2l b2h (by decide) t2_ok_27_5
lemma t2_case_3_1 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hq0 : 0 <= q 0) (hq0_hi : (4096 : RR) * q 0 <= 2048)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hd : 0 <= q 3) (h_half : (1 / 2 : RR) <= |q 3|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 0 -> 4096 * q 0 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 1 -> 4096 * q 1 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 2 -> 4096 * q 2 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 3 true l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 3 true l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hd) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 1) 0 with ha1n | ha1p <;> rcases le_total (q 2) 0 with ha2n | ha2p
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL45 | hR45
    · exact hc 0 P2 m7 m4 m7 0 t2T_28_0 b0l b0h b1l hL45 b2l b2h (by decide) t2_ok_28_0
    · exact hc 0 P2 m4 0 m7 0 t2T_28_1 b0l b0h hR45 b1h b2l b2h (by decide) t2_ok_28_1
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL46 | hR46
    · exact hc 0 P2 m7 m4 0 P5 t2T_29_0 b0l b0h b1l hL46 b2l b2h (by decide) t2_ok_29_0
    · rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL47 | hR47
      · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL48 | hR48
        · exact hc 0 P0 m4 0 0 P2 t2T_29_1 b0l hL48 hR46 b1h b2l hL47 (by decide) t2_ok_29_1
        · exact hc P0 P2 m4 0 0 P2 t2T_29_2 hR48 b0h hR46 b1h b2l hL47 (by decide) t2_ok_29_2
      · exact hc 0 P2 m4 0 P2 P5 t2T_29_3 b0l b0h hR46 b1h hR47 b2h (by decide) t2_ok_29_3
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL49 | hR49
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL50 | hR50
      · exact hc 0 P2 0 P2 m7 m4 t2T_30_0 b0l b0h b1l hL49 b2l hL50 (by decide) t2_ok_30_0
      · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL51 | hR51
        · exact hc 0 P0 0 P2 m4 0 t2T_30_1 b0l hL51 b1l hL49 hR50 b2h (by decide) t2_ok_30_1
        · exact hc P0 P2 0 P2 m4 0 t2T_30_2 hR51 b0h b1l hL49 hR50 b2h (by decide) t2_ok_30_2
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL52 | hR52
      · exact hc 0 P2 P2 P5 m7 m4 t2T_30_3 b0l b0h hR49 b1h b2l hL52 (by decide) t2_ok_30_3
      · rcases le_total (4096 * q 0) ((1024 : ℤ) : RR) with hL53 | hR53
        · exact hc 0 P0 P2 P5 m4 0 t2T_30_4 b0l hL53 hR49 b1h hR52 b2h (by decide) t2_ok_30_4
        · exact hc P0 P2 P2 P5 m4 0 t2T_30_5 hR53 b0h hR49 b1h hR52 b2h (by decide) t2_ok_30_5
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 0 := by push_cast; linarith
    have b0h : 4096 * q 0 <= ((2048 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b1h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b2h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL54 | hR54
    · exact hc 0 P2 0 P2 0 P5 t2T_31_0 b0l b0h b1l hL54 b2l b2h (by decide) t2_ok_31_0
    · exact hc 0 P2 P2 P5 0 P5 t2T_31_1 b0l b0h hR54 b1h b2l b2h (by decide) t2_ok_31_1
lemma t2_case_0_1 (q : Fin 4 -> RR) (u : Fin 3 -> RR) (hqu : q ⬝ᵥ q = 1) (hu : u ⬝ᵥ u = 1)
    (huc : inV3NCone uA0 uA1 uA2 u)
    (hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096)
    (hq0 : 0 <= q 0) (h_half : (1 / 2 : RR) <= |q 0|) : T2Goal q u := by
  have hq1_lo := (hql 1).1; have hq1_hi := (hql 1).2
  have hq2_lo := (hql 2).1; have hq2_hi := (hql 2).2
  have hq3_lo := (hql 3).1; have hq3_hi := (hql 3).2
  have hc : ∀ (l0 h0 l1 h1 l2 h2 : ℤ) (t : T2Tree),
      (l0 : RR) <= 4096 * q 1 -> 4096 * q 1 <= (h0 : RR) →
      (l1 : RR) <= 4096 * q 2 -> 4096 * q 2 <= (h1 : RR) →
      (l2 : RR) <= 4096 * q 3 -> 4096 * q 3 <= (h2 : RR) →
      B3 l0 h0 l1 h1 l2 h2 →
      checkT2 0 true l0 h0 l1 h1 l2 h2 uA0 uA1 uA2 t = true -> T2Goal q u :=
    fun l0 h0 l1 h1 l2 h2 t a0 b0 a1 b1 a2 b2 hs =>
      t2_call 0 true l0 h0 l1 h1 l2 h2 t q u hqu hu huc a0 b0 a1 b1 a2 b2 hs
        (by simpa [domCoord] using hq0) (by simpa [domCoord] using h_half) (by omega)
  rcases le_total (q 1) 0 with h1n | h1p <;> rcases le_total (q 2) 0 with h2n | h2p <;> rcases le_total (q 3) 0 with h3n | h3p
  · have b0l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL55 | hR55
    · exact hc m7 m4 m7 0 m7 0 t2T_0_0 b0l hL55 b1l b1h b2l b2h (by decide) t2_ok_0_0
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL56 | hR56
      · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL57 | hR57
        · exact hc m4 0 m7 m4 m7 m4 t2T_0_1 hR55 b0h b1l hL56 b2l hL57 (by decide) t2_ok_0_1
        · rcases le_total (4096 * q 1) ((-1024 : ℤ) : RR) with hL58 | hR58
          · rcases le_total (4096 * q 2) ((-3072 : ℤ) : RR) with hL59 | hR59
            · exact hc m4 m0 m7 m2 m4 0 t2T_0_2 hR55 hL58 b1l hL59 hR57 b2h (by decide) t2_ok_0_2
            · exact hc m4 m0 m2 m4 m4 0 t2T_0_3 hR55 hL58 hR59 hL56 hR57 b2h (by decide) t2_ok_0_3
          · exact hc m0 0 m7 m4 m4 0 t2T_0_4 hR58 b0h b1l hL56 hR57 b2h (by decide) t2_ok_0_4
      · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL60 | hR60
        · exact hc m4 0 m4 0 m7 m4 t2T_0_5 hR55 b0h hR56 b1h b2l hL60 (by decide) t2_ok_0_5
        · rcases le_total (4096 * q 1) ((-1024 : ℤ) : RR) with hL61 | hR61
          · exact hc m4 m0 m4 0 m4 0 t2T_0_6 hR55 hL61 hR56 b1h hR60 b2h (by decide) t2_ok_0_6
          · exact hc m0 0 m4 0 m4 0 t2T_0_7 hR61 b0h hR56 b1h hR60 b2h (by decide) t2_ok_0_7
  · have b0l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL62 | hR62
    · exact hc m7 m4 m7 0 0 P5 t2T_1_0 b0l hL62 b1l b1h b2l b2h (by decide) t2_ok_1_0
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL63 | hR63
      · exact hc m4 0 m7 m4 0 P5 t2T_1_1 hR62 b0h b1l hL63 b2l b2h (by decide) t2_ok_1_1
      · exact hc m4 0 m4 0 0 P5 t2T_1_2 hR62 b0h hR63 b1h b2l b2h (by decide) t2_ok_1_2
  · have b0l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL64 | hR64
    · exact hc m7 m4 0 P5 m7 0 t2T_2_0 b0l hL64 b1l b1h b2l b2h (by decide) t2_ok_2_0
    · rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL65 | hR65
      · exact hc m4 0 0 P2 m7 0 t2T_2_1 hR64 b0h b1l hL65 b2l b2h (by decide) t2_ok_2_1
      · exact hc m4 0 P2 P5 m7 0 t2T_2_2 hR64 b0h hR65 b1h b2l b2h (by decide) t2_ok_2_2
  · have b0l : ((-4096 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((-2048 : ℤ) : RR) with hL66 | hR66
    · exact hc m7 m4 0 P5 0 P5 t2T_3_0 b0l hL66 b1l b1h b2l b2h (by decide) t2_ok_3_0
    · rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL67 | hR67
      · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL68 | hR68
        · exact hc m4 0 0 P2 0 P2 t2T_3_1 hR66 b0h b1l hL67 b2l hL68 (by decide) t2_ok_3_1
        · exact hc m4 0 0 P2 P2 P5 t2T_3_2 hR66 b0h b1l hL67 hR68 b2h (by decide) t2_ok_3_2
      · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL69 | hR69
        · rcases le_total (4096 * q 1) ((-1024 : ℤ) : RR) with hL70 | hR70
          · exact hc m4 m0 P2 P5 0 P2 t2T_3_3 hR66 hL70 hR67 b1h b2l hL69 (by decide) t2_ok_3_3
          · exact hc m0 0 P2 P5 0 P2 t2T_3_4 hR70 b0h hR67 b1h b2l hL69 (by decide) t2_ok_3_4
        · exact hc m4 0 P2 P5 P2 P5 t2T_3_5 hR66 b0h hR67 b1h hR69 b2h (by decide) t2_ok_3_5
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL71 | hR71
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL72 | hR72
      · exact hc 0 P2 m7 m4 m7 0 t2T_4_0 b0l hL71 b1l hL72 b2l b2h (by decide) t2_ok_4_0
      · exact hc 0 P2 m4 0 m7 0 t2T_4_1 b0l hL71 hR72 b1h b2l b2h (by decide) t2_ok_4_1
    · exact hc P2 P5 m7 0 m7 0 t2T_4_2 hR71 b0h b1l b1h b2l b2h (by decide) t2_ok_4_2
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((-4096 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((0 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL73 | hR73
    · rcases le_total (4096 * q 2) ((-2048 : ℤ) : RR) with hL74 | hR74
      · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL75 | hR75
        · rcases le_total (4096 * q 1) ((1024 : ℤ) : RR) with hL76 | hR76
          · rcases le_total (4096 * q 2) ((-3072 : ℤ) : RR) with hL77 | hR77
            · exact hc 0 P0 m7 m2 0 P2 t2T_5_0 b0l hL76 b1l hL77 b2l hL75 (by decide) t2_ok_5_0
            · rcases le_total (4096 * q 3) ((1024 : ℤ) : RR) with hL78 | hR78
              · exact hc 0 P0 m2 m4 0 P0 t2T_5_1 b0l hL76 hR77 hL74 b2l hL78 (by decide) t2_ok_5_1
              · exact hc 0 P0 m2 m4 P0 P2 t2T_5_2 b0l hL76 hR77 hL74 hR78 hL75 (by decide) t2_ok_5_2
          · exact hc P0 P2 m7 m4 0 P2 t2T_5_3 hR76 hL73 b1l hL74 b2l hL75 (by decide) t2_ok_5_3
        · exact hc 0 P2 m7 m4 P2 P5 t2T_5_4 b0l hL73 b1l hL74 hR75 b2h (by decide) t2_ok_5_4
      · rcases le_total (4096 * q 3) ((2048 : ℤ) : RR) with hL79 | hR79
        · rcases le_total (4096 * q 1) ((1024 : ℤ) : RR) with hL80 | hR80
          · rcases le_total (4096 * q 2) ((-1024 : ℤ) : RR) with hL81 | hR81
            · exact hc 0 P0 m4 m0 0 P2 t2T_5_5 b0l hL80 hR74 hL81 b2l hL79 (by decide) t2_ok_5_5
            · exact hc 0 P0 m0 0 0 P2 t2T_5_6 b0l hL80 hR81 b1h b2l hL79 (by decide) t2_ok_5_6
          · exact hc P0 P2 m4 0 0 P2 t2T_5_7 hR80 hL73 hR74 b1h b2l hL79 (by decide) t2_ok_5_7
        · exact hc 0 P2 m4 0 P2 P5 t2T_5_8 b0l hL73 hR74 b1h hR79 b2h (by decide) t2_ok_5_8
    · exact hc P2 P5 m7 0 0 P5 t2T_5_9 hR73 b0h b1l b1h b2l b2h (by decide) t2_ok_5_9
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((-4096 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((0 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL82 | hR82
    · rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL83 | hR83
      · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL84 | hR84
        · exact hc 0 P2 0 P2 m7 m4 t2T_6_0 b0l hL82 b1l hL83 b2l hL84 (by decide) t2_ok_6_0
        · exact hc 0 P2 0 P2 m4 0 t2T_6_1 b0l hL82 b1l hL83 hR84 b2h (by decide) t2_ok_6_1
      · rcases le_total (4096 * q 3) ((-2048 : ℤ) : RR) with hL85 | hR85
        · exact hc 0 P2 P2 P5 m7 m4 t2T_6_2 b0l hL82 hR83 b1h b2l hL85 (by decide) t2_ok_6_2
        · rcases le_total (4096 * q 1) ((1024 : ℤ) : RR) with hL86 | hR86
          · rcases le_total (4096 * q 2) ((3072 : ℤ) : RR) with hL87 | hR87
            · exact hc 0 P0 P2 P4 m4 0 t2T_6_3 b0l hL86 hR83 hL87 hR85 b2h (by decide) t2_ok_6_3
            · exact hc 0 P0 P4 P5 m4 0 t2T_6_4 b0l hL86 hR87 b1h hR85 b2h (by decide) t2_ok_6_4
          · exact hc P0 P2 P2 P5 m4 0 t2T_6_5 hR86 hL82 hR83 b1h hR85 b2h (by decide) t2_ok_6_5
    · exact hc P2 P5 0 P5 m7 0 t2T_6_6 hR82 b0h b1l b1h b2l b2h (by decide) t2_ok_6_6
  · have b0l : ((0 : ℤ) : RR) <= 4096 * q 1 := by push_cast; linarith
    have b0h : 4096 * q 1 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b1l : ((0 : ℤ) : RR) <= 4096 * q 2 := by push_cast; linarith
    have b1h : 4096 * q 2 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    have b2l : ((0 : ℤ) : RR) <= 4096 * q 3 := by push_cast; linarith
    have b2h : 4096 * q 3 <= ((4096 : ℤ) : RR) := by push_cast; linarith
    rcases le_total (4096 * q 1) ((2048 : ℤ) : RR) with hL88 | hR88
    · rcases le_total (4096 * q 2) ((2048 : ℤ) : RR) with hL89 | hR89
      · exact hc 0 P2 0 P2 0 P5 t2T_7_0 b0l hL88 b1l hL89 b2l b2h (by decide) t2_ok_7_0
      · exact hc 0 P2 P2 P5 0 P5 t2T_7_1 b0l hL88 hR89 b1h b2l b2h (by decide) t2_ok_7_1
    · exact hc P2 P5 0 P5 0 P5 t2T_7_2 hR88 b0h b1l b1h b2l b2h (by decide) t2_ok_7_2
lemma t2_caps_cover (q : Fin 4 -> RR) (hq0 : 0 <= q 0) (hqu : q ⬝ᵥ q = 1) (u : Fin 3 -> RR) (hu : u ⬝ᵥ u = 1)
    (hcone : ∃ c0 c1 c2 : RR, 0 <= c0 /\ 0 <= c1 /\ 0 <= c2 ∧
      u = c0 • ![0, (0 : RR), 1] + c1 • ![0, 89, 233] + c2 • ![89, 0, 144]) :
    T2Goal q u := by
  have huc : inV3NCone uA0 uA1 uA2 u := by
    rcases hcone with ⟨c0, c1, c2, hc0, hc1, hc2, hue⟩
    refine ⟨by decide, by decide, by decide, c0, c1, c2, hc0, hc1, hc2, ?_⟩
    rw [hue]; ext i; fin_cases i <;> simp [V3N.toVec] <;> ring
  have hql : ∀ a : Fin 4, (-4096 : RR) <= 4096 * q a /\ 4096 * q a <= 4096 := fun a => by
    have ha := abs_le.mp (unit_quat_abs_le_one q hqu a)
    exact ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  rcases le_total (q 0) (1 / 2) with hq0_le | hq0_ge
  · have hq0_lo : (-4096 : RR) <= 4096 * q 0 := (hql 0).1
    have hq0_hi : (4096 : RR) * q 0 <= 2048 := by linarith only [hq0_le]
    have hq_any : (1 / 2 : RR) <= |q 1| \/ (1 / 2 : RR) <= |q 2| \/ (1 / 2 : RR) <= |q 3| := by
      simp only [dotProduct, Fin.sum_univ_four] at hqu
      have hsq0 : q 0 * q 0 <= 1 / 4 := by nlinarith only [hq0_le, hq0]
      have hor : 1 / 4 <= q 1 * q 1 \/ 1 / 4 <= q 2 * q 2 \/ 1 / 4 <= q 3 * q 3 := by
        by_contra! h; linarith only [hqu, hsq0, h.1, h.2.1, h.2.2]
      rcases hor with h1 | h2 | h3
      · exact Or.inl (by nlinarith only [h1, sq_abs (q 1), abs_nonneg (q 1), show q 1 * q 1 = q 1 ^ 2 from (sq _).symm])
      · exact Or.inr (Or.inl (by nlinarith only [h2, sq_abs (q 2), abs_nonneg (q 2), show q 2 * q 2 = q 2 ^ 2 from (sq _).symm]))
      · exact Or.inr (Or.inr (by nlinarith only [h3, sq_abs (q 3), abs_nonneg (q 3), show q 3 * q 3 = q 3 ^ 2 from (sq _).symm]))
    rcases hq_any with h_half | h_half | h_half
    · rcases le_total (q 1) 0 with hd | hd
      · exact t2_case_1_0 q u hqu hu huc hq0 hq0_hi hql hd h_half
      · exact t2_case_1_1 q u hqu hu huc hq0 hq0_hi hql hd h_half
    · rcases le_total (q 2) 0 with hd | hd
      · exact t2_case_2_0 q u hqu hu huc hq0 hq0_hi hql hd h_half
      · exact t2_case_2_1 q u hqu hu huc hq0 hq0_hi hql hd h_half
    · rcases le_total (q 3) 0 with hd | hd
      · exact t2_case_3_0 q u hqu hu huc hq0 hq0_hi hql hd h_half
      · exact t2_case_3_1 q u hqu hu huc hq0 hq0_hi hql hd h_half
  · have h_half : (1 / 2 : RR) <= |q 0| := by rw [abs_of_nonneg hq0]; exact hq0_ge
    exact t2_case_0_1 q u hqu hu huc hql hq0 h_half
lemma sigma_U_face (σ : ℂ ≃+* ℂ)
    (hσ5 : σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ)) (hσq : ∀ q : ℚ, σ q = q)
    (f : Fin 10) (r : Fin 3) :
    σ ((U_face f r : RR) : ℂ) = ((SU_face f r : RR) : ℂ) := by
  have h2 : σ ((2 : RR) : ℂ) = ((2 : RR) : ℂ) := by
    have : ((2 : RR) : ℂ) = ((2 : ℚ) : ℂ) := by norm_num
    rw [this, hσq]
  simp only [U_face, SU_face, su_2]
  rw [Complex.ofReal_div, Complex.ofReal_div, map_div₀, h2, ← Q5.toConjReal_eq_sigma σ hσ5 hσq, Q5.toConjReal_eq_toReal_conj]
lemma sG_real_eq_G_real_A4 (i : Fin 12) :
    sG_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ = G_real ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ := by
  ext r c
  have hb := G_ico_A4_int i r c
  simp only [sG_real, G_real, Matrix.of_apply, Q5.toConjReal, Q5.toReal, hb, Int.cast_zero, zero_mul, sub_zero, add_zero]
lemma so3_conj_skew3 (O : Matrix (Fin 3) (Fin 3) RR) (hO : Oᵀ * O = 1) (hD : O.det = 1) (u : Fin 3 -> RR) :
    O * skew3 u * Oᵀ = skew3 (O *ᵥ u) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hadj : O.adjugate = Oᵀ := by
    calc O.adjugate = (Oᵀ * O) * O.adjugate := by rw [hO, Matrix.one_mul]
      _ = Oᵀ * (O * O.adjugate) := Matrix.mul_assoc _ _ _
      _ = Oᵀ * (O.det • 1) := by rw [Matrix.mul_adjugate]
      _ = Oᵀ := by rw [hD, one_smul, Matrix.mul_one]
  have hcof : ∀ i j : Fin 3, O.adjugate i j = O j i := fun i j => by rw [hadj]; rfl
  have cof00 : O 1 1 * O 2 2 - O 1 2 * O 2 1 = O 0 0 := by
    have h := hcof 0 0; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof11 : O 0 0 * O 2 2 - O 0 2 * O 2 0 = O 1 1 := by
    have h := hcof 1 1; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof22 : O 0 0 * O 1 1 - O 0 1 * O 1 0 = O 2 2 := by
    have h := hcof 2 2; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof01 : O 1 2 * O 2 0 - O 1 0 * O 2 2 = O 0 1 := by
    have h := hcof 1 0; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof10 : O 0 2 * O 2 1 - O 0 1 * O 2 2 = O 1 0 := by
    have h := hcof 0 1; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof02 : O 1 0 * O 2 1 - O 1 1 * O 2 0 = O 0 2 := by
    have h := hcof 2 0; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof20 : O 0 1 * O 1 2 - O 0 2 * O 1 1 = O 2 0 := by
    have h := hcof 0 2; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof12 : O 0 1 * O 2 0 - O 0 0 * O 2 1 = O 1 2 := by
    have h := hcof 2 1; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  have cof21 : O 0 2 * O 1 0 - O 0 0 * O 1 2 = O 2 1 := by
    have h := hcof 1 2; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h; linarith
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [skew3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · rw [← cof20, ← cof21, ← cof22]; ring
  · rw [← cof10, ← cof11, ← cof12]; ring
  · rw [← cof20, ← cof21, ← cof22]; ring
  · ring
  · rw [← cof00, ← cof01, ← cof02]; ring
  · rw [← cof10, ← cof11, ← cof12]; ring
  · rw [← cof00, ← cof01, ← cof02]; ring
  · ring
lemma pullback_I60_vals (i : Fin 60) (Q : Matrix (Fin 3) (Fin 3) RR) (u : Fin 3 -> RR) (ε : RR) (hε : ε = 1 \/ ε = -1)
    (y : Fin 10 -> Fin 3 -> RR)
    (hy : ∀ f : Fin 10, WithLp.toLp 2 (y f) ∈ convexHull RR (Set.range (F_point f))) :
    let Q' := (sG_real i) * Q * (G_real i)ᵀ
    let u' := ε • ((sG_real i) *ᵥ u)
    ∃ y' : Fin 10 -> Fin 3 -> RR,
      (∀ f' : Fin 10, WithLp.toLp 2 (y' f') ∈ convexHull RR (Set.range (F_point f'))) ∧
      (∀ f' : Fin 10, ∃ f : Fin 10,
        (SU_face f' ⬝ᵥ (Q' *ᵥ y' f') = SU_face f ⬝ᵥ (Q *ᵥ y f)) ∧
        ((SU_face f' ⬝ᵥ u') * (u' ⬝ᵥ (Q' *ᵥ y' f')) = (SU_face f ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f))) ∧
        (SU_face f' ⬝ᵥ (skew3 u' *ᵥ (Q' *ᵥ y' f')) = ε * (SU_face f ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y f))))) := by
  have hsO := sG_real_orth i
  have hsO' : (sG_real i) * (sG_real i)ᵀ = 1 := mul_eq_one_comm.mp hsO
  have hGO := G_real_orth i
  have hD := sG_real_det i
  have hsk := so3_conj_skew3 (sG_real i) hsO hD u
  let fpre (f' : Fin 10) : Fin 10 := Classical.choose (fperm_surj i f')
  have hfpre (f' : Fin 10) : (fperm i (fpre f')).1 = f' := Classical.choose_spec (fperm_surj i f')
  let sgn (f : Fin 10) : RR := if (fperm i f).2 then -1 else 1
  let y' (f' : Fin 10) : Fin 3 -> RR := sgn (fpre f') • ((G_real i) *ᵥ y (fpre f'))
  refine ⟨y', fun f' => ?_, fun f' => ⟨fpre f', ?_, ?_, ?_⟩⟩
  · have hc := G_real_F_conv i (fpre f') (y (fpre f')) (hy (fpre f'))
    rwa [hfpre f'] at hc
  · have hs_su : (sG_real i) *ᵥ SU_face (fpre f') = sgn (fpre f') • SU_face f' := by
      simpa [hfpre f', sgn] using sG_real_fperm_SU i (fpre f')
    have hsgn2 : sgn (fpre f') * sgn (fpre f') = 1 := by
      dsimp only [sgn]; split_ifs <;> norm_num
    have hs_T : (sG_real i)ᵀ *ᵥ SU_face f' = sgn (fpre f') • SU_face (fpre f') := by
      calc (sG_real i)ᵀ *ᵥ SU_face f'
          = sgn (fpre f') • ((sG_real i)ᵀ *ᵥ (sgn (fpre f') • SU_face f')) := by
            rw [Matrix.mulVec_smul, smul_smul, hsgn2, one_smul]
        _ = sgn (fpre f') • ((sG_real i)ᵀ *ᵥ ((sG_real i) *ᵥ SU_face (fpre f'))) := by rw [← hs_su]
        _ = sgn (fpre f') • (((sG_real i)ᵀ * sG_real i) *ᵥ SU_face (fpre f')) := by rw [Matrix.mulVec_mulVec]
        _ = sgn (fpre f') • SU_face (fpre f') := by rw [hsO, Matrix.one_mulVec]
    have hGtG : (G_real i)ᵀ *ᵥ y' f' = sgn (fpre f') • y (fpre f') := by
      dsimp only [y']
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGO, Matrix.one_mulVec]
    calc SU_face f' ⬝ᵥ (((sG_real i) * Q * (G_real i)ᵀ) *ᵥ y' f')
        = ((sG_real i)ᵀ *ᵥ SU_face f') ⬝ᵥ (Q *ᵥ ((G_real i)ᵀ *ᵥ y' f')) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          rw [dot_mulVec_eq_transpose]
      _ = (sgn (fpre f') • SU_face (fpre f')) ⬝ᵥ (Q *ᵥ (sgn (fpre f') • y (fpre f'))) := by rw [hs_T, hGtG]
      _ = (sgn (fpre f') * sgn (fpre f')) * (SU_face (fpre f') ⬝ᵥ (Q *ᵥ y (fpre f'))) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      _ = SU_face (fpre f') ⬝ᵥ (Q *ᵥ y (fpre f')) := by rw [hsgn2, one_mul]
  · have hs_su : (sG_real i) *ᵥ SU_face (fpre f') = sgn (fpre f') • SU_face f' := by
      simpa [hfpre f', sgn] using sG_real_fperm_SU i (fpre f')
    have hsgn2 : sgn (fpre f') * sgn (fpre f') = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hs_T : (sG_real i)ᵀ *ᵥ SU_face f' = sgn (fpre f') • SU_face (fpre f') := by
      calc (sG_real i)ᵀ *ᵥ SU_face f'
          = sgn (fpre f') • ((sG_real i)ᵀ *ᵥ (sgn (fpre f') • SU_face f')) := by
            rw [Matrix.mulVec_smul, smul_smul, hsgn2, one_smul]
        _ = sgn (fpre f') • ((sG_real i)ᵀ *ᵥ ((sG_real i) *ᵥ SU_face (fpre f'))) := by rw [← hs_su]
        _ = sgn (fpre f') • (((sG_real i)ᵀ * sG_real i) *ᵥ SU_face (fpre f')) := by rw [Matrix.mulVec_mulVec]
        _ = sgn (fpre f') • SU_face (fpre f') := by rw [hsO, Matrix.one_mulVec]
    have hGtG : (G_real i)ᵀ *ᵥ y' f' = sgn (fpre f') • y (fpre f') := by
      dsimp only [y']; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGO, Matrix.one_mulVec]
    have he2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h1 : SU_face f' ⬝ᵥ (ε • ((sG_real i) *ᵥ u)) = ε * sgn (fpre f') * (SU_face (fpre f') ⬝ᵥ u) := by
      rw [dotProduct_smul, smul_eq_mul, dot_mulVec_eq_transpose, hs_T, smul_dotProduct, smul_eq_mul]; ring
    have h2 : (ε • ((sG_real i) *ᵥ u)) ⬝ᵥ (((sG_real i) * Q * (G_real i)ᵀ) *ᵥ y' f') =
        ε * sgn (fpre f') * (u ⬝ᵥ (Q *ᵥ y (fpre f'))) := by
      rw [smul_dotProduct, smul_eq_mul]
      have hsub : ((sG_real i) *ᵥ u) ⬝ᵥ (((sG_real i) * Q * (G_real i)ᵀ) *ᵥ y' f') =
          u ⬝ᵥ (Q *ᵥ (sgn (fpre f') • y (fpre f'))) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [dot_mulVec_eq_transpose, Matrix.mulVec_mulVec, hsO, Matrix.one_mulVec, hGtG]
      rw [hsub, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [h1, h2]
    calc (ε * sgn (fpre f') * (SU_face (fpre f') ⬝ᵥ u)) * (ε * sgn (fpre f') * (u ⬝ᵥ (Q *ᵥ y (fpre f'))))
        = (ε * ε) * (sgn (fpre f') * sgn (fpre f')) * ((SU_face (fpre f') ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y (fpre f')))) := by ring
      _ = (SU_face (fpre f') ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y (fpre f'))) := by rw [he2, hsgn2, one_mul, one_mul]
  · have hs_su : (sG_real i) *ᵥ SU_face (fpre f') = sgn (fpre f') • SU_face f' := by
      simpa [hfpre f', sgn] using sG_real_fperm_SU i (fpre f')
    have hsgn2 : sgn (fpre f') * sgn (fpre f') = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hs_T : (sG_real i)ᵀ *ᵥ SU_face f' = sgn (fpre f') • SU_face (fpre f') := by
      calc (sG_real i)ᵀ *ᵥ SU_face f'
          = sgn (fpre f') • ((sG_real i)ᵀ *ᵥ (sgn (fpre f') • SU_face f')) := by
            rw [Matrix.mulVec_smul, smul_smul, hsgn2, one_smul]
        _ = sgn (fpre f') • ((sG_real i)ᵀ *ᵥ ((sG_real i) *ᵥ SU_face (fpre f'))) := by rw [← hs_su]
        _ = sgn (fpre f') • (((sG_real i)ᵀ * sG_real i) *ᵥ SU_face (fpre f')) := by rw [Matrix.mulVec_mulVec]
        _ = sgn (fpre f') • SU_face (fpre f') := by rw [hsO, Matrix.one_mulVec]
    have hGtG : (G_real i)ᵀ *ᵥ y' f' = sgn (fpre f') • y (fpre f') := by
      dsimp only [y']; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGO, Matrix.one_mulVec]
    have hsk_e : skew3 (ε • ((sG_real i) *ᵥ u)) = ε • ((sG_real i) * skew3 u * (sG_real i)ᵀ) := by
      have hsk_smul : ∀ (a : RR) (v : Fin 3 -> RR), skew3 (a • v) = a • skew3 v := fun a v => by
        ext r c; fin_cases r <;> fin_cases c <;> simp [skew3] <;> ring
      rw [hsk_smul, hsk]
    rw [hsk_e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    calc SU_face f' ⬝ᵥ ((sG_real i * skew3 u * (sG_real i)ᵀ) *ᵥ (((sG_real i) * Q * (G_real i)ᵀ) *ᵥ y' f'))
        = ((sG_real i)ᵀ *ᵥ SU_face f') ⬝ᵥ ((skew3 u * (sG_real i)ᵀ) *ᵥ ((sG_real i) *ᵥ (Q *ᵥ ((G_real i)ᵀ *ᵥ y' f')))) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; rw [dot_mulVec_eq_transpose]
      _ = ((sG_real i)ᵀ *ᵥ SU_face f') ⬝ᵥ (skew3 u *ᵥ ((sG_real i)ᵀ * sG_real i) *ᵥ (Q *ᵥ ((G_real i)ᵀ *ᵥ y' f'))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (sgn (fpre f') • SU_face (fpre f')) ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ (sgn (fpre f') • y (fpre f')))) := by
          rw [hs_T, hsO, Matrix.one_mulVec, hGtG]
      _ = (sgn (fpre f') * sgn (fpre f')) * (SU_face (fpre f') ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y (fpre f')))) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      _ = SU_face (fpre f') ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y (fpre f'))) := by rw [hsgn2, one_mul]
lemma convexHull_triangle_combo (a b c p : OMA.S_mo_452847.Point)
    (hp : p ∈ convexHull RR ({a, b, c} : Set OMA.S_mo_452847.Point)) :
    ∃ t0 t1 t2 : RR, 0 <= t0 /\ 0 <= t1 /\ 0 <= t2 /\ t0 + t1 + t2 = 1 ∧
      p = t0 • a + t1 • b + t2 • c := by
  let S : Set OMA.S_mo_452847.Point :=
    {x | ∃ t0 t1 t2 : RR, 0 <= t0 /\ 0 <= t1 /\ 0 <= t2 /\ t0 + t1 + t2 = 1 /\ x = t0 • a + t1 • b + t2 • c}
  have hconv : Convex RR S := by
    rintro x ⟨x0,x1,x2,hx0,hx1,hx2,hxs,rfl⟩ y ⟨y0,y1,y2,hy0,hy1,hy2,hys,rfl⟩ u v hu hv huv
    refine ⟨u * x0 + v * y0, u * x1 + v * y1, u * x2 + v * y2,
      by nlinarith, by nlinarith, by nlinarith, by linear_combination u * hxs + v * hys + huv, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsub : ({a, b, c} : Set OMA.S_mo_452847.Point) ⊆ S := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  exact convexHull_min hsub hconv hp
end MO452847
open Matrix
open MO452847 (Q_hom skew3)
theorem OMA.solution : type_of% @OMA.S_mo_452847.main := by
  intro scale hscale rotation translation
  by_contra! h_all
  have h_face_pair : ∀ f : Fin 10, ∃ y : Fin 3 -> ℝ,
      WithLp.toLp 2 y ∈ convexHull ℝ (Set.range (MO452847.F_point f)) ∧
      ∀ i : Fin 3, ∃ q : ℚ, (q : ℝ) = scale * (rotation (WithLp.toLp 2 y)) i := by
    intro f
    have hp := h_all (MO452847.F_point f 0) (MO452847.F_point f 1) (MO452847.F_point f 2)
      (MO452847.F_point_mem_vertices f 0) (MO452847.F_point_mem_vertices f 1) (MO452847.F_point_mem_vertices f 2)
      (MO452847.F_point_dist f 0 1 (by decide)) (MO452847.F_point_dist f 1 2 (by decide)) (MO452847.F_point_dist f 2 0 (by decide))
    rcases hp with ⟨p1, hp1_ch, hp1_rat⟩
    rcases MO452847.convexHull_triangle_combo _ _ _ p1 hp1_ch with ⟨t0, t1, t2, ht0, ht1, ht2, hts, hp1_eq⟩
    have ha0 : MO452847.V12_pt (MO452847.anti_idx (MO452847.F_verts f 0)) ∈ OMA.S_mo_452847.vertices :=
      MO452847.V12_mem_vertices _
    have ha1 : MO452847.V12_pt (MO452847.anti_idx (MO452847.F_verts f 1)) ∈ OMA.S_mo_452847.vertices :=
      MO452847.V12_mem_vertices _
    have ha2 : MO452847.V12_pt (MO452847.anti_idx (MO452847.F_verts f 2)) ∈ OMA.S_mo_452847.vertices :=
      MO452847.V12_mem_vertices _
    have hpt0 : MO452847.V12_pt (MO452847.anti_idx (MO452847.F_verts f 0)) = -MO452847.F_point f 0 := MO452847.V12_pt_anti _
    have hpt1 : MO452847.V12_pt (MO452847.anti_idx (MO452847.F_verts f 1)) = -MO452847.F_point f 1 := MO452847.V12_pt_anti _
    have hpt2 : MO452847.V12_pt (MO452847.anti_idx (MO452847.F_verts f 2)) = -MO452847.F_point f 2 := MO452847.V12_pt_anti _
    have hd01 : dist (-MO452847.F_point f 0) (-MO452847.F_point f 1) = 2 := by
      rw [dist_neg_neg]; exact MO452847.F_point_dist f 0 1 (by decide)
    have hd12 : dist (-MO452847.F_point f 1) (-MO452847.F_point f 2) = 2 := by
      rw [dist_neg_neg]; exact MO452847.F_point_dist f 1 2 (by decide)
    have hd20 : dist (-MO452847.F_point f 2) (-MO452847.F_point f 0) = 2 := by
      rw [dist_neg_neg]; exact MO452847.F_point_dist f 2 0 (by decide)
    have hm := h_all (-MO452847.F_point f 0) (-MO452847.F_point f 1) (-MO452847.F_point f 2)
      (hpt0 ▸ ha0) (hpt1 ▸ ha1) (hpt2 ▸ ha2) hd01 hd12 hd20
    rcases hm with ⟨p2, hp2_ch, hp2_rat⟩
    rcases MO452847.convexHull_triangle_combo _ _ _ p2 hp2_ch with ⟨s0, s1, s2, hs0, hs1, hs2, hss, hp2_eq⟩
    let y1 : OMA.S_mo_452847.Point := t0 • MO452847.F_point f 0 + t1 • MO452847.F_point f 1 + t2 • MO452847.F_point f 2
    let y2 : OMA.S_mo_452847.Point := s0 • MO452847.F_point f 0 + s1 • MO452847.F_point f 1 + s2 • MO452847.F_point f 2
    let ym : OMA.S_mo_452847.Point := (1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2
    have hy1_ch : y1 ∈ convexHull ℝ (Set.range (MO452847.F_point f)) := by
      let S := convexHull ℝ (Set.range (MO452847.F_point f))
      have hconv : Convex ℝ S := convex_convexHull ℝ _
      have h0 : MO452847.F_point f 0 ∈ S := subset_convexHull ℝ _ ⟨0, rfl⟩
      have h1 : MO452847.F_point f 1 ∈ S := subset_convexHull ℝ _ ⟨1, rfl⟩
      have h2 : MO452847.F_point f 2 ∈ S := subset_convexHull ℝ _ ⟨2, rfl⟩
      by_cases h01 : t0 + t1 = 0
      · have h0z : t0 = 0 := by linarith
        have h1z : t1 = 0 := by linarith
        have h2o : t2 = 1 := by linarith
        simpa [y1, h0z, h1z, h2o] using h2
      · have hpos : 0 < t0 + t1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
        have hne : t0 + t1 ≠ 0 := ne_of_gt hpos
        have h12 : (t0 / (t0 + t1)) • MO452847.F_point f 0 + (t1 / (t0 + t1)) • MO452847.F_point f 1 ∈ S :=
          hconv h0 h1 (div_nonneg ht0 (le_of_lt hpos)) (div_nonneg ht1 (le_of_lt hpos)) (by field_simp [hne])
        have hm := hconv h12 h2 (le_of_lt hpos) ht2 hts
        convert hm using 1
        ext i; simp [y1, smul_add, smul_smul]; field_simp [hne]
    have hy2_ch : y2 ∈ convexHull ℝ (Set.range (MO452847.F_point f)) := by
      let S := convexHull ℝ (Set.range (MO452847.F_point f))
      have hconv : Convex ℝ S := convex_convexHull ℝ _
      have h0 : MO452847.F_point f 0 ∈ S := subset_convexHull ℝ _ ⟨0, rfl⟩
      have h1 : MO452847.F_point f 1 ∈ S := subset_convexHull ℝ _ ⟨1, rfl⟩
      have h2 : MO452847.F_point f 2 ∈ S := subset_convexHull ℝ _ ⟨2, rfl⟩
      by_cases h01 : s0 + s1 = 0
      · have h0z : s0 = 0 := by linarith
        have h1z : s1 = 0 := by linarith
        have h2o : s2 = 1 := by linarith
        simpa [y2, h0z, h1z, h2o] using h2
      · have hpos : 0 < s0 + s1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
        have hne : s0 + s1 ≠ 0 := ne_of_gt hpos
        have h12 : (s0 / (s0 + s1)) • MO452847.F_point f 0 + (s1 / (s0 + s1)) • MO452847.F_point f 1 ∈ S :=
          hconv h0 h1 (div_nonneg hs0 (le_of_lt hpos)) (div_nonneg hs1 (le_of_lt hpos)) (by field_simp [hne])
        have hm := hconv h12 h2 (le_of_lt hpos) hs2 hss
        convert hm using 1
        ext i; simp [y2, smul_add, smul_smul]; field_simp [hne]
    have hym_ch : ym ∈ convexHull ℝ (Set.range (MO452847.F_point f)) :=
      (convex_convexHull ℝ _ ) hy1_ch hy2_ch (by norm_num) (by norm_num) (by norm_num)
    have hp1_lin : p1 = translation + scale • rotation y1 := by
      rw [hp1_eq]; dsimp only [y1]; simp only [map_add, map_smul, smul_add, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination translation.ofLp i * hts
    have hp2_lin : p2 = translation - scale • rotation y2 := by
      rw [hp2_eq]; dsimp only [y2]; simp only [map_add, map_smul, map_neg, smul_add, smul_smul, smul_neg]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination translation.ofLp i * hss
    have hdiff_eq : (1 / 2 : ℝ) • (p1 - p2) = scale • rotation ym := by
      rw [hp1_lin, hp2_lin]
      dsimp only [ym]; simp only [map_add, map_smul]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine ⟨fun i => ym i, ?_, fun i => ?_⟩
    · exact hym_ch
    · rcases hp1_rat i with ⟨q1, hq1⟩
      rcases hp2_rat i with ⟨q2, hq2⟩
      refine ⟨(q1 - q2) / 2, ?_⟩
      have hi := congrFun (congrArg (fun p : OMA.S_mo_452847.Point => fun k => p k) hdiff_eq) i
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi
      have hym_id : (WithLp.toLp 2 fun j => ym j) = ym := rfl
      rw [hym_id, ← hi, ← hq1, ← hq2]; push_cast; ring
  let y : Fin 10 -> Fin 3 -> ℝ := fun f => Classical.choose (h_face_pair f)
  have hy_ch : ∀ f : Fin 10, WithLp.toLp 2 (y f) ∈ convexHull ℝ (Set.range (MO452847.F_point f)) :=
    fun f => (Classical.choose_spec (h_face_pair f)).1
  have hy_rat : ∀ (f : Fin 10) (i : Fin 3), ∃ q : ℚ, (q : ℝ) = scale * (rotation (WithLp.toLp 2 (y f))) i :=
    fun f => (Classical.choose_spec (h_face_pair f)).2
  let M_raw : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => (rotation (WithLp.toLp 2 (Pi.single j 1))) i
  have hM_mulVec : ∀ v : Fin 3 -> ℝ, M_raw *ᵥ v = fun i => (rotation (WithLp.toLp 2 v)) i := fun v => by
    have hv : WithLp.toLp 2 v =
        v 0 • WithLp.toLp 2 (Pi.single 0 1) + v 1 • WithLp.toLp 2 (Pi.single 1 1) + v 2 • WithLp.toLp 2 (Pi.single 2 1) := by
      ext j; fin_cases j <;> simp
    ext i
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [M_raw, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_three,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hM_orth : M_rawᵀ * M_raw = 1 := by
    ext j k
    have hi := rotation.inner_map_map (WithLp.toLp 2 (Pi.single j 1)) (WithLp.toLp 2 (Pi.single k 1))
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hi
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, M_raw, Matrix.one_apply] at hi ⊢
    fin_cases j <;> fin_cases k <;> simp at hi ⊢ <;> linarith
  have hM_det : M_raw.det = 1 \/ M_raw.det = -1 := by
    have h1 : (M_rawᵀ * M_raw).det = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := congrArg Matrix.det hM_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact sq_eq_one_iff.mp (by linear_combination h1)
  let R_mat : Matrix (Fin 3) (Fin 3) ℝ := if M_raw.det = 1 then M_raw else -M_raw
  let scale' : ℝ := if M_raw.det = 1 then scale else -scale
  have hsc'_ne : scale' ≠ 0 := by
    dsimp only [scale']; split_ifs <;> linarith
  have hR_orth : R_matᵀ * R_mat = 1 := by
    dsimp only [R_mat]; split_ifs
    · exact hM_orth
    · simp [Matrix.transpose_neg, hM_orth]
  have hR_det : R_mat.det = 1 := by
    dsimp only [R_mat]; split_ifs with h
    · exact h
    · rw [Matrix.det_neg, Fintype.card_fin]
      rcases hM_det with h1 | hm1
      · exact False.elim (h h1)
      · rw [hm1]; norm_num
  have hR_rat : ∀ (f : Fin 10) (i : Fin 3), ∃ q : ℚ, (q : ℝ) = scale' * (R_mat *ᵥ y f) i := fun f i => by
    rcases hy_rat f i with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq]
    dsimp only [R_mat, scale']
    split_ifs
    · simp [hM_mulVec]
    · simp [hM_mulVec, Matrix.neg_mulVec]
  rcases MO452847.exists_sigma with ⟨σ, hσ5, hσq⟩
  let S_R : Matrix (Fin 3) (Fin 3) ℂ := R_mat.map (fun x => σ (x : ℂ))
  let R_C : Matrix (Fin 3) (Fin 3) ℂ := R_mat.map Complex.ofReal
  let M_0 : Matrix (Fin 3) (Fin 3) ℂ := S_Rᵀ * R_C
  have hSR_orth : S_Rᵀ * S_R = 1 := by
    ext i j
    have hij := congrArg (fun x : ℝ => σ (x : ℂ)) (congrFun (congrFun hR_orth i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, S_R, Matrix.map_apply] at hij ⊢
    rw [Fin.sum_univ_three] at hij ⊢
    simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul] at hij
    split_ifs at hij ⊢ <;> simpa using hij
  have hSR_det : S_R.det = 1 := by
    have h1 := congrArg (fun x : ℝ => σ (x : ℂ)) hR_det
    rw [Matrix.det_fin_three] at h1 ⊢
    simp only [S_R, Matrix.map_apply]
    simp only [Matrix.det_fin_three, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one, map_add, map_sub, map_mul, map_one] at h1
    exact h1
  have hRC_orth : R_Cᵀ * R_C = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hR_orth i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, R_C, Matrix.map_apply] at hij ⊢
    rw [Fin.sum_univ_three] at hij ⊢
    simp only [Complex.ofReal_add, Complex.ofReal_mul] at hij
    split_ifs at hij ⊢ <;> simpa using hij
  have hRC_det : R_C.det = 1 := by
    change (Complex.ofRealHom.mapMatrix R_mat).det = 1
    rw [← RingHom.map_det, hR_det, map_one]
  have hM0_orth : M_0ᵀ * M_0 = 1 := by
    have hSR_comm : S_R * S_Rᵀ = 1 := mul_eq_one_comm.mp hSR_orth
    calc M_0ᵀ * M_0 = (R_Cᵀ * S_R) * (S_Rᵀ * R_C) := by simp [M_0, Matrix.transpose_mul]
      _ = R_Cᵀ * (S_R * S_Rᵀ) * R_C := by simp only [Matrix.mul_assoc]
      _ = R_Cᵀ * R_C := by rw [hSR_comm, Matrix.mul_one]
      _ = 1 := hRC_orth
  have hM0_det : M_0.det = 1 := by
    simp only [M_0, Matrix.det_mul, Matrix.det_transpose, hSR_det, hRC_det, mul_one]
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (M_0 i j).re
  let R2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (M_0 i j).im
  have hM0_decomp : R1.map Complex.ofReal + Complex.I • R2.map Complex.ofReal = M_0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, R1, R2, smul_eq_mul,
      mul_comm Complex.I]
    exact Complex.re_add_im (M_0 i j)
  rcases MO452847.o3_complex_normal_form R1 R2 (by rwa [hM0_decomp]) (by rwa [hM0_decomp]) with
    ⟨c, s, u, Q, hc, hcs, hu, hQ_orth, hQ_det, hR1_nf, hR2_nf⟩
  have hconst_face : ∀ f : Fin 10,
      ((MO452847.SU_face f ⬝ᵥ (R1 *ᵥ y f) : ℝ) : ℂ) + Complex.I * ((MO452847.SU_face f ⬝ᵥ (R2 *ᵥ y f) : ℝ) : ℂ) =
        (σ (scale' : ℂ) / (scale' : ℂ)) * (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    intro f
    let d : Fin 3 -> ℚ := fun i => Classical.choose (hR_rat f i)
    have hd : ∀ i : Fin 3, (d i : ℝ) = scale' * (R_mat *ᵥ y f) i := fun i => Classical.choose_spec (hR_rat f i)
    have h_sig_eq : ∀ i : Fin 3,
        σ (scale' : ℂ) * (S_R *ᵥ (fun c => σ ((y f c : ℝ) : ℂ))) i =
          (scale' : ℂ) * (R_C *ᵥ (fun c => ((y f c : ℝ) : ℂ))) i := fun i => by
      have h1 : σ ((scale' * (R_mat *ᵥ y f) i : ℝ) : ℂ) = σ ((d i : ℝ) : ℂ) := by rw [hd i]
      have h2 : σ ((d i : ℝ) : ℂ) = ((d i : ℝ) : ℂ) := by
        have hq : ((d i : ℝ) : ℂ) = ((d i : ℚ) : ℂ) := by norm_cast
        rw [hq, hσq]
      have h3 : ((d i : ℝ) : ℂ) = (scale' : ℂ) * (R_C *ᵥ (fun c => ((y f c : ℝ) : ℂ))) i := by
        rw [hd i]
        simp only [R_C, Matrix.mulVec, Matrix.map_apply, dotProduct, Fin.sum_univ_three]
        push_cast; ring
      have h12 : σ ((scale' * (R_mat *ᵥ y f) i : ℝ) : ℂ) = ((d i : ℝ) : ℂ) := h1.trans h2
      have h4 : σ ((scale' * (R_mat *ᵥ y f) i : ℝ) : ℂ) =
          σ (scale' : ℂ) * (S_R *ᵥ (fun c => σ ((y f c : ℝ) : ℂ))) i := by
        simp only [S_R, Matrix.mulVec, Matrix.map_apply, dotProduct, Fin.sum_univ_three]
        push_cast; simp only [map_add, map_mul]
      rw [← h4, h12]; exact h3
    have h_mul : σ (scale' : ℂ) • (fun c => σ ((y f c : ℝ) : ℂ)) =
        (scale' : ℂ) • (M_0 *ᵥ (fun c => ((y f c : ℝ) : ℂ))) := by
      have hvec : S_R *ᵥ (σ (scale' : ℂ) • (fun c => σ ((y f c : ℝ) : ℂ))) =
          (scale' : ℂ) • (R_C *ᵥ (fun c => ((y f c : ℝ) : ℂ))) := by
        ext i; simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; exact h_sig_eq i
      have hmul2 := congrArg (fun v => S_Rᵀ *ᵥ v) hvec
      simp only [Matrix.mulVec_mulVec, hSR_orth, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul2
      simpa [M_0, Matrix.mulVec_mulVec] using hmul2
    have hudot : MO452847.U_face f ⬝ᵥ y f = ((1 + Real.sqrt 5) / 2) ^ 2 := MO452847.U_dot_conv f (y f) (hy_ch f)
    have hsdot : (fun r => ((MO452847.SU_face f r : ℝ) : ℂ)) ⬝ᵥ (σ (scale' : ℂ) • (fun c => σ ((y f c : ℝ) : ℂ))) =
        σ (scale' : ℂ) * (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
      have h1 : σ ((MO452847.U_face f ⬝ᵥ y f : ℝ) : ℂ) =
          (fun r => ((MO452847.SU_face f r : ℝ) : ℂ)) ⬝ᵥ (fun c => σ ((y f c : ℝ) : ℂ)) := by
        simp only [dotProduct, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul,
          MO452847.sigma_U_face σ hσ5 hσq]
      have h2 : σ ((MO452847.U_face f ⬝ᵥ y f : ℝ) : ℂ) = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
        rw [hudot]
        have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hphi2 : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by nlinarith
        rw [hphi2]
        have h2c : σ (2 : ℂ) = (2 : ℂ) := by simpa using hσq 2
        have h3c : σ (3 : ℂ) = (3 : ℂ) := by simpa using hσq 3
        push_cast
        rw [map_div₀, map_add, h3c, h2c, hσ5]
        ring
      rw [dotProduct_smul, smul_eq_mul, ← h1, h2]
    rw [h_mul, dotProduct_smul, smul_eq_mul] at hsdot
    have hsc_c : (scale' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc'_ne
    have hM_dot : (fun r => ((MO452847.SU_face f r : ℝ) : ℂ)) ⬝ᵥ (M_0 *ᵥ (fun c => ((y f c : ℝ) : ℂ))) =
        ((MO452847.SU_face f ⬝ᵥ (R1 *ᵥ y f) : ℝ) : ℂ) + Complex.I * ((MO452847.SU_face f ⬝ᵥ (R2 *ᵥ y f) : ℝ) : ℂ) := by
      rw [← hM0_decomp]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_three]
      push_cast; ring
    rw [hM_dot] at hsdot
    rw [div_mul_eq_mul_div, eq_div_iff hsc_c, mul_comm _ (scale' : ℂ), hsdot]
  have hRe_zero : ∀ j k : Fin 10,
      MO452847.SU_face j ⬝ᵥ (R1 *ᵥ y j) - MO452847.SU_face k ⬝ᵥ (R1 *ᵥ y k) = 0 := fun j k => by
    have h := congrArg Complex.re ((hconst_face j).trans (hconst_face k).symm)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
    linarith
  have hIm_zero : ∀ j k : Fin 10,
      MO452847.SU_face j ⬝ᵥ (R2 *ᵥ y j) - MO452847.SU_face k ⬝ᵥ (R2 *ᵥ y k) = 0 := fun j k => by
    have h := congrArg Complex.im ((hconst_face j).trans (hconst_face k).symm)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, mul_zero, zero_add] at h
    linarith
  rcases MO452847.ico_schwarz_reduction u hu with ⟨i60, ε, hε, hu'u, hcone⟩
  let Q' : Matrix (Fin 3) (Fin 3) ℝ := (MO452847.sG_real i60) * Q * (MO452847.G_real i60)ᵀ
  let u' : Fin 3 -> ℝ := ε • ((MO452847.sG_real i60) *ᵥ u)
  have hQ'_orth : Q'ᵀ * Q' = 1 := by
    have hsO := MO452847.sG_real_orth i60
    have hGO_comm : (MO452847.G_real i60) * (MO452847.G_real i60)ᵀ = 1 :=
      mul_eq_one_comm.mp (MO452847.G_real_orth i60)
    calc Q'ᵀ * Q' = ((MO452847.G_real i60) * Qᵀ * (MO452847.sG_real i60)ᵀ) * ((MO452847.sG_real i60) * Q * (MO452847.G_real i60)ᵀ) := by
          simp [Q', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (MO452847.G_real i60) * (Qᵀ * ((MO452847.sG_real i60)ᵀ * (MO452847.sG_real i60)) * Q) * (MO452847.G_real i60)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (MO452847.G_real i60) * (Qᵀ * Q) * (MO452847.G_real i60)ᵀ := by rw [hsO, Matrix.mul_one]
      _ = (MO452847.G_real i60) * (MO452847.G_real i60)ᵀ := by rw [hQ_orth, Matrix.mul_one]
      _ = 1 := hGO_comm
  have hQ'_det : Q'.det = 1 := by
    simp only [Q', Matrix.det_mul, Matrix.det_transpose, MO452847.sG_real_det i60, MO452847.G_real_det i60, hQ_det, mul_one]
  rcases MO452847.so3_exists_quat Q' hQ'_orth hQ'_det with ⟨q, hq0, hqu, hQq⟩
  rcases MO452847.pullback_I60_vals i60 Q u ε hε y hy_ch with ⟨y', hy'_ch, hy'_pull⟩
  have hR1_expr : ∀ f : Fin 10,
      MO452847.SU_face f ⬝ᵥ (R1 *ᵥ y f) =
        c * (MO452847.SU_face f ⬝ᵥ (Q *ᵥ y f) - (1 - c⁻¹) * ((MO452847.SU_face f ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f)))) := fun f => by
    rw [hR1_nf, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hv : (Matrix.vecMulVec u u *ᵥ (Q *ᵥ y f)) = (u ⬝ᵥ (Q *ᵥ y f)) • u := by
      ext r; simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hv, dotProduct_smul, smul_eq_mul]; ring
  have hR2_expr : ∀ f : Fin 10,
      MO452847.SU_face f ⬝ᵥ (R2 *ᵥ y f) = s * (MO452847.SU_face f ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y f))) := fun f => by
    rw [hR2_nf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]
  rcases lt_or_ge (c⁻¹) (199 / 200) with hcinv_lt | hcinv_ge
  · have hc_gt1 : 1 < c := (inv_lt_one_iff₀.mp (by linarith)).resolve_left (by linarith)
    have hs_ne : s ≠ 0 := by
      intro hs0; rw [hs0] at hcs; nlinarith
    rcases MO452847.t2_caps_cover q hq0 hqu u' hu'u hcone with ⟨jf, kf, _, h_t2⟩
    rcases hy'_pull jf with ⟨fj, hj_re, hj_uu, hj_im⟩
    rcases hy'_pull kf with ⟨fk, hk_re, hk_uu, hk_im⟩
    rcases h_t2 (y' jf) (y' kf) (hy'_ch jf) (hy'_ch kf) with him | ⟨hre, hB⟩
    · have him_eq : MO452847.SU_face jf ⬝ᵥ (skew3 u' *ᵥ (Q_hom q *ᵥ y' jf)) -
          MO452847.SU_face kf ⬝ᵥ (skew3 u' *ᵥ (Q_hom q *ᵥ y' kf)) =
          ε * (MO452847.SU_face fj ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y fj)) -
               MO452847.SU_face fk ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y fk))) := by
        rw [hQq]; dsimp only [Q', u'] at hj_im hk_im ⊢; rw [hj_im, hk_im]; ring
      have him0 : MO452847.SU_face fj ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y fj)) -
          MO452847.SU_face fk ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y fk)) = 0 := by
        have h0 := hIm_zero fj fk
        rw [hR2_expr fj, hR2_expr fk] at h0
        have : s * (MO452847.SU_face fj ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y fj)) -
             MO452847.SU_face fk ⬝ᵥ (skew3 u *ᵥ (Q *ᵥ y fk))) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hs_ne
      rw [him_eq, him0, mul_zero] at him
      linarith
    · have hRe0 := hRe_zero fj fk
      rw [hR1_expr fj, hR1_expr fk] at hRe0
      have hc0 : 0 < c := by linarith
      have hdiv : (MO452847.SU_face fj ⬝ᵥ (Q *ᵥ y fj) - MO452847.SU_face fk ⬝ᵥ (Q *ᵥ y fk)) -
          (1 - c⁻¹) * ((MO452847.SU_face fj ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fj)) -
                       (MO452847.SU_face fk ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fk))) = 0 := by
        have : c * ((MO452847.SU_face fj ⬝ᵥ (Q *ᵥ y fj) - MO452847.SU_face fk ⬝ᵥ (Q *ᵥ y fk)) -
            (1 - c⁻¹) * ((MO452847.SU_face fj ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fj)) -
                         (MO452847.SU_face fk ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fk)))) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hc0)
      have hre_pull : MO452847.SU_face jf ⬝ᵥ (Q_hom q *ᵥ y' jf) - MO452847.SU_face kf ⬝ᵥ (Q_hom q *ᵥ y' kf) =
          MO452847.SU_face fj ⬝ᵥ (Q *ᵥ y fj) - MO452847.SU_face fk ⬝ᵥ (Q *ᵥ y fk) := by
        rw [hQq]; dsimp only [Q'] at hj_re hk_re ⊢; rw [hj_re, hk_re]
      have huu_pull : (MO452847.SU_face jf ⬝ᵥ u') * (u' ⬝ᵥ (Q_hom q *ᵥ y' jf)) -
          (MO452847.SU_face kf ⬝ᵥ u') * (u' ⬝ᵥ (Q_hom q *ᵥ y' kf)) =
          (MO452847.SU_face fj ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fj)) -
          (MO452847.SU_face fk ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fk)) := by
        rw [hQq]; dsimp only [Q', u'] at hj_uu hk_uu ⊢; rw [hj_uu, hk_uu]
      have hB_eq : MO452847.B_form jf kf q (y' jf) (y' kf) u' u' =
          (MO452847.SU_face fj ⬝ᵥ (Q *ᵥ y fj) - MO452847.SU_face fk ⬝ᵥ (Q *ᵥ y fk)) -
          ((MO452847.SU_face fj ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fj)) -
           (MO452847.SU_face fk ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y fk))) := by
        dsimp only [MO452847.B_form]
        rw [hu'u, one_mul, hre_pull, huu_pull]
      rw [← hre_pull] at hdiv
      have hcomb : c⁻¹ * (MO452847.SU_face jf ⬝ᵥ (Q_hom q *ᵥ y' jf) - MO452847.SU_face kf ⬝ᵥ (Q_hom q *ᵥ y' kf)) +
          (1 - c⁻¹) * MO452847.B_form jf kf q (y' jf) (y' kf) u' u' = 0 := by
        rw [hB_eq, hre_pull]; linarith
      have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
      have h1m_pos : 0 < 1 - c⁻¹ := by linarith
      have h1 : 0 < c⁻¹ * (MO452847.SU_face jf ⬝ᵥ (Q_hom q *ᵥ y' jf) - MO452847.SU_face kf ⬝ᵥ (Q_hom q *ᵥ y' kf)) :=
        mul_pos hc_inv_pos hre
      have h2 : 0 < (1 - c⁻¹) * MO452847.B_form jf kf q (y' jf) (y' kf) u' u' :=
        mul_pos h1m_pos hB
      linarith
  · rcases MO452847.a4_q_reduction q hq0 hqu with ⟨jA, qA, hqA0, hqAu, hqA1, hqA2, hqA13, hqA23, hQqA⟩
    rcases MO452847.t1_caps_cover qA hqA0 hqAu ⟨hqA1, hqA2, hqA13, hqA23⟩ with ⟨jf, kf, _, h_t1⟩
    let j60 : Fin 60 := ⟨jA.1, Nat.lt_trans jA.2 (by decide)⟩
    have hsG_eq : MO452847.sG_real j60 = MO452847.G_real j60 := MO452847.sG_real_eq_G_real_A4 jA
    have hQqA' : MO452847.Q_hom qA = MO452847.sG_real j60 * MO452847.Q_hom q * (MO452847.G_real j60)ᵀ := by
      rw [hsG_eq]; exact hQqA
    rcases MO452847.pullback_I60_vals j60 (MO452847.Q_hom q) u' 1 (Or.inl rfl) y' hy'_ch with ⟨y'', hy''_ch, hy''_pull⟩
    rcases hy''_pull jf with ⟨fA1, h1_re, _, _⟩
    rcases hy''_pull kf with ⟨fA2, h2_re, _, _⟩
    rcases hy'_pull fA1 with ⟨f1, hf1_re, _, _⟩
    rcases hy'_pull fA2 with ⟨f2, hf2_re, _, _⟩
    have hgt := h_t1 (y'' jf) (y'' kf) (hy''_ch jf) (hy''_ch kf)
    have hD_re_eq : MO452847.SU_face jf ⬝ᵥ (MO452847.Q_hom qA *ᵥ y'' jf) -
        MO452847.SU_face kf ⬝ᵥ (MO452847.Q_hom qA *ᵥ y'' kf) =
        MO452847.SU_face f1 ⬝ᵥ (Q *ᵥ y f1) - MO452847.SU_face f2 ⬝ᵥ (Q *ᵥ y f2) := by
      rw [hQqA']
      rw [h1_re, h2_re, hQq]
      rw [hf1_re, hf2_re]
    have hRe0 := hRe_zero f1 f2
    rw [hR1_expr f1, hR1_expr f2] at hRe0
    have hc0 : 0 < c := by linarith
    have hdiv : MO452847.SU_face f1 ⬝ᵥ (Q *ᵥ y f1) - MO452847.SU_face f2 ⬝ᵥ (Q *ᵥ y f2) =
        (1 - c⁻¹) * ((MO452847.SU_face f1 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f1)) -
                     (MO452847.SU_face f2 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f2))) := by
      have : c * ((MO452847.SU_face f1 ⬝ᵥ (Q *ᵥ y f1) - MO452847.SU_face f2 ⬝ᵥ (Q *ᵥ y f2)) -
          (1 - c⁻¹) * ((MO452847.SU_face f1 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f1)) -
                       (MO452847.SU_face f2 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f2)))) = 0 := by linarith
      have hsub0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hc0)
      linarith
    have hc_le : 1 - c⁻¹ <= 1 / 200 := by linarith
    have hc_nn : 0 <= 1 - c⁻¹ := by
      have : c⁻¹ <= 1 := inv_le_one_of_one_le₀ hc
      linarith
    have hcb : |(MO452847.SU_face f1 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f1)) -
        (MO452847.SU_face f2 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f2))| <= 8039 / 1220 :=
      MO452847.C_im_bound_lemma f1 f2 u (y f1) (y f2) Q hu hQ_orth (hy_ch f1) (hy_ch f2)
    have hle_prod : (MO452847.SU_face f1 ⬝ᵥ (Q *ᵥ y f1) - MO452847.SU_face f2 ⬝ᵥ (Q *ᵥ y f2)) ≤
        (1 / 200 : ℝ) * (8039 / 1220) := by
      rw [hdiv]
      calc (1 - c⁻¹) * ((MO452847.SU_face f1 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f1)) -
                        (MO452847.SU_face f2 ⬝ᵥ u) * (u ⬝ᵥ (Q *ᵥ y f2)))
          <= (1 - c⁻¹) * (8039 / 1220) := mul_le_mul_of_nonneg_left (abs_le.mp hcb).2 hc_nn
        _ <= (1 / 200 : ℝ) * (8039 / 1220) := mul_le_mul_of_nonneg_right hc_le (by norm_num)
    linarith [hgt, hD_re_eq, hle_prod]
