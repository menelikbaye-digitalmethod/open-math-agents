import OMAStatements.S_mo_178058
import Mathlib

namespace OMA.P_mo_178058

open MeasureTheory

/-- Zero sets of nonzero polynomials are null for products of atomless measures. -/
theorem null_zero (ν : Measure ℝ) [SigmaFinite ν] [NullSingletonClass ν] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
      Measure.pi (fun _ : Fin n => ν) {x | MvPolynomial.eval x P = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx =>
        hP (MvPolynomial.funext fun y => by simpa [Subsingleton.elim y x] using hx)
    rw [this, measure_empty]
  | succ n ih =>
    intro P hP
    set Q := MvPolynomial.finSuccEquiv ℝ n P with hQ
    have hlc : Q.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by simpa [Q] using hP)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    set S : Set (ℝ × (Fin n → ℝ)) :=
      {q | Polynomial.eval q.1 (Polynomial.map (MvPolynomial.eval q.2) Q) = 0} with hS
    have hpre : {x : Fin (n + 1) → ℝ | MvPolynomial.eval x P = 0} = e ⁻¹' S := by
      ext x
      have hx : e x = (x 0, Fin.tail x) := by
        ext j
        · simp [e, MeasurableEquiv.piFinSuccAbove_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      rw [Set.mem_preimage, hx, hS, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hQ,
        ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    rw [hpre, hmp.measure_preimage_equiv]
    have hSm : MeasurableSet S := by
      refine (isClosed_eq ?_ continuous_const).measurableSet
      simpa only [Function.comp_def, MvPolynomial.eval_eq_eval_mv_eval', ← hQ] using
        (MvPolynomial.continuous_eval P).comp
          (show Continuous (fun q : ℝ × (Fin n → ℝ) => Fin.cons q.1 q.2) by fun_prop)
    rw [Measure.prod_apply_symm hSm]
    have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => ν),
        MvPolynomial.eval y Q.leadingCoeff ≠ 0 := by
      rw [ae_iff]; simpa using ih _ hlc
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hae] with y hy
    have hm : Polynomial.map (MvPolynomial.eval y) Q ≠ 0 :=
      fun h => hy (by
        simpa [Polynomial.coeff_map] using congrArg (fun r => Polynomial.coeff r Q.natDegree) h)
    simpa [hS, Polynomial.IsRoot] using (Polynomial.finite_setOfPred_isRoot hm).measure_zero (μ := ν)



open OMA.S_mo_178058

theorem null_fintype {σ : Type*} [Fintype σ] (ν : Measure ℝ) [SigmaFinite ν]
    [NullSingletonClass ν] (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    Measure.pi (fun _ : σ => ν) {x | MvPolynomial.eval x P = 0} = 0 := by
  set f := Fintype.equivFin σ
  have hP' : MvPolynomial.rename f P ≠ 0 := by
    simpa only [map_zero] using (MvPolynomial.rename_injective f f.injective).ne hP
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) => ν) f
  have key := null_zero ν _ _ hP'
  rw [← hmp.measure_preimage_equiv] at key
  simpa [MeasurableEquiv.piCongrLeft, MvPolynomial.eval_rename, Function.comp_def] using key

theorem mem_idx {κ d : ℕ} (j : Fin κ → ℕ) : j ∈ idx κ d ↔ ∑ i, j i ≤ d := by
  simp only [idx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem card_idx (κ d : ℕ) : Fintype.card (idx κ d) = p κ d := by
  rw [← Nat.card_eq_fintype_card]
  have e1 : (idx κ d) ≃ {j : Fin κ → ℕ // ∑ i, j i ≤ d} :=
    Equiv.subtypeEquivRight fun j => mem_idx j
  have e2 : {j : Fin κ → ℕ // ∑ i, j i ≤ d} ≃ {P : Fin (κ + 1) → ℕ // ∑ i, P i = d} :=
    { toFun := fun j => ⟨Fin.cons (d - ∑ i, j.1 i) j.1, by
        rw [Fin.sum_cons]; have := j.2; omega⟩
      invFun := fun P => ⟨Fin.tail P.1, by
        have := P.2; rw [Fin.sum_univ_succ] at this; simp only [Fin.tail]; omega⟩
      left_inv := fun j => by ext i; simp
      right_inv := fun P => by
        ext i
        refine Fin.cases ?_ ?_ i
        · have := P.2; rw [Fin.sum_univ_succ] at this
          simp only [Fin.cons_zero, Fin.tail]; omega
        · intro i; simp [Fin.tail] }
  rw [Nat.card_congr (e1.trans (e2.trans (Sym.equivNatSumOfFintype (Fin (κ + 1)) d).symm)),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin, p]
  rw [show κ + 1 + d - 1 = κ + d by omega, Nat.choose_symm_add]

noncomputable def nu : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-1) 1)

instance : IsProbabilityMeasure nu := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite <;> simp [Real.volume_Icc]

instance : NullSingletonClass nu :=
  ⟨fun a => ProbabilityTheory.cond_absolutelyContinuous (measure_singleton a)⟩

theorem unif_eq (κ : ℕ) : unif κ = Measure.pi fun _ : Fin κ => nu := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hc : MeasurableSet (cube κ) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [unif, ProbabilityTheory.cond_apply hc, cube, ← Set.pi_inter_distrib, volume_pi_pi,
    volume_pi_pi]
  simp only [nu, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ENNReal.inv_pow]

theorem pi_unif (κ m : ℕ) : (Measure.pi fun _ : Fin m => unif κ) =
    (Measure.pi fun _ : Fin m × Fin κ => nu).map (MeasurableEquiv.curry (Fin m) (Fin κ) ℝ) := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin κ) => nu)
  simp only [Measure.infinitePi_eq_pi] at h
  rw [h]
  simp only [unif_eq]


open MvPolynomial in
/-- The determinant as a polynomial in the coordinates `x (l, i)`. -/
noncomputable def polyMat {κ m : ℕ} (g : Fin m → Fin κ → ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin κ) ℝ) :=
  Matrix.of fun l l' => ∏ i, X (l, i) ^ g l' i

open MvPolynomial in
theorem prod_X {κ m : ℕ} (g : Fin m → Fin κ → ℕ) (τ : Equiv.Perm (Fin m)) :
    (∏ l', ∏ i, (X (τ l', i) : MvPolynomial (Fin m × Fin κ) ℝ) ^ g l' i) =
      monomial (Finsupp.equivFunOnFinite.symm fun q => g (τ.symm q.1) q.2) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  rw [Fintype.prod_prod_type, ← Equiv.prod_comp τ (fun l => ∏ i, X (l, i) ^ g (τ.symm l) i)]
  simp

open MvPolynomial in
theorem det_ne_zero {κ m : ℕ} (g : Fin m → Fin κ → ℕ) (hg : Function.Injective g) :
    (polyMat g).det ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.equivFunOnFinite.symm fun q : Fin m × Fin κ => g q.1 q.2)) h
  rw [Matrix.det_apply] at this
  simp only [polyMat, Matrix.of_apply, prod_X, coeff_sum, coeff_zero, Units.smul_def,
    coeff_smul, coeff_monomial] at this
  rw [Finset.sum_eq_single 1] at this
  · rw [if_pos, Equiv.Perm.sign_one, Units.val_one, one_smul] at this
    · exact one_ne_zero this
    · rfl
  · intro τ _ hτ
    rw [if_neg, smul_zero]
    intro heq
    apply hτ
    have h2 := congrArg (fun F => (Finsupp.equivFunOnFinite F)) heq
    simp only [Equiv.apply_symm_apply] at h2
    refine Equiv.ext fun l => ?_
    have h3 : g (τ.symm l) = g l := funext fun i => congrFun h2 (l, i)
    have := hg h3
    rw [Equiv.symm_apply_eq] at this
    exact this.symm
  · simp

theorem solution' : ∀ κ d : ℕ, ∀ᵐ s ∂(Measure.pi fun _ : Fin (p κ d) => unif κ),
    ∃ N : Matrix (idx κ d) (Fin (p κ d)) ℝ,
      vandermonde κ d s * N = 1 ∧ N * vandermonde κ d s = 1 := by
  intro κ d
  let e : Fin (p κ d) ≃ idx κ d := (Fintype.equivFinOfCardEq (card_idx κ d)).symm
  let g : Fin (p κ d) → Fin κ → ℕ := fun l => (e l : Fin κ → ℕ)
  have hg : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
  have hnull := null_fintype nu _ (det_ne_zero g hg)
  rw [pi_unif, ae_iff, MeasurableEquiv.map_apply]
  refine measure_mono_null ?_ hnull
  intro x hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  by_contra hD
  apply hx
  set s := MeasurableEquiv.curry (Fin (p κ d)) (Fin κ) ℝ x with hs
  set A : Matrix (Fin (p κ d)) (Fin (p κ d)) ℝ :=
    Matrix.of fun l l' => vandermonde κ d s l (e l') with hAdef
  have hA : A.det = MvPolynomial.eval x (polyMat g).det := by
    rw [RingHom.map_det]
    congr 1
    ext l l'
    simp [hAdef, polyMat, vandermonde, g, hs, MeasurableEquiv.coe_curry]
  have hu : IsUnit A.det := by rw [hA]; exact isUnit_iff_ne_zero.mpr hD
  have hV : vandermonde κ d s = A.submatrix id e.symm := by ext l j; simp [hAdef]
  refine ⟨A⁻¹.submatrix e.symm id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, Matrix.mul_nonsing_inv _ hu,
      Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.nonsing_inv_mul _ hu, Matrix.submatrix_one_equiv]

end OMA.P_mo_178058

theorem OMA.solution : type_of% @OMA.S_mo_178058.main := OMA.P_mo_178058.solution'
