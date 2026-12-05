import OMAStatements.S_mo_322584

open OMA.S_mo_322584
open scoped TensorProduct

noncomputable section

private abbrev R := Polynomial Coeff
private abbrev Shift := Multiplicative ℕ
private abbrev Dual := TrivSqZeroExt ℚ ℚ

private def shiftedVariable (n : Shift) : R :=
  Polynomial.X + Polynomial.C ((n.toAdd : Coeff) * (Polynomial.X : Coeff) ^ 2)

local instance : MulSemiringAction Shift R where
  smul n p := p.comp (shiftedVariable n)
  one_smul p := by
    change p.comp (shiftedVariable 1) = p
    simp [shiftedVariable, toAdd_one]
  mul_smul n m p := by
    change p.comp (shiftedVariable (n * m)) = (p.comp (shiftedVariable m)).comp (shiftedVariable n)
    rw [Polynomial.comp_assoc]
    congr 1
    simp [shiftedVariable, Nat.cast_add, add_mul]
    all_goals ring
  smul_zero n := Polynomial.zero_comp
  smul_add n p q := Polynomial.add_comp
  smul_one n := Polynomial.one_comp
  smul_mul n p q := Polynomial.mul_comp p q (shiftedVariable n)

local instance : SMulCommClass Shift ℚ R where
  smul_comm n c p := by
    change (c • p).comp (shiftedVariable n) = c • p.comp (shiftedVariable n)
    exact Polynomial.smul_comp c p (shiftedVariable n)

-- Use the ring and algebra projections consistently in the tensor products.
private def ExampleAlgebra := SkewPolynomial R

local instance : Ring ExampleAlgebra := SkewPolynomial.instRing

local instance : Algebra ℚ ExampleAlgebra := inferInstanceAs (Algebra ℚ (SkewPolynomial R))

private def exampleMonomial (i : ℕ) (r : R) : ExampleAlgebra := SkewPolynomial.monomial i r

private theorem exampleMonomial_mul (i k : ℕ) (r s : R) :
    exampleMonomial i r * exampleMonomial k s =
      exampleMonomial (i + k) (r * (Multiplicative.ofAdd i • s)) := by
  exact (SkewPolynomial.monomial_mul_monomial i k r s).trans
    (congrArg (fun q => SkewPolynomial.monomial (i + k) (r * q))
      (SkewPolynomial.φ_iterate_apply i s))

private theorem exampleMonomial_sub (i : ℕ) (r s : R) :
    exampleMonomial i (r - s) = exampleMonomial i r - exampleMonomial i s :=
  SkewPolynomial.monomial_sub i

private def normalForm : ExampleAlgebra ≃ₗ[ℚ] NormalForm :=
  (SkewMonoidAlgebra.coeffLinearEquiv (S := ℚ)).trans (Finsupp.domLCongr Multiplicative.toAdd)

private theorem normalForm_apply (p : ExampleAlgebra) (i : ℕ) :
    normalForm p i = SkewPolynomial.coeff p i := by
  change (Finsupp.domCongr Multiplicative.toAdd (SkewMonoidAlgebra.coeff p)) i = _
  exact Finsupp.equivMapDomain_apply _ _ _

private theorem normalForm_monomial (i : ℕ) (r : R) :
    normalForm (exampleMonomial i r) = Finsupp.single i r := by
  apply Finsupp.ext
  intro k
  rw [normalForm_apply]
  change SkewPolynomial.coeff (SkewPolynomial.monomial i r) k = _
  simp only [SkewPolynomial.coeff_monomial, Finsupp.single_apply]

private theorem shift_degree (p : R) (n : Shift) :
    (p.comp (shiftedVariable n)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp]
  simp only [shiftedVariable, Polynomial.natDegree_X_add_C, mul_one]

private theorem shift_coeff_top (p : R) (n : Shift) (j : ℕ) (hj : p.natDegree ≤ j) :
    (p.comp (shiftedVariable n)).coeff j = p.coeff j := by
  obtain he | hlt := eq_or_lt_of_le hj
  · subst j
    have hlead : (p.comp (shiftedVariable n)).leadingCoeff = p.leadingCoeff := by
      have hn : (shiftedVariable n).natDegree ≠ 0 := by
        simpa only [shiftedVariable, Polynomial.natDegree_X_add_C] using Nat.one_ne_zero
      rw [Polynomial.leadingCoeff_comp hn]
      simp only [shiftedVariable, Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
    simpa only [Polynomial.leadingCoeff, shift_degree] using hlead
  · have hlt' : (p.comp (shiftedVariable n)).natDegree < j := by simpa only [shift_degree] using hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt', Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private theorem top_product_coeff (i j l b : ℕ) (r s : Coeff) (hb : j + l ≤ b) :
    (Polynomial.monomial j r *
      (Polynomial.monomial l s).comp (shiftedVariable (Multiplicative.ofAdd i))).coeff b =
    (Polynomial.monomial (j + l) (r * s)).coeff b := by
  have hr : (Polynomial.monomial j r).natDegree ≤ j := Polynomial.natDegree_monomial_le r
  have hs : (Polynomial.monomial l s).natDegree ≤ l := Polynomial.natDegree_monomial_le s
  have hs' : ((Polynomial.monomial l s).comp (shiftedVariable (Multiplicative.ofAdd i))).natDegree ≤ l :=
    by simpa only [shift_degree] using hs
  obtain he | hlt := eq_or_lt_of_le hb
  · subst b
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hr hs', shift_coeff_top _ _ _ hs]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (Polynomial.natDegree_mul_le.trans_lt ((Nat.add_le_add hr hs').trans_lt hlt)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_monomial_le (r * s)).trans_lt hlt)]

private theorem polynomialAssociatedGraded : HasPolynomialAssociatedGraded ExampleAlgebra := by
  refine ⟨normalForm, ?_, ?_⟩
  · change normalForm (exampleMonomial 0 1) = _
    simpa only [normalMonomial, Polynomial.monomial_zero_one] using normalForm_monomial 0 1
  · intro i j k l r s a b hb
    have h₁ : normalForm.symm (normalMonomial i j r) =
        exampleMonomial i (Polynomial.monomial j r) := by
      apply normalForm.injective
      simp only [LinearEquiv.apply_symm_apply, normalForm_monomial, normalMonomial]
    have h₂ : normalForm.symm (normalMonomial k l s) =
        exampleMonomial k (Polynomial.monomial l s) := by
      apply normalForm.injective
      simp only [LinearEquiv.apply_symm_apply, normalForm_monomial, normalMonomial]
    rw [h₁, h₂, exampleMonomial_mul, normalForm_monomial]
    by_cases ha : i + k = a
    · subst a
      rw [show (Multiplicative.ofAdd i : Shift) • Polynomial.monomial l s =
        (Polynomial.monomial l s).comp (shiftedVariable (Multiplicative.ofAdd i)) from rfl]
      simpa only [normalMonomial, Finsupp.single_eq_same] using top_product_coeff i j l b r s hb
    · simp [normalMonomial, ha]

private def infinitesimal : Dual := TrivSqZeroExt.inr 1

private def zJet : Coeff →ₐ[ℚ] Dual := Polynomial.aeval infinitesimal

private def coefficientJet : R →ₐ[ℚ] Dual where
  __ := Polynomial.eval₂RingHom zJet.toRingHom 0
  commutes' q := by
    change (Polynomial.C (algebraMap ℚ Coeff q)).eval₂ zJet.toRingHom 0 = _
    rw [Polynomial.eval₂_C]
    exact zJet.commutes q

private theorem coefficientJet_shift (n : Shift) (p : R) :
    coefficientJet (n • p) = coefficientJet p := by
  change (p.comp (shiftedVariable n)).eval₂ zJet.toRingHom 0 = p.eval₂ zJet.toRingHom 0
  rw [Polynomial.eval₂_comp]
  have hz : zJet.toRingHom ((Polynomial.X : Coeff) ^ 2) = 0 := by
    simp [zJet, infinitesimal, pow_two]
  have h : (shiftedVariable n).eval₂ zJet.toRingHom 0 = 0 := by
    rw [shiftedVariable, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_mul, hz, mul_zero, add_zero]
  rw [h]

private def jet : ExampleAlgebra →ₐ[ℚ] Dual :=
  SkewMonoidAlgebra.liftNCAlgHom coefficientJet (1 : Shift →* Dual)
    (by
      intro p n
      simpa only [MonoidHom.one_apply, mul_one, one_mul] using coefficientJet_shift n p)

private theorem jet_monomial (n : ℕ) (p : R) :
    jet (exampleMonomial n p) = coefficientJet p := by
  change SkewMonoidAlgebra.liftNC (coefficientJet.toRingHom.toAddMonoidHom)
    (1 : Shift →* Dual) (SkewMonoidAlgebra.single (Multiplicative.ofAdd n) p) = _
  rw [SkewMonoidAlgebra.liftNC_single, MonoidHom.one_apply, mul_one]
  all_goals rfl

private def augmentation : ExampleAlgebra →ₐ[ℚ] ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp jet

private def delta : ExampleAlgebra →ₗ[ℚ] ℚ :=
  (TrivSqZeroExt.sndHom ℚ ℚ).comp jet.toLinearMap

private theorem delta_mul (a b : ExampleAlgebra) :
    delta (a * b) = augmentation a * delta b + delta a * augmentation b := by
  change (jet (a * b)).snd = (jet a).fst * (jet b).snd + (jet a).snd * (jet b).fst
  rw [map_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]

private def detect : ExampleAlgebra ⊗[ℚ] ExampleAlgebra →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map delta delta)

private theorem detect_tmul (a b : ExampleAlgebra) :
    detect (a ⊗ₜ[ℚ] b) = delta a * delta b := by
  simp [detect, smul_eq_mul]

private theorem detect_alternating : alternatingChains ExampleAlgebra ≤ LinearMap.ker detect := by
  unfold alternatingChains
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change detect (a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a) = 0
  simp [detect_tmul, mul_comm]

private theorem detect_boundaries : boundaries augmentation ≤ LinearMap.ker detect := by
  unfold boundaries
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, b, c⟩, rfl⟩
  change detect (barThree augmentation a b c) = 0
  simp only [barThree, map_sub, map_add, map_smul, detect_tmul, delta_mul, smul_eq_mul]
  ring

private def t : ExampleAlgebra := exampleMonomial 1 1
private def y : ExampleAlgebra := exampleMonomial 0 Polynomial.X
private def z : ExampleAlgebra := exampleMonomial 0 (Polynomial.C Polynomial.X)
private def zt : ExampleAlgebra := exampleMonomial 1 (Polynomial.C Polynomial.X)

private theorem jet_t : jet t = 1 := by
  rw [t, jet_monomial, map_one]

private theorem jet_y : jet y = 0 := by
  rw [y, jet_monomial]
  exact Polynomial.eval₂_X _ _

private theorem jet_z : jet z = infinitesimal := by
  rw [z, jet_monomial]
  change (Polynomial.C (Polynomial.X : Coeff)).eval₂ zJet.toRingHom 0 = _
  simp [zJet]

private theorem jet_zt : jet zt = infinitesimal := by
  rw [zt, jet_monomial]
  exact (jet_monomial 0 (Polynomial.C Polynomial.X)).symm.trans jet_z

private theorem relation_t_y : t * y - y * t = z * zt := by
  unfold t y z zt
  simp only [exampleMonomial_mul, Nat.add_zero, Nat.zero_add, ofAdd_zero, one_smul, one_mul, mul_one]
  change exampleMonomial 1
      ((Polynomial.X : R).comp (shiftedVariable (Multiplicative.ofAdd 1))) -
    exampleMonomial 1 (Polynomial.X : R) =
    exampleMonomial 1 (Polynomial.C (Polynomial.X : Coeff) * Polynomial.C Polynomial.X)
  rw [← exampleMonomial_sub]
  apply congrArg (exampleMonomial 1)
  rw [Polynomial.X_comp, ← Polynomial.C_mul]
  change Polynomial.X + Polynomial.C ((1 : Coeff) * (Polynomial.X : Coeff) ^ 2) -
    Polynomial.X = Polynomial.C ((Polynomial.X : Coeff) * Polynomial.X)
  simp only [one_mul, pow_two, add_sub_cancel_left]

private theorem relation : (t - 1) * y - y * (t - 1) = z * zt := by
  rw [sub_mul, mul_sub, one_mul, mul_one,
    show t * y - y - (y * t - y) = t * y - y * t by abel, relation_t_y]

private theorem barTwo_tmul (a b : ExampleAlgebra) :
    barTwo augmentation (a ⊗ₜ[ℚ] b) = augmentation a • b - a * b + augmentation b • a :=
  rfl

private theorem not_surjective : ¬ DegreeTwoSurjective augmentation := by
  intro h
  let cycle := (t - 1) ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] (t - 1) - z ⊗ₜ[ℚ] zt
  have ht : augmentation (t - 1) = 0 := by
    simp [augmentation, jet_t]
  have hy : augmentation y = 0 := by
    simp [augmentation, jet_y]
  have hz : augmentation z = 0 := by
    simp [augmentation, jet_z, infinitesimal]
  have hzt : augmentation zt = 0 := by
    simp [augmentation, jet_zt, infinitesimal]
  have hc : barTwo augmentation cycle = 0 := by
    simp only [cycle, map_sub, barTwo_tmul, ht, hy, hz, hzt, zero_smul, zero_sub, add_zero]
    calc
      -((t - 1) * y) - -(y * (t - 1)) - -(z * zt) =
          z * zt - ((t - 1) * y - y * (t - 1)) := by abel
      _ = 0 := by simp only [relation, sub_self]
  obtain ⟨w, hw, _, hw'⟩ := h cycle hc
  have hw0 : detect w = 0 := detect_alternating hw
  have hdiff : detect (cycle - w) = 0 := detect_boundaries hw'
  rw [map_sub, hw0, sub_zero] at hdiff
  have hz1 : delta z = 1 := by
    simp [delta, jet_z, infinitesimal]
  have hzt1 : delta zt = 1 := by
    simp [delta, jet_zt, infinitesimal]
  have hc' : detect cycle = -1 := by
    simp [cycle, detect_tmul, hz1, hzt1, mul_comm]
  rw [hc'] at hdiff
  norm_num at hdiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322584.main) := by
  intro h
  exact not_surjective (h ExampleAlgebra polynomialAssociatedGraded augmentation)

end

