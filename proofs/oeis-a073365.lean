import OMAStatements.S_oeis_a073365

open scoped IntermediateField.algebraAdjoinAdjoin

namespace OMA.A073365

private lemma algIndep_of_le_trdeg (n : ℕ) (x : Fin n → ℂ)
    (hle : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x))) :
    AlgebraicIndependent ℚ x := by
  let S : Set ℂ := Set.range x
  let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ S
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have htr : Algebra.trdeg ℚ A = Algebra.trdeg ℚ E := by
    have hadd : Algebra.trdeg ℚ (↥A) + Algebra.trdeg (↥A) (↥E) = Algebra.trdeg ℚ (↥E) :=
      trdeg_add_eq ℚ (↥A)
    have h0 : Algebra.trdeg (↥A) (↥E) = 0 := trdeg_eq_zero
    rw [h0, add_zero] at hadd
    exact hadd
  let xA : Fin n → A := fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin ℚ (Set.range xA) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have himg : (Subalgebra.val A) '' Set.range xA = S := by
      ext z
      simp [S, xA]
    have hy' : y ∈ Algebra.adjoin ℚ ((Subalgebra.val A) '' Set.range xA) := by
      rw [himg]
      exact hy
    rw [Algebra.adjoin_image] at hy'
    rcases Subalgebra.mem_map.mp hy' with ⟨z, hz, rfl⟩
    exact hz
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range xA)) A := by
    rw [htop]
    refine ⟨fun ⟨y, hy⟩ => ?_⟩
    exact ⟨Polynomial.X - Polynomial.C ⟨⟨y, hy⟩, trivial⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩
  have hle' : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ A := by
    simpa [htr] using hle
  have htb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ xA hle'
  exact htb.1.map' (f := Subalgebra.val A) Subtype.val_injective

private lemma trdeg_adjoin_le_of_subset_adjoin_I {n : ℕ} (x : Fin n → ℂ) (T : Set ℂ)
    (hT : T ⊆ (IntermediateField.adjoin ℚ (insert Complex.I (Set.range x)) : Set ℂ)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) := by
  let E₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range x)
  let E₁ : IntermediateField (↥E₀) ℂ := IntermediateField.adjoin (↥E₀) ({Complex.I} : Set ℂ)
  let E₁Q : IntermediateField ℚ ℂ := E₁.restrictScalars ℚ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ T
  have hE₀E₁ : (E₀ : Set ℂ) ⊆ (E₁Q : Set ℂ) := by
    intro y hy
    change y ∈ E₁
    exact E₁.algebraMap_mem ⟨y, hy⟩
  have hIE₁ : Complex.I ∈ (E₁Q : Set ℂ) := by
    change Complex.I ∈ E₁
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton Complex.I)
  have hsubE₁ : IntermediateField.adjoin ℚ (insert Complex.I (Set.range x)) ≤ E₁Q := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | hy)
    · exact hIE₁
    · exact hE₀E₁ (IntermediateField.subset_adjoin _ _ hy)
  have hKE₁ : K ≤ E₁Q := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun y hy => hsubE₁ (hT hy)
  have hle1 : Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ E₁Q :=
    trdeg_le_of_injective (IntermediateField.inclusion hKE₁)
      (IntermediateField.inclusion_injective hKE₁)
  have hIint : IsIntegral (↥E₀) Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
    · simp
  have : FiniteDimensional (↥E₀) (↥E₁) := IntermediateField.adjoin.finiteDimensional hIint
  have hadd : Algebra.trdeg ℚ (↥E₀) + Algebra.trdeg (↥E₀) (↥E₁) = Algebra.trdeg ℚ (↥E₁) :=
    trdeg_add_eq ℚ (↥E₀)
  have h0 : Algebra.trdeg (↥E₀) (↥E₁) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at hadd
  have heq : Algebra.trdeg ℚ E₁Q = Algebra.trdeg ℚ E₀ := hadd.symm
  exact le_trans hle1 heq.le

private lemma one_lt_log_pi : 1 < Real.log Real.pi := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3 : Real.exp 1 < Real.pi := by linarith
  rw [← Real.exp_lt_exp]
  rwa [Real.exp_log Real.pi_pos]

private lemma linearIndep_two :
    LinearIndependent ℚ ![Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Algebra.smul_def, eq_ratCast] at hc
  have him := congrArg Complex.im hc
  have hre := congrArg Complex.re hc
  simp at him hre
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  fin_cases i
  · exact him
  · simpa [hpi1.ne', (by linarith : Real.pi ≠ -1)] using hre

private lemma algIndep_pi_log_pi (hS : OMA.S_oeis_a073365.SchanuelConjecture) :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)] := by
  let z : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ)]
  have htrS := hS 2 z linearIndep_two
  let x : Fin 2 → ℂ := ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)]
  have hT : Set.range z ∪ Set.range (Complex.exp ∘ z) ⊆
      (IntermediateField.adjoin ℚ (insert Complex.I (Set.range x)) : Set ℂ) := by
    let F := IntermediateField.adjoin ℚ (insert Complex.I (Set.range x))
    have hI : Complex.I ∈ F := IntermediateField.subset_adjoin _ _ (Or.inl rfl)
    have hx0 : (Real.pi : ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)
    have hx1 : (Real.log Real.pi : ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact F.mul_mem hI hx0
      · exact hx1
    · fin_cases i
      · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ F
        rw [mul_comm, Complex.exp_pi_mul_I]
        exact F.neg_mem F.one_mem
      · change Complex.exp (Real.log Real.pi : ℂ) ∈ F
        rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
        exact hx0
  have htrle := trdeg_adjoin_le_of_subset_adjoin_I x _ hT
  exact algIndep_of_le_trdeg 2 x (le_trans htrS htrle)

private lemma poly_ne_zero_of_eval_one_two {P : MvPolynomial (Fin 2) ℚ}
    (h : MvPolynomial.eval ![1, 2] P ≠ 0) : P ≠ 0 := by
  intro hP
  subst hP
  simp at h

private lemma linearIndep_three
    (hind : AlgebraicIndependent ℚ ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)]) :
    LinearIndependent ℚ
      ![Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ),
        (Real.log (Real.log Real.pi) : ℂ)] := by
  have hlog : 0 < Real.log Real.pi := lt_trans zero_lt_one one_lt_log_pi
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Algebra.smul_def, eq_ratCast] at hc
  have him := congrArg Complex.im hc
  have hre := congrArg Complex.re hc
  simp at him hre
  have hc0 : c 0 = 0 := him
  have hc2 : c 2 = 0 := by
    by_contra hc2ne
    let d₁ : ℕ := (c 1).den
    let d₂ : ℕ := (c 2).den
    have hd1 : 0 < d₁ := Nat.pos_of_ne_zero (c 1).den_nz
    have hd2 : 0 < d₂ := Nat.pos_of_ne_zero (c 2).den_nz
    let u : ℤ := (c 1).num * (d₂ : ℤ)
    let v : ℤ := (c 2).num * (d₁ : ℤ)
    have hv : v ≠ 0 := by
      have hnum : (c 2).num ≠ 0 := Rat.num_ne_zero.mpr hc2ne
      exact mul_ne_zero hnum (Int.natCast_ne_zero.mpr hd1.ne')
    have hmul : (u : ℝ) * Real.log Real.pi + (v : ℝ) * Real.log (Real.log Real.pi) = 0 := by
      have hq1 : (c 1 : ℝ) * d₁ = (c 1).num := by
        dsimp only [d₁]
        rw [Rat.cast_def]
        have : ((c 1).den : ℝ) ≠ 0 := by positivity
        field_simp
      have hq2 : (c 2 : ℝ) * d₂ = (c 2).num := by
        dsimp only [d₂]
        rw [Rat.cast_def]
        have : ((c 2).den : ℝ) ≠ 0 := by positivity
        field_simp
      have hscaled := congrArg (· * ((d₁ : ℝ) * d₂)) hre
      simp only [zero_mul] at hscaled
      calc
        (u : ℝ) * Real.log Real.pi + (v : ℝ) * Real.log (Real.log Real.pi)
          = ((c 1).num : ℝ) * d₂ * Real.log Real.pi +
              ((c 2).num : ℝ) * d₁ * Real.log (Real.log Real.pi) := by
              simp [u, v]
        _ = ((c 1 : ℝ) * d₁) * d₂ * Real.log Real.pi +
              ((c 2 : ℝ) * d₂) * d₁ * Real.log (Real.log Real.pi) := by
              rw [hq1, hq2]
        _ = ((c 1 : ℝ) * Real.log Real.pi + (c 2 : ℝ) * Real.log (Real.log Real.pi)) *
              ((d₁ : ℝ) * d₂) := by ring
        _ = 0 := hscaled
    have hexp : Real.pi ^ u * (Real.log Real.pi) ^ v = 1 := by
      have he : Real.exp ((u : ℝ) * Real.log Real.pi + (v : ℝ) * Real.log (Real.log Real.pi)) = 1 := by
        rw [hmul, Real.exp_zero]
      rw [Real.exp_add, mul_comm (u : ℝ), mul_comm (v : ℝ),
        ← Real.rpow_def_of_pos Real.pi_pos, ← Real.rpow_def_of_pos hlog,
        Real.rpow_intCast, Real.rpow_intCast] at he
      exact he
    have hexpC : (Real.pi : ℂ) ^ u * (Real.log Real.pi : ℂ) ^ v = 1 := by
      exact_mod_cast hexp
    have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hlog0 : (Real.log Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog.ne'
    set a := u.natAbs
    set b := v.natAbs
    have hb : 1 ≤ b := Int.natAbs_pos.mpr hv
    have haeval : ∀ (P : MvPolynomial (Fin 2) ℚ),
        MvPolynomial.aeval ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)] P = 0 →
        MvPolynomial.eval ![1, 2] P ≠ 0 → False := by
      intro P hzero hne
      have hP0 := poly_ne_zero_of_eval_one_two hne
      exact hP0 (algebraicIndependent_iff.mp hind P hzero)
    rcases le_or_gt 0 u with hu | hu <;> rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · have hu' : (u : ℤ) = (a : ℤ) := Int.natAbs_of_nonneg hu |>.symm
      have hv' : (v : ℤ) = -(b : ℤ) := by omega
      rw [hu', hv', zpow_natCast, zpow_neg, zpow_natCast] at hexpC
      have hrel : (Real.pi : ℂ) ^ a - (Real.log Real.pi : ℂ) ^ b = 0 := by
        have hpow : (Real.log Real.pi : ℂ) ^ b ≠ 0 := pow_ne_zero b hlog0
        field_simp at hexpC
        exact sub_eq_zero.mpr hexpC
      let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ a - MvPolynomial.X 1 ^ b
      refine haeval P (by simp [P, hrel]) ?_
      simp only [P, map_sub, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow]
      have : (2 : ℚ) ≤ (2 : ℚ) ^ b := by
        exact_mod_cast Nat.le_self_pow (by omega : b ≠ 0) 2
      linarith
    · have hu' : (u : ℤ) = (a : ℤ) := Int.natAbs_of_nonneg hu |>.symm
      have hv' : (v : ℤ) = (b : ℤ) := Int.natAbs_of_nonneg hvpos.le |>.symm
      rw [hu', hv', zpow_natCast, zpow_natCast] at hexpC
      let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - 1
      refine haeval P (by simp [P, hexpC]) ?_
      simp only [P, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
      have : (2 : ℚ) ≤ (2 : ℚ) ^ b := by
        exact_mod_cast Nat.le_self_pow (by omega : b ≠ 0) 2
      linarith
    · have hu' : (u : ℤ) = -(a : ℤ) := by omega
      have hv' : (v : ℤ) = -(b : ℤ) := by omega
      rw [hu', hv', zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hexpC
      have hrel : 1 - (Real.pi : ℂ) ^ a * (Real.log Real.pi : ℂ) ^ b = 0 := by
        have hpow1 : (Real.pi : ℂ) ^ a ≠ 0 := pow_ne_zero a hπ0
        have hpow2 : (Real.log Real.pi : ℂ) ^ b ≠ 0 := pow_ne_zero b hlog0
        field_simp at hexpC
        exact sub_eq_zero.mpr hexpC
      let P : MvPolynomial (Fin 2) ℚ := 1 - MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b
      refine haeval P (by simp [P, hrel]) ?_
      simp only [P, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
      have : (2 : ℚ) ≤ (2 : ℚ) ^ b := by
        exact_mod_cast Nat.le_self_pow (by omega : b ≠ 0) 2
      linarith
    · have hu' : (u : ℤ) = -(a : ℤ) := by omega
      have hv' : (v : ℤ) = (b : ℤ) := Int.natAbs_of_nonneg hvpos.le |>.symm
      rw [hu', hv', zpow_neg, zpow_natCast, zpow_natCast] at hexpC
      have hrel : (Real.log Real.pi : ℂ) ^ b - (Real.pi : ℂ) ^ a = 0 := by
        have hpow1 : (Real.pi : ℂ) ^ a ≠ 0 := pow_ne_zero a hπ0
        field_simp at hexpC
        exact sub_eq_zero.mpr hexpC
      let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ b - MvPolynomial.X 0 ^ a
      refine haeval P (by simp [P, hrel]) ?_
      simp only [P, map_sub, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow]
      have : (2 : ℚ) ≤ (2 : ℚ) ^ b := by
        exact_mod_cast Nat.le_self_pow (by omega : b ≠ 0) 2
      linarith
  have hc1 : c 1 = 0 := by
    rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hre
    simpa [hlog.ne'] using hre
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

end OMA.A073365

open OMA.S_oeis_a073365 OMA.A073365 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073365.main := by
  intro hS
  have hind2 := algIndep_pi_log_pi hS
  have hlog : 0 < Real.log Real.pi := lt_trans zero_lt_one one_lt_log_pi
  let z : Fin 3 → ℂ :=
    ![Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ), (Real.log (Real.log Real.pi) : ℂ)]
  have htrS := hS 3 z (linearIndep_three hind2)
  let x : Fin 3 → ℂ :=
    ![(Real.pi : ℂ), (Real.log Real.pi : ℂ), (Real.log (Real.log Real.pi) : ℂ)]
  have hT : Set.range z ∪ Set.range (Complex.exp ∘ z) ⊆
      (IntermediateField.adjoin ℚ (insert Complex.I (Set.range x)) : Set ℂ) := by
    let F := IntermediateField.adjoin ℚ (insert Complex.I (Set.range x))
    have hI : Complex.I ∈ F := IntermediateField.subset_adjoin _ _ (Or.inl rfl)
    have hx0 : (Real.pi : ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)
    have hx1 : (Real.log Real.pi : ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)
    have hx2 : (Real.log (Real.log Real.pi) : ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨2, rfl⟩)
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact F.mul_mem hI hx0
      · exact hx1
      · exact hx2
    · fin_cases i
      · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ F
        rw [mul_comm, Complex.exp_pi_mul_I]
        exact F.neg_mem F.one_mem
      · change Complex.exp (Real.log Real.pi : ℂ) ∈ F
        rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
        exact hx0
      · change Complex.exp (Real.log (Real.log Real.pi) : ℂ) ∈ F
        rw [← Complex.ofReal_exp, Real.exp_log hlog]
        exact hx1
  have htrle := trdeg_adjoin_le_of_subset_adjoin_I x _ hT
  have hind3 := algIndep_of_le_trdeg 3 x (le_trans htrS htrle)
  have hsub := hind3.comp ![2, 0] (fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢)
  convert hsub using 1
  ext i
  fin_cases i <;> simp [x]
