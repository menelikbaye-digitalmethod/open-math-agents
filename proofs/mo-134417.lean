import OMAStatements.S_mo_134417

open OMA.S_mo_134417

namespace OMA.S_mo_134417_Proof

private abbrev R2 := MvPolynomial (Fin 2) ℝ
private abbrev PS2 := MvPowerSeries (Fin 2) ℝ
private abbrev Rx := Polynomial ℝ

private lemma coeff_f_20 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 2) f = 1 := by
  simp only [f, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simp at this
  have h2 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single (0 : Fin 2) 2 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simp at this
  simp [h1, h2]

private lemma coeff_f_02 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 2) f = 1 := by
  simp only [f, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have h1 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 2 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simp at this
  have h2 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single (1 : Fin 2) 2 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
    simp at this
  simp [h1, h2]

private lemma coeff_f_03 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 3) f = -1 := by
  simp only [f, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have h1 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 3 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simp at this
  have h2 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 3 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
    simp at this
  simp [h1, h2]

private lemma coeff_f_11 :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) f = 0 := by
  simp only [f, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have h1 : Finsupp.single (0 : Fin 2) 2 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
    simp at this
  have h2 : Finsupp.single (1 : Fin 2) 2 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simp at this
  have h3 : Finsupp.single (1 : Fin 2) 3 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := fun h => by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simp at this
  simp [h1, h2, h3]

private lemma not_homogeneous_f : ¬ ∃ d : ℕ, f.IsHomogeneous d := by
  rintro ⟨d, hd⟩
  have h2 : d = 2 := by
    have := hd (d := Finsupp.single (0 : Fin 2) 2) (by rw [coeff_f_20]; norm_num)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this.symm
  have h3 : d = 3 := by
    have := hd (d := Finsupp.single (1 : Fin 2) 3) (by rw [coeff_f_03]; norm_num)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this.symm
  omega

private lemma f_ne_zero : f ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 2)) h
  rw [coeff_f_20, MvPolynomial.coeff_zero] at this
  norm_num at this

private lemma irreducible_toMvPowerSeries_f : Irreducible (MvPolynomial.toMvPowerSeries f) := by
  have hconst_f : MvPowerSeries.constantCoeff (MvPolynomial.toMvPowerSeries f) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq]
    simp [f]
  refine ⟨?_, ?_⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, hconst_f]
    exact not_isUnit_zero
  · intro g h hgh
    by_contra hnot
    push Not at hnot
    obtain ⟨hg_nu, hh_nu⟩ := hnot
    have hg0 : MvPowerSeries.coeff 0 g = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
      by_contra hc
      exact hg_nu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc))
    have hh0 : MvPowerSeries.coeff 0 h = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
      by_contra hc
      exact hh_nu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc))
    let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let c₀ := MvPowerSeries.coeff e₀ g
    let c₁ := MvPowerSeries.coeff e₁ g
    let d₀ := MvPowerSeries.coeff e₀ h
    let d₁ := MvPowerSeries.coeff e₁ h
    have h20 : c₀ * d₀ = 1 := by
      have h1 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2) (g * h) = 1 := by
        rw [← hgh, MvPolynomial.coeff_coe, coeff_f_20]
      rw [MvPowerSeries.coeff_mul] at h1
      have hsum :
          ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 2) 2),
            MvPowerSeries.coeff uv.1 g * MvPowerSeries.coeff uv.2 h = c₀ * d₀ := by
        rw [Finset.sum_eq_single (e₀, e₀)]
        · intro uv huv hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          have h0 : uv.1 0 + uv.2 0 = 2 := by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) huv
            simpa using this
          have h1' : uv.1 1 + uv.2 1 = 0 := by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) huv
            simpa using this
          by_cases hu1 : uv.1 0 = 0
          · have : uv.1 = 0 := by ext i; fin_cases i <;> simp <;> omega
            rw [this, hg0, zero_mul]
          · by_cases hu2 : uv.2 0 = 0
            · have : uv.2 = 0 := by ext i; fin_cases i <;> simp <;> omega
              rw [this, hh0, mul_zero]
            · exfalso
              apply hne
              ext i
              · fin_cases i <;> simp [e₀] <;> omega
              · fin_cases i <;> simp [e₀] <;> omega
        · intro hmem
          exfalso
          apply hmem
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; fin_cases i <;> simp [e₀]
      linarith
    have h02 : c₁ * d₁ = 1 := by
      have h1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 2) (g * h) = 1 := by
        rw [← hgh, MvPolynomial.coeff_coe, coeff_f_02]
      rw [MvPowerSeries.coeff_mul] at h1
      have hsum :
          ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (1 : Fin 2) 2),
            MvPowerSeries.coeff uv.1 g * MvPowerSeries.coeff uv.2 h = c₁ * d₁ := by
        rw [Finset.sum_eq_single (e₁, e₁)]
        · intro uv huv hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          have h0 : uv.1 0 + uv.2 0 = 0 := by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) huv
            simpa using this
          have h1' : uv.1 1 + uv.2 1 = 2 := by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) huv
            simpa using this
          by_cases hu1 : uv.1 1 = 0
          · have : uv.1 = 0 := by ext i; fin_cases i <;> simp <;> omega
            rw [this, hg0, zero_mul]
          · by_cases hu2 : uv.2 1 = 0
            · have : uv.2 = 0 := by ext i; fin_cases i <;> simp <;> omega
              rw [this, hh0, mul_zero]
            · exfalso
              apply hne
              ext i
              · fin_cases i <;> simp [e₁] <;> omega
              · fin_cases i <;> simp [e₁] <;> omega
        · intro hmem
          exfalso
          apply hmem
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; fin_cases i <;> simp [e₁]
      linarith
    have h11 : c₀ * d₁ + c₁ * d₀ = 0 := by
      have h1 : MvPowerSeries.coeff (e₀ + e₁) (g * h) = 0 := by
        rw [← hgh, MvPolynomial.coeff_coe, coeff_f_11]
      rw [MvPowerSeries.coeff_mul] at h1
      have hpair_ne : (e₀, e₁) ≠ (e₁, e₀) := fun h => by
        have := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 0) h
        simp [e₀, e₁] at this
      have hpair_sub : ({(e₀, e₁), (e₁, e₀)} : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))) ⊆
          Finset.HasAntidiagonal.antidiagonal (e₀ + e₁) := by
        intro uv huv
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        simp only [Finset.mem_insert, Finset.mem_singleton] at huv
        rcases huv with rfl | rfl
        · rfl
        · exact add_comm e₁ e₀
      have hsum :
          ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal (e₀ + e₁),
            MvPowerSeries.coeff uv.1 g * MvPowerSeries.coeff uv.2 h =
          ∑ uv ∈ ({(e₀, e₁), (e₁, e₀)} : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))),
            MvPowerSeries.coeff uv.1 g * MvPowerSeries.coeff uv.2 h := by
        symm
        refine Finset.sum_subset hpair_sub fun uv huv hnotmem => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        have h0 : uv.1 0 + uv.2 0 = 1 := by
          have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) huv
          simpa [e₀, e₁] using this
        have h1' : uv.1 1 + uv.2 1 = 1 := by
          have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) huv
          simpa [e₀, e₁] using this
        by_cases hu0 : uv.1 0 = 0
        · by_cases hu1 : uv.1 1 = 0
          · have : uv.1 = 0 := by ext i; fin_cases i <;> simp <;> omega
            rw [this, hg0, zero_mul]
          · exfalso
            apply hnotmem
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right
            ext i
            · fin_cases i <;> simp [e₁] <;> omega
            · fin_cases i <;> simp [e₀] <;> omega
        · by_cases hu1 : uv.1 1 = 0
          · exfalso
            apply hnotmem
            simp only [Finset.mem_insert, Finset.mem_singleton]
            left
            ext i
            · fin_cases i <;> simp [e₀] <;> omega
            · fin_cases i <;> simp [e₁] <;> omega
          · have : uv.2 = 0 := by ext i; fin_cases i <;> simp <;> omega
            rw [this, hh0, mul_zero]
      rw [hsum, Finset.sum_pair hpair_ne] at h1
      exact h1
    have hsq : (c₀ * d₁) ^ 2 + 1 = 0 := by
      calc
        (c₀ * d₁) ^ 2 + 1
          = (c₀ * d₁) * (c₀ * d₁ + c₁ * d₀) - (c₀ * d₀) * (c₁ * d₁) + 1 := by ring
        _ = 0 := by rw [h11, h20, h02]; ring
    nlinarith [sq_nonneg (c₀ * d₁)]

private noncomputable def φ : R2 →ₐ[ℝ] Rx :=
  MvPolynomial.aeval ![Polynomial.X * (Polynomial.X ^ 2 + 1), Polynomial.X ^ 2 + 1]

private lemma φ_f : φ f = 0 := by
  simp only [φ, f, map_sub, map_add, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma reduce_mod_f (g : R2) :
    ∃ p q : Rx,
      g - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p +
        MvPolynomial.X (0 : Fin 2) * Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q) ∈
      Ideal.span {f} := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    refine ⟨Polynomial.C r, 0, ?_⟩
    simp
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨p₁, q₁, h₁⟩ := h₁
    obtain ⟨p₂, q₂, h₂⟩ := h₂
    refine ⟨p₁ + p₂, q₁ + q₂, ?_⟩
    have heq :
        g₁ + g₂ -
          (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) (p₁ + p₂) +
            MvPolynomial.X (0 : Fin 2) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) (q₁ + q₂)) =
        (g₁ - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p₁ +
          MvPolynomial.X (0 : Fin 2) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q₁)) +
        (g₂ - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p₂ +
          MvPolynomial.X (0 : Fin 2) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q₂)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ h₁ h₂
  | mul_X g i ih =>
    obtain ⟨p, q, hg⟩ := ih
    fin_cases i
    · refine ⟨(Polynomial.X ^ 3 - Polynomial.X ^ 2) * q, p, ?_⟩
      change g * MvPolynomial.X (0 : Fin 2) -
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ))
            ((Polynomial.X ^ 3 - Polynomial.X ^ 2) * q) +
          MvPolynomial.X (0 : Fin 2) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p) ∈ Ideal.span {f}
      have heq :
          g * MvPolynomial.X (0 : Fin 2) -
            (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ))
                ((Polynomial.X ^ 3 - Polynomial.X ^ 2) * q) +
              MvPolynomial.X (0 : Fin 2) *
                Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p) =
          (g - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p +
            MvPolynomial.X (0 : Fin 2) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q)) *
            MvPolynomial.X (0 : Fin 2) +
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q * f := by
        simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, f]
        ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hg)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f)))
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      change g * MvPolynomial.X (1 : Fin 2) -
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) (p * Polynomial.X) +
          MvPolynomial.X (0 : Fin 2) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) (q * Polynomial.X)) ∈
        Ideal.span {f}
      have heq :
          g * MvPolynomial.X (1 : Fin 2) -
            (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) (p * Polynomial.X) +
              MvPolynomial.X (0 : Fin 2) *
                Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) (q * Polynomial.X)) =
          (g - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p +
            MvPolynomial.X (0 : Fin 2) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q)) *
            MvPolynomial.X (1 : Fin 2) := by
        simp only [map_mul, Polynomial.aeval_X]
        ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ hg

private lemma φ_aeval_X1 (p : Rx) :
    φ (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p) =
      p.comp (Polynomial.X ^ 2 + 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.add_comp, hp, hq]
  | monomial n r =>
    have hX1 : φ (MvPolynomial.X (1 : Fin 2)) = Polynomial.X ^ 2 + 1 := by simp [φ]
    rw [Polynomial.aeval_monomial, map_mul, map_pow, φ.commutes, Polynomial.algebraMap_eq,
      hX1, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]

private lemma comp_X_sq_add_one_eq_zero {p : Rx} (hp : p.comp (Polynomial.X ^ 2 + 1) = 0) :
    p = 0 := by
  by_contra hne
  have hmon : (Polynomial.X ^ 2 + 1 : Rx).Monic := by
    have : Polynomial.X ^ 2 + (1 : Rx) = Polynomial.X ^ 2 + Polynomial.C 1 := by simp
    rw [this]
    exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hdeg : (Polynomial.X ^ 2 + 1 : Rx).natDegree = 2 := by
    have : Polynomial.X ^ 2 + (1 : Rx) = Polynomial.X ^ 2 + Polynomial.C 1 := by simp
    rw [this]
    exact Polynomial.natDegree_X_pow_add_C
  have hlc : (p.comp (Polynomial.X ^ 2 + 1)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by omega), hmon.leadingCoeff, one_pow, mul_one]
  rw [hp, Polynomial.leadingCoeff_zero] at hlc
  exact hne (Polynomial.leadingCoeff_eq_zero.mp hlc.symm)

private lemma ker_φ : RingHom.ker φ.toRingHom = Ideal.span {f} := by
  refine le_antisymm ?_ ?_
  · intro g hg
    obtain ⟨p, q, hred⟩ := reduce_mod_f g
    have hspan_le : Ideal.span {f} ≤ RingHom.ker φ.toRingHom :=
      Ideal.span_le.mpr (by simp [Set.singleton_subset_iff, φ_f])
    have hred0 : φ (g - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) p +
        MvPolynomial.X (0 : Fin 2) *
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2) (R := ℝ)) q)) = 0 :=
      hspan_le hred
    have h0 : p.comp (Polynomial.X ^ 2 + 1) +
        Polynomial.X * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1) = 0 := by
      rw [map_sub, show φ g = 0 from hg, zero_sub, neg_eq_zero, map_add, map_mul,
        φ_aeval_X1, φ_aeval_X1] at hred0
      simpa [φ] using hred0
    have hneg : p.comp (Polynomial.X ^ 2 + 1) -
        Polynomial.X * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1) = 0 := by
      have hc := congrArg (fun r : Rx => r.comp (-Polynomial.X)) h0
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.comp_assoc,
        Polynomial.zero_comp, Polynomial.X_comp, Polynomial.pow_comp, Polynomial.one_comp] at hc
      have hsq : (-Polynomial.X : Rx) ^ 2 + 1 = Polynomial.X ^ 2 + 1 := by ring
      rw [hsq] at hc
      calc
        p.comp (Polynomial.X ^ 2 + 1) -
            Polynomial.X * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1)
          = p.comp (Polynomial.X ^ 2 + 1) +
              (-Polynomial.X) * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1) := by ring
        _ = 0 := hc
    have hp0 : p.comp (Polynomial.X ^ 2 + 1) = 0 := by
      have h2 : (2 : Rx) * p.comp (Polynomial.X ^ 2 + 1) = 0 := by
        calc
          (2 : Rx) * p.comp (Polynomial.X ^ 2 + 1)
            = (p.comp (Polynomial.X ^ 2 + 1) +
                Polynomial.X * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1)) +
              (p.comp (Polynomial.X ^ 2 + 1) -
                Polynomial.X * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1)) := by ring
          _ = 0 := by rw [h0, hneg, add_zero]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hq0 : q.comp (Polynomial.X ^ 2 + 1) = 0 := by
      have hmul : Polynomial.X * (Polynomial.X ^ 2 + 1) * q.comp (Polynomial.X ^ 2 + 1) = 0 := by
        rw [hp0, zero_add] at h0
        exact h0
      have hX_ne : (Polynomial.X : Rx) ≠ 0 := Polynomial.X_ne_zero
      have hX2_ne : (Polynomial.X ^ 2 + 1 : Rx) ≠ 0 := fun h => by
        have := congrArg (Polynomial.eval (0 : ℝ)) h
        simp at this
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hX_ne hX2_ne)
    have hp : p = 0 := comp_X_sq_add_one_eq_zero hp0
    have hq : q = 0 := comp_X_sq_add_one_eq_zero hq0
    simpa [hp, hq] using hred
  · exact Ideal.span_le.mpr (by simp [Set.singleton_subset_iff, φ_f])

private lemma span_f_isPrime : (Ideal.span {f}).IsPrime := by
  rw [← ker_φ]
  exact RingHom.ker_isPrime φ.toRingHom

private lemma irreducible_f : Irreducible f :=
  ((Ideal.span_singleton_prime f_ne_zero).mp span_f_isPrime).irreducible

private instance isDomain_B : IsDomain B := by
  have : (Ideal.span {f}).IsPrime := span_f_isPrime
  exact Ideal.Quotient.isDomain (Ideal.span {f})

private noncomputable def φB : B →ₐ[ℝ] Rx :=
  Ideal.Quotient.liftₐ (Ideal.span {f}) φ fun _ ha => by
    rw [← ker_φ] at ha
    exact ha

private lemma φB_injective : Function.Injective φB := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_φ]
  exact hx

private noncomputable def aBar : B :=
  Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X 0)

private noncomputable def bBar : B :=
  Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X 1)

private lemma φB_aBar : φB aBar = Polynomial.X * (Polynomial.X ^ 2 + 1) := by
  change φ (MvPolynomial.X 0) = _
  simp [φ]

private lemma φB_bBar : φB bBar = Polynomial.X ^ 2 + 1 := by
  change φ (MvPolynomial.X 1) = _
  simp [φ]

private lemma bBar_ne_zero : bBar ≠ 0 := fun h => by
  have h0 := congrArg (fun p : B => Polynomial.eval (0 : ℝ) (φB p)) h
  simp [φB_bBar] at h0

private lemma aBar_sq_eq : aBar ^ 2 + bBar ^ 2 - bBar ^ 3 = 0 := by
  have : aBar ^ 2 + bBar ^ 2 - bBar ^ 3 = Ideal.Quotient.mk (Ideal.span {f}) f := by
    symm
    change Ideal.Quotient.mk (Ideal.span {f})
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 ^ 3) = _
    rw [map_sub, map_add, map_pow, map_pow, map_pow]
    rfl
  rw [this, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton f)

private lemma m_isMaximal : m.IsMaximal := by
  let ev0 : B →+* ℝ :=
    Ideal.Quotient.lift (Ideal.span {f}) (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℝ))
      fun g hg => by
        rw [Ideal.mem_span_singleton] at hg
        obtain ⟨q, rfl⟩ := hg
        simp [f]
  have hev0_surj : Function.Surjective ev0 := fun r =>
    ⟨Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.C r), by simp [ev0]⟩
  have hm_eq : m = RingHom.ker ev0 := by
    refine le_antisymm ?_ ?_
    · rw [m, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [ev0]
    · intro x hx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hcg : MvPolynomial.constantCoeff g = 0 := hx
      have hg_span : g ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set R2) := by
        rw [g.as_sum]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hd_ne : d ≠ 0 := fun h0 => by
          rw [h0] at hd
          exact MvPolynomial.mem_support_iff.mp hd (by simpa [MvPolynomial.constantCoeff_eq] using hcg)
        have hpos : 0 < d 0 ∨ 0 < d 1 := by
          by_contra h
          push Not at h
          apply hd_ne
          ext i; fin_cases i <;> simp <;> omega
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        refine Ideal.mul_mem_left _ _ ?_
        rcases hpos with h0 | h1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h0)
          rw [hk, pow_succ, mul_assoc]
          exact Ideal.mul_mem_left _ _
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h1)
          rw [hk, pow_succ, ← mul_assoc]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have : Ideal.Quotient.mk (Ideal.span {f}) g ∈
          Ideal.map (Ideal.Quotient.mk (Ideal.span {f}))
            (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set R2)) :=
        Ideal.mem_map_of_mem _ hg_span
      simpa [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, m] using this
  rw [hm_eq]
  exact RingHom.ker_isMaximal_of_surjective ev0 hev0_surj

private lemma irreducible_X_sq_add_one : Irreducible (Polynomial.X ^ 2 + 1 : Rx) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Rx).natDegree = 2 := by
    have : Polynomial.X ^ 2 + (1 : Rx) = Polynomial.X ^ 2 + Polynomial.C 1 := by simp
    rw [this]
    exact Polynomial.natDegree_X_pow_add_C
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hu0 : u ≠ 0 := fun h => by
      rw [h, zero_mul] at huv
      have := congrArg (Polynomial.eval (0 : ℝ)) huv
      simp at this
    have hv0 : v ≠ 0 := fun h => by
      rw [h, mul_zero] at huv
      have := congrArg (Polynomial.eval (0 : ℝ)) huv
      simp at this
    have hsum : u.natDegree + v.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
    by_cases hdu : u.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdu]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hu0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdu, hc, map_zero])))
    · by_cases hdv : v.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdv]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hv0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdv, hc, map_zero])))
      · exfalso
        have hdu1 : u.natDegree = 1 := by omega
        have hlc : u.coeff 1 ≠ 0 := by
          rw [← hdu1, Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr hu0
        let r : ℝ := -u.coeff 0 / u.coeff 1
        have hu_eq : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) :=
          Polynomial.eq_X_add_C_of_degree_le_one
            (Polynomial.degree_le_of_natDegree_le (le_of_eq hdu1))
        have hur : u.eval r = 0 := by
          rw [hu_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [r]
          field_simp [hlc]
          ring
        have h0 : r ^ 2 + 1 = 0 := by
          have := congrArg (Polynomial.eval r) huv
          simp [hur] at this
          exact this
        nlinarith [sq_nonneg r]

private noncomputable def Q₀ : Ideal Rx :=
  Ideal.span {Polynomial.X ^ 2 + 1}

private lemma Q₀_isMaximal : Q₀.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_X_sq_add_one

private lemma normEquiv_exists :
    ∃ e : Rx ≃ₐ[ℝ] C, ∀ b : B, e (φB b) = algebraMap B C b := by
  let K := FractionRing B
  let L := FractionRing Rx
  have hinj_BL : Function.Injective ((algebraMap Rx L).comp φB.toRingHom) :=
    (IsFractionRing.injective Rx L).comp φB_injective
  let φK_ring : K →+* L := IsFractionRing.lift hinj_BL
  have hφK_algB : ∀ b : B, φK_ring (algebraMap B K b) = algebraMap Rx L (φB b) :=
    fun b => IsFractionRing.lift_algebraMap hinj_BL b
  have hφK_inj : Function.Injective φK_ring :=
    RingHom.injective φK_ring
  let t : K := algebraMap B K aBar / algebraMap B K bBar
  have hb_ne : algebraMap B K bBar ≠ 0 :=
    fun h => bBar_ne_zero (IsFractionRing.injective B K (by rwa [map_zero]))
  have hφK_t : φK_ring t = algebraMap Rx L Polynomial.X := by
    rw [show t = algebraMap B K aBar / algebraMap B K bBar from rfl,
      map_div₀, hφK_algB, hφK_algB, φB_aBar, φB_bBar, map_mul]
    have hX2_ne : algebraMap Rx L (Polynomial.X ^ 2 + 1) ≠ 0 := fun h => by
      have h0 : (Polynomial.X ^ 2 + 1 : Rx) = 0 :=
        IsFractionRing.injective Rx L (by rwa [map_zero])
      have := congrArg (Polynomial.eval (0 : ℝ)) h0
      simp at this
    exact mul_div_cancel_right₀ _ hX2_ne
  have ht_int : IsIntegral B t := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (1 - bBar), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C (1 - bBar) (by norm_num)
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_sub, map_one]
      have hsq : (algebraMap B K aBar) ^ 2 + (algebraMap B K bBar) ^ 2 -
          (algebraMap B K bBar) ^ 3 = 0 := by
        rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_sub, aBar_sq_eq, map_zero]
      have hmul : (t ^ 2 + (1 - algebraMap B K bBar)) * (algebraMap B K bBar) ^ 2 = 0 := by
        dsimp only [t]
        rw [div_pow, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hb_ne)]
        calc
          (algebraMap B K aBar) ^ 2 + (1 - algebraMap B K bBar) * (algebraMap B K bBar) ^ 2
            = (algebraMap B K aBar) ^ 2 + (algebraMap B K bBar) ^ 2 -
                (algebraMap B K bBar) ^ 3 := by ring
          _ = 0 := hsq
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hb_ne)
  have haeval_mem : ∀ p : Rx, Polynomial.aeval t p ∈ integralClosure B K := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact (integralClosure B K).add_mem hp hq
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      have hr : algebraMap ℝ K r ∈ integralClosure B K := by
        rw [IsScalarTower.algebraMap_apply ℝ B K]
        exact (integralClosure B K).algebraMap_mem _
      exact (integralClosure B K).mul_mem hr ((integralClosure B K).pow_mem ht_int n)
  have hφK_aeval : ∀ p : Rx, φK_ring (Polynomial.aeval t p) = algebraMap Rx L p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [hp, hq]
    | monomial n r =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, hφK_t,
        IsScalarTower.algebraMap_apply ℝ B K, hφK_algB, φB.commutes,
        ← map_pow, ← map_mul, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
  let eHom : Rx →ₐ[ℝ] C :=
    { toFun := fun p => ⟨Polynomial.aeval t p, haeval_mem p⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun p q => Subtype.ext (map_mul _ p q)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun p q => Subtype.ext (map_add _ p q)
      commutes' := fun r => Subtype.ext ((Polynomial.aeval t).commutes r) }
  have he_bij : Function.Bijective eHom := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hv : Polynomial.aeval t p = Polynomial.aeval t q := congrArg Subtype.val hpq
      have hL : algebraMap Rx L p = algebraMap Rx L q := by
        rw [← hφK_aeval p, ← hφK_aeval q, hv]
      exact IsFractionRing.injective Rx L hL
    · rintro ⟨x, hx⟩
      have hx_int_Rx : IsIntegral Rx (φK_ring x) := by
        obtain ⟨q, hq_monic, hq_eval⟩ := hx
        refine ⟨q.map φB.toRingHom, hq_monic.map φB.toRingHom, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap Rx L).comp φB.toRingHom = φK_ring.comp (algebraMap B K) :=
          RingHom.ext fun b => (hφK_algB b).symm
        rw [hcomp, ← Polynomial.hom_eval₂, hq_eval, map_zero]
      obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_int_Rx
      refine ⟨p, Subtype.ext ?_⟩
      apply hφK_inj
      change φK_ring (Polynomial.aeval t p) = φK_ring x
      rw [hφK_aeval p, hp]
  refine ⟨AlgEquiv.ofBijective eHom he_bij, fun b => Subtype.ext ?_⟩
  apply hφK_inj
  change φK_ring (Polynomial.aeval t (φB b)) = φK_ring (algebraMap B K b)
  rw [hφK_aeval, hφK_algB]

private lemma Q₀_residueField_equiv_complex :
    Nonempty ((Rx ⧸ Q₀) ≃ₐ[ℝ] ℂ) := by
  let evI : Rx →ₐ[ℝ] ℂ := Polynomial.aeval Complex.I
  have hevI_surj : Function.Surjective evI := fun z =>
    ⟨Polynomial.C z.re + Polynomial.C z.im * Polynomial.X, by
      simp [evI, Complex.re_add_im]⟩
  have hQ₀_le : Q₀ ≤ RingHom.ker evI.toRingHom := by
    rw [Q₀, Ideal.span_le]
    intro p hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    simp [evI]
  have hker : RingHom.ker evI.toRingHom = Q₀ := by
    have hne : RingHom.ker evI.toRingHom ≠ ⊤ := by
      intro htop
      have h1 : (1 : Rx) ∈ RingHom.ker evI.toRingHom := htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    exact (Q₀_isMaximal.eq_of_le hne hQ₀_le).symm
  exact ⟨(Ideal.quotientEquivAlgOfEq ℝ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hevI_surj)⟩

private lemma finrank_residueField_eq_two {S : Type*} [CommRing S] [Algebra ℝ S]
    (e : Rx ≃ₐ[ℝ] S) (P : Ideal S) [P.IsPrime] (hP : Q₀.map e.toRingHom = P) :
    Module.finrank ℝ P.ResidueField = 2 := by
  have : Q₀.IsMaximal := Q₀_isMaximal
  have hP_max : P.IsMaximal := by
    rw [← hP]
    refine Ideal.IsMaximal.map_of_surjective_of_ker_le e.surjective fun x hx => ?_
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 := e.injective (by simpa using hx)
    rw [hx0]
    exact Q₀.zero_mem
  let eQuot : (Rx ⧸ Q₀) ≃ₐ[ℝ] (S ⧸ P) := Ideal.quotientEquivAlg Q₀ P e hP.symm
  let eRes : (S ⧸ P) ≃ₐ[ℝ] P.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℝ (S ⧸ P) P.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField P)
  obtain ⟨eC⟩ := Q₀_residueField_equiv_complex
  let eTotal : ℂ ≃ₗ[ℝ] P.ResidueField := (eC.symm.trans (eQuot.trans eRes)).toLinearEquiv
  rw [← eTotal.finrank_eq, Complex.finrank_real_complex]

end OMA.S_mo_134417_Proof

open OMA.S_mo_134417_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_134417.main := by
  obtain ⟨e, heB⟩ := normEquiv_exists
  have : Q₀.IsMaximal := Q₀_isMaximal
  have hQ₀_prime : Q₀.IsPrime := Q₀_isMaximal.isPrime
  have hQ₀_comap : m = Q₀.comap φB.toRingHom := by
    have hle : m ≤ Q₀.comap φB.toRingHom := by
      rw [m, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · change φB aBar ∈ Q₀
        rw [φB_aBar, Q₀]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · change φB bBar ∈ Q₀
        rw [φB_bBar, Q₀]
        exact Ideal.subset_span (Set.mem_singleton _)
    have hne : Q₀.comap φB.toRingHom ≠ ⊤ := by
      intro htop
      have h1 : (1 : B) ∈ Q₀.comap φB.toRingHom := htop ▸ Submodule.mem_top
      have h1' : (1 : Rx) ∈ Q₀ := by simpa using h1
      exact Q₀_isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem Q₀ h1' isUnit_one)
    exact m_isMaximal.eq_of_le hne hle
  have hcomap_iff : ∀ P : Ideal C, P.IsPrime →
      (P.LiesOver m ↔ P.comap e.toRingHom = Q₀) := by
    intro P hP
    have hQ_prime : (P.comap e.toRingHom).IsPrime := Ideal.IsPrime.comap e.toRingHom
    have hunder : P.under B = (P.comap e.toRingHom).comap φB.toRingHom := by
      ext b
      change algebraMap B C b ∈ P ↔ e (φB b) ∈ P
      rw [heB]
    constructor
    · intro hL
      have hb_mem : bBar ∈ P.under B :=
        hL.over ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [hunder] at hb_mem
      have hX2_mem : (Polynomial.X ^ 2 + 1 : Rx) ∈ P.comap e.toRingHom := by
        simpa [φB_bBar] using hb_mem
      have hle : Q₀ ≤ P.comap e.toRingHom :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX2_mem)
      exact (Q₀_isMaximal.eq_of_le hQ_prime.ne_top hle).symm
    · intro hEq
      refine ⟨?_⟩
      rw [hunder, hEq]
      exact hQ₀_comap
  let P₀ : Ideal C := Q₀.map e.toRingHom
  have hP₀_comap : P₀.comap e.toRingHom = Q₀ :=
    Ideal.comap_map_of_bijective e.toRingHom e.bijective
  have hP₀_max : P₀.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le e.surjective fun x hx => by
      rw [RingHom.mem_ker] at hx
      have hx0 : x = 0 := e.injective (by simpa using hx)
      rw [hx0]
      exact Q₀.zero_mem
  have hP₀_prime : P₀.IsPrime := hP₀_max.isPrime
  have hP₀_over : P₀.LiesOver m := (hcomap_iff P₀ hP₀_prime).mpr hP₀_comap
  have huniq : ∃! P : Ideal C, P.IsPrime ∧ P.LiesOver m := by
    refine ⟨P₀, ⟨hP₀_prime, hP₀_over⟩, fun P ⟨hPp, hPL⟩ => ?_⟩
    have hc : P.comap e.toRingHom = Q₀ := (hcomap_iff P hPp).mp hPL
    have hmap : (P.comap e.toRingHom).map e.toRingHom = P :=
      Ideal.map_comap_of_surjective e.toRingHom e.surjective P
    rw [← hmap, hc]
  have hfinrank : ∀ (P : Ideal C) [P.IsPrime], P.LiesOver m →
      1 < Module.finrank ℝ P.ResidueField := by
    intro P hPp hPL
    have hEq : P = P₀ := huniq.unique ⟨hPp, hPL⟩ ⟨hP₀_prime, hP₀_over⟩
    rw [finrank_residueField_eq_two e P hEq.symm]
    norm_num
  exact ⟨not_homogeneous_f, irreducible_f, irreducible_toMvPowerSeries_f,
    isDomain_B, huniq, hfinrank⟩
