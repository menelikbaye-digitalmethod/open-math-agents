import OMAStatements.S_mo_420098

noncomputable section

open MvPolynomial

private abbrev R : Type := MvPolynomial (Fin 2) ℤ
private abbrev R' : Type := MvPolynomial (Fin 2) ℚ

private abbrev X0 : R := MvPolynomial.X 0
private abbrev X1 : R := MvPolynomial.X 1
private abbrev X0' : R' := MvPolynomial.X 0
private abbrev X1' : R' := MvPolynomial.X 1

private def m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private def m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
private def m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
private def m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private def m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
private def m30 : Fin 2 →₀ ℕ := Finsupp.single 0 3
private def m21 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
private def m12 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2

private lemma m_vals :
    m10 0 = 1 ∧ m10 1 = 0 ∧
    m01 0 = 0 ∧ m01 1 = 1 ∧
    m20 0 = 2 ∧ m20 1 = 0 ∧
    m11 0 = 1 ∧ m11 1 = 1 ∧
    m02 0 = 0 ∧ m02 1 = 2 ∧
    m30 0 = 3 ∧ m30 1 = 0 ∧
    m21 0 = 2 ∧ m21 1 = 1 ∧
    m12 0 = 1 ∧ m12 1 = 2 := by
  simp [m10, m01, m20, m11, m02, m30, m21, m12]

private lemma fin2_finsupp_eq_iff (a b : Fin 2 →₀ ℕ) :
    a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> assumption

private lemma X0_pow2_eq {S : Type*} [CommSemiring S] :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) ^ 2 = MvPolynomial.monomial m20 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m20]
  simp

private lemma X0_mul_X1_eq {S : Type*} [CommSemiring S] :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) * MvPolynomial.X 1 =
      MvPolynomial.monomial m11 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, m11]

private lemma X1_pow2_eq {S : Type*} [CommSemiring S] :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ 2 = MvPolynomial.monomial m02 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m02]
  simp

private lemma two_X0_sq_eq {S : Type*} [CommSemiring S] :
    (2 : MvPolynomial (Fin 2) S) * MvPolynomial.X 0 ^ 2 = MvPolynomial.monomial m20 2 := by
  rw [X0_pow2_eq, show (2 : MvPolynomial (Fin 2) S) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
    C_mul_monomial, mul_one]

private lemma three_X0_X1_eq {S : Type*} [CommSemiring S] :
    (3 : MvPolynomial (Fin 2) S) * MvPolynomial.X 0 * MvPolynomial.X 1 =
      MvPolynomial.monomial m11 3 := by
  rw [mul_assoc, X0_mul_X1_eq,
    show (3 : MvPolynomial (Fin 2) S) = MvPolynomial.C 3 from (map_ofNat _ 3).symm,
    C_mul_monomial, mul_one]

private lemma five_X1_sq_eq {S : Type*} [CommSemiring S] :
    (5 : MvPolynomial (Fin 2) S) * MvPolynomial.X 1 ^ 2 = MvPolynomial.monomial m02 5 := by
  rw [X1_pow2_eq, show (5 : MvPolynomial (Fin 2) S) = MvPolynomial.C 5 from (map_ofNat _ 5).symm,
    C_mul_monomial, mul_one]

private lemma coeff_monomial_mul_add {S : Type*} [CommSemiring S]
    (a b : Fin 2 →₀ ℕ) (c : S) (p : MvPolynomial (Fin 2) S) :
    (MvPolynomial.monomial a c * p).coeff (a + b) = c * p.coeff b := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · simp [MvPolynomial.coeff_monomial]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    dsimp only at hxy
    by_cases hxa : x = a
    · subst hxa
      have hyb : y = b := add_left_cancel hxy
      subst hyb
      exact absurd rfl hne
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hxa), zero_mul]
  · intro hab
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rfl : (a, b).1 + (a, b).2 = a + b)) hab

private lemma coeff_monomial_mul_eq_zero {S : Type*} [CommSemiring S]
    (a α : Fin 2 →₀ ℕ) (c : S) (p : MvPolynomial (Fin 2) S)
    (h : ∃ i : Fin 2, α i < a i) :
    (MvPolynomial.monomial a c * p).coeff α = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  have hxa : x ≠ a := by
    rintro rfl
    rcases h with ⟨i, hi⟩
    have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hxy
    simp at this
    omega
  rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hxa), zero_mul]

private lemma coeff_mul_of_deg2 {S : Type*} [CommSemiring S]
    (h q : MvPolynomial (Fin 2) S)
    (hq0 : q.coeff 0 = 0) (hq10 : q.coeff m10 = 0) (hq01 : q.coeff m01 = 0)
    (α : Fin 2 →₀ ℕ) (hα : α = m20 ∨ α = m11 ∨ α = m02) :
    (h * q).coeff α = h.coeff 0 * q.coeff α := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_single (0, α) ?_ ?_
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_add] at hxy
      subst hxy
      exact hne rfl
    have hy_sum : y 0 + y 1 ≤ 1 := by
      have hx_pos : 1 ≤ x 0 + x 1 := by
        by_contra hle
        apply hx0
        rw [fin2_finsupp_eq_iff]
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hxy
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hxy
      dsimp only at h0 h1
      simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
      rcases m_vals with ⟨hm10_0, hm10_1, hm01_0, hm01_1, hm20_0, hm20_1, hm11_0, hm11_1, hm02_0, hm02_1, _⟩
      rcases hα with rfl | rfl | rfl
      · rw [hm20_0] at h0; rw [hm20_1] at h1; omega
      · rw [hm11_0] at h0; rw [hm11_1] at h1; omega
      · rw [hm02_0] at h0; rw [hm02_1] at h1; omega
    have hy_zero : q.coeff y = 0 := by
      by_cases hy0 : y = 0
      · rw [hy0, hq0]
      · have hy10_or : y = m10 ∨ y = m01 := by
          rcases m_vals with ⟨hm10_0, hm10_1, hm01_0, hm01_1, _⟩
          rw [fin2_finsupp_eq_iff, fin2_finsupp_eq_iff, hm10_0, hm10_1, hm01_0, hm01_1]
          have hne0 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
            by_contra hno
            apply hy0
            rw [fin2_finsupp_eq_iff]
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            omega
          omega
        rcases hy10_or with rfl | rfl
        · exact hq10
        · exact hq01
    rw [hy_zero, mul_zero]
  · intro hab
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add α)) hab

private def cexA : Matrix (Fin 1) (Fin 3) R :=
  !![2 * X0 ^ 2, 3 * X0 * X1, 5 * X1 ^ 2]

private def cexA' : Matrix (Fin 1) (Fin 3) R' :=
  cexA.map (MvPolynomial.map (Int.castRingHom ℚ))

private def cexPhi : (Fin 3 → R) →ₗ[R] (Fin 1 → R) := Matrix.mulVecLin cexA
private def cexPhi' : (Fin 3 → R') →ₗ[R'] (Fin 1 → R') := Matrix.mulVecLin cexA'

private lemma cexA'_entries :
    cexA' 0 0 = 2 * X0' ^ 2 ∧ cexA' 0 1 = 3 * X0' * X1' ∧ cexA' 0 2 = 5 * X1' ^ 2 := by
  simp [cexA', cexA]

private lemma mem_ker_cexPhi_iff (v : Fin 3 → R) :
    v ∈ LinearMap.ker cexPhi ↔
      2 * X0 ^ 2 * v 0 + 3 * X0 * X1 * v 1 + 5 * X1 ^ 2 * v 2 = 0 := by
  simp [LinearMap.mem_ker, cexPhi, dotProduct, Fin.sum_univ_three, cexA,
    funext_iff, mul_assoc]

private lemma mem_ker_cexPhi'_iff (v : Fin 3 → R') :
    v ∈ LinearMap.ker cexPhi' ↔
      2 * X0' ^ 2 * v 0 + 3 * X0' * X1' * v 1 + 5 * X1' ^ 2 * v 2 = 0 := by
  rcases cexA'_entries with ⟨h0, h1, h2⟩
  simp [LinearMap.mem_ker, cexPhi', Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    h0, h1, h2, funext_iff, mul_assoc]

private lemma range_cexPhi'_vanish_low (p : Fin 1 → R') (hp : p ∈ LinearMap.range cexPhi') :
    (p 0).coeff 0 = 0 ∧ (p 0).coeff m10 = 0 ∧ (p 0).coeff m01 = 0 := by
  rcases hp with ⟨v, rfl⟩
  rcases cexA'_entries with ⟨h0, h1, h2⟩
  have heq : cexPhi' v 0 =
      (MvPolynomial.monomial m20 2 * v 0) +
      (MvPolynomial.monomial m11 3 * v 1) +
      (MvPolynomial.monomial m02 5 * v 2) := by
    simp only [cexPhi', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      h0, h1, h2]
    have e0 : (2 : R') * X0' ^ 2 = MvPolynomial.monomial m20 2 := two_X0_sq_eq
    have e1 : (3 : R') * X0' * X1' = MvPolynomial.monomial m11 3 := three_X0_X1_eq
    have e2 : (5 : R') * X1' ^ 2 = MvPolynomial.monomial m02 5 := five_X1_sq_eq
    rw [e0, e1, e2]
  rw [heq]
  have hz0 : ∀ (a : Fin 2 →₀ ℕ) (c : ℚ) (f : R') (α : Fin 2 →₀ ℕ),
      (∃ i : Fin 2, α i < a i) → (MvPolynomial.monomial a c * f).coeff α = 0 :=
    fun a c f α h => coeff_monomial_mul_eq_zero a α c f h
  refine ⟨?_, ?_, ?_⟩
  · simp only [MvPolynomial.coeff_add]
    rw [hz0 m20 2 (v 0) 0 ⟨0, by simp [m20]⟩,
      hz0 m11 3 (v 1) 0 ⟨0, by simp [m11]⟩,
      hz0 m02 5 (v 2) 0 ⟨1, by simp [m02]⟩]
    norm_num
  · simp only [MvPolynomial.coeff_add]
    rw [hz0 m20 2 (v 0) m10 ⟨0, by simp [m20, m10]⟩,
      hz0 m11 3 (v 1) m10 ⟨1, by simp [m11, m10]⟩,
      hz0 m02 5 (v 2) m10 ⟨1, by simp [m02, m10]⟩]
    norm_num
  · simp only [MvPolynomial.coeff_add]
    rw [hz0 m20 2 (v 0) m01 ⟨0, by simp [m20, m01]⟩,
      hz0 m11 3 (v 1) m01 ⟨0, by simp [m11, m01]⟩,
      hz0 m02 5 (v 2) m01 ⟨1, by simp [m02, m01]⟩]
    norm_num

private def quadVec (p : Fin 1 → R') : Fin 3 → ℚ :=
  ![(p 0).coeff m20, (p 0).coeff m11, (p 0).coeff m02]

private lemma quadVec_smul (h : R') (q : Fin 1 → R') (hq : q ∈ LinearMap.range cexPhi') :
    quadVec (h • q) = (h.coeff 0) • quadVec q := by
  obtain ⟨hq0, hq10, hq01⟩ := range_cexPhi'_vanish_low q hq
  ext i
  fin_cases i
  · simp only [quadVec, Pi.smul_apply, smul_eq_mul]
    exact coeff_mul_of_deg2 h (q 0) hq0 hq10 hq01 m20 (Or.inl rfl)
  · simp only [quadVec, Pi.smul_apply, smul_eq_mul]
    exact coeff_mul_of_deg2 h (q 0) hq0 hq10 hq01 m11 (Or.inr (Or.inl rfl))
  · simp only [quadVec, Pi.smul_apply, smul_eq_mul]
    exact coeff_mul_of_deg2 h (q 0) hq0 hq10 hq01 m02 (Or.inr (Or.inr rfl))

private lemma quadVec_add (p q : Fin 1 → R') :
    quadVec (p + q) = quadVec p + quadVec q := by
  ext i
  fin_cases i <;> simp [quadVec]

private lemma quadVec_zero : quadVec 0 = 0 := by
  ext i
  fin_cases i <;> simp [quadVec]

private lemma cexPhi'_min_gen (m : ℕ) (g : Fin m → ↥(LinearMap.range cexPhi'))
    (hg : Submodule.span R' (Set.range g) = ⊤) : 3 ≤ m := by
  let S : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ (Set.range fun j => quadVec (g j).1)
  have hmem : ∀ p ∈ LinearMap.range cexPhi', quadVec p ∈ S := by
    intro p hp
    have hptop : (⟨p, hp⟩ : ↥(LinearMap.range cexPhi')) ∈ Submodule.span R' (Set.range g) := by
      rw [hg]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hptop
    obtain ⟨c, hc⟩ := hptop
    have hp_eq : p = ∑ j : Fin m, c j • (g j).1 := by
      have := congr_arg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this.symm
    rw [hp_eq]
    clear hp_eq hc hp p
    have hquad_sum : quadVec (∑ j : Fin m, c j • (g j).1) =
        ∑ j : Fin m, (c j).coeff 0 • quadVec (g j).1 := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp [quadVec_zero]
      | @insert j s hjs ih =>
        rw [Finset.sum_insert hjs, quadVec_add, quadVec_smul _ _ (g j).2,
          Finset.sum_insert hjs, ih]
    rw [hquad_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have e0 : quadVec (cexPhi' (Pi.single 0 1)) = ![2, 0, 0] := by
    rcases cexA'_entries with ⟨h0, _, _⟩
    have hcol : cexPhi' (Pi.single 0 1) 0 = MvPolynomial.monomial m20 2 := by
      simp [cexPhi', Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0]
      exact two_X0_sq_eq
    ext i
    fin_cases i <;> simp [quadVec, hcol, m20, m11, m02, fin2_finsupp_eq_iff]
  have e1 : quadVec (cexPhi' (Pi.single 1 1)) = ![0, 3, 0] := by
    rcases cexA'_entries with ⟨_, h1, _⟩
    have hcol : cexPhi' (Pi.single 1 1) 0 = MvPolynomial.monomial m11 3 := by
      simp [cexPhi', Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1]
      exact three_X0_X1_eq
    ext i
    fin_cases i <;> simp [quadVec, hcol, m20, m11, m02, fin2_finsupp_eq_iff]
  have e2 : quadVec (cexPhi' (Pi.single 2 1)) = ![0, 0, 5] := by
    rcases cexA'_entries with ⟨_, _, h2⟩
    have hcol : cexPhi' (Pi.single 2 1) 0 = MvPolynomial.monomial m02 5 := by
      simp [cexPhi', Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2]
      exact five_X1_sq_eq
    ext i
    fin_cases i <;> simp [quadVec, hcol, m20, m11, m02, fin2_finsupp_eq_iff]
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 := hmem _ (LinearMap.mem_range_self _ (Pi.single 0 1))
    have h1 := hmem _ (LinearMap.mem_range_self _ (Pi.single 1 1))
    have h2 := hmem _ (LinearMap.mem_range_self _ (Pi.single 2 1))
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    have hv : v = (v 0 / 2) • ![2, 0, 0] + (v 1 / 3) • ![0, 3, 0] + (v 2 / 5) • ![0, 0, 5] := by
      ext i
      fin_cases i <;> simp
    rw [hv]
    exact S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)) (S.smul_mem _ h2)
  have hfr : Module.finrank ℚ (Fin 3 → ℚ) ≤ m := by
    have h1 : Module.finrank ℚ S ≤ (Set.range fun j : Fin m => quadVec (g j).1).toFinset.card := by
      simpa using finrank_span_le_card (R := ℚ) (s := Set.range fun j : Fin m => quadVec (g j).1)
    rw [hS_top, finrank_top] at h1
    have h2 : (Set.range fun j : Fin m => quadVec (g j).1).toFinset.card ≤ m := by
      simpa using (Finset.card_image_le (f := fun j : Fin m => quadVec (g j).1) (s := Finset.univ))
    exact h1.trans h2
  simpa using hfr

private def v1' : Fin 3 → R' := ![3 * X1', -2 * X0', 0]
private def v2' : Fin 3 → R' := ![0, 5 * X1', -3 * X0']

private lemma v1'_mem_ker : v1' ∈ LinearMap.ker cexPhi' := by
  rw [mem_ker_cexPhi'_iff]
  dsimp [v1']
  ring

private lemma v2'_mem_ker : v2' ∈ LinearMap.ker cexPhi' := by
  rw [mem_ker_cexPhi'_iff]
  dsimp [v2']
  ring

private lemma ker_cexPhi'_x0_vanish (x : Fin 3 → R') (hx : x ∈ LinearMap.ker cexPhi')
    (α : Fin 2 →₀ ℕ) (hα : α 1 = 0) : (x 0).coeff α = 0 := by
  rw [mem_ker_cexPhi'_iff] at hx
  have hcoeff := congr_arg (MvPolynomial.coeff (m20 + α)) hx
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hcoeff
  have t0 : (2 * X0' ^ 2 * x 0).coeff (m20 + α) = 2 * (x 0).coeff α := by
    rw [two_X0_sq_eq, coeff_monomial_mul_add]
  have t1 : (3 * X0' * X1' * x 1).coeff (m20 + α) = 0 := by
    rw [three_X0_X1_eq]
    exact coeff_monomial_mul_eq_zero m11 (m20 + α) 3 (x 1)
      ⟨1, by simp [m11, m20, hα]⟩
  have t2 : (5 * X1' ^ 2 * x 2).coeff (m20 + α) = 0 := by
    rw [five_X1_sq_eq]
    exact coeff_monomial_mul_eq_zero m02 (m20 + α) 5 (x 2)
      ⟨1, by simp [m02, m20, hα]⟩
  rw [t0, t1, t2] at hcoeff
  linarith

private lemma ker_cexPhi'_x2_vanish (x : Fin 3 → R') (hx : x ∈ LinearMap.ker cexPhi')
    (α : Fin 2 →₀ ℕ) (hα : α 0 = 0) : (x 2).coeff α = 0 := by
  rw [mem_ker_cexPhi'_iff] at hx
  have hcoeff := congr_arg (MvPolynomial.coeff (m02 + α)) hx
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hcoeff
  have t0 : (2 * X0' ^ 2 * x 0).coeff (m02 + α) = 0 := by
    rw [two_X0_sq_eq]
    exact coeff_monomial_mul_eq_zero m20 (m02 + α) 2 (x 0)
      ⟨0, by simp [m20, m02, hα]⟩
  have t1 : (3 * X0' * X1' * x 1).coeff (m02 + α) = 0 := by
    rw [three_X0_X1_eq]
    exact coeff_monomial_mul_eq_zero m11 (m02 + α) 3 (x 1)
      ⟨0, by simp [m11, m02, hα]⟩
  have t2 : (5 * X1' ^ 2 * x 2).coeff (m02 + α) = 5 * (x 2).coeff α := by
    rw [five_X1_sq_eq, coeff_monomial_mul_add]
  rw [t0, t1, t2] at hcoeff
  linarith

private lemma factor_var {S : Type*} [CommRing S] (i : Fin 2) (p : MvPolynomial (Fin 2) S)
    (hp : ∀ α : Fin 2 →₀ ℕ, α i = 0 → p.coeff α = 0) :
    ∃ q : MvPolynomial (Fin 2) S, MvPolynomial.X i * q = p := by
  refine ⟨∑ α ∈ p.support, MvPolynomial.monomial (α - Finsupp.single i 1) (p.coeff α), ?_⟩
  rw [Finset.mul_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hne : α i ≠ 0 := by
    intro h0
    exact (MvPolynomial.mem_support_iff.mp hα) (hp α h0)
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  refine congrArg (fun d => MvPolynomial.monomial d (p.coeff α)) ?_
  ext j
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [hj]

private lemma ker_cexPhi'_span_two :
    Submodule.span R' (Set.range ![(⟨v1', v1'_mem_ker⟩ : ↥(LinearMap.ker cexPhi')),
      ⟨v2', v2'_mem_ker⟩]) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  obtain ⟨q0, hq0⟩ := factor_var 1 (x 0) (ker_cexPhi'_x0_vanish x hx)
  obtain ⟨q2, hq2⟩ := factor_var 0 (x 2) (ker_cexPhi'_x2_vanish x hx)
  let c1 : R' := MvPolynomial.C (1 / 3 : ℚ) * q0
  let c2 : R' := MvPolynomial.C (-1 / 3 : ℚ) * q2
  let y : Fin 3 → R' := x - (c1 • v1' + c2 • v2')
  have hy_mem : y ∈ LinearMap.ker cexPhi' :=
    (LinearMap.ker cexPhi').sub_mem hx
      ((LinearMap.ker cexPhi').add_mem ((LinearMap.ker cexPhi').smul_mem c1 v1'_mem_ker)
        ((LinearMap.ker cexPhi').smul_mem c2 v2'_mem_ker))
  have hy0 : y 0 = 0 := by
    dsimp [y, c1, c2, v1', v2']
    have h3 : MvPolynomial.C (1 / 3 : ℚ) * q0 * (3 * X1') = X1' * q0 := by
      calc MvPolynomial.C (1 / 3 : ℚ) * q0 * (3 * X1')
          = (MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.C (3 : ℚ)) * (X1' * q0) := by
            rw [← show MvPolynomial.C (3 : ℚ) = (3 : R') from map_ofNat _ 3]; ring
        _ = MvPolynomial.C ((1 / 3 : ℚ) * 3) * (X1' * q0) := by rw [← map_mul]
        _ = X1' * q0 := by norm_num
    rw [h3, hq0]
    ring
  have hy2 : y 2 = 0 := by
    dsimp [y, c1, c2, v1', v2']
    have h3 : MvPolynomial.C (-1 / 3 : ℚ) * q2 * (-3 * X0') = X0' * q2 := by
      calc MvPolynomial.C (-1 / 3 : ℚ) * q2 * (-3 * X0')
          = (MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.C (-3 : ℚ)) * (X0' * q2) := by
            rw [← show MvPolynomial.C (-3 : ℚ) = (-3 : R') from by simp only [map_neg, map_ofNat]]
            ring
        _ = MvPolynomial.C ((-1 / 3 : ℚ) * (-3)) * (X0' * q2) := by rw [← map_mul]
        _ = X0' * q2 := by norm_num
    rw [h3, hq2]
    ring
  have hy1 : y 1 = 0 := by
    rw [mem_ker_cexPhi'_iff] at hy_mem
    rw [hy0, hy2, mul_zero, zero_add, mul_zero, add_zero] at hy_mem
    have hne0 : (3 : R') * X0' * X1' ≠ 0 := by
      intro h0
      have hc := congr_arg (MvPolynomial.coeff m11) h0
      rw [three_X0_X1_eq, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hc
      norm_num at hc
    exact (mul_eq_zero.mp hy_mem).resolve_left hne0
  have hy_eq : y = 0 := by
    funext i
    fin_cases i
    · exact hy0
    · exact hy1
    · exact hy2
  have hx_eq : (⟨x, hx⟩ : ↥(LinearMap.ker cexPhi')) =
      c1 • ⟨v1', v1'_mem_ker⟩ + c2 • ⟨v2', v2'_mem_ker⟩ := by
    ext1
    exact sub_eq_zero.mp hy_eq
  rw [hx_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ c1 (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ c2 (Submodule.subset_span ⟨1, rfl⟩))

private lemma ker_cexPhi_coeff_props (w : Fin 3 → R) (hw : w ∈ LinearMap.ker cexPhi) :
    (w 0).coeff 0 = 0 ∧ (w 0).coeff m10 = 0 ∧ (w 1).coeff 0 = 0 ∧
    (3 : ℤ) ∣ (w 0).coeff m01 ∧ (5 : ℤ) ∣ (w 1).coeff m01 := by
  rw [mem_ker_cexPhi_iff] at hw
  have hw' : MvPolynomial.monomial m20 2 * w 0 + MvPolynomial.monomial m11 3 * w 1 +
      MvPolynomial.monomial m02 5 * w 2 = 0 := by
    simpa [two_X0_sq_eq, three_X0_X1_eq, five_X1_sq_eq] using hw
  have h_m20 : (w 0).coeff 0 = 0 := by
    have hc := congr_arg (MvPolynomial.coeff m20) hw'
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
    have t0 : (MvPolynomial.monomial m20 2 * w 0).coeff m20 = 2 * (w 0).coeff 0 := by
      simpa using coeff_monomial_mul_add m20 0 2 (w 0)
    have t1 : (MvPolynomial.monomial m11 3 * w 1).coeff m20 = 0 :=
      coeff_monomial_mul_eq_zero m11 m20 3 (w 1) ⟨1, by simp [m11, m20]⟩
    have t2 : (MvPolynomial.monomial m02 5 * w 2).coeff m20 = 0 :=
      coeff_monomial_mul_eq_zero m02 m20 5 (w 2) ⟨1, by simp [m02, m20]⟩
    rw [t0, t1, t2] at hc
    omega
  have h_m30 : (w 0).coeff m10 = 0 := by
    have hc := congr_arg (MvPolynomial.coeff m30) hw'
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
    have hadd : m20 + m10 = m30 := by
      rw [fin2_finsupp_eq_iff]; simp [m20, m10, m30]
    have t0 : (MvPolynomial.monomial m20 2 * w 0).coeff m30 = 2 * (w 0).coeff m10 := by
      rw [← hadd, coeff_monomial_mul_add]
    have t1 : (MvPolynomial.monomial m11 3 * w 1).coeff m30 = 0 :=
      coeff_monomial_mul_eq_zero m11 m30 3 (w 1) ⟨1, by simp [m11, m30]⟩
    have t2 : (MvPolynomial.monomial m02 5 * w 2).coeff m30 = 0 :=
      coeff_monomial_mul_eq_zero m02 m30 5 (w 2) ⟨1, by simp [m02, m30]⟩
    rw [t0, t1, t2] at hc
    omega
  have h_m11 : (w 1).coeff 0 = 0 := by
    have hc := congr_arg (MvPolynomial.coeff m11) hw'
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
    have t0 : (MvPolynomial.monomial m20 2 * w 0).coeff m11 = 0 :=
      coeff_monomial_mul_eq_zero m20 m11 2 (w 0) ⟨0, by simp [m20, m11]⟩
    have t1 : (MvPolynomial.monomial m11 3 * w 1).coeff m11 = 3 * (w 1).coeff 0 := by
      simpa using coeff_monomial_mul_add m11 0 3 (w 1)
    have t2 : (MvPolynomial.monomial m02 5 * w 2).coeff m11 = 0 :=
      coeff_monomial_mul_eq_zero m02 m11 5 (w 2) ⟨1, by simp [m02, m11]⟩
    rw [t0, t1, t2] at hc
    omega
  have h_m21 : (3 : ℤ) ∣ (w 0).coeff m01 := by
    have hc := congr_arg (MvPolynomial.coeff m21) hw'
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
    have ha0 : m20 + m01 = m21 := by
      rw [fin2_finsupp_eq_iff]; simp [m20, m01, m21]
    have ha1 : m11 + m10 = m21 := by
      rw [fin2_finsupp_eq_iff]; simp [m11, m10, m21]
    have t0 : (MvPolynomial.monomial m20 2 * w 0).coeff m21 = 2 * (w 0).coeff m01 := by
      rw [← ha0, coeff_monomial_mul_add]
    have t1 : (MvPolynomial.monomial m11 3 * w 1).coeff m21 = 3 * (w 1).coeff m10 := by
      rw [← ha1, coeff_monomial_mul_add]
    have t2 : (MvPolynomial.monomial m02 5 * w 2).coeff m21 = 0 :=
      coeff_monomial_mul_eq_zero m02 m21 5 (w 2) ⟨1, by simp [m02, m21]⟩
    rw [t0, t1, t2] at hc
    exact ⟨(w 1).coeff m10 + (w 0).coeff m01, by omega⟩
  have h_m12 : (5 : ℤ) ∣ (w 1).coeff m01 := by
    have hc := congr_arg (MvPolynomial.coeff m12) hw'
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
    have ha0 : m11 + m01 = m12 := by
      rw [fin2_finsupp_eq_iff]; simp [m11, m01, m12]
    have ha1 : m02 + m10 = m12 := by
      rw [fin2_finsupp_eq_iff]; simp [m02, m10, m12]
    have t0 : (MvPolynomial.monomial m20 2 * w 0).coeff m12 = 0 :=
      coeff_monomial_mul_eq_zero m20 m12 2 (w 0) ⟨0, by simp [m20, m12]⟩
    have t1 : (MvPolynomial.monomial m11 3 * w 1).coeff m12 = 3 * (w 1).coeff m01 := by
      rw [← ha0, coeff_monomial_mul_add]
    have t2 : (MvPolynomial.monomial m02 5 * w 2).coeff m12 = 5 * (w 2).coeff m10 := by
      rw [← ha1, coeff_monomial_mul_add]
    rw [t0, t1, t2] at hc
    exact ⟨2 * (w 1).coeff m01 + 3 * (w 2).coeff m10, by omega⟩
  exact ⟨h_m20, h_m30, h_m11, h_m21, h_m12⟩

private def invMap (w : Fin 3 → R) : Fin 3 → ZMod 3 :=
  ![((w 0).coeff m01 / 3 : ℤ), ((w 1).coeff m01 / 5 : ℤ), ((w 0).coeff m02 : ℤ)]

private lemma coeff_mul_m01 {S : Type*} [CommSemiring S] (h q : MvPolynomial (Fin 2) S)
    (hq0 : q.coeff 0 = 0) : (h * q).coeff m01 = h.coeff 0 * q.coeff m01 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_single (0, m01) ?_ ?_
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    dsimp only at hxy
    have hy0 : y = 0 := by
      have hx0 : x ≠ 0 := by
        rintro rfl; rw [zero_add] at hxy; subst hxy; exact hne rfl
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hxy
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hxy
      have hm01_0 : m01 0 = 0 := by simp [m01]
      have hm01_1 : m01 1 = 1 := by simp [m01]
      simp only [Finsupp.coe_add, Pi.add_apply, hm01_0, hm01_1] at h0 h1
      have hx_pos : 1 ≤ x 0 + x 1 := by
        by_contra hle; apply hx0; rw [fin2_finsupp_eq_iff]; simp; omega
      rw [fin2_finsupp_eq_iff]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [hy0, hq0, mul_zero]
  · intro hab
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m01)) hab

private lemma coeff_mul_m02_z {S : Type*} [CommSemiring S] (h q : MvPolynomial (Fin 2) S)
    (hq0 : q.coeff 0 = 0) :
    (h * q).coeff m02 = h.coeff 0 * q.coeff m02 + h.coeff m01 * q.coeff m01 := by
  rw [MvPolynomial.coeff_mul]
  have hsub : ({(0, m02), (m01, m01)} : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))) ⊆
      Finset.HasAntidiagonal.antidiagonal m02 := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hxy
    rw [Finset.HasAntidiagonal.mem_antidiagonal, fin2_finsupp_eq_iff]
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [m02, m01]
  rw [← Finset.sum_subset hsub]
  · have hne : ((0, m02) : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) ≠ (m01, m01) := by
      intro h0
      have := congr_arg (fun p => p.1 1) h0
      simp [m01] at this
    rw [Finset.sum_pair hne]
  · rintro ⟨x, y⟩ hxy hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    dsimp only at hxy
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hy0 : y = 0 := by
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hxy
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hxy
      have hm02_0 : m02 0 = 0 := by simp [m02]
      have hm02_1 : m02 1 = 2 := by simp [m02]
      have hm01_0 : m01 0 = 0 := by simp [m01]
      have hm01_1 : m01 1 = 1 := by simp [m01]
      simp only [Finsupp.coe_add, Pi.add_apply, hm02_0, hm02_1] at h0 h1
      have hne0 : (x, y) ≠ (0, m02) := hnot.1
      have hne1 : (x, y) ≠ (m01, m01) := hnot.2
      have hx0 : x ≠ 0 := by
        intro hx; apply hne0; ext1
        · exact hx
        · rw [fin2_finsupp_eq_iff, hm02_0, hm02_1]
          rw [hx] at h0 h1
          simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add] at h0 h1
          exact ⟨h0, h1⟩
      have hx1 : x ≠ m01 := by
        intro hx; apply hne1; ext1
        · exact hx
        · dsimp only
          rw [fin2_finsupp_eq_iff, hm01_0, hm01_1]
          rw [hx] at h0 h1
          rw [hm01_0] at h0
          rw [hm01_1] at h1
          omega
      have h1x : x 0 = 0 := by omega
      have h2x : x 1 ≠ 0 := by
        intro h; apply hx0; rw [fin2_finsupp_eq_iff]; simp [h1x, h]
      have h3x : x 1 ≠ 1 := by
        intro h; apply hx1; rw [fin2_finsupp_eq_iff, hm01_0, hm01_1]; exact ⟨h1x, h⟩
      rw [fin2_finsupp_eq_iff]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [hy0, hq0, mul_zero]

private lemma invMap_add (u v : Fin 3 → R)
    (hu : u ∈ LinearMap.ker cexPhi) (hv : v ∈ LinearMap.ker cexPhi) :
    invMap (u + v) = invMap u + invMap v := by
  obtain ⟨_, _, _, hu3, hu5⟩ := ker_cexPhi_coeff_props u hu
  obtain ⟨_, _, _, hv3, hv5⟩ := ker_cexPhi_coeff_props v hv
  rcases hu3 with ⟨au, hau⟩
  rcases hv3 with ⟨av, hav⟩
  rcases hu5 with ⟨bu, hbu⟩
  rcases hv5 with ⟨bv, hbv⟩
  ext i
  fin_cases i
  · simp only [invMap, Pi.add_apply, MvPolynomial.coeff_add]
    rw [hau, hav, ← mul_add, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    rfl
  · simp only [invMap, Pi.add_apply, MvPolynomial.coeff_add]
    rw [hbu, hbv, ← mul_add, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    rfl
  · simp only [invMap, Pi.add_apply, MvPolynomial.coeff_add]
    push_cast
    rfl

private lemma invMap_smul (h : R) (w : Fin 3 → R) (hw : w ∈ LinearMap.ker cexPhi) :
    invMap (h • w) = (Int.cast (h.coeff 0) : ZMod 3) • invMap w := by
  obtain ⟨hw00, _, hw10, hw3, hw5⟩ := ker_cexPhi_coeff_props w hw
  rcases hw3 with ⟨a, ha⟩
  rcases hw5 with ⟨b, hb⟩
  ext i
  fin_cases i
  · simp only [invMap, Pi.smul_apply, smul_eq_mul]
    rw [coeff_mul_m01 h (w 0) hw00, ha, ← mul_assoc, mul_comm (h.coeff 0) 3, mul_assoc,
      Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    rfl
  · simp only [invMap, Pi.smul_apply, smul_eq_mul]
    rw [coeff_mul_m01 h (w 1) hw10, hb, ← mul_assoc, mul_comm (h.coeff 0) 5, mul_assoc,
      Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    rfl
  · simp only [invMap, Pi.smul_apply, smul_eq_mul]
    rw [coeff_mul_m02_z h (w 0) hw00, ha]
    push_cast
    simp [show (3 : ZMod 3) = 0 by decide]

private def v1 : Fin 3 → R := ![3 * X1, -2 * X0, 0]
private def v2 : Fin 3 → R := ![0, 5 * X1, -3 * X0]
private def v3 : Fin 3 → R := ![5 * X1 ^ 2, 0, -2 * X0 ^ 2]

private lemma v1_mem_ker : v1 ∈ LinearMap.ker cexPhi := by
  rw [mem_ker_cexPhi_iff]; dsimp [v1]; ring

private lemma v2_mem_ker : v2 ∈ LinearMap.ker cexPhi := by
  rw [mem_ker_cexPhi_iff]; dsimp [v2]; ring

private lemma v3_mem_ker : v3 ∈ LinearMap.ker cexPhi := by
  rw [mem_ker_cexPhi_iff]; dsimp [v3]; ring

private lemma invMap_v123 :
    invMap v1 = ![1, 0, 0] ∧ invMap v2 = ![0, 1, 0] ∧ invMap v3 = ![0, 0, 2] := by
  have h1 : ((3 : R) * X1).coeff m01 = 3 := by
    rw [show (3 : R) = MvPolynomial.C 3 by simp, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]; simp [m01]
  have h2 : ((3 : R) * X1).coeff m02 = 0 := by
    rw [show (3 : R) = MvPolynomial.C 3 by simp, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, if_neg, mul_zero]
    intro h; have := congr_arg (fun f => f 1) h; simp [m02] at this
  have h3 : (-(2 * X0)).coeff m01 = 0 := by
    rw [MvPolynomial.coeff_neg, show (2 : R) = MvPolynomial.C 2 by simp,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg, mul_zero, neg_zero]
    intro h; have := congr_arg (fun f => f 0) h; simp [m01] at this
  have h4 : ((5 : R) * X1).coeff m01 = 5 := by
    rw [show (5 : R) = MvPolynomial.C 5 by simp, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]; simp [m01]
  have h5 : ((5 : R) * X1 ^ 2).coeff m01 = 0 := by
    rw [five_X1_sq_eq, MvPolynomial.coeff_monomial, if_neg]
    intro h; have := congr_arg (fun f => f 1) h; simp [m01, m02] at this
  have h6 : ((5 : R) * X1 ^ 2).coeff m02 = 5 := by
    rw [five_X1_sq_eq, MvPolynomial.coeff_monomial, if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [invMap, v1, h1]
    · simp [invMap, v1, h3]
    · simp [invMap, v1, h2]
  · ext i; fin_cases i
    · simp [invMap, v2]
    · simp [invMap, v2, h4]
    · simp [invMap, v2]
  · ext i; fin_cases i
    · simp [invMap, v3, h5]
    · simp [invMap, v3]
    · simp [invMap, v3, h6]; decide

private lemma invMap_zero : invMap 0 = 0 := by
  ext i
  fin_cases i <;> simp [invMap]

private lemma invMap_sum {m : ℕ} (s : Finset (Fin m)) (u : Fin m → ↥(LinearMap.ker cexPhi)) :
    invMap (∑ j ∈ s, (u j).1) = ∑ j ∈ s, invMap (u j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invMap_zero]
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, invMap_add]
    · rw [ih]
    · exact (u j).2
    · exact (LinearMap.ker cexPhi).sum_mem fun k _ => (u k).2

private lemma ker_cexPhi_lower_bound (m : ℕ) (g : Fin m → ↥(LinearMap.ker cexPhi))
    (hg : Submodule.span R (Set.range g) = ⊤) : 3 ≤ m := by
  let f : (Fin m → ZMod 3) → (Fin 3 → ZMod 3) := fun c => ∑ j : Fin m, c j • invMap (g j).1
  have hf_surj : Function.Surjective f := by
    intro y
    let c0 : R := MvPolynomial.C ((y 0).val : ℤ)
    let c1 : R := MvPolynomial.C ((y 1).val : ℤ)
    let c2 : R := MvPolynomial.C (2 * ((y 2).val : ℤ))
    let w : ↥(LinearMap.ker cexPhi) :=
      c0 • ⟨v1, v1_mem_ker⟩ + c1 • ⟨v2, v2_mem_ker⟩ + c2 • ⟨v3, v3_mem_ker⟩
    have hw_top : w ∈ Submodule.span R (Set.range g) := by rw [hg]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_top
    obtain ⟨c, hc⟩ := hw_top
    have hw_eq : w.1 = ∑ j : Fin m, c j • (g j).1 := by
      have := congr_arg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this.symm
    have hinv_lhs : invMap w.1 = y := by
      have hw12 : c0 • v1 + c1 • v2 ∈ LinearMap.ker cexPhi :=
        (LinearMap.ker cexPhi).add_mem
          ((LinearMap.ker cexPhi).smul_mem c0 v1_mem_ker)
          ((LinearMap.ker cexPhi).smul_mem c1 v2_mem_ker)
      change invMap (c0 • v1 + c1 • v2 + c2 • v3) = y
      rw [invMap_add _ _ hw12 ((LinearMap.ker cexPhi).smul_mem c2 v3_mem_ker),
        invMap_add _ _ ((LinearMap.ker cexPhi).smul_mem c0 v1_mem_ker)
          ((LinearMap.ker cexPhi).smul_mem c1 v2_mem_ker),
        invMap_smul c0 v1 v1_mem_ker, invMap_smul c1 v2 v2_mem_ker,
        invMap_smul c2 v3 v3_mem_ker, invMap_v123.1, invMap_v123.2.1, invMap_v123.2.2]
      have hc0 : (Int.cast (c0.coeff 0) : ZMod 3) = y 0 := by
        dsimp [c0]; rw [MvPolynomial.coeff_C, if_pos rfl]; simp
      have hc1 : (Int.cast (c1.coeff 0) : ZMod 3) = y 1 := by
        dsimp [c1]; rw [MvPolynomial.coeff_C, if_pos rfl]; simp
      have hc2 : (Int.cast (c2.coeff 0) : ZMod 3) = 2 * y 2 := by
        dsimp [c2]; rw [MvPolynomial.coeff_C, if_pos rfl]; push_cast; simp
      rw [hc0, hc1, hc2]
      ext i
      fin_cases i
      · simp
      · simp
      · simp
        rw [mul_right_comm, show (2 * 2 : ZMod 3) = 1 by decide, one_mul]
    have hinv_rhs : invMap (∑ j : Fin m, c j • (g j).1) =
        ∑ j : Fin m, (Int.cast ((c j).coeff 0) : ZMod 3) • invMap (g j).1 := by
      let u : Fin m → ↥(LinearMap.ker cexPhi) := fun j => c j • g j
      change invMap (∑ j : Fin m, (u j).1) = _
      rw [invMap_sum Finset.univ u]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact invMap_smul (c j) (g j).1 (g j).2
    refine ⟨fun j => (Int.cast ((c j).coeff 0) : ZMod 3), ?_⟩
    dsimp [f]
    rw [← hinv_rhs, ← hw_eq, hinv_lhs]
  have hcard : Fintype.card (Fin 3 → ZMod 3) ≤ Fintype.card (Fin m → ZMod 3) :=
    Fintype.card_le_of_surjective f hf_surj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  by_contra hlt
  have hm : m ≤ 2 := by omega
  have hpow : 3 ^ m ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hm
  omega

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420098.main) := by
  intro hmain
  have hres := hmain 2 1 3 cexA cexPhi'_min_gen
  have hR_le : sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker cexPhi'),
      Submodule.span R' (Set.range g) = ⊤ } ≤ 2 :=
    Nat.sInf_le ⟨![⟨v1', v1'_mem_ker⟩, ⟨v2', v2'_mem_ker⟩], ker_cexPhi'_span_two⟩
  have hL_ne : { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker cexPhi),
      Submodule.span R (Set.range g) = ⊤ }.Nonempty := by
    have : IsNoetherianRing R := inferInstance
    have : IsNoetherian R (Fin 3 → R) := isNoetherian_pi
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker cexPhi)
    have hs_mem : ∀ x ∈ s, x ∈ LinearMap.ker cexPhi :=
      fun x hx => hs ▸ Submodule.subset_span hx
    let g : Fin s.card → ↥(LinearMap.ker cexPhi) :=
      fun i => ⟨(s.equivFin.symm i).1, hs_mem _ (s.equivFin.symm i).2⟩
    refine ⟨s.card, g, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    rw [← hs, Submodule.mem_span_finset] at hx
    obtain ⟨f, _, hfx⟩ := hx
    have hsum : (⟨x, hx⟩ : ↥(LinearMap.ker cexPhi)) =
        ∑ i : Fin s.card, f (s.equivFin.symm i).1 • g i := by
      ext1
      dsimp only
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      change x = ∑ i : Fin s.card, f (s.equivFin.symm i).1 • (s.equivFin.symm i).1
      rw [← hfx, ← Finset.sum_coe_sort s fun a => f a • a]
      exact (Fintype.sum_equiv s.equivFin.symm _ _ fun _ => rfl).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL_ge : 3 ≤ sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker cexPhi),
      Submodule.span R (Set.range g) = ⊤ } :=
    le_csInf hL_ne fun m ⟨g, hg⟩ => ker_cexPhi_lower_bound m g hg
  change sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker cexPhi),
      Submodule.span R (Set.range g) = ⊤ } =
    sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker cexPhi'),
      Submodule.span R' (Set.range g) = ⊤ } at hres
  omega
