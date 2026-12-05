import OMAStatements.S_mo_167926

open scoped TensorProduct
open KaehlerDifferential

namespace OMA.S_mo_167926

private theorem quotient_differentials {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : A) (hf : D R A f = 0) :
    Function.Bijective (mapBaseChange R A (A ⧸ Ideal.span {f})) := by
  let I : Ideal A := Ideal.span {f}
  let B := A ⧸ I
  have hs : Function.Surjective (algebraMap A B) := Ideal.Quotient.mk_surjective
  refine ⟨?_, mapBaseChange_surjective R A B hs⟩
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro w hw
  obtain ⟨c, rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange R A B hs w).mp hw
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [kerCotangentToTensor_toCotangent, Submodule.mem_bot]
  have hx : x.1 ∈ I := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    (show (Ideal.Quotient.mk I) x.1 = 0 from RingHom.mem_ker.mp x.2)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
  have hz : algebraMap A B f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [ha, Derivation.leibniz, hf, smul_zero, add_zero]
  rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, hz, TensorProduct.zero_tmul]

private theorem quotient_not_etale {A : Type*} [CommRing A] (I : Ideal A)
    (hI : ¬ IsIdempotentElem I) : ¬ Algebra.Etale A (A ⧸ I) := by
  intro h
  let : Algebra.Etale A (A ⧸ I) := h
  have ht : Algebra.FormallyEtale A (A ⧸ I) := inferInstance
  have hker := (Algebra.FormallyEtale.iff_of_surjective
    (R := A) (S := A ⧸ I) Ideal.Quotient.mk_surjective).mp ht
  apply hI
  simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using hker

private noncomputable def exponents (x y : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false x + Finsupp.single true y

open MvPolynomial in
private theorem monomial_xy (x y : ℕ) (c : ℚ) :
    monomial (exponents x y) c = C c * x₀ ^ x * y₀ ^ y := by
  rw [x₀, y₀, X_pow_eq_monomial, X_pow_eq_monomial]
  change _ = monomial 0 c * monomial (Finsupp.single false x) 1 * monomial (Finsupp.single true y) 1
  rw [monomial_mul, monomial_mul, zero_add, mul_one, mul_one]
  rfl

open MvPolynomial in
private noncomputable def coefficientTest (p : P₀) : ℚ :=
  coeff (exponents 2 2) p - (2/5) * coeff (exponents 5 0) p -
    (2/5) * coeff (exponents 0 5) p

open MvPolynomial in
private theorem in_J₀_test_zero (p : P₀) (hp : p ∈ J₀) : coefficientTest p = 0 := by
  classical
  have hg : g₀ = monomial (exponents 1 2) 2 + monomial (exponents 4 0) 5 := by
    simp [monomial_xy, g₀, show C (2 : ℚ) = (2 : P₀) by norm_cast,
      show C (5 : ℚ) = (5 : P₀) by norm_cast]
  have hh : h₀ = monomial (exponents 2 1) 2 + monomial (exponents 0 4) 5 := by
    simp [monomial_xy, h₀, show C (2 : ℚ) = (2 : P₀) by norm_cast,
      show C (5 : ℚ) = (5 : P₀) by norm_cast]
  have hx : x₀ ^ 6 = monomial (exponents 6 0) 1 := by simp [monomial_xy]
  have hy : y₀ ^ 6 = monomial (exponents 0 6) 1 := by simp [monomial_xy]
  have hd (a b c d : ℕ) :
      exponents a b ≤ exponents c d ↔ a ≤ c ∧ b ≤ d := by
    simp [Finsupp.le_def, Bool.forall_bool, exponents]
  have hs (a b c d : ℕ) :
      exponents a b - exponents c d = exponents (a - c) (b - d) := by
    ext i
    cases i <;> simp [Finsupp.tsub_apply, exponents]
  have H (q : P₀) (hq : q ∈ J₀) : ∀ a : P₀, coefficientTest (a * q) = 0 := by
    change q ∈ Submodule.span P₀ ({g₀, h₀, x₀ ^ 6, y₀ ^ 6} : Set P₀) at hq
    apply Submodule.span_induction (p := fun v _ => ∀ a, coefficientTest (a * v) = 0) _ _ _ _ hq
    · intro v hv a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp only [hg, hh, hx, hy, coefficientTest, mul_add, coeff_add, coeff_mul_monomial'] <;>
        norm_num [hd, hs] <;> ring
    · simp [coefficientTest]
    · intro v w _ _ hv hw a
      rw [mul_add]
      have hv' := hv a
      have hw' := hw a
      unfold coefficientTest at *
      simp only [coeff_add]
      linarith
    · intro r v _ hv a
      change coefficientTest (a * (r * v)) = _
      rw [← mul_assoc]
      exact hv _
  simpa using H p hp 1

open MvPolynomial in
private theorem e₀_nonzero : e₀ ≠ 0 := by
  intro he
  have h := in_J₀_test_zero f₀ (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have heq : f₀ = monomial (exponents 2 2) 1 + monomial (exponents 5 0) 1 +
      monomial (exponents 0 5) 1 := by simp [monomial_xy, f₀]
  rw [heq] at h
  have hne (a b c d : ℕ) : exponents a b = exponents c d ↔ a = c ∧ b = d := by
    simp [Finsupp.ext_iff, Bool.forall_bool, exponents]
  norm_num [coefficientTest, coeff_add, coeff_monomial, hne] at h

private theorem D_e₀ : D ℚ A₀ e₀ = 0 := by
  let x : A₀ := Ideal.Quotient.mk J₀ x₀
  let y : A₀ := Ideal.Quotient.mk J₀ y₀
  have hf : e₀ = x ^ 2 * y ^ 2 + x ^ 5 + y ^ 5 := by simp [e₀, f₀, x, y]
  have hx : (2 : A₀) * x * y ^ 2 + 5 * x ^ 4 = 0 := by
    have hg : Ideal.Quotient.mk J₀ g₀ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [g₀, x, y, map_add, map_mul, map_pow, map_ofNat] using hg
  have hy : (2 : A₀) * x ^ 2 * y + 5 * y ^ 4 = 0 := by
    have hh : Ideal.Quotient.mk J₀ h₀ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [h₀, x, y, map_add, map_mul, map_pow, map_ofNat] using hh
  have heq : D ℚ A₀ e₀ =
      ((2 : A₀) * x * y ^ 2 + 5 * x ^ 4) • D ℚ A₀ x +
      ((2 : A₀) * x ^ 2 * y + 5 * y ^ 4) • D ℚ A₀ y := by
    rw [hf]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow,
      show 2 - 1 = 1 from rfl, show 5 - 1 = 4 from rfl, pow_one]
    module
  rw [heq, hx, hy]
  exact (congrArg₂ (· + ·) (zero_smul A₀ (D ℚ A₀ x))
    (zero_smul A₀ (D ℚ A₀ y))).trans (zero_add _)

private theorem e₀_nilpotent : IsNilpotent e₀ := by
  let x : A₀ := Ideal.Quotient.mk J₀ x₀
  let y : A₀ := Ideal.Quotient.mk J₀ y₀
  have hx : x ^ 6 = 0 := (map_pow (Ideal.Quotient.mk J₀) x₀ 6).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have hy : y ^ 6 = 0 := (map_pow (Ideal.Quotient.mk J₀) y₀ 6).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have hpow (z : A₀) (h : z ^ 6 = 0) (k : ℕ) (hk : k ≠ 0) : (z ^ k) ^ 6 = 0 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, h, zero_pow hk]
  have hxy : IsNilpotent (x ^ 2 * y ^ 2) := ⟨6, by rw [mul_pow, hpow x hx 2 (by decide), zero_mul]⟩
  have hx5 : IsNilpotent (x ^ 5) := ⟨6, hpow x hx 5 (by decide)⟩
  have hy5 : IsNilpotent (y ^ 5) := ⟨6, hpow y hy 5 (by decide)⟩
  have heq : e₀ = x ^ 2 * y ^ 2 + x ^ 5 + y ^ 5 := by simp [e₀, f₀, x, y]
  rw [heq]
  exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_add hxy hx5) hy5

private theorem not_etale₀ : ¬ Algebra.Etale A₀ B₀ := by
  apply quotient_not_etale
  intro h
  obtain ⟨k, hk⟩ := e₀_nilpotent
  have hnil : IsNilpotent (Ideal.span {e₀}) :=
    ⟨k, by rw [Ideal.span_singleton_pow, hk]; simp⟩
  have hz := h.eq_zero_of_isNilpotent hnil
  exact e₀_nonzero (Ideal.span_singleton_eq_bot.mp hz)

private theorem f₂_irreducible : Irreducible f₂ := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hdegree : f₂.natDegree = 2 := by simp [f₂]
    simp [hdegree]
  · intro a ha
    have han : a * a = RatFunc.X := by
      simpa [Polynomial.IsRoot, f₂, pow_two, sub_eq_zero] using ha
    have hne : a ≠ 0 := by
      intro hz
      have hx : (RatFunc.X : K₂) ≠ 0 := RatFunc.X_ne_zero
      exact hx (by simpa [hz] using han.symm)
    have h := congrArg RatFunc.intDegree han
    rw [RatFunc.intDegree_mul hne hne, RatFunc.intDegree_X] at h
    omega

private theorem D_f₂ : D K₂ A₂ f₂ = 0 := by
  have htwo : ((2 : ℕ) : A₂) = 0 := (CharP.cast_eq_zero_iff A₂ 2 2).mpr dvd_rfl
  unfold f₂
  rw [map_sub, Derivation.leibniz_pow]
  change 2 • Polynomial.X ^ (2 - 1) • D K₂ A₂ Polynomial.X -
    D K₂ A₂ (algebraMap K₂ A₂ RatFunc.X) = 0
  rw [Derivation.map_algebraMap, ← Nat.cast_smul_eq_nsmul A₂, htwo, zero_smul, sub_zero]

private theorem not_etale₂ : ¬ Algebra.Etale A₂ B₂ := by
  apply quotient_not_etale
  intro h
  have he : Ideal.span {f₂ ^ 2} = Ideal.span {f₂} := by
    rw [← Ideal.span_singleton_pow, pow_two]
    exact h
  have hdiv : f₂ ^ 2 ∣ f₂ := Ideal.mem_span_singleton.mp
    (he.symm ▸ Ideal.mem_span_singleton_self f₂)
  obtain ⟨z, hz⟩ := hdiv
  have hunit : IsUnit f₂ := by
    refine IsUnit.of_mul_eq_one z ?_
    apply mul_right_injective₀ f₂_irreducible.ne_zero
    linear_combination -hz
  exact f₂_irreducible.not_isUnit hunit

end OMA.S_mo_167926

open OMA.S_mo_167926

open KaehlerDifferential

theorem OMA.solution : type_of% @OMA.S_mo_167926.main := by
  let : (Ideal.span {f₂}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible f₂_irreducible
  have hJ : J₀.FG := by
    unfold J₀
    exact Submodule.fg_span (by simp)
  have hA : Algebra.FinitePresentation ℚ A₀ := Algebra.FinitePresentation.quotient hJ
  let : Algebra.FinitePresentation ℚ A₀ := hA
  have hB : Algebra.FinitePresentation ℚ B₀ :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton e₀)
  have hB₂ : Algebra.FinitePresentation K₂ B₂ :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f₂)
  exact ⟨hA, hB, inferInstance, inferInstance, inferInstance,
    quotient_differentials e₀ D_e₀, not_etale₀, inferInstance, hB₂,
    inferInstance, inferInstance, inferInstance, quotient_differentials f₂ D_f₂, not_etale₂⟩
