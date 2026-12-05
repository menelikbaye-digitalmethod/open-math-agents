import FormalConjectures.Wikipedia.WallSunSun

-- Reduction WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1 of Infinitude of Wall–Sun–Sun primes — infinite isWallSunSunPrime of disc eq
-- Credit: @Cameron-Lyons

/-!
# Explicit `Type 0` radicand classification, ring-of-integers isomorphism & Dirichlet fundamental-unit reduction for Wall–Sun–Sun primes

We prove unconditionally (without any `sorry`):
1. **Explicit `Type 0` classification of totally real quadratic number fields
   (`exists_sqfree_ge_two_ringEquiv_quadraticAlgebra`)**:
   Every totally real quadratic extension `K : Type u` of `ℚ` (`[IsQuadraticExtension ℚ K]`,
   `[IsTotallyReal K]`) is ring-isomorphic (`K ≃+* QuadraticAlgebra ℚ (d : ℚ) 0`) to the concrete
   `Type 0` quadratic field `QuadraticAlgebra ℚ (d : ℚ) 0` for some squarefree integer `d ≥ 2`.
2. **Dirichlet rank-`1` fundamental-unit decomposition (`exists_fundamental_unit_pm`)**:
   For any totally real quadratic field `L`, its torsion units in `(𝓞 L)ˣ` are `{1, -1}`, its
   Dirichlet unit rank `NumberField.Units.rank L` equals `1`, and the fundamental unit
   `η = NumberField.Units.fundSystem L ⟨0, _⟩` satisfies `η ≠ 1`, `η ≠ -1`, and generates every
   unit `ε : (𝓞 L)ˣ` up to sign (`∃ m : ℤ, ε = η ^ m ∨ ε = -(η ^ m)`).
3. **Even-exponent congruence lifting from a single fundamental unit (`dvd_unit_pow_sub_one_of_gen`)
   & ring-isomorphism invariance (`wallSunSunSet_eq_of_ringEquiv`)**:
   Since `p - 1` and `2 * p + 2` are even for every odd prime `p`, `(p : 𝓞 L)^2 ∣ (η : 𝓞 L)^E - 1`
   for `η` alone implies `(p : 𝓞 L)^2 ∣ (ε : 𝓞 L)^E - 1` for every unit `ε : (𝓞 L)ˣ`, and the full
   prime set is invariant under any ring isomorphism `K ≃+* L` via
   `NumberField.RingOfIntegers.mapRingEquiv` and `NumberField.discr_eq_discr_of_ringEquiv`.
4. **Arithmetic `mod 4` split (`H1`, `H2`, `main`)**:
   Splits the concrete `Type 0` single-unit infinitude problem over squarefree integers `d ≥ 2`
   into `H1` (`d ≡ 1 [ZMOD 4]`, including `d = 5`, `ℚ(√5)`) and `H2` (`¬ d ≡ 1 [ZMOD 4]`, i.e.,
   `d ≡ 2, 3 [ZMOD 4]`).
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1

theorem exists_non_rat_element {K : Type*} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    ∃ α : K, ∀ q : ℚ, algebraMap ℚ K q ≠ α := by
  by_contra hall
  push Not at hall
  let f : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
  have hf_bij : Function.Bijective f := ⟨(algebraMap ℚ K).injective, hall⟩
  have hfin : Module.finrank ℚ ℚ = Module.finrank ℚ K :=
    LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hf_bij)
  rw [Module.finrank_self ℚ, Algebra.IsQuadraticExtension.finrank_eq_two ℚ K] at hfin
  omega

theorem exists_sqfree_ge_two_ringEquiv_quadraticAlgebra {K : Type*} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [NumberField.IsTotallyReal K] :
    ∃ d : ℤ, 2 ≤ d ∧ Squarefree d ∧ Nonempty (K ≃+* QuadraticAlgebra ℚ (d : ℚ) 0) := by
  obtain ⟨α, hα⟩ := exists_non_rat_element (K := K)
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  let P : Polynomial ℚ := minpoly ℚ α
  have hmonic : P.Monic := minpoly.monic hint
  have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hdeg_le : P.natDegree ≤ 2 :=
    (minpoly.natDegree_le α).trans_eq (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
  have hdeg_ne1 : P.natDegree ≠ 1 := by
    intro h1
    have hP1 : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have hc1 : P.coeff 1 = 1 := by
      rw [← h1]
      exact hmonic.leadingCoeff
    have haeval : Polynomial.aeval α P = 0 := minpoly.aeval ℚ α
    rw [hP1, hc1] at haeval
    simp only [map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X, one_mul] at haeval
    have hα_eq : algebraMap ℚ K (-P.coeff 0) = α := by
      rw [map_neg]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact haeval)
    exact hα (-P.coeff 0) hα_eq
  have hdeg2 : P.natDegree = 2 := by omega
  have hP2 :
      P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
          Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    Polynomial.eq_quadratic_of_degree_le_two (Polynomial.degree_le_of_natDegree_le hdeg_le)
  have hc2 : P.coeff 2 = 1 := by
    rw [← hdeg2]
    exact hmonic.leadingCoeff
  have haeval : α ^ 2 + (P.coeff 1 : K) * α + (P.coeff 0 : K) = 0 := by
    have h0 : Polynomial.aeval α P = 0 := minpoly.aeval ℚ α
    rw [hP2, hc2] at h0
    simpa [eq_ratCast] using h0
  let b : ℚ := P.coeff 1
  let c : ℚ := P.coeff 0
  let β₀ : K := α + ((b / 2 : ℚ) : K)
  let r : ℚ := (b / 2) ^ 2 - c
  have hβ₀_sq : β₀ ^ 2 = (r : K) := by
    dsimp [β₀, r, b, c]
    push_cast
    linear_combination haeval
  have hβ₀_nrat : ∀ q : ℚ, (q : K) ≠ β₀ := by
    intro q hq
    apply hα (q - b / 2)
    rw [eq_ratCast]
    dsimp [β₀] at hq
    push_cast at hq ⊢
    linear_combination hq
  let n_den : ℕ := r.den
  have hn_ne : (n_den : K) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  let β₁ : K := (n_den : K) * β₀
  let m : ℤ := r.num * (n_den : ℤ)
  have hβ₁_sq : β₁ ^ 2 = (m : K) := by
    have hr_eq : (r : K) = (r.num : K) / (n_den : K) := by
      have hdiv := Rat.num_div_den r
      have hcast := congrArg (fun x : ℚ ↦ (x : K)) hdiv
      simpa [n_den] using hcast.symm
    dsimp [β₁, m]
    rw [mul_pow, hβ₀_sq, hr_eq]
    push_cast
    field_simp [hn_ne]
  have hβ₁_nrat : ∀ q : ℚ, (q : K) ≠ β₁ := by
    intro q hq
    apply hβ₀_nrat (q / (n_den : ℚ))
    dsimp [β₁] at hq
    push_cast
    field_simp [hn_ne]
    exact hq
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hβ₁_nrat 0
    have hsq0 : β₁ ^ 2 = 0 := by simpa [hm0] using hβ₁_sq
    simpa using (sq_eq_zero_iff.mp hsq0).symm
  obtain ⟨a_nat, k_nat, hk_eq, ha_sqf⟩ := Nat.sq_mul_squarefree m.natAbs
  have hm_abs_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm_ne
  have hk_nat_ne : k_nat ≠ 0 := by
    intro hk0
    rw [hk0] at hk_eq
    simp at hk_eq
    exact hm_abs_ne hk_eq.symm
  let d : ℤ := if 0 ≤ m then (a_nat : ℤ) else -(a_nat : ℤ)
  have hm_eq : m = (k_nat : ℤ) ^ 2 * d := by
    have hk_int : (k_nat : ℤ) ^ 2 * (a_nat : ℤ) = (m.natAbs : ℤ) := by exact_mod_cast hk_eq
    dsimp [d]
    split_ifs with hm_nonneg
    · rw [hk_int, Int.natAbs_of_nonneg hm_nonneg]
    · push Not at hm_nonneg
      rw [mul_neg, hk_int, Int.ofNat_natAbs_of_nonpos hm_nonneg.le, neg_neg]
  have hd_abs : d.natAbs = a_nat := by
    dsimp [d]
    split_ifs <;> simp
  have hd_sqf : Squarefree d := Int.squarefree_natAbs.mp (hd_abs ▸ ha_sqf)
  have hk_ne : (k_nat : K) ≠ 0 := Nat.cast_ne_zero.mpr hk_nat_ne
  let β : K := β₁ / (k_nat : K)
  have hβ_sq : β ^ 2 = (d : K) := by
    dsimp [β]
    rw [div_pow, hβ₁_sq, hm_eq]
    push_cast
    field_simp [hk_ne]
  have hβ_nrat : ∀ q : ℚ, (q : K) ≠ β := by
    intro q hq
    apply hβ₁_nrat (q * (k_nat : ℚ))
    dsimp [β] at hq
    push_cast
    have hmul := congrArg (· * (k_nat : K)) hq
    simpa [div_mul_cancel₀ _ hk_ne] using hmul
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hφ_real : NumberField.ComplexEmbedding.IsReal φ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ
  have him0 : (φ β).im = 0 := by
    have hconj : starRingEnd ℂ (φ β) = φ β := by
      have hfun := NumberField.ComplexEmbedding.isReal_iff.mp hφ_real
      exact congrFun (congrArg DFunLike.coe hfun) β
    exact Complex.conj_eq_iff_im.mp hconj
  have hφβ_re : φ β = ((φ β).re : ℂ) := by
    apply Complex.ext <;> simp [him0]
  have hd_nonneg : 0 ≤ d := by
    have hφ_sq : φ (β ^ 2) = φ (d : K) := congrArg φ hβ_sq
    rw [map_pow, map_intCast, hφβ_re] at hφ_sq
    have hreal_eq : ((φ β).re) ^ 2 = (d : ℝ) := by
      apply Complex.ofReal_injective
      simpa using hφ_sq
    have h0 : (0 : ℝ) ≤ (d : ℝ) := by
      rw [← hreal_eq]
      exact sq_nonneg _
    exact_mod_cast h0
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    exact not_squarefree_zero (hd0 ▸ hd_sqf)
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    have hsq1 : β ^ 2 = 1 := by simpa [hd1] using hβ_sq
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exact hβ_nrat 1 (by simpa using h1.symm)
    · exact hβ_nrat (-1) (by simpa using hm1.symm)
  have hd2 : 2 ≤ d := by omega
  have : Fact (Squarefree d) := ⟨hd_sqf⟩
  have : Fact (d ≠ 1) := ⟨hd_ne1⟩
  let f : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨β, by simp [Algebra.smul_def, eq_ratCast, ← sq, hβ_sq]⟩
  have hf_inj : Function.Injective f := f.toRingHom.injective
  have hfin_eq :
      Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = Module.finrank ℚ K := by
    rw [QuadraticAlgebra.finrank_eq_two (d : ℚ) 0,
        Algebra.IsQuadraticExtension.finrank_eq_two ℚ K]
  have hf_surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq (f := f.toLinearMap)).mp hf_inj
  let e_alg : QuadraticAlgebra ℚ (d : ℚ) 0 ≃ₐ[ℚ] K :=
    AlgEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact ⟨d, hd2, hd_sqf, ⟨e_alg.symm.toRingEquiv⟩⟩

theorem torsion_unit_eq_one_or_neg_one {L : Type*} [Field L] [NumberField L]
    [NumberField.IsTotallyReal L] (ζ : NumberField.Units.torsion L) :
    (ζ : (NumberField.RingOfIntegers L)ˣ) = 1 ∨
      (ζ : (NumberField.RingOfIntegers L)ˣ) = -1 := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
  have hφ_real : NumberField.ComplexEmbedding.IsReal φ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ
  have hfin : IsOfFinOrder (ζ.1 : (NumberField.RingOfIntegers L)ˣ) :=
    (CommGroup.mem_torsion _).mp ζ.2
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let z : L := ((ζ.1 : (NumberField.RingOfIntegers L)ˣ) : L)
  have hz_im : (φ z).im = 0 := by
    have hfun := NumberField.ComplexEmbedding.isReal_iff.mp hφ_real
    exact Complex.conj_eq_iff_im.mp (congrFun (congrArg DFunLike.coe hfun) z)
  have hφz_re : φ z = ((φ z).re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  have hz_pow : z ^ n = 1 := by
    rw [← NumberField.Units.coe_pow, hn_pow, NumberField.Units.coe_one]
  have hre_pow : ((φ z).re) ^ n = 1 := by
    apply Complex.ofReal_injective
    have h := congrArg φ hz_pow
    rw [map_pow, map_one, hφz_re] at h
    simpa using h
  have habs_pow : |(φ z).re| ^ n = 1 := by
    rw [← abs_pow, hre_pow, abs_one]
  have habs_eq1 : |(φ z).re| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn_pos.ne').mp habs_pow
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs_eq1 with h1 | hm1
  · left
    apply NumberField.Units.coe_injective L
    apply φ.injective
    dsimp only
    rw [hφz_re, h1]
    simp
  · right
    apply NumberField.Units.coe_injective L
    apply φ.injective
    dsimp only
    rw [hφz_re, hm1]
    simp

theorem exists_fundamental_unit_pm {L : Type*} [Field L] [NumberField L]
    [Algebra.IsQuadraticExtension ℚ L] [NumberField.IsTotallyReal L] :
    ∃ η : (NumberField.RingOfIntegers L)ˣ,
      η ≠ 1 ∧ η ≠ -1 ∧
      ∀ ε : (NumberField.RingOfIntegers L)ˣ, ∃ m : ℤ, ε = η ^ m ∨ ε = -(η ^ m) := by
  have hcard_inf : Fintype.card (NumberField.InfinitePlace L) = 2 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces L,
        ← NumberField.IsTotallyReal.finrank L,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero L,
        Algebra.IsQuadraticExtension.finrank_eq_two ℚ L]
  have hrank : NumberField.Units.rank L = 1 := by
    unfold NumberField.Units.rank
    omega
  let i₀ : Fin (NumberField.Units.rank L) := ⟨0, by omega⟩
  let η : (NumberField.RingOfIntegers L)ˣ := NumberField.Units.fundSystem L i₀
  have huniv_eq : (Finset.univ : Finset (Fin (NumberField.Units.rank L))) = {i₀} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hi := i.2
    change i.1 = 0
    omega
  have hprod_eval : ∀ f : Fin (NumberField.Units.rank L) → ℤ,
      (∏ i, NumberField.Units.fundSystem L i ^ f i) = η ^ f i₀ := by
    intro f
    rw [huniv_eq, Finset.prod_singleton]
  have hgen : ∀ ε : (NumberField.RingOfIntegers L)ˣ, ∃ m : ℤ, ε = η ^ m ∨ ε = -(η ^ m) := by
    intro ε
    obtain ⟨⟨ζ, f⟩, hε_eq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod L ε
    dsimp only at hε_eq
    rw [hprod_eval f] at hε_eq
    refine ⟨f i₀, ?_⟩
    rcases torsion_unit_eq_one_or_neg_one ζ with h1 | hm1
    · left
      rw [hε_eq, h1, one_mul]
    · right
      rw [hε_eq, hm1, neg_one_mul]
  have hη_sq_ne_one : η ^ (2 : ℤ) ≠ 1 := by
    intro hsq1
    let w₀ : NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → ℤ) :=
      ⟨⟨1, Subgroup.one_mem _⟩, fun _ ↦ 0⟩
    let w₂ : NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → ℤ) :=
      ⟨⟨1, Subgroup.one_mem _⟩, fun _ ↦ 2⟩
    have hw₀ : (1 : (NumberField.RingOfIntegers L)ˣ) =
        w₀.1 * ∏ i, NumberField.Units.fundSystem L i ^ w₀.2 i := by
      simp [w₀]
    have hw₂ : (1 : (NumberField.RingOfIntegers L)ˣ) =
        w₂.1 * ∏ i, NumberField.Units.fundSystem L i ^ w₂.2 i := by
      dsimp [w₂]
      rw [hprod_eval (fun _ ↦ 2), one_mul, hsq1]
    have heq_w := (NumberField.Units.exist_unique_eq_mul_prod L 1).unique hw₀ hw₂
    have h02 : (0 : ℤ) = 2 := congrFun (congrArg Prod.snd heq_w) i₀
    omega
  refine ⟨η, ?_, ?_, hgen⟩
  · intro h1
    apply hη_sq_ne_one
    rw [h1]
    simp
  · intro hm1
    apply hη_sq_ne_one
    rw [hm1]
    change (-1 : (NumberField.RingOfIntegers L)ˣ) ^ (2 : ℕ) = 1
    ext
    simp

theorem dvd_unit_pow_sub_one_of_gen {R : Type*} [CommRing R] {a : R} {η : Rˣ} {E : ℕ}
    (hE : Even E) (hdvd : a ∣ (η : R) ^ E - 1)
    {ε : Rˣ} (hε : ∃ m : ℤ, ε = η ^ m ∨ ε = -(η ^ m)) :
    a ∣ (ε : R) ^ E - 1 := by
  obtain ⟨m, hm⟩ := hε
  have hpow_eq : (ε : R) ^ E = ((η ^ m : Rˣ) : R) ^ E := by
    rcases hm with rfl | rfl
    · rfl
    · rcases hE with ⟨k, rfl⟩
      rw [Units.val_neg, ← two_mul, pow_mul, neg_sq, ← pow_mul]
  rw [hpow_eq]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
    exact hdvd.trans (by simpa using sub_dvd_pow_sub_pow ((η : R) ^ E) 1 n)
  · have hzpow : (η ^ (-(n : ℤ)) : Rˣ) = (η⁻¹) ^ n := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hzpow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
    have hdvd_n : a ∣ ((η : R) ^ E) ^ n - 1 :=
      hdvd.trans (by simpa using sub_dvd_pow_sub_pow ((η : R) ^ E) 1 n)
    have hprod : (((η⁻¹ : Rˣ) : R) ^ E) ^ n * ((η : R) ^ E) ^ n = 1 := by
      rw [← mul_pow, ← mul_pow, Units.inv_mul, one_pow, one_pow]
    have hid :
        (((η⁻¹ : Rˣ) : R) ^ E) ^ n - 1 =
          -((((η⁻¹ : Rˣ) : R) ^ E) ^ n * (((η : R) ^ E) ^ n - 1)) := by
      linear_combination hprod
    rw [hid]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hdvd_n _)

theorem wallSunSun_dvd_iff_of_ringEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (p E : ℕ) :
    (∀ ε : (NumberField.RingOfIntegers K)ˣ,
        (p : NumberField.RingOfIntegers K) ^ 2 ∣
          (ε : NumberField.RingOfIntegers K) ^ E - 1) ↔
      (∀ ε' : (NumberField.RingOfIntegers L)ˣ,
        (p : NumberField.RingOfIntegers L) ^ 2 ∣
          (ε' : NumberField.RingOfIntegers L) ^ E - 1) := by
  let φ : NumberField.RingOfIntegers K ≃+* NumberField.RingOfIntegers L :=
    NumberField.RingOfIntegers.mapRingEquiv e
  let uEquiv : (NumberField.RingOfIntegers K)ˣ ≃* (NumberField.RingOfIntegers L)ˣ :=
    Units.mapEquiv φ.toMulEquiv
  constructor
  · intro hK ε'
    obtain ⟨c, hc⟩ := hK (uEquiv.symm ε')
    refine ⟨φ c, ?_⟩
    have hmap := congrArg φ hc
    have hu : φ ((uEquiv.symm ε' : (NumberField.RingOfIntegers K)ˣ) :
        NumberField.RingOfIntegers K) = (ε' : NumberField.RingOfIntegers L) := by
      change ((uEquiv (uEquiv.symm ε') : (NumberField.RingOfIntegers L)ˣ) :
        NumberField.RingOfIntegers L) = (ε' : NumberField.RingOfIntegers L)
      rw [uEquiv.apply_symm_apply]
    simpa [map_sub, map_pow, map_one, map_mul, map_natCast, hu] using hmap
  · intro hL ε
    obtain ⟨c', hc'⟩ := hL (uEquiv ε)
    refine ⟨φ.symm c', ?_⟩
    have hmap := congrArg φ.symm hc'
    have hu : φ.symm ((uEquiv ε : (NumberField.RingOfIntegers L)ˣ) :
        NumberField.RingOfIntegers L) = (ε : NumberField.RingOfIntegers K) := by
      exact φ.symm_apply_apply (ε : NumberField.RingOfIntegers K)
    simpa [map_sub, map_pow, map_one, map_mul, map_natCast, hu] using hmap

/-- Congruent-to-`1 mod 4` squarefree real quadratic radicands (`2 ≤ d`, `Squarefree d`,
`d ≡ 1 [ZMOD 4]`, including `d = 5` for classical Fibonacci Wall–Sun–Sun primes) in `Type 0`,
reduced to a single fundamental unit `η` generating `(𝓞 (ℚ(√d)))ˣ` modulo `{±1}`. -/
def H1 : Prop :=
  ∀ (d : ℤ), 2 ≤ d → ∀ [Fact (Squarefree d)] [Fact (d ≠ 1)], d ≡ 1 [ZMOD 4] →
    ∀ (η : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ),
      η ≠ 1 → η ≠ -1 →
      (∀ ε : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
        ∃ m : ℤ, ε = η ^ m ∨ ε = -(η ^ m)) →
      {p : ℕ | p.Prime ∧ Odd p ∧
        ¬ (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) ∧
        (p : NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)) ^ 2 ∣
          (η : NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)) ^
            (if jacobiSym (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) p = 1
             then p - 1 else 2 * p + 2) - 1}.Infinite

/-- Non-`1 mod 4` squarefree real quadratic radicands (`2 ≤ d`, `Squarefree d`, `¬ d ≡ 1 [ZMOD 4]`,
so `4 ∣ discr`) in `Type 0`, reduced to a single fundamental unit `η` generating `(𝓞 (ℚ(√d)))ˣ`
modulo `{±1}`. -/
def H2 : Prop :=
  ∀ (d : ℤ), 2 ≤ d → ∀ [Fact (Squarefree d)] [Fact (d ≠ 1)], ¬ d ≡ 1 [ZMOD 4] →
    ∀ (η : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ),
      η ≠ 1 → η ≠ -1 →
      (∀ ε : (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
        ∃ m : ℤ, ε = η ^ m ∨ ε = -(η ^ m)) →
      {p : ℕ | p.Prime ∧ Odd p ∧
        ¬ (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) ∧
        (p : NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)) ^ 2 ∣
          (η : NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)) ^
            (if jacobiSym (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) p = 1
             then p - 1 else 2 * p + 2) - 1}.Infinite

theorem main :
    H1 → H2 → type_of% @WallSunSun.infinite_isWallSunSunPrime_of_disc_eq := by
  intro h1 h2 K _ _ _ _ D hD
  obtain ⟨d, hd2, hsf, ⟨e⟩⟩ := exists_sqfree_ge_two_ringEquiv_quadraticAlgebra (K := K)
  have : Fact (Squarefree d) := ⟨hsf⟩
  have : Fact (d ≠ 1) := ⟨by omega⟩
  have : NumberField.IsTotallyReal (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    NumberField.IsTotallyReal.ofRingEquiv e
  have hD_eq : NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = D := by
    rw [← hD]
    exact (NumberField.discr_eq_discr_of_ringEquiv K e).symm
  obtain ⟨η, hη1, hηm1, hη_gen⟩ :=
    exists_fundamental_unit_pm (L := QuadraticAlgebra ℚ (d : ℚ) 0)
  have hinf_η :
      {p : ℕ | p.Prime ∧ Odd p ∧
        ¬ (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) ∧
        (p : NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)) ^ 2 ∣
          (η : NumberField.RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)) ^
            (if jacobiSym (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) p = 1
             then p - 1 else 2 * p + 2) - 1}.Infinite := by
    by_cases hd_mod : d ≡ 1 [ZMOD 4]
    · exact h1 d hd2 hd_mod η hη1 hηm1 hη_gen
    · exact h2 d hd2 hd_mod η hη1 hηm1 hη_gen
  refine hinf_η.mono ?_
  rintro p ⟨hp, hodd, hpD, hdvd_η⟩
  rw [hD_eq] at hpD hdvd_η
  refine ⟨hp, hodd, hpD, ?_⟩
  have hE_even : Even (if jacobiSym D p = 1 then p - 1 else 2 * p + 2) := by
    rcases hodd with ⟨j, rfl⟩
    split_ifs
    · exact ⟨j, by omega⟩
    · exact ⟨2 * j + 1 + 1, by omega⟩
  rw [wallSunSun_dvd_iff_of_ringEquiv e p _]
  intro ε'
  exact dvd_unit_pow_sub_one_of_gen hE_even hdvd_η (hη_gen ε')

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1
