import OMAStatements.S_mo_332763

/-
Crux
regular_hyperelliptic_upper {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (pb : PowerBasis (RatFunc k) K) (hpb : pb.dim = 2)
    (h₂ : (2 : k) ≠ 0) (H : Polynomial k) (hH₁ : H.Monic) (hH : H.Separable)
    (g : ℕ) (hg : 1 ≤ g) (hdeg : H.natDegree = 2 * g + 1)
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H)
    {ω : KaehlerDifferential k K} (hω : ω ∈ regularDifferentials k K) :
    ∃ P : Polynomial k, P.natDegree < g ∧
      ω = (algebraMap (Polynomial k) K P) •
        (pb.gen⁻¹ • KaehlerDifferential.D k K (algebraMap (Polynomial k) K X))

The charts have coordinates (x,y) and (u,v) = (x⁻¹,y*x⁻¹^(g+1)). Compare
the two polynomial coefficient pairs using dx/y = -u^(g-1) du/v.
-/

namespace OMA.Mo332763

open Polynomial
open OMA.S_mo_332763
open TensorProduct
open scoped TensorProduct

private noncomputable def quadratic {R : Type*} [Ring R] (h : R) : Polynomial R :=
  X ^ 2 - C h

private theorem ratFunc_not_square {k : Type*} [Field k] (H : Polynomial k)
    (g : ℕ) (hd : H.natDegree = 2 * g + 1) (z : RatFunc k) :
    z ^ 2 ≠ algebraMap (Polynomial k) (RatFunc k) H := by
  intro hz
  have hH : H ≠ 0 := by
    rintro rfl
    simp at hd
  have heq : z.num ^ 2 = H * z.denom ^ 2 := by
    apply (RatFunc.algebraMap_injective k)
    have hz' := hz
    rw [← z.num_div_denom, div_pow,
      div_eq_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero z.denom_ne_zero))] at hz'
    simpa only [map_mul, map_pow] using hz'
  have hdeg := congrArg natDegree heq
  rw [natDegree_pow, natDegree_mul hH (pow_ne_zero _ z.denom_ne_zero), natDegree_pow, hd] at hdeg
  omega

private theorem irreducible_quadratic_ratFunc {k : Type*} [Field k] (H : Polynomial k)
    (g : ℕ) (hd : H.natDegree = 2 * g + 1) :
    Irreducible (quadratic (algebraMap (Polynomial k) (RatFunc k) H)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [quadratic]
  · intro z hz
    apply ratFunc_not_square H g hd z
    simpa [quadratic, IsRoot, sub_eq_zero] using hz

private noncomputable def kaehlerAtX (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [IsScalarTower k (Polynomial k) K]
    [Algebra.FormallyEtale (Polynomial k) K] :
    KaehlerDifferential k K ≃ₗ[K] K :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) K).symm.trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl K K)
        (KaehlerDifferential.polynomialEquiv k)).trans
      (AlgebraTensorModule.rid (Polynomial k) K K))

private theorem kaehlerAtX_D (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [IsScalarTower k (Polynomial k) K]
    [Algebra.FormallyEtale (Polynomial k) K] :
    kaehlerAtX k K (KaehlerDifferential.D k K (algebraMap (Polynomial k) K X)) = 1 := by
  simp [kaehlerAtX, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    KaehlerDifferential.polynomialEquiv_D]

private noncomputable abbrev atValuation {k K : Type*} [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) : Submodule k (KaehlerDifferential k K) :=
  Submodule.span k {ω | ∃ a ∈ V, ∃ b ∈ V, ω = a • KaehlerDifferential.D k K b}

private theorem aeval_mem_valuation {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : ValuationSubring K} (hV : ∀ c : k, algebraMap k K c ∈ V)
    {x : K} (hx : x ∈ V) (P : Polynomial k) : aeval x P ∈ V := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => exact (map_add (aeval x) P Q).symm ▸ add_mem hP hQ
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem (hV c) (pow_mem hx n)

private theorem valuation_omega_of_bezout {k K : Type*} [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k K c ∈ V)
    {x y : K} (hx : x ∈ V) (hy : y ∈ V) (hy0 : y ≠ 0)
    (H : Polynomial k) (he : y ^ 2 = aeval x H)
    {r s : K} (hr : r ∈ V) (hs : s ∈ V)
    (hbez : r * y ^ 2 + s * aeval x H.derivative = 1)
    {a : K} (ha : a ∈ V) :
    a • (y⁻¹ • KaehlerDifferential.D k K x) ∈ atValuation (k := k) V := by
  let D := KaehlerDifferential.D k K
  let ω := y⁻¹ • D x
  have hx' : D x = y • ω := by
    simp [ω, smul_smul, hy0]
  have hy' : (2 : K) • D y = aeval x H.derivative • ω := by
    have hh : D (y ^ 2) = D (aeval x H) := congrArg D he
    rw [D.leibniz_pow, D.map_aeval, hx'] at hh
    have hh' : y • ((2 : K) • D y) = y • (aeval x H.derivative • ω) := by
      calc
        y • ((2 : K) • D y) = (2 : ℕ) • y ^ (2 - 1) • D y := by
          norm_num [two_nsmul, two_smul, smul_add]
        _ = aeval x H.derivative • y • ω := hh
        _ = y • (aeval x H.derivative • ω) := smul_comm _ _ _
    simpa [smul_smul, hy0, ← mul_assoc] using
      congrArg (fun m : KaehlerDifferential k K => y⁻¹ • m) hh'
  have hrepr : a • ω = (a * r * y) • D x + (a * s * (2 : K)) • D y := by
    rw [hx', mul_smul (a * s), hy']
    simp only [smul_smul, ← add_smul]
    congr 1
    linear_combination -a * hbez
  change a • ω ∈ _
  rw [hrepr]
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_, mul_mem (mul_mem ha hr) hy, x, hx, rfl⟩
  · exact Submodule.subset_span ⟨_, mul_mem (mul_mem ha hs)
      (by rw [← map_ofNat (algebraMap k K)]; exact hV 2), y, hy, rfl⟩

private theorem valuation_omega {k K : Type*} [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k K c ∈ V)
    {x y : K} (hx : x ∈ V) (hy : y ∈ V) (hy0 : y ≠ 0)
    (H : Polynomial k) (hH : H.Separable) (he : y ^ 2 = aeval x H)
    {a : K} (ha : a ∈ V) :
    a • (y⁻¹ • KaehlerDifferential.D k K x) ∈ atValuation (k := k) V := by
  obtain ⟨r, s, hrs⟩ := hH
  refine valuation_omega_of_bezout V hV hx hy hy0 H he
    (aeval_mem_valuation hV hx r) (aeval_mem_valuation hV hx s) ?_ ha
  rw [he, ← map_mul, ← map_mul, ← map_add, hrs, map_one]

private theorem mem_valuation_of_sq {K : Type*} [Field K] (V : ValuationSubring K)
    {z : K} (hz : z ^ 2 ∈ V) : z ∈ V := by
  rw [← V.valuation_le_one_iff, map_pow] at hz
  rw [← V.valuation_le_one_iff]
  exact (pow_le_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)).mp hz

private theorem aeval_inv_mem_of_coeff_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k K c ∈ V)
    {u : K} (hu : u ∈ V.nonunits) (P : Polynomial k) (hP : P.coeff 0 = 1) :
    (aeval u P)⁻¹ ∈ V ∧ aeval u P ≠ 0 := by
  have hu' : u ∈ V := V.nonunits_subset hu
  let a : V := ⟨aeval u P, aeval_mem_valuation hV hu' P⟩
  obtain ⟨Q, hQ⟩ : X ∣ (1 - P) := X_dvd_iff.mpr (by simp [hP])
  have hh : (1 - a : V) ∈ IsLocalRing.maximalIdeal V := by
    apply V.coe_mem_nonunits_iff.mp
    change 1 - aeval u P ∈ V.nonunits
    have h : 1 - aeval u P = u * aeval u Q := by
      simpa using congrArg (aeval u) hQ
    rw [h, V.mem_nonunits_iff, map_mul]
    exact (mul_le_mul_of_nonneg_left ((V.valuation_le_one_iff _).mpr
      (aeval_mem_valuation hV hu' Q)) zero_le).trans_lt
      (by simpa using V.mem_nonunits_iff.mp hu)
  have hau : IsUnit a := IsLocalRing.isUnit_of_mem_nonunits_one_sub_self a hh
  obtain ⟨z, hz⟩ := hau
  have hz' : V.subtype (z : V) = aeval u P :=
    congrArg V.subtype hz
  have h0 : aeval u P ≠ 0 := by
    rw [← hz']
    exact Units.ne_zero (z.map V.subtype.toMonoidHom)
  refine ⟨?_, h0⟩
  rw [← hz', ← map_units_inv V.subtype z]
  exact (↑(z⁻¹) : V).property

private theorem infinity_equation {k K : Type*} [Field k] [Field K] [Algebra k K]
    {x y : K} (hx : x ≠ 0) (H : Polynomial k) (g : ℕ) (hdeg : H.natDegree = 2 * g + 1)
    (he : y ^ 2 = aeval x H) :
    (y * x⁻¹ ^ (g + 1)) ^ 2 = aeval x⁻¹ (X * H.reverse) := by
  let : Invertible x := invertibleOfNonzero hx
  have hh : aeval x⁻¹ H.reverse * x ^ (2 * g + 1) = aeval x H := by
    simpa [aeval_def, invOf_eq_inv, hdeg] using
      (eval₂_reverse_mul_pow (algebraMap k K) x H)
  rw [mul_pow, he, ← hh, ← pow_mul, map_mul, aeval_X]
  have hn : (g + 1) * 2 = (2 * g + 1) + 1 := by omega
  have hpow : x ^ (2 * g + 1) * x⁻¹ ^ ((2 * g + 1) + 1) = x⁻¹ := by
    rw [pow_succ x⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]
  rw [hn, mul_assoc, hpow, mul_comm]

private theorem regular_hyperelliptic_power {k K : Type*} [Field k] [Field K] [Algebra k K]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (H : Polynomial k) (hH₁ : H.Monic)
    (hH : H.Separable) (g : ℕ) (hdeg : H.natDegree = 2 * g + 1) (he : y ^ 2 = aeval x H)
    (j : ℕ) (hj : j < g) :
    x ^ j • (y⁻¹ • KaehlerDifferential.D k K x) ∈ regularDifferentials k K := by
  simp only [regularDifferentials, Submodule.mem_iInf]
  intro V hV
  by_cases hxV : x ∈ V
  · have hyV := mem_valuation_of_sq V (he ▸ aeval_mem_valuation hV hxV H)
    exact valuation_omega V hV hxV hyV hy H hH he (pow_mem hxV j)
  · let u := x⁻¹
    let v := y * u ^ (g + 1)
    let P := X * H.reverse
    have hu : u ∈ V.nonunits := (V.inv_mem_nonunits_iff).mpr (Or.inr hxV)
    have hu' : u ∈ V := V.nonunits_subset hu
    have hv0 : v ≠ 0 := mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero hx))
    have hP : P.derivative.coeff 0 = 1 := by
      simp [P, coeff_derivative, coeff_zero_reverse, hH₁]
    have hv : v ^ 2 = aeval u P := infinity_equation hx H g hdeg he
    have hv' : v ∈ V := mem_valuation_of_sq V (hv ▸ aeval_mem_valuation hV hu' P)
    obtain ⟨hs, hs₀⟩ := aeval_inv_mem_of_coeff_one V hV hu P.derivative hP
    have hw := valuation_omega_of_bezout V hV hu' hv' hv0 P hv (zero_mem V) hs
      (by simp [hs₀]) (pow_mem hu' (g - 1 - j))
    have heq : x ^ j • (y⁻¹ • KaehlerDifferential.D k K x) =
        -(u ^ (g - 1 - j) • (v⁻¹ • KaehlerDifferential.D k K u)) := by
      have hD : KaehlerDifferential.D k K u = -u ^ 2 • KaehlerDifferential.D k K x :=
        (KaehlerDifferential.D k K).leibniz_inv x
      simp only [hD, smul_neg, neg_neg, smul_smul, neg_smul]
      congr 1
      apply mul_right_cancel₀ hv0
      have h₁ : (x ^ j * y⁻¹) * v = x ^ j * u ^ (g + 1) := by
        dsimp [v]
        field_simp
      have h₂ : (u ^ (g - 1 - j) * (v⁻¹ * u ^ 2)) * v = u ^ (g - 1 - j) * u ^ 2 := by
        field_simp
      rw [h₁, h₂, show g + 1 = j + ((g - 1 - j) + 2) by omega, pow_add, ← mul_assoc,
        ← mul_pow, show x * u = 1 from mul_inv_cancel₀ hx, one_pow, one_mul, pow_add]
    exact heq.symm ▸ Submodule.neg_mem _ hw

private theorem regular_coeff_mem_chart {k K R : Type*} [Field k] [Field K]
    [Algebra k K] [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] [IsFractionRing R K] (δ : Derivation k K K)
    (hδ : ∀ r : R, δ (algebraMap R K r) ∈ (algebraMap R K).range)
    {ω : KaehlerDifferential k K} (hω : ω ∈ regularDifferentials k K) :
    δ.liftKaehlerDifferential ω ∈ (algebraMap R K).range := by
  open IsDedekindDomain in
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  let val := v.valuation K
  let V := val.valuationSubring
  have hR (r : R) : algebraMap R K r ∈ V := v.valuation_le_one r
  have hV (c : k) : algebraMap k K c ∈ V := by
    rw [IsScalarTower.algebraMap_apply k R K]
    exact hR _
  have hδV (z : K) (hz : z ∈ V) : δ z ∈ V := by
    obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer z
      (show val z ≤ 1 from hz)
    have hb : val (algebraMap R K (b : R)) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr b.property
    have hb0 : algebraMap R K (b : R) ≠ 0 := by
      intro h
      simp [h] at hb
    have hb' : (algebraMap R K (b : R))⁻¹ ∈ V := by
      change val ((algebraMap R K (b : R))⁻¹) ≤ 1
      rw [map_inv₀, hb, inv_one]
    have haδ (r : R) : δ (algebraMap R K r) ∈ V := by
      obtain ⟨s, hs⟩ := hδ r
      exact hs ▸ hR s
    have he : (algebraMap R K a) / (algebraMap R K (b : R)) = z :=
      (div_eq_iff hb0).mpr hab.symm
    rw [← he, δ.leibniz_div]
    exact mul_mem (pow_mem hb' 2) (sub_mem (mul_mem (hR _) (haδ _)) (mul_mem (hR _) (haδ _)))
  let W : Submodule k K :=
    { carrier := V
      zero_mem' := zero_mem V
      add_mem' := fun ha hb => add_mem ha hb
      smul_mem' := fun c z hz => by
        change c • z ∈ V
        rw [Algebra.smul_def]
        exact mul_mem (hV c) hz }
  let L := δ.liftKaehlerDifferential.restrictScalars k
  have hle : atValuation V ≤ W.comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change δ.liftKaehlerDifferential (a • KaehlerDifferential.D k K b) ∈ V
    rw [_root_.map_smul, δ.liftKaehlerDifferential_comp_D]
    exact mul_mem ha (hδV b hb)
  simp only [regularDifferentials, Submodule.mem_iInf] at hω
  exact hle (hω V hV)

private noncomputable def transformed {R : Type*} [CommRing R] (d b H : R) : Polynomial R :=
  (C d * X + C b) ^ 2 - C H

private theorem transformed_expand {R : Type*} [CommRing R] (d b H : R) :
    transformed d b H = C (d ^ 2) * X ^ 2 + C (2 * d * b) * X + C (b ^ 2 - H) := by
  simp only [transformed, map_mul, map_pow, map_sub, map_ofNat]
  ring

private theorem transformed_degree {R : Type*} [CommRing R] [IsDomain R] {d : R}
    (hd : d ≠ 0) (b H : R) : (transformed d b H).natDegree = 2 := by
  have h₂ : (C (d ^ 2) * X ^ 2).natDegree = 2 :=
    natDegree_C_mul_X_pow _ _ (pow_ne_zero _ hd)
  have h₁ : (C (2 * d * b) * X).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le (2 * d * b) 1
  have hlt : (C (2 * d * b) * X).natDegree < (C (d ^ 2) * X ^ 2).natDegree := by
    rw [h₂]
    exact h₁.trans_lt (by decide)
  rw [transformed_expand, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt hlt, h₂]

private theorem transformed_map {R S : Type*} [CommRing R] [CommRing S]
    (i : R →+* S) (d b H : R) :
    (transformed d b H).map i = transformed (i d) (i b) (i H) := by
  simp [transformed]

private theorem irreducible_transformed {k : Type*} [Field k] [IsAlgClosed k]
    (d b H : Polynomial k) (hd : d ≠ 0)
    (hmiss : ∀ a : k, d.eval a = 0 → b.eval a ^ 2 ≠ H.eval a)
    (g : ℕ) (hdeg : H.natDegree = 2 * g + 1) :
    Irreducible (transformed d b H) := by
  have hprim : (transformed d b H).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff r _).mp hr
    have h₂ : r ∣ d ^ 2 := by
      simpa [transformed_expand, ← map_pow, coeff_add, coeff_C_mul, coeff_X_pow] using hc 2
    have h₀ : r ∣ b ^ 2 - H := by
      simpa [transformed_expand, ← map_pow, coeff_add, coeff_C_mul, coeff_X_pow] using hc 0
    by_contra hu
    have hrd : r.degree ≠ 0 := fun he => hu (isUnit_iff_degree_eq_zero.mpr he)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r hrd
    have ha₂ : IsRoot (d ^ 2) a := by
      obtain ⟨q, hq⟩ := h₂
      rw [hq, IsRoot, eval_mul, show r.eval a = 0 from ha, zero_mul]
    have ha₀ : IsRoot (b ^ 2 - H) a := by
      obtain ⟨q, hq⟩ := h₀
      rw [hq, IsRoot, eval_mul, show r.eval a = 0 from ha, zero_mul]
    exact hmiss a (by simpa [IsRoot] using ha₂) (by simpa [IsRoot, sub_eq_zero] using ha₀)
  apply (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc k) hprim).mpr
  rw [transformed_map]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [transformed_degree (RatFunc.algebraMap_ne_zero hd)]
  · intro a ha
    apply ratFunc_not_square H g hdeg
      (algebraMap (Polynomial k) (RatFunc k) d * a + algebraMap (Polynomial k) (RatFunc k) b)
    simpa [IsRoot, transformed, sub_eq_zero] using ha

private noncomputable def inFirst {k : Type*} [Field k] :
    Polynomial k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval (MvPolynomial.X 1)

private noncomputable def plane {k : Type*} [Field k] (d b H : Polynomial k) :
    MvPolynomial (Fin 2) k :=
  (inFirst d * MvPolynomial.X 0 + inFirst b) ^ 2 - inFirst H

private theorem eval_inFirst {k : Type*} [Field k] (a : Fin 2 → k) (P : Polynomial k) :
    MvPolynomial.eval a (inFirst P) = P.eval (a 1) := by
  change MvPolynomial.aeval a (aeval (MvPolynomial.X 1) P) = _
  rw [← aeval_algHom_apply, MvPolynomial.aeval_X]
  simp [aeval_def]

private theorem eval_plane {k : Type*} [Field k] (a : Fin 2 → k) (d b H : Polynomial k) :
    MvPolynomial.eval a (plane d b H) = (d.eval (a 1) * a 0 + b.eval (a 1)) ^ 2 - H.eval (a 1) := by
  simp [plane, eval_inFirst]

private theorem pderiv_inFirst {k : Type*} [Field k] (i : Fin 2) (P : Polynomial k) :
    MvPolynomial.pderiv i (inFirst P) =
      inFirst P.derivative * MvPolynomial.pderiv i (MvPolynomial.X 1) := by
  exact (MvPolynomial.pderiv i).map_aeval P _

private theorem smooth_plane {k : Type*} [Field k] (d b H : Polynomial k)
    (h₂ : (2 : k) ≠ 0) (hH : H.Separable)
    (hmiss : ∀ a : k, d.eval a = 0 → b.eval a ^ 2 ≠ H.eval a)
    (a : Fin 2 → k) (ha : MvPolynomial.eval a (plane d b H) = 0) :
    ∃ i, MvPolynomial.eval a (MvPolynomial.pderiv i (plane d b H)) ≠ 0 := by
  rw [eval_plane, sub_eq_zero] at ha
  let z := d.eval (a 1) * a 0 + b.eval (a 1)
  have hd : d.eval (a 1) ≠ 0 := by
    intro hd
    exact hmiss _ hd (by simpa [hd] using ha)
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    have hroot : IsRoot H (a 1) := by
      change z ^ 2 = H.eval (a 1) at ha
      simpa [IsRoot, hz] using ha.symm
    have hder : H.derivative.eval (a 1) ≠ 0 := by
      intro hzero
      obtain ⟨r, s, hrs⟩ := hH
      have h := congrArg (Polynomial.eval (a 1)) hrs
      simp [show H.eval (a 1) = 0 from hroot, hzero] at h
    simpa [plane, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, pderiv_inFirst,
      MvPolynomial.pderiv_X, eval_inFirst, z, show d.eval (a 1) * a 0 + b.eval (a 1) = 0 from hz]
      using hder
  · refine ⟨0, ?_⟩
    simpa [plane, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, pderiv_inFirst,
      MvPolynomial.pderiv_X, eval_inFirst, h₂, show d.eval (a 1) * a 0 + b.eval (a 1) ≠ 0 from hz]
      using hd

private noncomputable def planeEquiv (k : Type*) [Field k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  (MvPolynomial.finSuccEquiv k 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))

private theorem planeEquiv_plane {k : Type*} [Field k] (d b H : Polynomial k) :
    planeEquiv k (plane d b H) = transformed d b H := by
  have hx : planeEquiv k (MvPolynomial.X 1) = C X := by
    change Polynomial.mapAlgEquiv _ (MvPolynomial.finSuccEquiv k 1
      (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
    rw [MvPolynomial.finSuccEquiv_X_succ]
    simp [MvPolynomial.uniqueAlgEquiv]
  have hy : planeEquiv k (MvPolynomial.X 0) = X := by
    simp [planeEquiv, MvPolynomial.finSuccEquiv_X_zero]
  have hP (P : Polynomial k) : planeEquiv k (inFirst P) = C P := by
    change planeEquiv k (aeval (MvPolynomial.X 1) P) = _
    rw [← aeval_algHom_apply, hx]
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial,
        IsScalarTower.algebraMap_apply k (Polynomial k) (Polynomial (Polynomial k))]
  simp [plane, transformed, hP, hy]

private theorem map_plane {k L : Type*} [Field k] [Field L] (i : k →+* L)
    (d b H : Polynomial k) :
    MvPolynomial.map i (plane d b H) = plane (d.map i) (b.map i) (H.map i) := by
  have hP (P : Polynomial k) : MvPolynomial.map i (inFirst P) = inFirst (P.map i) := by
    change MvPolynomial.map i (aeval (MvPolynomial.X 1) P) = _
    rw [map_aeval_eq_aeval_map (φ := i) (by ext c; simp), MvPolynomial.map_X]
    rfl
  simp [plane, hP]

private theorem exists_base (k : Type*) [Field k] (g : ℕ) (hg : 1 ≤ g) :
    ∃ H : Polynomial k, H.Monic ∧ H.Separable ∧ H.natDegree = 2 * g + 1 := by
  let n := 2 * g + 1
  have hn : 1 < n := by dsimp [n]; omega
  by_cases hc : (n : k) = 0
  · refine ⟨X ^ n + X + 1, ?_, ?_, ?_⟩
    · rw [Monic, add_assoc, ← C_1, leadingCoeff_add_of_degree_lt']
      · exact monic_X.pow n
      · rw [degree_add_C (by simp : 0 < (X : Polynomial k).degree), degree_X, degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hn
    · have hder : (X ^ n + X + 1 : Polynomial k).derivative = 1 := by
        simp [derivative_X_pow, hc]
      rw [separable_def, hder]
      exact isCoprime_one_right
    · have hlt : (X : Polynomial k).natDegree < (X ^ n : Polynomial k).natDegree := by
        simpa using hn
      rw [← C_1, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  · refine ⟨X ^ n - C (-1), monic_X_pow_sub_C _ (by omega), ?_, natDegree_X_pow_sub_C⟩
    exact separable_X_pow_sub_C _ hc (neg_ne_zero.mpr one_ne_zero)

private theorem eval_map_at {k L : Type*} [Field k] [Field L] (i : k →+* L)
    (P : Polynomial k) (a : k) : (P.map i).eval (i a) = i (P.eval a) := by
  rw [eval_map, eval₂_at_apply]

private theorem ratFunc_squarefree_coefficient {k : Type*} [Field k] (H : Polynomial k)
    (hH : Squarefree H) (z : RatFunc k) (A : Polynomial k)
    (hz : z ^ 2 * algebraMap (Polynomial k) (RatFunc k) H =
      algebraMap (Polynomial k) (RatFunc k) A) :
    ∃ B : Polynomial k, z = algebraMap (Polynomial k) (RatFunc k) B := by
  have he : z.num ^ 2 * H = A * z.denom ^ 2 := by
    apply RatFunc.algebraMap_injective k
    rw [← z.num_div_denom, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero z.denom_ne_zero))] at hz
    simpa only [map_mul, map_pow] using hz
  have hc : IsCoprime (z.denom ^ 2) (z.num ^ 2) :=
    z.isCoprime_num_denom.symm.pow
  have hd : z.denom ^ 2 ∣ H := hc.dvd_of_dvd_mul_left ⟨A, by rw [he, mul_comm]⟩
  have hu : IsUnit z.denom := hH _ (by simpa [pow_two] using hd)
  obtain ⟨u, hu⟩ := hu
  refine ⟨z.num * (↑(u⁻¹) : Polynomial k), ?_⟩
  calc
    z = algebraMap (Polynomial k) (RatFunc k) z.num /
        algebraMap (Polynomial k) (RatFunc k) z.denom := z.num_div_denom.symm
    _ = _ := by rw [← hu, div_eq_mul_inv, map_mul, map_units_inv]

private theorem irreducible_quadratic_squarefree {k : Type*} [Field k]
    (H : Polynomial k) (hH : Squarefree H) (hdeg : H.natDegree ≠ 0) :
    Irreducible (quadratic (algebraMap (Polynomial k) (RatFunc k) H)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [quadratic]
  · intro z hz
    have he : z ^ 2 = algebraMap (Polynomial k) (RatFunc k) H := by
      simpa [quadratic, IsRoot, sub_eq_zero] using hz
    obtain ⟨A, hA⟩ := ratFunc_squarefree_coefficient H hH z (H ^ 2)
      (by rw [he, map_pow, pow_two])
    have hsq : A ^ 2 = H := RatFunc.algebraMap_injective k (by rw [map_pow, ← hA, he])
    have hu : IsUnit A := hH A ⟨1, by rw [mul_one, ← pow_two, hsq]⟩
    exact hdeg (by rw [← hsq, natDegree_pow, natDegree_eq_zero_of_isUnit hu, mul_zero])

private theorem ratFunc_inverse_coordinate (k : Type*) [Field k] :
    ∃ e : RatFunc k ≃ₐ[k] RatFunc k, e RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ := by
  let x : RatFunc k := RatFunc.X
  have htr : Transcendental k x⁻¹ := fun h =>
    RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  have hu : x⁻¹ ∈ IntermediateField.adjoin k {x⁻¹} :=
    IntermediateField.mem_adjoin_simple_self k x⁻¹
  have hx : x ∈ IntermediateField.adjoin k {x⁻¹} := by
    simpa only [inv_inv] using (IntermediateField.adjoin k {x⁻¹}).inv_mem hu
  have htop : IntermediateField.adjoin k {x⁻¹} = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  refine ⟨(RatFunc.algEquivOfTranscendental x⁻¹ htr).trans
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv), ?_⟩
  change (↑(RatFunc.algEquivOfTranscendental x⁻¹ htr RatFunc.X) : RatFunc k) = x⁻¹
  exact RatFunc.algEquivOfTranscendental_X x⁻¹ htr

private theorem quadratic_integral_coordinates {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    (pb : PowerBasis (RatFunc k) K) (hpb : pb.dim = 2) (h₂ : (2 : k) ≠ 0)
    (H : Polynomial k) (hH : Squarefree H)
    (hmin : minpoly (RatFunc k) pb.gen =
      quadratic (algebraMap (Polynomial k) (RatFunc k) H))
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H)
    {z : K} (hz : IsIntegral (Polynomial k) z) :
    ∃ A B : Polynomial k, z = algebraMap (Polynomial k) K A +
      algebraMap (Polynomial k) K B * pb.gen := by
  let R := Polynomial k
  let F := RatFunc k
  let i := algebraMap F K
  have hneg : aeval (-pb.gen) (minpoly F pb.gen) = 0 := by
    rw [show minpoly F pb.gen = quadratic (algebraMap R F H) from hmin]
    simp [quadratic, ← IsScalarTower.algebraMap_apply R F K, he, R]
  let σ := pb.lift (-pb.gen) hneg
  have hσ : σ pb.gen = -pb.gen := pb.lift_gen _ _
  have hσi (a : F) : σ (i a) = i a := σ.commutes a
  obtain ⟨P, hP, eqP⟩ := pb.exists_eq_aeval z
  obtain ⟨b, a, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show P.natDegree ≤ 1 by omega)
  have eqz : z = i a + i b * pb.gen := by simpa [add_comm] using eqP
  have eqσ : σ z = i a - i b * pb.gen := by
    rw [eqz, map_add, map_mul, hσi, hσi, hσ, mul_neg, ← sub_eq_add_neg]
  have hσz : IsIntegral R (σ z) := hz.map σ
  have h₂K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap k K)).mpr h₂
  have hinv : IsIntegral R ((2 : K)⁻¹) := by
    rw [← map_ofNat (algebraMap k K), ← map_inv₀, IsScalarTower.algebraMap_apply k R K]
    exact isIntegral_algebraMap
  have haK : IsIntegral R (i a) := by
    have hh : (z + σ z) * (2 : K)⁻¹ = i a := by
      rw [eqσ, eqz]
      field_simp
      ring
    exact hh ▸ (hz.add hσz).mul hinv
  have ha : IsIntegral R a := (isIntegral_algebraMap_iff i.injective).mp haK
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  have hbK : IsIntegral R (i b * pb.gen) := by
    have hh : z - i a = i b * pb.gen := by rw [eqz, add_sub_cancel_left]
    exact hh ▸ hz.sub haK
  have hbsq : IsIntegral R (i (b ^ 2 * algebraMap R F H)) := by
    simpa only [i, map_mul, map_pow, mul_pow, ← IsScalarTower.algebraMap_apply R F K, he]
      using hbK.pow 2
  have hb : IsIntegral R (b ^ 2 * algebraMap R F H) :=
    (isIntegral_algebraMap_iff i.injective).mp hbsq
  obtain ⟨C, hC⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb
  obtain ⟨B, hB⟩ := ratFunc_squarefree_coefficient H hH b C hC.symm
  refine ⟨A, B, ?_⟩
  rw [eqz, ← hA, hB]
  change algebraMap F K (algebraMap R F A) + algebraMap F K (algebraMap R F B) * pb.gen =
    algebraMap R K A + algebraMap R K B * pb.gen
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

private theorem regular_coeff_quadratic_chart {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [Algebra.IsSeparable (RatFunc k) K]
    (pb : PowerBasis (RatFunc k) K) (hpb : pb.dim = 2) (h₂ : (2 : k) ≠ 0)
    (H : Polynomial k) (hH : Squarefree H)
    (hmin : minpoly (RatFunc k) pb.gen =
      quadratic (algebraMap (Polynomial k) (RatFunc k) H))
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H) (hy : pb.gen ≠ 0)
    (δ : Derivation k K K) (hδ : δ (algebraMap (Polynomial k) K X) = pb.gen)
    {ω : KaehlerDifferential k K} (hω : ω ∈ regularDifferentials k K) :
    ∃ A B : Polynomial k, δ.liftKaehlerDifferential ω = algebraMap (Polynomial k) K A +
      algebraMap (Polynomial k) K B * pb.gen := by
  let R := Polynomial k
  let F := RatFunc k
  let x := algebraMap R K X
  let y := pb.gen
  let S := integralClosure R K
  let : FiniteDimensional F K := Module.Finite.of_basis pb.basis
  let : IsDedekindDomain S := integralClosure.isDedekindDomain R F K
  let : IsFractionRing S K := integralClosure.isFractionRing_of_finite_extension F K
  have hA (P : R) : aeval x P = algebraMap R K P := by
    change aeval ((IsScalarTower.toAlgHom k R K) X) P = _
    rw [aeval_algHom_apply, aeval_X_left_apply]
    rfl
  have h₂K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap k K)).mpr h₂
  have hinv : IsIntegral R ((2 : K)⁻¹) := by
    rw [← map_ofNat (algebraMap k K), ← map_inv₀, IsScalarTower.algebraMap_apply k R K]
    exact isIntegral_algebraMap
  have hDy : δ y = algebraMap R K H.derivative * (2 : K)⁻¹ := by
    have h := congrArg δ he
    rw [← hA, δ.leibniz_pow, δ.map_aeval, hδ, hA] at h
    apply mul_left_cancel₀ (mul_ne_zero h₂K hy)
    change (2 : K) * y * δ y = _
    calc
      (2 : K) * y * δ y = algebraMap R K H.derivative * y := by
        simpa [y, two_mul, two_nsmul, add_mul, smul_eq_mul] using h
      _ = 2 * y * (algebraMap R K H.derivative * 2⁻¹) := by
        field_simp
  have hyi : IsIntegral R y :=
    ⟨quadratic H, monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0), by simp [quadratic, y, R, he]⟩
  have hDyi : IsIntegral R (δ y) := hDy.symm ▸ isIntegral_algebraMap.mul hinv
  have hDi (P : R) : IsIntegral R (δ (algebraMap R K P)) := by
    rw [← hA P, δ.map_aeval, hδ, hA, smul_eq_mul]
    exact isIntegral_algebraMap.mul hyi
  have hpres (r : S) : δ (algebraMap S K r) ∈ (algebraMap S K).range := by
    obtain ⟨A, B, h⟩ := quadratic_integral_coordinates pb hpb h₂ H hH hmin he r.property
    change δ (r : K) ∈ _
    have hi : IsIntegral R (δ (r : K)) := by
      rw [h, map_add, δ.leibniz, smul_eq_mul, smul_eq_mul]
      exact (hDi A).add ((isIntegral_algebraMap.mul hDyi).add (hyi.mul (hDi B)))
    exact ⟨⟨_, hi⟩, rfl⟩
  obtain ⟨r, hr⟩ := regular_coeff_mem_chart (R := S) δ hpres hω
  rw [← hr]
  exact quadratic_integral_coordinates pb hpb h₂ H hH hmin he r.property

private theorem quadratic_chart_data {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    (pb : PowerBasis (RatFunc k) K) (h₂ : (2 : k) ≠ 0)
    (H : Polynomial k)
    (hQi : Irreducible (quadratic (algebraMap (Polynomial k) (RatFunc k) H)))
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H) :
    minpoly (RatFunc k) pb.gen = quadratic (algebraMap (Polynomial k) (RatFunc k) H) ∧
      Algebra.IsSeparable (RatFunc k) K := by
  let F := RatFunc k
  let Q := quadratic (algebraMap (Polynomial k) F H)
  have hQm : Q.Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have h₂' : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap k F)).mpr h₂
  have hQd : Q.derivative ≠ 0 := by
    intro hzero
    apply h₂'
    simpa [Q, quadratic, derivative_X_pow, coeff_C_mul, one_add_one_eq_two] using
      congrArg (fun P : Polynomial F => P.coeff 1) hzero
  have hQr : aeval pb.gen Q = 0 := by
    simp [Q, quadratic, ← IsScalarTower.algebraMap_apply (Polynomial k) F K, he]
  have hmin : minpoly F pb.gen = Q := (minpoly.eq_of_irreducible_of_monic hQi hQr hQm).symm
  have hsep : IsSeparable F pb.gen := by
    rw [IsSeparable, hmin]
    exact (separable_iff_derivative_ne_zero hQi).mpr hQd
  have htop : IntermediateField.adjoin F {pb.gen} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (by simpa only [Set.mem_singleton_iff, forall_eq] using hsep.isIntegral.isAlgebraic)).mpr
        pb.adjoin_gen_eq_top
  have hsep' := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F K).mpr hsep
  rw [htop] at hsep'
  exact ⟨hmin, (IntermediateField.isSeparable_top F K).mp hsep'⟩

private theorem hyperelliptic_etale {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    (pb : PowerBasis (RatFunc k) K) (h₂ : (2 : k) ≠ 0)
    (H : Polynomial k) (g : ℕ) (hdeg : H.natDegree = 2 * g + 1)
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H) :
    Algebra.FormallyEtale (Polynomial k) K := by
  let F := RatFunc k
  let : Algebra.IsSeparable F K :=
    (quadratic_chart_data pb h₂ H (irreducible_quadratic_ratFunc H g hdeg) he).2
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let : Algebra.FormallyEtale (Polynomial k) F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial k))
  exact Algebra.FormallyEtale.comp (Polynomial k) F K

private theorem squarefree_infinity_polynomial {k : Type*} [Field k] (H : Polynomial k)
    (hH₁ : H.Monic) (hH : Squarefree H) : Squarefree (X * H.reverse) := by
  have hM : Squarefree H.mirror := by
    intro A hA
    obtain ⟨B, hB⟩ := hA
    have h := congrArg (Polynomial.mirror) hB
    simp only [mirror_mirror, mirror_mul_of_domain] at h
    have hu := hH A.mirror ⟨B.mirror, h⟩
    have hd : A.natDegree = 0 := by
      rw [← mirror_natDegree A]
      exact natDegree_eq_zero_of_isUnit hu
    rw [eq_C_of_natDegree_eq_zero hd]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hzero : A = 0 := (eq_C_of_natDegree_eq_zero hd).trans (by rw [hz, map_zero])
    exact hH₁.ne_zero (by simpa [hzero] using h)
  apply squarefree_mul_iff.mpr
  refine ⟨irreducible_X.isRelPrime_iff_not_dvd.mpr ?_, irreducible_X.squarefree, ?_⟩
  · rw [X_dvd_iff, coeff_zero_reverse, hH₁.leadingCoeff]
    exact one_ne_zero
  · exact hM.squarefree_of_dvd ⟨_, rfl⟩

private theorem degree_le_of_inverse_overlap {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [IsScalarTower k (Polynomial k) K]
    (hinj : Function.Injective (algebraMap (Polynomial k) K))
    (hx : algebraMap (Polynomial k) K X ≠ 0)
    (A C : Polynomial k) (n : ℕ)
    (h : algebraMap (Polynomial k) K A =
      (algebraMap (Polynomial k) K X) ^ n * aeval (algebraMap (Polynomial k) K X)⁻¹ C) :
    A.natDegree ≤ n := by
  by_cases hA : A = 0
  · simp [hA]
  let x := algebraMap (Polynomial k) K X
  have hmap (P : Polynomial k) : aeval x P = algebraMap (Polynomial k) K P := by
    change aeval ((IsScalarTower.toAlgHom k (Polynomial k) K) X) P = _
    rw [aeval_algHom_apply, aeval_X_left_apply]
    rfl
  let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have hrev : aeval x⁻¹ C * x ^ C.natDegree = algebraMap (Polynomial k) K C.reverse := by
    have hh := eval₂_reverse_mul_pow (algebraMap k K) x⁻¹ C
    have hh' : aeval x C.reverse * (x⁻¹) ^ C.natDegree = aeval x⁻¹ C := by
      simpa [aeval_def, invOf_eq_inv] using hh
    rw [← hh', hmap, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]
  have heq : A * X ^ C.natDegree = X ^ n * C.reverse := by
    apply hinj
    simp only [map_mul, map_pow]
    change algebraMap (Polynomial k) K A * x ^ C.natDegree =
      x ^ n * algebraMap (Polynomial k) K C.reverse
    rw [h, mul_assoc, hrev]
  have hd := congrArg natDegree heq
  rw [natDegree_mul hA (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hd
  have hb := natDegree_mul_le (p := (X : Polynomial k) ^ n) (q := C.reverse)
  rw [natDegree_X_pow] at hb
  exact Nat.le_of_add_le_add_right (hd.le.trans (hb.trans (Nat.add_le_add_left C.reverse_natDegree_le n)))

private noncomputable def powerBasisOfMapCoeffs {F F' K : Type*}
    [Field F] [Field F'] [Field K] [Algebra F K] [Algebra F' K]
    {n : ℕ} (b : Module.Basis (Fin n) F K) (v : K)
    (hb : ∀ j : Fin n, b j = v ^ (j : ℕ)) (e : F ≃+* F')
    (he : ∀ a, algebraMap F' K (e a) = algebraMap F K a) : PowerBasis F' K := by
  have he' (a : F) (z : K) : e a • z = a • z := by
    simp only [Algebra.smul_def, he]
  exact ⟨v, n, b.mapCoeffs e he', fun j => (b.mapCoeffs_apply e he' j).trans (hb j)⟩

private theorem regular_coeff_inverse_chart {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (pb : PowerBasis (RatFunc k) K) (hpb : pb.dim = 2)
    (h₂ : (2 : k) ≠ 0) (H : Polynomial k) (hH₁ : H.Monic) (hH : Squarefree H)
    (g : ℕ) (hdeg : H.natDegree = 2 * g + 1)
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H) (hy : pb.gen ≠ 0)
    (δ : Derivation k K K)
    (hδ : δ (algebraMap (Polynomial k) K X)⁻¹ =
      pb.gen * (algebraMap (Polynomial k) K X)⁻¹ ^ (g + 1))
    {ω : KaehlerDifferential k K} (hω : ω ∈ regularDifferentials k K) :
    ∃ C D : Polynomial k,
      δ.liftKaehlerDifferential ω = aeval (algebraMap (Polynomial k) K X)⁻¹ C +
        aeval (algebraMap (Polynomial k) K X)⁻¹ D *
          (pb.gen * (algebraMap (Polynomial k) K X)⁻¹ ^ (g + 1)) := by
  let i := IsScalarTower.toAlgHom k (RatFunc k) K
  let x := algebraMap (Polynomial k) K X
  let u := x⁻¹
  let v := pb.gen * u ^ (g + 1)
  change ∃ C D : Polynomial k, δ.liftKaehlerDifferential ω = aeval u C + aeval u D * v
  have hxF : (RatFunc.X : RatFunc k) ≠ 0 := by
    rw [← RatFunc.algebraMap_X]
    exact RatFunc.algebraMap_ne_zero X_ne_zero
  have hx : i RatFunc.X = x := by
    rw [← RatFunc.algebraMap_X]
    exact (IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) K X).symm
  have hu : i (RatFunc.X : RatFunc k)⁻¹ = u := by rw [map_inv₀, hx]
  have hxu : x ≠ 0 := hx ▸ (map_ne_zero i).mpr hxF
  have hv : v ≠ 0 := mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero hxu))
  have hae (P : Polynomial k) : aeval x P = algebraMap (Polynomial k) K P := by
    change aeval ((IsScalarTower.toAlgHom k (Polynomial k) K) X) P = _
    rw [aeval_algHom_apply, aeval_X_left_apply]
    rfl
  let P := X * H.reverse
  have hP : Squarefree P := squarefree_infinity_polynomial H hH₁ hH
  have hPd : P.natDegree ≠ 0 := by
    rw [natDegree_mul X_ne_zero (reverse_eq_zero.not.mpr hH₁.ne_zero), natDegree_X]
    omega
  have hve : v ^ 2 = aeval u P := infinity_equation hxu H g hdeg (by rwa [hae])
  let t : (RatFunc k)ˣ := Units.mk0 ((RatFunc.X : RatFunc k)⁻¹ ^ (g + 1))
    (pow_ne_zero _ (inv_ne_zero hxF))
  let b := pb.basis.unitsSMul (fun j => t ^ (j : ℕ))
  have hb (j : Fin pb.dim) : b j = v ^ (j : ℕ) := by
    rw [show b j = (t ^ (j : ℕ)) • pb.basis j from Module.Basis.unitsSMul_apply j,
      Units.smul_def, Algebra.smul_def, pb.basis_eq_pow, Units.val_pow_eq_pow_val]
    change i (((RatFunc.X : RatFunc k)⁻¹ ^ (g + 1)) ^ (j : ℕ)) *
      pb.gen ^ (j : ℕ) = _
    rw [map_pow, map_pow, hu, mul_comm, ← mul_pow]
  obtain ⟨e, heX⟩ := ratFunc_inverse_coordinate k
  let i' := i.comp e.toAlgHom
  have hiX : i' RatFunc.X = u := by
    change i (e RatFunc.X) = u
    rw [heX, hu]
  have hiP : i'.comp (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)) = aeval u := by
    apply Polynomial.algHom_ext
    change i' (algebraMap (Polynomial k) (RatFunc k) X) = aeval u X
    rw [RatFunc.algebraMap_X, hiX, aeval_X]
  let n := pb.dim
  have hn : n = 2 := hpb
  let aF : Algebra (RatFunc k) K := inferInstance
  letI aF' : Algebra (RatFunc k) K := i'.toRingHom.toAlgebra
  letI : Algebra (Polynomial k) K := (aeval u).toRingHom.toAlgebra
  let : IsScalarTower k (Polynomial k) K :=
    IsScalarTower.of_algebraMap_eq fun c => ((aeval u).commutes c).symm
  let : IsScalarTower (Polynomial k) (RatFunc k) K :=
    IsScalarTower.of_algebraMap_eq fun Q => (DFunLike.congr_fun hiP Q).symm
  let pb' := @powerBasisOfMapCoeffs (RatFunc k) (RatFunc k) K _ _ _ aF aF' n b v hb
    e.symm.toRingEquiv (fun a => by
      change i (e (e.symm a)) = i a
      rw [e.apply_symm_apply])
  have hmin := quadratic_chart_data pb' h₂ P (irreducible_quadratic_squarefree P hP hPd) hve
  let : Algebra.IsSeparable (RatFunc k) K := hmin.2
  have hδ' : δ (algebraMap (Polynomial k) K X) = pb'.gen := by
    change δ (aeval u X) = v
    rw [aeval_X]
    exact hδ
  exact regular_coeff_quadratic_chart pb' hn h₂ P hP hmin.1 hve hv δ hδ' hω

private theorem quadratic_coordinates_unique {F K : Type*} [Field F] [Field K]
    [Algebra F K] (pb : PowerBasis F K) (hpb : pb.dim = 2) {a b c d : F}
    (h : algebraMap F K a + algebraMap F K b * pb.gen =
      algebraMap F K c + algebraMap F K d * pb.gen) : a = c ∧ b = d := by
  let j₀ : Fin pb.dim := ⟨0, by omega⟩
  let j₁ : Fin pb.dim := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hj₀ : pb.basis j₀ = 1 := by simp [pb.basis_eq_pow, j₀]
  have hj₁ : pb.basis j₁ = pb.gen := by simp [pb.basis_eq_pow, j₁]
  have hs (r s : F) : algebraMap F K r + algebraMap F K s * pb.gen =
      r • pb.basis j₀ + s • pb.basis j₁ := by
    simp [hj₀, hj₁, Algebra.smul_def]
  rw [hs, hs] at h
  constructor
  · simpa only [map_add, _root_.map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, if_true, if_pos rfl, if_neg (Ne.symm hne), smul_eq_mul,
      mul_one, mul_zero, add_zero] using congrArg (fun z => pb.basis.repr z j₀) h
  · simpa only [map_add, _root_.map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, if_true, if_pos rfl, if_neg hne, smul_eq_mul,
      mul_one, mul_zero, zero_add] using congrArg (fun z => pb.basis.repr z j₁) h

set_option maxHeartbeats 1200000 in
private theorem regular_hyperelliptic_upper {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (pb : PowerBasis (RatFunc k) K) (hpb : pb.dim = 2)
    (h₂ : (2 : k) ≠ 0) (H : Polynomial k) (hH₁ : H.Monic) (hH : H.Separable)
    (g : ℕ) (hg : 1 ≤ g) (hdeg : H.natDegree = 2 * g + 1)
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H)
    {ω : KaehlerDifferential k K} (hω : ω ∈ regularDifferentials k K) :
    ∃ P : Polynomial k, P.natDegree < g ∧
      ω = (algebraMap (Polynomial k) K P) •
        (pb.gen⁻¹ • KaehlerDifferential.D k K (algebraMap (Polynomial k) K X)) := by
  let A₀ := Polynomial k
  let F := RatFunc k
  let ix := algebraMap A₀ K
  let x := ix X
  let u := x⁻¹
  let y := pb.gen
  let v := y * u ^ (g + 1)
  let i := IsScalarTower.toAlgHom k F K
  let xF : F := RatFunc.X
  let uF := xF⁻¹
  let ax := algebraMap A₀ F
  let au : A₀ →ₐ[k] F := aeval uF
  have hax (P : A₀) : i (ax P) = ix P :=
    (IsScalarTower.algebraMap_apply A₀ F K P).symm
  have hxF : i xF = x := by
    rw [show xF = ax X from RatFunc.algebraMap_X.symm, hax]
  have huF : i uF = u := by rw [show uF = xF⁻¹ from rfl, map_inv₀, hxF]
  have hau (P : A₀) : i (au P) = aeval u P := by
    change i (aeval uF P) = _
    rw [← aeval_algHom_apply, huF]
  have hinj : Function.Injective ix := by
    rw [show ix = (algebraMap F K).comp ax from IsScalarTower.algebraMap_eq A₀ F K]
    exact (algebraMap F K).injective.comp (RatFunc.algebraMap_injective k)
  have hx : x ≠ 0 := fun hz => X_ne_zero (hinj (hz.trans (map_zero _).symm))
  have hy : y ≠ 0 := by
    intro hz
    have hzero : ix H = 0 := by simpa [show pb.gen = 0 from hz] using he.symm
    exact hH₁.ne_zero (hinj (hzero.trans (map_zero _).symm))
  have hchart := quadratic_chart_data pb h₂ H (irreducible_quadratic_ratFunc H g hdeg) he
  let : Algebra.IsSeparable F K := hchart.2
  let : Algebra.FormallyEtale A₀ K := hyperelliptic_etale pb h₂ H g hdeg he
  let d := KaehlerDifferential.D k K
  let q := kaehlerAtX k K
  let L : KaehlerDifferential k K →ₗ[K] K := y • q.toLinearMap
  let L' : KaehlerDifferential k K →ₗ[K] K := (-(u ^ (g - 1))) • L
  let E := KaehlerDifferential.linearMapEquivDerivation (M := K) k K
  let δ := E L
  let δ' := E L'
  have hL : δ.liftKaehlerDifferential = L := E.symm_apply_apply L
  have hL' : δ'.liftKaehlerDifferential = L' := E.symm_apply_apply L'
  have hdx : q (d x) = 1 := kaehlerAtX_D k K
  have hxδ : δ x = y := by
    rw [← δ.liftKaehlerDifferential_comp_D, hL]
    change y * q (d x) = y
    rw [hdx, mul_one]
  have huδ : δ' u = v := by
    rw [← δ'.liftKaehlerDifferential_comp_D, hL']
    have hdu : d u = -(u ^ 2) • d x := d.leibniz_inv x
    change -(u ^ (g - 1)) * (y * q (d u)) = y * u ^ (g + 1)
    rw [hdu, _root_.map_smul, hdx, smul_eq_mul, mul_one,
      show g + 1 = (g - 1) + 2 by omega, pow_add]
    ring
  obtain ⟨A, B, hAB⟩ :=
    regular_coeff_quadratic_chart pb hpb h₂ H hH.squarefree hchart.1 he hy δ hxδ hω
  obtain ⟨C, D, hCD⟩ :=
    regular_coeff_inverse_chart pb hpb h₂ H hH₁ hH.squarefree g hdeg he hy δ' huδ hω
  rw [hL] at hAB
  rw [hL'] at hCD
  change L ω = ix A + ix B * y at hAB
  change L' ω = aeval u C + aeval u D * v at hCD
  have huinv (n : ℕ) : x ^ n * u ^ n = 1 := by
    rw [← mul_pow, show x * u = 1 from mul_inv_cancel₀ hx, one_pow]
  have hshift : x ^ (g - 1) * u ^ (g + 1) = u ^ 2 := by
    rw [show g + 1 = (g - 1) + 2 by omega, pow_add, ← mul_assoc, huinv, one_mul]
  have hrel : L ω = -(x ^ (g - 1)) * L' ω := by
    change L ω = -(x ^ (g - 1)) * (-(u ^ (g - 1)) * L ω)
    rw [← mul_assoc, neg_mul_neg, huinv, one_mul]
  have hnegpow (z : F) (n : ℕ) : i (-(z ^ n)) = -((i z) ^ n) :=
    (_root_.map_neg i (z ^ n)).trans (congrArg (fun w : K => -w) (map_pow i z n))
  have hnegX : i (-(xF ^ (g - 1))) = -(x ^ (g - 1)) := by rw [hnegpow, hxF]
  have hnegU : i (-(uF ^ 2)) = -(u ^ 2) := by rw [hnegpow, huF]
  have hcomp : i (ax A) + i (ax B) * y =
      i (-(xF ^ (g - 1)) * au C) + i (-(uF ^ 2) * au D) * y := by
    simp only [hax, map_mul, hnegX, hnegU, hau]
    calc
      _ = L ω := hAB.symm
      _ = _ := by
        rw [hrel, hCD]
        change -(x ^ (g - 1)) * (aeval u C + aeval u D * (y * u ^ (g + 1))) = _
        rw [← hshift]
        ring
  have hcomp' := quadratic_coordinates_unique pb hpb hcomp
  have hA : ix A = x ^ (g - 1) * aeval u (-C) := by
    simpa only [hax, _root_.map_neg, map_mul, hnegX, hau, neg_mul, mul_neg]
      using congrArg i hcomp'.1
  have hB : ix B = -(u ^ 2) * aeval u D := by
    simpa only [hax, map_mul, hnegU, hau] using congrArg i hcomp'.2
  have hB' : ix (X ^ 2 * B) = x ^ 0 * aeval u (-D) := by
    rw [map_mul, map_pow, show ix X = x from rfl, hB, pow_zero, one_mul, _root_.map_neg,
      neg_mul, mul_neg, ← mul_assoc, huinv, one_mul]
  have hAdeg := degree_le_of_inverse_overlap hinj hx A (-C) (g - 1) hA
  have hBdeg := degree_le_of_inverse_overlap hinj hx (X ^ 2 * B) (-D) 0 hB'
  have hBzero : B = 0 := by
    by_contra hn
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hBdeg
    omega
  refine ⟨A, by omega, ?_⟩
  apply q.injective
  apply mul_left_cancel₀ hy
  change L ω = y * q (ix A • (y⁻¹ • d x))
  rw [hAB, hBzero, map_zero, zero_mul, add_zero, _root_.map_smul, _root_.map_smul, hdx]
  simp only [smul_eq_mul, mul_one]
  rw [mul_comm (ix A), ← mul_assoc, mul_inv_cancel₀ hy, one_mul]

private theorem hyperelliptic_genus {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra (Polynomial k) K] [Algebra (RatFunc k) K]
    [IsScalarTower k (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (pb : PowerBasis (RatFunc k) K) (hpb : pb.dim = 2)
    (h₂ : (2 : k) ≠ 0) (H : Polynomial k) (hH₁ : H.Monic) (hH : H.Separable)
    (g : ℕ) (hg : 1 ≤ g) (hdeg : H.natDegree = 2 * g + 1)
    (he : pb.gen ^ 2 = algebraMap (Polynomial k) K H) :
    Module.finrank k (regularDifferentials k K) = g := by
  let : Algebra.FormallyEtale (Polynomial k) K := hyperelliptic_etale pb h₂ H g hdeg he
  let A := Polynomial k
  let x := algebraMap A K X
  let y := pb.gen
  let η := y⁻¹ • KaehlerDifferential.D k K x
  have hinj : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A (RatFunc k) K]
    exact (algebraMap (RatFunc k) K).injective.comp (RatFunc.algebraMap_injective k)
  have hx : x ≠ 0 := fun hz => X_ne_zero (hinj (hz.trans (map_zero _).symm))
  have hy : y ≠ 0 := by
    intro hz
    have hzero : algebraMap A K H = 0 := by simpa [y, show pb.gen = 0 from hz] using he.symm
    exact hH₁.ne_zero (hinj (hzero.trans (map_zero _).symm))
  have haeval (P : A) : aeval x P = algebraMap A K P := by
    change aeval ((IsScalarTower.toAlgHom k A K) X) P = _
    rw [aeval_algHom_apply, aeval_X_left_apply]
    rfl
  let L : K →ₗ[K] KaehlerDifferential k K := LinearMap.id.smulRight η
  have hL : Function.Injective L := by
    intro r s hrs
    have h := congrArg (kaehlerAtX k K) hrs
    change kaehlerAtX k K (r • (y⁻¹ • KaehlerDifferential.D k K x)) =
      kaehlerAtX k K (s • (y⁻¹ • KaehlerDifferential.D k K x)) at h
    apply mul_right_cancel₀ (inv_ne_zero hy)
    simpa only [_root_.map_smul, smul_eq_mul, x, A, kaehlerAtX_D, mul_one] using h
  let M := (L.restrictScalars k).comp (IsScalarTower.toAlgHom k A K).toLinearMap
  have hM : Function.Injective M := hL.comp hinj
  have hMX (i : Fin g) : M (X ^ (i : ℕ)) = x ^ (i : ℕ) • η := by
    change (algebraMap A K (X ^ (i : ℕ))) • η = _
    rw [map_pow]
  have hli : LinearIndependent k (fun i : Fin g => M (X ^ (i : ℕ))) := by
    apply LinearIndependent.map' _ M (LinearMap.ker_eq_bot.mpr hM)
    simpa only [Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow] using
      (basisMonomials k).linearIndependent.comp (fun i : Fin g => (i : ℕ)) Fin.val_injective
  have hspan : regularDifferentials k K =
      Submodule.span k (Set.range fun i : Fin g => M (X ^ (i : ℕ))) := by
    apply le_antisymm
    · intro ω hω
      obtain ⟨P, hP, hω'⟩ := regular_hyperelliptic_upper pb hpb h₂ H hH₁ hH g hg hdeg he hω
      have hP' : P ∈ Submodule.span k (Set.range fun i : Fin g => (X : A) ^ (i : ℕ)) :=
        (PowerBasis.mem_span_pow (by omega : g ≠ 0)).mpr ⟨P, hP, (aeval_X_left_apply P).symm⟩
      change ω ∈ Submodule.span k (Set.range (M ∘ fun i : Fin g => (X : A) ^ (i : ℕ)))
      rw [Set.range_comp, ← Submodule.map_span]
      exact hω' ▸ Submodule.mem_map_of_mem hP'
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change M (X ^ (i : ℕ)) ∈ regularDifferentials k K
      rw [hMX]
      exact regular_hyperelliptic_power hx hy H hH₁ hH g hdeg (by rwa [haeval])
        i i.isLt
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

set_option maxHeartbeats 850000 in
private theorem genus_plane {k : Type*} [Field k] (d b H : Polynomial k)
    (hd : d ≠ 0) (h₂ : (2 : k) ≠ 0) (hH₁ : H.Monic) (hH : H.Separable)
    (g : ℕ) (hg : 1 ≤ g) (hdeg : H.natDegree = 2 * g + 1)
    (hf : Irreducible (geometricEquation (plane d b H))) :
    HasGenus hf g := by
  classical
  let L := AlgebraicClosure k
  let i : k →+* L := algebraMap k L
  let R := GeometricCoordinateRing (plane d b H)
  let : IsDomain R := (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime hf.ne_zero).mpr (irreducible_iff_prime.mp hf))
  let K := FractionRing R
  change Module.finrank L (regularDifferentials L K) = g
  let A := Polynomial L
  let h := H.map i
  let b' := b.map i
  let d' := d.map i
  have hd' : d' ≠ 0 := fun h => hd (Polynomial.map_eq_zero_iff i.injective |>.mp h)
  have hdeg' : h.natDegree = 2 * g + 1 := by simpa [h] using hdeg
  let G := transformed d' b' h
  have hG : planeEquiv L (geometricEquation (plane d b H)) = G := by
    change planeEquiv L (MvPolynomial.map i (plane d b H)) = G
    rw [map_plane, planeEquiv_plane]
  let e : R ≃ₐ[L] AdjoinRoot G :=
    Ideal.quotientEquivAlg _ _ (planeEquiv L) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun P : Polynomial A => Ideal.span {P}) hG.symm)
  let j : AdjoinRoot G →ₐ[L] K := (IsScalarTower.toAlgHom L R K).comp e.symm.toAlgHom
  let i₀ : A →ₐ[L] K := j.comp (IsScalarTower.toAlgHom L A (AdjoinRoot G))
  have hGd : G.degree ≠ 0 := by
    have hnat : G.natDegree = 2 := transformed_degree hd' b' h
    rw [degree_eq_natDegree (by intro hzero; simp [hzero] at hnat), hnat]
    decide
  have hi₀ : Function.Injective i₀ :=
    ((IsFractionRing.injective R K).comp e.symm.injective).comp
      (AdjoinRoot.of.injective_of_degree_ne_zero hGd)
  let ρ : RatFunc L →ₐ[L] K := IsFractionRing.liftAlgHom (g := i₀) hi₀
  let : Algebra A K := i₀.toRingHom.toAlgebra
  let : Algebra (RatFunc L) K := ρ.toRingHom.toAlgebra
  let : IsScalarTower L A K := IsScalarTower.of_algebraMap_eq fun r => (i₀.commutes r).symm
  let : IsScalarTower L (RatFunc L) K :=
    IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  have hρ (P : A) : ρ (algebraMap A (RatFunc L) P) = i₀ P :=
    IsFractionRing.lift_algebraMap hi₀ P
  let : IsScalarTower A (RatFunc L) K :=
    IsScalarTower.of_algebraMap_eq fun P => (hρ P).symm
  let z := j (AdjoinRoot.root G)
  let y := i₀ d' * z + i₀ b'
  have he : y ^ 2 = i₀ h := by
    have hh := congrArg j (AdjoinRoot.eval₂_root G)
    change j ((transformed d' b' h).eval₂ (AdjoinRoot.of G) (AdjoinRoot.root G)) = j 0 at hh
    simp only [transformed, eval₂_sub, eval₂_pow, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      map_sub, map_pow, map_add, map_mul, map_zero] at hh
    exact sub_eq_zero.mp hh
  let T := quadratic (algebraMap A (RatFunc L) h)
  let : Fact (Irreducible T) := ⟨irreducible_quadratic_ratFunc h g hdeg'⟩
  have hT : T.eval₂ (algebraMap (RatFunc L) K) y = 0 := by
    change T.eval₂ ρ y = 0
    simp [T, quadratic, hρ, he]
  let φ : AdjoinRoot T →ₐ[RatFunc L] K :=
    AdjoinRoot.liftAlgHom T (Algebra.ofId _ _) y hT
  have hφ : Function.Surjective φ := by
    let S := φ.toRingHom.fieldRange
    have hSc (r : RatFunc L) : ρ r ∈ S := ⟨algebraMap _ _ r, φ.commutes r⟩
    have hSa (P : A) : i₀ P ∈ S := hρ P ▸ hSc (algebraMap A (RatFunc L) P)
    have hφroot : φ (AdjoinRoot.root T) = y := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hyS : y ∈ S := ⟨AdjoinRoot.root T, hφroot⟩
    have hzS : z ∈ S := by
      have h₀ : i₀ d' ≠ 0 := fun h => hd' (hi₀ (h.trans (map_zero i₀).symm))
      have hdiv : z = (y - i₀ b') / i₀ d' := by
        rw [show y - i₀ b' = i₀ d' * z from add_sub_cancel_right _ _,
          mul_comm (i₀ d') z, mul_div_cancel_right₀ _ h₀]
      rw [hdiv]
      exact div_mem (sub_mem hyS (hSa b')) (hSa d')
    have hSj (r : AdjoinRoot G) : j r ∈ S := by
      induction r using AdjoinRoot.induction_on with
      | ih P =>
        induction P using Polynomial.induction_on' with
        | add P Q hP hQ => simpa only [map_add] using add_mem hP hQ
        | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, map_mul, map_pow]
          exact mul_mem (hSa a) (pow_mem hzS n)
    have hR (r : R) : algebraMap R K r ∈ S := by
      have hj : j (e r) = algebraMap R K r := by
        change (IsScalarTower.toAlgHom L R K) (e.symm (e r)) = _
        rw [e.symm_apply_apply]
        rfl
      exact hj ▸ hSj (e r)
    intro w
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R w
    exact div_mem (hR a) (hR b)
  have hTm : T.Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  let pb := (AdjoinRoot.powerBasis' hTm).map (AlgEquiv.ofBijective φ ⟨φ.injective, hφ⟩)
  have hdim : pb.dim = 2 := by
    change T.natDegree = 2
    exact natDegree_X_pow_sub_C
  have hy : pb.gen = y := by
    change φ (AdjoinRoot.root T) = y
    exact AdjoinRoot.liftAlgHom_root T (Algebra.ofId (RatFunc L) K) y hT
  have h₂' : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero i).mpr h₂
  have hgen : pb.gen ^ 2 = algebraMap A K h := by
    rw [hy]
    exact he
  exact hyperelliptic_genus pb hdim h₂' h (hH₁.map i) (hH.map (f := i)) g hg hdeg' hgen

end OMA.Mo332763

open OMA.Mo332763 OMA.S_mo_332763 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_332763.main := by
  classical
  refine ⟨3, ?_⟩
  intro p hp hp3 g hg
  let k := ZMod p
  let L := AlgebraicClosure k
  let i : k →+* L := algebraMap k L
  have h₂ : (2 : k) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    have hp2 := Nat.le_of_dvd (by decide : 0 < 2) ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h)
    omega
  let : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨H, hH₁, hH, hdeg⟩ := exists_base k g hg
  let d : Polynomial k := ∏ a : k, (X - C a)
  let b : Polynomial k := 1 - H ^ (p - 1)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero a
  have hd' : d.map i ≠ 0 := fun h => hd (Polynomial.map_eq_zero_iff i.injective |>.mp h)
  have hb (a : k) : b.eval a ^ 2 ≠ H.eval a := by
    by_cases ha : H.eval a = 0
    · simp [b, ha, show p - 1 ≠ 0 by omega]
    · simp [b, ZMod.pow_card_sub_one_eq_one ha, Ne.symm ha]
  have hmiss (x : L) (hx : (d.map i).eval x = 0) :
      (b.map i).eval x ^ 2 ≠ (H.map i).eval x := by
    simp only [d, Polynomial.map_prod, eval_prod, Polynomial.map_sub, map_X, map_C,
      eval_sub, eval_X, eval_C] at hx
    obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp hx
    rw [sub_eq_zero.mp ha, eval_map_at, eval_map_at, ← map_pow]
    exact fun h => hb a (i.injective h)
  have hgeo : geometricEquation (plane d b H) = plane (d.map i) (b.map i) (H.map i) :=
    map_plane i d b H
  have hf : Irreducible (geometricEquation (plane d b H)) := by
    rw [hgeo, ← MulEquiv.irreducible_iff (planeEquiv L), planeEquiv_plane]
    exact irreducible_transformed _ _ _ hd' hmiss g (by simpa using hdeg)
  refine ⟨plane d b H, hf, ?_, genus_plane d b H hd h₂ hH₁ hH g hg hdeg hf, ?_⟩
  · rw [IsNonsingular, hgeo]
    have h₂' : (2 : L) ≠ 0 := by
      intro h
      apply h₂
      apply i.injective
      rw [map_ofNat i 2, map_zero, h]
    exact smooth_plane _ _ _ h₂' (hH.map (f := i)) hmiss
  · intro a
    have hda : d.eval (a 1) = 0 := by
      change (evalRingHom (a 1)) (∏ c : k, (X - C c)) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (a 1)) (by simp)
    rw [eval_plane, hda, zero_mul, zero_add, sub_ne_zero]
    exact hb (a 1)
