import OMAStatements.S_mo_503170
import Mathlib

namespace OMA.P_mo_503170

open Polynomial PowerSeries LaurentSeries

abbrev P0 := Polynomial (ZMod 2)
abbrev PS := PowerSeries (ZMod 2)
abbrev LS := LaurentSeries (ZMod 2)

noncomputable abbrev ofPS : PS →+* LS := HahnSeries.ofPowerSeries ℤ (ZMod 2)
noncomputable abbrev polyToPS : P0 →+* PS := Polynomial.coeToPowerSeries.ringHom
noncomputable abbrev polyToLS : P0 →+* LS := ofPS.comp polyToPS

private lemma polyToPS_injective : Function.Injective polyToPS := by
  intro p q h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [polyToPS] using this

private lemma ofPS_injective : Function.Injective ofPS :=
  HahnSeries.ofPowerSeries_injective

private lemma two_eq_zero_LS : (2 : LS) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (2 : LS) = HahnSeries.C (2 : ZMod 2) := (map_ofNat (HahnSeries.C (Γ := ℤ)) 2).symm
    _ = HahnSeries.C (0 : ZMod 2) := by rw [h2]
    _ = 0 := map_zero _

private lemma add_sq_LS (a b : LS) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, two_eq_zero_LS, zero_mul, zero_mul, add_zero]

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let enc : Polynomial R → List R := fun p =>
    List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i
  have henc : Function.Injective enc := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [enc] using this
    apply Polynomial.ext
    intro i
    by_cases hi : i < p.natDegree + 1
    · have hget := congrArg (fun l : List R => l[i]?) h
      have hiq : i < q.natDegree + 1 := by omega
      simp only [enc, List.getElem?_ofFn, hi, hiq, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · have hp : p.natDegree < i := by omega
      have hq : q.natDegree < i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp,
        Polynomial.coeff_eq_zero_of_natDegree_lt hq]
  exact henc.countable

private lemma exists_transcendental_PS :
    ∃ s : PS, ∀ P : Polynomial P0, P ≠ 0 → P.eval₂ polyToPS s ≠ 0 := by
  classical
  have : Countable P0 := countable_polynomial
  have : Countable (Polynomial P0) := countable_polynomial
  let Alg : Set PS :=
    ⋃ (P : Polynomial P0) (_ : P ≠ 0), {x : PS | P.eval₂ polyToPS x = 0}
  have hAlg : Alg.Countable := by
    refine Set.countable_iUnion fun P => Set.countable_iUnion fun hP => ?_
    let Q : Polynomial PS := P.map polyToPS
    have hQ : Q ≠ 0 := by
      intro h0
      apply hP
      exact Polynomial.map_injective polyToPS polyToPS_injective (by simpa [Q] using h0)
    have hsub : {x : PS | P.eval₂ polyToPS x = 0} ⊆ (Q.roots.toFinset : Set PS) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot]
      simpa [Q, Polynomial.eval_map] using hx
    exact (Q.roots.toFinset.finite_toSet.subset hsub).countable
  by_contra hnone
  push Not at hnone
  have huniv : (Set.univ : Set PS).Countable :=
    hAlg.mono fun x _ => by
      obtain ⟨P, hP, hPx⟩ := hnone x
      exact Set.mem_iUnion₂.mpr ⟨P, hP, hPx⟩
  have hcntPS : Countable PS := Set.countable_univ_iff.mp huniv
  let emb : (ℕ → Bool) → PS := fun f => PowerSeries.mk fun n => if f n then 1 else 0
  have hemb : Function.Injective emb := by
    intro f g hfg
    funext n
    have hn := congrArg (PowerSeries.coeff n) hfg
    simp only [emb, PowerSeries.coeff_mk] at hn
    cases hf : f n <;> cases hg : g n <;> simp [hf, hg] at hn ⊢
  have : Countable (ℕ → Bool) := hemb.countable
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(φ n n)
  obtain ⟨k, hk⟩ := hφ d
  have hkk : φ k k = d k := congrFun hk k
  dsimp only [d] at hkk
  cases h : φ k k <;> simp [h] at hkk

private noncomputable def sTrans : PS := Classical.choose exists_transcendental_PS

private lemma hsTrans : ∀ P : Polynomial P0, P ≠ 0 → P.eval₂ polyToPS sTrans ≠ 0 :=
  Classical.choose_spec exists_transcendental_PS

private noncomputable def sLS : LS := ofPS sTrans

private lemma eval₂_sLS_ne_zero {P : Polynomial P0} (hP : P ≠ 0) :
    P.eval₂ polyToLS sLS ≠ 0 := by
  have heq : P.eval₂ polyToLS sLS = ofPS (P.eval₂ polyToPS sTrans) := by
    simpa [polyToLS, sLS] using (Polynomial.hom_eval₂ P polyToPS ofPS sTrans).symm
  rw [heq]
  intro h0
  exact hsTrans P hP (ofPS_injective (by simpa using h0))

private lemma comp_X_sq_coeff_even (Q : Polynomial P0) (i : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * i) = Q.coeff i := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ n : ℕ,
      (Polynomial.C (Q.coeff n) * (Polynomial.X ^ 2 : Polynomial P0) ^ n).coeff (2 * i) =
        if n = i then Q.coeff i else 0 := by
    intro n
    rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = i
    · subst h; simp
    · have hne : 2 * i ≠ 2 * n := by omega
      simp [h, hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hi).symm

private lemma comp_X_sq_coeff_odd (Q : Polynomial P0) (i : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * i + 1) = 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
  have hne : 2 * i + 1 ≠ 2 * n := by omega
  simp [hne]

private noncomputable def e2 : Polynomial P0 →+* LS :=
  Polynomial.eval₂RingHom polyToLS (sLS ^ 2)

private lemma e2_eq_eval₂ (Q : Polynomial P0) :
    e2 Q = (Q.comp (Polynomial.X ^ 2)).eval₂ polyToLS sLS := by
  simp only [e2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]

private lemma e2_ne_zero {Q : Polynomial P0} (hQ : Q ≠ 0) : e2 Q ≠ 0 := by
  rw [e2_eq_eval₂]
  apply eval₂_sLS_ne_zero
  intro h0
  apply hQ
  apply Polynomial.ext
  intro i
  have := congrArg (fun f : Polynomial P0 => f.coeff (2 * i)) h0
  simpa [comp_X_sq_coeff_even] using this

private noncomputable def KSub : Subfield LS where
  carrier := {x : LS | ∃ P Q : Polynomial P0, Q ≠ 0 ∧ x * e2 Q = e2 P}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨P, Q, hQ, h⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, ← h, neg_mul]⟩
  add_mem' := by
    rintro x y ⟨P1, Q1, hQ1, h1⟩ ⟨P2, Q2, hQ2, h2⟩
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, mul_ne_zero hQ1 hQ2, ?_⟩
    simp only [map_add, map_mul]
    calc (x + y) * (e2 Q1 * e2 Q2)
        = (x * e2 Q1) * e2 Q2 + (y * e2 Q2) * e2 Q1 := by ring
      _ = e2 P1 * e2 Q2 + e2 P2 * e2 Q1 := by rw [h1, h2]
  mul_mem' := by
    rintro x y ⟨P1, Q1, hQ1, h1⟩ ⟨P2, Q2, hQ2, h2⟩
    refine ⟨P1 * P2, Q1 * Q2, mul_ne_zero hQ1 hQ2, ?_⟩
    simp only [map_mul]
    calc (x * y) * (e2 Q1 * e2 Q2)
        = (x * e2 Q1) * (y * e2 Q2) := by ring
      _ = e2 P1 * e2 P2 := by rw [h1, h2]
  inv_mem' := by
    rintro x ⟨P, Q, hQ, h⟩
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, 1, one_ne_zero, by simp⟩
    · have hP : P ≠ 0 := by
        intro hP0
        rw [hP0, map_zero] at h
        exact mul_ne_zero hx (e2_ne_zero hQ) h
      refine ⟨Q, P, hP, ?_⟩
      rw [← h, inv_mul_cancel_left₀ hx]

private noncomputable def XLS : LS := ofPS PowerSeries.X

private lemma XLS_ne_zero : XLS ≠ 0 := by
  intro h
  have h1 : (PowerSeries.X : PS) = 0 := ofPS_injective (h.trans (map_zero ofPS).symm)
  have h2 := congrArg (PowerSeries.coeff 1) h1
  simp at h2

private lemma XLS_mem_KSub : XLS ∈ KSub := by
  refine ⟨Polynomial.C Polynomial.X, 1, one_ne_zero, ?_⟩
  simp [e2, polyToLS, polyToPS, XLS]

private lemma sLS_sq_mem_KSub : sLS ^ 2 ∈ KSub := by
  refine ⟨Polynomial.X, 1, one_ne_zero, ?_⟩
  simp [e2]

private lemma sLS_not_mem_KSub : sLS ∉ KSub := by
  rintro ⟨P, Q, hQ, h⟩
  let R : Polynomial P0 :=
    Polynomial.X * Q.comp (Polynomial.X ^ 2) - P.comp (Polynomial.X ^ 2)
  have hR0 : R.eval₂ polyToLS sLS = 0 := by
    simp only [R, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, ← e2_eq_eval₂]
    exact sub_eq_zero.mpr h
  have hR : R = 0 := by
    by_contra hne
    exact eval₂_sLS_ne_zero hne hR0
  apply hQ
  apply Polynomial.ext
  intro i
  have hc := congrArg (fun f : Polynomial P0 => f.coeff (2 * i + 1)) hR
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_mul, comp_X_sq_coeff_even,
    comp_X_sq_coeff_odd, sub_zero, Polynomial.coeff_zero] at hc
  exact hc

private noncomputable def OSub : Subring KSub where
  carrier := {x : KSub | (x : LS) ∈ Set.range ofPS}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by rintro x ⟨f, hf⟩; exact ⟨-f, by simp [hf]⟩
  add_mem' := by rintro x y ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, by simp [hf, hg]⟩
  mul_mem' := by rintro x y ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f * g, by simp [hf, hg]⟩

private noncomputable def psOfFun (a : OSub) : PS := Classical.choose a.2

private lemma ofPS_psOfFun (a : OSub) : ofPS (psOfFun a) = ((a : KSub) : LS) :=
  Classical.choose_spec a.2

private noncomputable def psOf : OSub →+* PS where
  toFun := psOfFun
  map_one' := ofPS_injective (by simp [ofPS_psOfFun])
  map_mul' a b := ofPS_injective (by simp [ofPS_psOfFun])
  map_zero' := ofPS_injective (by simp [ofPS_psOfFun])
  map_add' a b := ofPS_injective (by simp [ofPS_psOfFun])

private lemma ofPS_psOf (a : OSub) : ofPS (psOf a) = ((a : KSub) : LS) :=
  ofPS_psOfFun a

private lemma psOf_injective : Function.Injective psOf := by
  intro a b h
  have hLS : ((a : KSub) : LS) = ((b : KSub) : LS) := by
    rw [← ofPS_psOf a, ← ofPS_psOf b, h]
  exact Subtype.ext (Subtype.ext hLS)

private noncomputable def ϖ : OSub :=
  ⟨⟨XLS, XLS_mem_KSub⟩, ⟨PowerSeries.X, rfl⟩⟩

private lemma psOf_ϖ : psOf ϖ = PowerSeries.X :=
  ofPS_injective (by simp [ofPS_psOf, ϖ, XLS])

private lemma isUnit_O_iff (a : OSub) :
    IsUnit a ↔ PowerSeries.constantCoeff (psOf a) ≠ 0 := by
  constructor
  · intro ha
    have hps : IsUnit (psOf a) := ha.map psOf
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hps).ne_zero
  · intro hc
    have hps : IsUnit (psOf a) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
    obtain ⟨u, hu⟩ := hps
    have ha0 : (a : KSub) ≠ 0 := by
      intro h0
      have : psOf a = 0 := by
        apply ofPS_injective
        simp [ofPS_psOf, h0]
      rw [this, map_zero] at hc
      exact hc rfl
    have hinv_eq : (((a : KSub)⁻¹ : KSub) : LS) = ofPS (↑u⁻¹ : PS) := by
      have hmul : ((a : KSub) : LS) * ofPS (↑u⁻¹ : PS) = 1 := by
        rw [← ofPS_psOf a, ← hu, ← map_mul, Units.mul_inv, map_one]
      have haLS : ((a : KSub) : LS) ≠ 0 := by
        intro h0; exact ha0 (Subtype.ext h0)
      calc (((a : KSub)⁻¹ : KSub) : LS) = ((a : KSub) : LS)⁻¹ := rfl
        _ = ((a : KSub) : LS)⁻¹ * (((a : KSub) : LS) * ofPS (↑u⁻¹ : PS)) := by rw [hmul, mul_one]
        _ = ofPS (↑u⁻¹ : PS) := inv_mul_cancel_left₀ haLS _
    let b : OSub := ⟨(a : KSub)⁻¹, ⟨↑u⁻¹, hinv_eq.symm⟩⟩
    exact isUnit_iff_exists_inv.mpr ⟨b, Subtype.ext (mul_inv_cancel₀ ha0)⟩

private lemma irreducible_ϖ : Irreducible ϖ := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_O_iff, psOf_ϖ, PowerSeries.constantCoeff_X]
    exact not_not.mpr rfl
  · intro a b hab
    by_contra hnot
    rw [not_or, isUnit_O_iff, isUnit_O_iff, not_not, not_not] at hnot
    have ha1 : (1 : ℕ∞) ≤ (psOf a).order :=
      PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hnot.1
    have hb1 : (1 : ℕ∞) ≤ (psOf b).order :=
      PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hnot.2
    have hmul : (psOf ϖ).order = (psOf a).order + (psOf b).order := by
      rw [hab, map_mul, PowerSeries.order_mul]
    rw [psOf_ϖ, PowerSeries.order_X] at hmul
    have h2 : (2 : ℕ∞) ≤ 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ (psOf a).order + (psOf b).order := add_le_add ha1 hb1
        _ = 1 := hmul.symm
    exact absurd h2 (by decide)

private lemma hasUnitMulPow_O :
    IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization OSub := by
  refine ⟨ϖ, irreducible_ϖ, fun {a} ha => ?_⟩
  have hpsa : psOf a ≠ 0 := fun h0 => ha (psOf_injective (by simpa using h0))
  let n : ℕ := (psOf a).order.toNat
  let u : PS := (psOf a).divXPowOrder
  have hfac : (PowerSeries.X : PS) ^ n * u = psOf a :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  have hu_const : PowerSeries.constantCoeff u ≠ 0 := by
    intro h0
    exact hpsa (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp h0)
  have hu_mem_K : ofPS u ∈ KSub := by
    have hX : XLS ^ n * ofPS u = ((a : KSub) : LS) := by
      rw [← ofPS_psOf a, ← hfac, map_mul, map_pow]; rfl
    have heq : ofPS u = (XLS ^ n)⁻¹ * ((a : KSub) : LS) := by
      rw [← hX, inv_mul_cancel_left₀ (pow_ne_zero n XLS_ne_zero)]
    rw [heq]
    exact KSub.mul_mem (KSub.inv_mem (KSub.pow_mem XLS_mem_KSub n)) a.1.2
  let uO : OSub := ⟨⟨ofPS u, hu_mem_K⟩, ⟨u, rfl⟩⟩
  have hps_uO : psOf uO = u := ofPS_injective (ofPS_psOf uO)
  have huO_unit : IsUnit uO := (isUnit_O_iff uO).mpr (by rwa [hps_uO])
  obtain ⟨uUnit, huUnit⟩ := huO_unit
  refine ⟨n, uUnit, ?_⟩
  apply psOf_injective
  rw [map_mul, map_pow, psOf_ϖ, huUnit, hps_uO]
  exact hfac

private noncomputable instance instDVR_O : IsDiscreteValuationRing OSub :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hasUnitMulPow_O

private lemma isFractionRing_O_KSub : IsFractionRing OSub KSub := by
  have : FaithfulSMul OSub KSub :=
    (faithfulSMul_iff_algebraMap_injective OSub KSub).mpr Subtype.val_injective
  refine IsFractionRing.of_field OSub KSub fun z => ?_
  by_cases hz : z = 0
  · exact ⟨0, 1, by simp [hz]⟩
  · have hzLS : (z : LS) ≠ 0 := fun h0 => hz (Subtype.ext h0)
    have hpart := LaurentSeries.single_order_mul_powerSeriesPart (z : LS)
    by_cases hord : 0 ≤ (z : LS).order
    · let m : ℕ := (z : LS).order.toNat
      have hm : (m : ℤ) = (z : LS).order := Int.toNat_of_nonneg hord
      have hmem : (z : LS) ∈ Set.range ofPS := by
        refine ⟨PowerSeries.X ^ m * (z : LS).powerSeriesPart, ?_⟩
        rw [map_mul, HahnSeries.ofPowerSeries_X_pow, hm]
        exact hpart
      exact ⟨⟨z, hmem⟩, 1, by simp; rfl⟩
    · push Not at hord
      let d : ℕ := (-(z : LS).order).toNat
      have hd : (d : ℤ) = -(z : LS).order := Int.toNat_of_nonneg (by omega)
      have hmul : XLS ^ d * (z : LS) = ofPS (z : LS).powerSeriesPart := by
        have hXd : XLS ^ d = HahnSeries.single (d : ℤ) (1 : ZMod 2) := by
          rw [XLS, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
        rw [hXd, ← hpart, ← mul_assoc, HahnSeries.single_mul_single, hd, neg_add_cancel, mul_one]
        simp
      have hnum_mem : ((ϖ ^ d : OSub) : KSub) * z ∈ OSub :=
        ⟨(z : LS).powerSeriesPart, hmul.symm⟩
      have hden_ne : ((ϖ ^ d : OSub) : KSub) ≠ 0 := by
        intro h0
        have hLS : XLS ^ d = 0 := by
          calc XLS ^ d = ofPS (PowerSeries.X ^ d) := (map_pow ofPS PowerSeries.X d).symm
            _ = ofPS (psOf (ϖ ^ d)) := congrArg ofPS (by rw [map_pow, psOf_ϖ])
            _ = (((ϖ ^ d : OSub) : KSub) : LS) := ofPS_psOf (ϖ ^ d)
            _ = 0 := by rw [h0]; rfl
        exact pow_ne_zero d XLS_ne_zero hLS
      refine ⟨⟨((ϖ ^ d : OSub) : KSub) * z, hnum_mem⟩, ϖ ^ d, ?_⟩
      change z = (((ϖ ^ d : OSub) : KSub) * z) / ((ϖ ^ d : OSub) : KSub)
      rw [mul_div_cancel_left₀ z hden_ne]

private lemma mem_maxIdeal_iff (a : OSub) :
    a ∈ IsLocalRing.maximalIdeal OSub ↔ PowerSeries.constantCoeff (psOf a) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_O_iff, not_not]

private lemma maxIdeal_eq_span_ϖ :
    IsLocalRing.maximalIdeal OSub = Ideal.span {ϖ} := by
  ext a
  rw [mem_maxIdeal_iff, Ideal.mem_span_singleton]
  constructor
  · intro hc
    obtain ⟨f, hf⟩ := PowerSeries.X_dvd_iff.mpr hc
    have hf_K : ofPS f ∈ KSub := by
      have hmul : XLS * ofPS f = ((a : KSub) : LS) := by
        rw [← ofPS_psOf a, hf, map_mul]; rfl
      have heq : ofPS f = XLS⁻¹ * ((a : KSub) : LS) := by
        rw [← hmul, inv_mul_cancel_left₀ XLS_ne_zero]
      rw [heq]
      exact KSub.mul_mem (KSub.inv_mem XLS_mem_KSub) a.1.2
    refine ⟨⟨⟨ofPS f, hf_K⟩, ⟨f, rfl⟩⟩, ?_⟩
    apply psOf_injective
    rw [map_mul, psOf_ϖ, show psOf ⟨⟨ofPS f, hf_K⟩, ⟨f, rfl⟩⟩ = f from ofPS_injective (ofPS_psOf _)]
    exact hf
  · rintro ⟨b, rfl⟩
    rw [map_mul, psOf_ϖ, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private noncomputable def K'Sub : Subfield LS where
  carrier := {x : LS | ∃ a b : KSub, x = (a : LS) + (b : LS) * sLS}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨-a, -b, by simp; ring⟩
  add_mem' := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    exact ⟨a1 + a2, b1 + b2, by simp; ring⟩
  mul_mem' := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    let s2 : KSub := ⟨sLS ^ 2, sLS_sq_mem_KSub⟩
    refine ⟨a1 * a2 + b1 * b2 * s2, a1 * b2 + b1 * a2, ?_⟩
    simp only [Subfield.coe_add, Subfield.coe_mul, s2]
    ring
  inv_mem' := by
    rintro x ⟨a, b, rfl⟩
    by_cases hx : (a : LS) + (b : LS) * sLS = 0
    · rw [hx, inv_zero]
      exact ⟨0, 0, by simp⟩
    · let s2 : KSub := ⟨sLS ^ 2, sLS_sq_mem_KSub⟩
      let c : KSub := a * a + b * b * s2
      have hcLS : (c : LS) = ((a : LS) + (b : LS) * sLS) ^ 2 := by
        rw [add_sq_LS, mul_pow]
        simp only [c, s2, Subfield.coe_add, Subfield.coe_mul]
        ring
      have hc0 : (c : LS) ≠ 0 := by rw [hcLS]; exact pow_ne_zero 2 hx
      refine ⟨a * c⁻¹, b * c⁻¹, ?_⟩
      apply (mul_left_cancel₀ hx)
      rw [mul_inv_cancel₀ hx]
      simp only [Subfield.coe_mul, Subfield.coe_inv]
      symm
      calc ((a : LS) + (b : LS) * sLS) * ((a : LS) * (c : LS)⁻¹ + (b : LS) * (c : LS)⁻¹ * sLS)
          = ((a : LS) + (b : LS) * sLS) ^ 2 * (c : LS)⁻¹ := by ring
        _ = (c : LS) * (c : LS)⁻¹ := by rw [hcLS]
        _ = 1 := mul_inv_cancel₀ hc0

private noncomputable def KToK' : KSub →+* K'Sub where
  toFun a := ⟨(a : LS), a, 0, by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable instance instAlgKK' : Algebra KSub K'Sub := KToK'.toAlgebra

private noncomputable instance instAlgOK' : Algebra OSub K'Sub :=
  (KToK'.comp (algebraMap OSub KSub)).toAlgebra

private instance instTowerOKK' : IsScalarTower OSub KSub K'Sub :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private noncomputable def yEl : K'Sub := ⟨sLS, 0, 1, by simp⟩

private noncomputable def sSqO : OSub :=
  ⟨⟨sLS ^ 2, sLS_sq_mem_KSub⟩, ⟨sTrans ^ 2, by simp [sLS]⟩⟩

private lemma yEl_sq : yEl ^ 2 = algebraMap OSub K'Sub sSqO := by
  apply Subtype.ext
  rfl

private lemma adjoin_yEl_eq_top :
    IntermediateField.adjoin KSub ({yEl} : Set K'Sub) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, b, hz⟩ := z.2
  have hzeq : z = algebraMap KSub K'Sub a + algebraMap KSub K'Sub b * yEl :=
    Subtype.ext hz
  rw [hzeq]
  exact add_mem (IntermediateField.algebraMap_mem _ a)
    (mul_mem (IntermediateField.algebraMap_mem _ b)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton yEl)))

private lemma module_finite_KK' : Module.Finite KSub K'Sub := by
  have hspan : Submodule.span KSub ({(1 : K'Sub), yEl} : Set K'Sub) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨a, b, hz⟩ := z.2
    have hzeq : z = a • (1 : K'Sub) + b • yEl := by
      apply Subtype.ext
      change (z : LS) = (a : LS) * 1 + (b : LS) * sLS
      simpa using hz
    rw [hzeq]
    exact add_mem
      (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  refine Module.Finite.of_fg_top ?_
  rw [← hspan]
  exact Submodule.fg_span (Set.toFinite _)

private lemma yEl_isIntegral_O : IsIntegral OSub yEl := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C sSqO, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
  simp [yEl_sq]

private lemma lin_indep_K {a b : KSub}
    (h : (a : LS) + (b : LS) * sLS = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have hbLS : (b : LS) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
    have hs : sLS = (-(a * b⁻¹) : KSub) := by
      apply mul_left_cancel₀ hbLS
      have h1 : (b : LS) * sLS = -(a : LS) := eq_neg_of_add_eq_zero_right h
      rw [h1]
      simp only [Subfield.coe_neg, Subfield.coe_mul, Subfield.coe_inv]
      field_simp [hbLS]
    exact sLS_not_mem_KSub (hs ▸ (-(a * b⁻¹) : KSub).2)
  subst hb
  simp only [ZeroMemClass.coe_zero, zero_mul, add_zero] at h
  exact ⟨Subtype.ext h, rfl⟩

private lemma minpoly_yEl :
    minpoly KSub yEl = Polynomial.X ^ 2 - Polynomial.C (algebraMap OSub KSub sSqO) := by
  let g : Polynomial KSub := Polynomial.X ^ 2 - Polynomial.C (algebraMap OSub KSub sSqO)
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hg_eval : Polynomial.aeval yEl g = 0 := by
    simp [g, yEl_sq, ← IsScalarTower.algebraMap_apply]
  have hg_deg : g.degree = (2 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero]
    congr 1
    exact Polynomial.natDegree_X_pow_sub_C
  refine (minpoly.unique KSub yEl hg_monic hg_eval fun q hq0 hq_eval => ?_).symm
  by_contra hlt
  rw [not_le, hg_deg] at hlt
  have hnat : q.natDegree < 2 := Polynomial.natDegree_lt_iff_degree_lt hq0.ne_zero |>.mpr hlt
  have hq_eq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp
    · have hgt : q.natDegree < i + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev : (q.coeff 0 : LS) + (q.coeff 1 : LS) * sLS = 0 := by
    rw [hq_eq] at hq_eval
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hq_eval
    exact congrArg Subtype.val hq_eval
  obtain ⟨h0, h1⟩ := lin_indep_K hev
  apply hq0.ne_zero
  rw [hq_eq, h0, h1]
  simp

private lemma minpoly_yEl_coeffs (i : ℕ) :
    (minpoly KSub yEl).coeff i ∈ Set.range (algebraMap OSub KSub) := by
  rw [minpoly_yEl]
  rcases i with _ | _ | _ | i
  · exact ⟨-sSqO, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma mem_Oy_iff (z : K'Sub) :
    z ∈ Algebra.adjoin OSub ({yEl} : Set K'Sub) ↔
      ∃ a b : OSub, z = algebraMap OSub K'Sub a + algebraMap OSub K'Sub b * yEl := by
  constructor
  · intro hz
    let S : Subalgebra OSub K'Sub :=
      { carrier := {w : K'Sub | ∃ a b : OSub,
          w = algebraMap OSub K'Sub a + algebraMap OSub K'Sub b * yEl}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
          exact ⟨a1 + a2, b1 + b2, by simp; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
          refine ⟨a1 * a2 + b1 * b2 * sSqO, a1 * b2 + b1 * a2, ?_⟩
          calc (algebraMap OSub K'Sub a1 + algebraMap OSub K'Sub b1 * yEl) *
                (algebraMap OSub K'Sub a2 + algebraMap OSub K'Sub b2 * yEl)
              = algebraMap OSub K'Sub a1 * algebraMap OSub K'Sub a2 +
                  algebraMap OSub K'Sub b1 * algebraMap OSub K'Sub b2 * yEl ^ 2 +
                  (algebraMap OSub K'Sub a1 * algebraMap OSub K'Sub b2 +
                    algebraMap OSub K'Sub b1 * algebraMap OSub K'Sub a2) * yEl := by ring
            _ = algebraMap OSub K'Sub (a1 * a2 + b1 * b2 * sSqO) +
                  algebraMap OSub K'Sub (a1 * b2 + b1 * a2) * yEl := by
                rw [yEl_sq]; simp [map_add, map_mul]
        algebraMap_mem' := fun a => ⟨a, 0, by simp⟩ }
    have hle : Algebra.adjoin OSub ({yEl} : Set K'Sub) ≤ S :=
      Algebra.adjoin_le (by
        rintro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨0, 1, by simp⟩)
    exact hle hz
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.algebraMap_mem _ a)
      (mul_mem (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin (Set.mem_singleton yEl)))

private lemma sq_mem_KSub_of_mem_K'Sub (z : K'Sub) : (z : LS) ^ 2 ∈ KSub := by
  obtain ⟨a, b, hz⟩ := z.2
  rw [hz, add_sq_LS, mul_pow]
  exact KSub.add_mem (KSub.pow_mem a.2 2) (KSub.mul_mem (KSub.pow_mem b.2 2) sLS_sq_mem_KSub)

private lemma mem_range_ofPS_of_sq {z : LS} (hz2 : z ^ 2 ∈ Set.range ofPS) :
    z ∈ Set.range ofPS := by
  have hv2 : Valued.v (z ^ 2) ≤ (1 : WithZero (Multiplicative ℤ)) :=
    (LaurentSeries.val_le_one_iff_eq_coe (ZMod 2) (z ^ 2)).mpr hz2
  rw [map_pow] at hv2
  have hv : Valued.v z ≤ (1 : WithZero (Multiplicative ℤ)) := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v z ^ 2 := by
      rw [sq]
      calc (1 : WithZero (Multiplicative ℤ)) < Valued.v z := hlt
        _ = 1 * Valued.v z := (one_mul _).symm
        _ ≤ Valued.v z * Valued.v z := mul_le_mul_left hlt.le _
    exact not_lt_of_ge hv2 h1
  exact (LaurentSeries.val_le_one_iff_eq_coe (ZMod 2) z).mp hv

private lemma mem_integralClosure_iff (z : K'Sub) :
    z ∈ integralClosure OSub K'Sub ↔ (z : LS) ∈ Set.range ofPS := by
  constructor
  · intro hz
    have hz2_int : IsIntegral OSub (z ^ 2) := hz.pow 2
    let c : KSub := ⟨(z : LS) ^ 2, sq_mem_KSub_of_mem_K'Sub z⟩
    have hc_eq : algebraMap KSub K'Sub c = z ^ 2 := Subtype.ext rfl
    have hc_int : IsIntegral OSub c := by
      obtain ⟨P, hP_monic, hP_eval⟩ := hz2_int
      refine ⟨P, hP_monic, ?_⟩
      apply (show Function.Injective (algebraMap KSub K'Sub) from fun u v huv =>
        Subtype.ext (congrArg (Subtype.val : K'Sub → LS) huv))
      rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq, hc_eq]
      exact hP_eval
    have : IsFractionRing OSub KSub := isFractionRing_O_KSub
    have hc_mem : c ∈ Set.range (algebraMap OSub KSub) :=
      IsIntegrallyClosed.isIntegral_iff.mp hc_int
    obtain ⟨w, hw⟩ := hc_mem
    have hz2_range : (z : LS) ^ 2 ∈ Set.range ofPS := by
      refine ⟨psOf w, ?_⟩
      rw [ofPS_psOf w]
      exact congrArg Subtype.val hw
    exact mem_range_ofPS_of_sq hz2_range
  · rintro ⟨f, hf⟩
    have hc_mem_O : (⟨(z : LS) ^ 2, sq_mem_KSub_of_mem_K'Sub z⟩ : KSub) ∈ OSub :=
      ⟨f ^ 2, by rw [map_pow, hf]⟩
    let w : OSub := ⟨⟨(z : LS) ^ 2, sq_mem_KSub_of_mem_K'Sub z⟩, hc_mem_O⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C w, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    have hsq : z ^ 2 = algebraMap OSub K'Sub w := Subtype.ext rfl
    simp [hsq]

private def ODom : Type := OSub
private def KDom : Type := KSub
private def K'Dom : Type := K'Sub

private noncomputable instance : CommRing ODom := inferInstanceAs (CommRing OSub)
private instance : IsDomain ODom := inferInstanceAs (IsDomain OSub)
private noncomputable instance : IsDiscreteValuationRing ODom :=
  inferInstanceAs (IsDiscreteValuationRing OSub)
private noncomputable instance : Field KDom := inferInstanceAs (Field KSub)
private noncomputable instance : Field K'Dom := inferInstanceAs (Field K'Sub)
private noncomputable instance : Algebra ODom KDom := inferInstanceAs (Algebra OSub KSub)
private noncomputable instance : Algebra KDom K'Dom := inferInstanceAs (Algebra KSub K'Sub)
private noncomputable instance : Algebra ODom K'Dom := inferInstanceAs (Algebra OSub K'Sub)
private instance : IsScalarTower ODom KDom K'Dom :=
  inferInstanceAs (IsScalarTower OSub KSub K'Sub)

private noncomputable def yDom : K'Dom := yEl
private noncomputable def ϖDom : ODom := ϖ

private def toOSub (a : ODom) : OSub := a
private def ofOSub (a : OSub) : ODom := a
private def toK'Sub (z : K'Dom) : K'Sub := z
private def ofK'Sub (z : K'Sub) : K'Dom := z

private lemma oy_quotient_equiv :
    let m := IsLocalRing.maximalIdeal ODom
    let Oy := Algebra.adjoin ODom ({yDom} : Set K'Dom)
    Nonempty (((ODom ⧸ m) × (ODom ⧸ m)) ≃ₗ[ODom ⧸ m] Oy ⧸ Ideal.map (algebraMap ODom Oy) m) := by
  intro m Oy
  let yOy : Oy := ⟨yDom, Algebra.subset_adjoin (Set.mem_singleton yDom)⟩
  let f : ((ODom ⧸ m) × (ODom ⧸ m)) →ₗ[ODom ⧸ m] Oy ⧸ Ideal.map (algebraMap ODom Oy) m :=
    (LinearMap.fst (ODom ⧸ m) (ODom ⧸ m) (ODom ⧸ m)).smulRight (Ideal.Quotient.mk _ (1 : Oy)) +
    (LinearMap.snd (ODom ⧸ m) (ODom ⧸ m) (ODom ⧸ m)).smulRight (Ideal.Quotient.mk _ yOy)
  have hf_mk : ∀ a b : ODom,
      f (Ideal.Quotient.mk m a, Ideal.Quotient.mk m b) =
        Ideal.Quotient.mk (Ideal.map (algebraMap ODom Oy) m)
          (algebraMap ODom Oy a + algebraMap ODom Oy b * yOy) := by
    intro a b
    dsimp only [f]
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply,
      Ideal.Quotient.mk_smul_mk_quotient_map_quotient,
      Ideal.Quotient.mk_smul_mk_quotient_map_quotient, mul_one, ← map_add]
  have hm_span : m = Ideal.span {ϖDom} := maxIdeal_eq_span_ϖ
  have hm_map : Ideal.map (algebraMap ODom Oy) m = Ideal.span {algebraMap ODom Oy ϖDom} := by
    rw [hm_span, Ideal.map_span, Set.image_singleton]
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      have hsub : f (p1 - q1, p2 - q2) = 0 := by
        have h1 : (p1 - q1, p2 - q2) = (p1, p2) - (q1, q2) := rfl
        rw [h1, map_sub, h, sub_self]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p1 - q1)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (p2 - q2)
      rw [← ha, ← hb, hf_mk] at hsub
      have hmem : algebraMap ODom Oy a + algebraMap ODom Oy b * yOy ∈
          Ideal.map (algebraMap ODom Oy) m :=
        Ideal.Quotient.eq_zero_iff_mem.mp hsub
      rw [hm_map, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      obtain ⟨c, d, hcd⟩ := (mem_Oy_iff (toK'Sub w.1)).mp w.2
      have hK' : algebraMap OSub K'Sub (toOSub a) + algebraMap OSub K'Sub (toOSub b) * yEl =
          algebraMap OSub K'Sub (ϖ * c) + algebraMap OSub K'Sub (ϖ * d) * yEl := by
        have hw1 : algebraMap OSub K'Sub (toOSub a) + algebraMap OSub K'Sub (toOSub b) * yEl =
            algebraMap OSub K'Sub ϖ * toK'Sub w.1 := congrArg (fun u : Oy => toK'Sub u.1) hw
        rw [hw1, hcd, map_mul, map_mul]
        ring
      have hLS : (((toOSub a - ϖ * c : OSub) : KSub) : LS) +
          (((toOSub b - ϖ * d : OSub) : KSub) : LS) * sLS = 0 := by
        have := congrArg (Subtype.val : K'Sub → LS) hK'
        change (((toOSub a : KSub) : LS) + ((toOSub b : KSub) : LS) * sLS) =
          (((ϖ * c : OSub) : KSub) : LS) + (((ϖ * d : OSub) : KSub) : LS) * sLS at this
        change (((toOSub a : KSub) : LS) - (((ϖ * c : OSub) : KSub) : LS)) +
          (((toOSub b : KSub) : LS) - (((ϖ * d : OSub) : KSub) : LS)) * sLS = 0
        linear_combination this
      obtain ⟨hca, hdb⟩ := lin_indep_K hLS
      have ha_eq : toOSub a = ϖ * c := sub_eq_zero.mp (Subtype.ext hca)
      have hb_eq : toOSub b = ϖ * d := sub_eq_zero.mp (Subtype.ext hdb)
      have ha_m : a ∈ m := by
        rw [hm_span, Ideal.mem_span_singleton]
        exact ⟨ofOSub c, ha_eq⟩
      have hb_m : b ∈ m := by
        rw [hm_span, Ideal.mem_span_singleton]
        exact ⟨ofOSub d, hb_eq⟩
      have hp1 : p1 - q1 = 0 := by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact ha_m
      have hp2 : p2 - q2 = 0 := by rw [← hb, Ideal.Quotient.eq_zero_iff_mem]; exact hb_m
      exact Prod.ext (sub_eq_zero.mp hp1) (sub_eq_zero.mp hp2)
    · intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, b, hab⟩ := (mem_Oy_iff (toK'Sub z.1)).mp z.2
      refine ⟨(Ideal.Quotient.mk m (ofOSub a), Ideal.Quotient.mk m (ofOSub b)), ?_⟩
      rw [hf_mk]
      congr 1
      exact Subtype.ext hab.symm
  exact ⟨LinearEquiv.ofBijective f hbij⟩

private lemma r_quotient_equiv :
    let m := IsLocalRing.maximalIdeal ODom
    let R := integralClosure ODom K'Dom
    Nonempty ((ODom ⧸ m) ≃ₗ[ODom ⧸ m] R ⧸ Ideal.map (algebraMap ODom R) m) := by
  intro m R
  let f : (ODom ⧸ m) →ₗ[ODom ⧸ m] R ⧸ Ideal.map (algebraMap ODom R) m :=
    LinearMap.id.smulRight (Ideal.Quotient.mk _ (1 : R))
  have hf_mk : ∀ a : ODom,
      f (Ideal.Quotient.mk m a) =
        Ideal.Quotient.mk (Ideal.map (algebraMap ODom R) m) (algebraMap ODom R a) := by
    intro a
    dsimp only [f]
    rw [LinearMap.smulRight_apply, LinearMap.id_apply,
      Ideal.Quotient.mk_smul_mk_quotient_map_quotient, mul_one]
  have hm_span : m = Ideal.span {ϖDom} := maxIdeal_eq_span_ϖ
  have hm_map : Ideal.map (algebraMap ODom R) m = Ideal.span {algebraMap ODom R ϖDom} := by
    rw [hm_span, Ideal.map_span, Set.image_singleton]
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      have hsub : f (p - q) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p - q)
      rw [← ha, hf_mk] at hsub
      have hmem : algebraMap ODom R a ∈ Ideal.map (algebraMap ODom R) m :=
        Ideal.Quotient.eq_zero_iff_mem.mp hsub
      rw [hm_map, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      obtain ⟨fw, hfw⟩ := (mem_integralClosure_iff (toK'Sub w.1)).mp w.2
      have hps : psOf (toOSub a) = PowerSeries.X * fw := by
        apply ofPS_injective
        have hw1 : (((toOSub a : KSub) : LS)) = XLS * (toK'Sub w.1 : LS) :=
          congrArg (fun u : R => (toK'Sub u.1 : LS)) hw
        rw [ofPS_psOf (toOSub a), map_mul, show ofPS PowerSeries.X = XLS from rfl, hfw]
        exact hw1
      have ha_m : a ∈ m := by
        change toOSub a ∈ IsLocalRing.maximalIdeal OSub
        rw [mem_maxIdeal_iff, hps, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      have hpq : p - q = 0 := by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact ha_m
      exact sub_eq_zero.mp hpq
    · intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨gz, hgz⟩ := (mem_integralClosure_iff (toK'Sub z.1)).mp z.2
      let aO : OSub := if PowerSeries.constantCoeff gz = 0 then 0 else 1
      have ha_const : PowerSeries.constantCoeff (psOf aO) = PowerSeries.constantCoeff gz := by
        have hZ : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hZ (PowerSeries.constantCoeff gz) with hc | hc
        · simp [aO, hc]
        · simp [aO, hc]
      have hdvd : (PowerSeries.X : PS) ∣ gz - psOf aO := by
        rw [PowerSeries.X_dvd_iff, map_sub, ha_const, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      let a : ODom := ofOSub aO
      have hq_K' : ofPS q ∈ K'Sub := by
        have hmul : XLS * ofPS q = (toK'Sub (z - algebraMap ODom R a).1 : LS) := by
          change XLS * ofPS q = (toK'Sub z.1 : LS) - ((aO : KSub) : LS)
          rw [← hgz, ← ofPS_psOf aO, ← map_sub, hq, map_mul]; rfl
        have heq : ofPS q = XLS⁻¹ * (toK'Sub (z - algebraMap ODom R a).1 : LS) := by
          rw [← hmul, inv_mul_cancel_left₀ XLS_ne_zero]
        rw [heq]
        have hX_K' : XLS ∈ K'Sub := ⟨⟨XLS, XLS_mem_KSub⟩, 0, by simp⟩
        exact K'Sub.mul_mem (K'Sub.inv_mem hX_K') (toK'Sub (z - algebraMap ODom R a).1).2
      let wK' : K'Dom := ofK'Sub ⟨ofPS q, hq_K'⟩
      have hwR : wK' ∈ R := (mem_integralClosure_iff (toK'Sub wK')).mpr ⟨q, rfl⟩
      let w : R := ⟨wK', hwR⟩
      have hdiff : z - algebraMap ODom R a = algebraMap ODom R ϖDom * w := by
        apply Subtype.ext
        change toK'Sub (z - algebraMap ODom R a).1 = toK'Sub (algebraMap ODom R ϖDom * w).1
        apply Subtype.ext
        change (toK'Sub z.1 : LS) - ((aO : KSub) : LS) = XLS * ofPS q
        rw [← hgz, ← ofPS_psOf aO, ← map_sub, hq, map_mul]; rfl
      have hmem : z - algebraMap ODom R a ∈ Ideal.map (algebraMap ODom R) m := by
        rw [hm_map, Ideal.mem_span_singleton]
        exact ⟨w, hdiff⟩
      refine ⟨Ideal.Quotient.mk m a, ?_⟩
      rw [hf_mk, Ideal.Quotient.eq]
      simpa [neg_sub] using (Ideal.map (algebraMap ODom R) m).neg_mem hmem
  exact ⟨LinearEquiv.ofBijective f hbij⟩

end OMA.P_mo_503170

open OMA.P_mo_503170

theorem OMA.solution : type_of% @OMA.S_mo_503170.main := by
  refine ⟨ODom, KDom, K'Dom, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isFractionRing_O_KSub,
    inferInstance, inferInstance, inferInstance, module_finite_KK', yDom,
    adjoin_yEl_eq_top, yEl_isIntegral_O, minpoly_yEl_coeffs, ?_⟩
  dsimp only
  obtain ⟨eOy⟩ := oy_quotient_equiv
  obtain ⟨eR⟩ := r_quotient_equiv
  have hfinR : Module.Finite (ODom ⧸ IsLocalRing.maximalIdeal ODom)
      (integralClosure ODom K'Dom ⧸
        Ideal.map (algebraMap ODom (integralClosure ODom K'Dom))
          (IsLocalRing.maximalIdeal ODom)) :=
    Module.Finite.equiv eR
  have hfinOy : Module.Finite (ODom ⧸ IsLocalRing.maximalIdeal ODom)
      (Algebra.adjoin ODom ({yDom} : Set K'Dom) ⧸
        Ideal.map (algebraMap ODom (Algebra.adjoin ODom ({yDom} : Set K'Dom)))
          (IsLocalRing.maximalIdeal ODom)) :=
    Module.Finite.equiv eOy
  refine ⟨hfinR, hfinOy, ?_⟩
  rw [← eR.finrank_eq, ← eOy.finrank_eq, Module.finrank_prod, Module.finrank_self]
  omega
