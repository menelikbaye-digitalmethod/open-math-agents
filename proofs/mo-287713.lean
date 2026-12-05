import OMAStatements.S_mo_287713
import Mathlib

open Polynomial

private lemma squarefree_toPowerSeries_of_squarefree {K : Type*} [Field K] {c : Polynomial K}
    (hc : Squarefree c) : Squarefree c.toPowerSeries := by
  have hc0 : c ≠ 0 := hc.ne_zero
  have hps0 : c.toPowerSeries ≠ 0 := fun h =>
    hc0 (Polynomial.coe_injective K (by simpa using h))
  have hirr : Irreducible (PowerSeries.X : PowerSeries K) := PowerSeries.X_prime.irreducible
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hps0 hirr
  by_cases hn2 : 2 ≤ n
  · exfalso
    have hdvd_ps : PowerSeries.X ^ 2 ∣ c.toPowerSeries :=
      (pow_dvd_pow PowerSeries.X hn2).trans hn.symm.dvd
    have hc0' : c.coeff 0 = 0 := by
      rcases hdvd_ps with ⟨g, hg⟩
      have h0 := congrArg (PowerSeries.coeff 0) hg
      have hmk0 : PowerSeries.coeff 0 c.toPowerSeries = c.coeff 0 := PowerSeries.coeff_mk 0 c.coeff
      rw [hmk0, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h0
      exact h0
    have hc1' : c.coeff 1 = 0 := by
      rcases hdvd_ps with ⟨g, hg⟩
      have h1 := congrArg (PowerSeries.coeff 1) hg
      have hmk1 : PowerSeries.coeff 1 c.toPowerSeries = c.coeff 1 := PowerSeries.coeff_mk 1 c.coeff
      rw [hmk1, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h1
      exact h1
    have hdvd_poly : Polynomial.X * Polynomial.X ∣ c := by
      rw [← sq, Polynomial.X_pow_dvd_iff]
      intro d hd
      interval_cases d <;> assumption
    exact Polynomial.not_isUnit_X (hc _ hdvd_poly)
  · have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl
    · rw [pow_zero] at hn
      exact (associated_one_iff_isUnit.1 hn).squarefree
    · rw [pow_one] at hn
      exact (hn.symm.irreducible hirr).squarefree

private lemma isPrimitive_map_toPowerSeries {K : Type*} [Field K] {p : Polynomial (Polynomial K)}
    (hp : p.IsPrimitive) : (p.map Polynomial.coeToPowerSeries.ringHom).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  by_contra hnu
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hnu
  have hXr : PowerSeries.X ∣ r := PowerSeries.X_dvd_iff.2 hnu
  have hCX : Polynomial.C PowerSeries.X ∣ p.map Polynomial.coeToPowerSeries.ringHom :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i =>
      hXr.trans ((Polynomial.C_dvd_iff_dvd_coeff _ _).1 hr i)
  have hCX' : Polynomial.C Polynomial.X ∣ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 hCX i
    rw [Polynomial.coeff_map] at h1
    rcases h1 with ⟨g, hg⟩
    have h0 := congrArg (PowerSeries.coeff 0) hg
    have hmk0 : PowerSeries.coeff 0 (Polynomial.coeToPowerSeries.ringHom (p.coeff i)) =
        (p.coeff i).coeff 0 := PowerSeries.coeff_mk 0 (p.coeff i).coeff
    rw [hmk0, ← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow_mul',
      if_neg (by omega)] at h0
    exact Polynomial.X_dvd_iff.2 h0
  exact Polynomial.not_isUnit_X ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.1 hp) _ hCX')

private lemma isRelPrime_C_of_isPrimitive {R : Type*} [CommRing R] [IsDomain R] {c : R}
    (hc : c ≠ 0) {p : Polynomial R} (hp : p.IsPrimitive) :
    IsRelPrime (Polynomial.C c) p := by
  intro d hdc hdp
  have hdeg : d.natDegree ≤ (Polynomial.C c).natDegree :=
    Polynomial.natDegree_le_of_dvd hdc (Polynomial.C_ne_zero.2 hc)
  rw [Polynomial.natDegree_C, Nat.le_zero] at hdeg
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hdp ⊢
  exact ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.1 hp) _ hdp).map Polynomial.C

private lemma exists_associated_isPrimitive_of_ne_zero {R F : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field F] [Algebra R F] [IsFractionRing R F]
    {u : Polynomial F} (hu : u ≠ 0) :
    ∃ v : Polynomial R, v.IsPrimitive ∧ Associated (v.map (algebraMap R F)) u := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) (Finset.image u.coeff (Finset.range (u.natDegree + 1)))
  let q : Polynomial R := ∑ i ∈ Finset.range (u.natDegree + 1),
    Polynomial.C (if hi : i < u.natDegree + 1 then
      Classical.choose (hd (u.coeff i) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)))
    else 0) * Polynomial.X ^ i
  have hq : q.map (algebraMap R F) = Polynomial.C (algebraMap R F d) * u := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < u.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, dif_pos hi]
        have hspec := Classical.choose_spec
          (hd (u.coeff i) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)))
        exact hspec.trans (Algebra.smul_def (d : R) (u.coeff i))
      · intro b _ hbi; simp [hbi.symm]
      · intro hmem; exact absurd (Finset.mem_range.2 hi) hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [Finset.sum_eq_zero]
      · simp
      · intro b hb
        rw [Finset.mem_range] at hb
        have hne : i ≠ b := by omega
        simp [hne]
  have hd_ne : (algebraMap R F) (d : R) ≠ 0 := by
    intro h0
    rw [← map_zero (algebraMap R F), (IsFractionRing.injective R F).eq_iff] at h0
    exact nonZeroDivisors.coe_ne_zero d h0
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq
    exact (mul_ne_zero (Polynomial.C_ne_zero.2 hd_ne) hu) hq.symm
  refine ⟨q.primPart, q.isPrimitive_primPart, ?_⟩
  have hdecomp : q = Polynomial.C q.content * q.primPart := q.eq_C_content_mul_primPart
  have hcont0 : q.content ≠ 0 := fun h => hq0 (by rw [hdecomp, h, map_zero, zero_mul])
  have hmap : q.map (algebraMap R F) =
      Polynomial.C (algebraMap R F q.content) * q.primPart.map (algebraMap R F) := by
    conv_lhs => rw [hdecomp]
    simp
  have hcont_ne : algebraMap R F q.content ≠ 0 := fun h =>
    hcont0 ((IsFractionRing.injective R F) (by simpa using h))
  let cF : F := algebraMap R F (d : R) * (algebraMap R F q.content)⁻¹
  have hcF : IsUnit cF := isUnit_iff_ne_zero.2 (mul_ne_zero hd_ne (inv_ne_zero hcont_ne))
  refine ⟨(hcF.inv.map Polynomial.C).unit, ?_⟩
  have h1 : (q.primPart.map (algebraMap R F)) * Polynomial.C (cF⁻¹) = u := by
    have hmul := congrArg (Polynomial.C (algebraMap R F (d : R))⁻¹ * ·) hq
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul] at hmul
    rw [← hmul, hmap, mul_comm (q.primPart.map (algebraMap R F)), ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    simp only [cF, mul_inv, inv_inv]
  simpa using h1

private lemma squarefree_map_fraction_of_isPrimitive {R F : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field F] [Algebra R F] [IsFractionRing R F]
    {p : Polynomial R} (_hp : p.IsPrimitive) (hsq : Squarefree p) :
    Squarefree (p.map (algebraMap R F)) := by
  intro u hu
  by_cases hu0 : u = 0
  · rw [hu0, zero_mul, zero_dvd_iff] at hu
    have hp0 : p = 0 := Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
      (by simpa using hu)
    exact absurd hp0 hsq.ne_zero
  obtain ⟨v, hv_prim, hv_ass⟩ := exists_associated_isPrimitive_of_ne_zero (R := R) hu0
  have hvv : (v * v).IsPrimitive := hv_prim.mul hv_prim
  have hdvd_F : (v * v).map (algebraMap R F) ∣ p.map (algebraMap R F) := by
    rw [Polynomial.map_mul]
    exact (mul_dvd_mul hv_ass.dvd hv_ass.dvd).trans hu
  have hdvd_R : v * v ∣ p :=
    (hvv.dvd_iff_fraction_map_dvd_fraction_map F).2 hdvd_F
  have hv_unit : IsUnit v := hsq v hdvd_R
  exact hv_ass.isUnit_iff.1 (hv_unit.map (Polynomial.mapRingHom (algebraMap R F)))

private lemma squarefree_of_isPrimitive_of_squarefree_map_fraction {R F : Type*} [CommRing R]
    [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    {p : Polynomial R} (hp : p.IsPrimitive) (hsq : Squarefree (p.map (algebraMap R F))) :
    Squarefree p := by
  intro u hu
  have huF : IsUnit (u.map (algebraMap R F)) :=
    hsq _ (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ hu)
  have hdeg0 : (u.map (algebraMap R F)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huF
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F)] at hdeg0
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hu ⊢
  have hCu : Polynomial.C (u.coeff 0) ∣ p := (dvd_mul_right _ _).trans hu
  exact ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.1 hp) _ hCu).map Polynomial.C

private noncomputable def ratFuncToLaurent (K : Type*) [Field K] : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift
    (g := (algebraMap (PowerSeries K) (LaurentSeries K)).comp Polynomial.coeToPowerSeries.ringHom)
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp (Polynomial.coe_injective K))

private lemma ratFuncToLaurent_algebraMap {K : Type*} [Field K] (P : Polynomial K) :
    ratFuncToLaurent K (algebraMap (Polynomial K) (RatFunc K) P) =
      algebraMap (PowerSeries K) (LaurentSeries K) P.toPowerSeries :=
  IsFractionRing.lift_algebraMap _ _

private lemma dvd_of_expand_dvd_expand {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (hm : 0 < m) {a b : Polynomial R} (h : expand R m a ∣ expand R m b) : a ∣ b := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp only [map_zero, zero_dvd_iff] at h
    have hb0 : b = 0 := by
      by_contra hb0
      exact (Polynomial.expand_ne_zero hm).2 hb0 h
    rw [hb0]
  rcases h with ⟨w, hw⟩
  have hw_coeff : ∀ k, ¬ m ∣ k → w.coeff k = 0 := by
    by_contra! hbad
    have hset : (Finset.filter (fun k => ¬ m ∣ k ∧ w.coeff k ≠ 0)
        (Finset.range (w.natDegree + 1))).Nonempty := by
      rcases hbad with ⟨k, hmk, hwk⟩
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), hmk, hwk⟩⟩
      exact Polynomial.le_natDegree_of_ne_zero hwk
    let k := (Finset.filter (fun k => ¬ m ∣ k ∧ w.coeff k ≠ 0)
      (Finset.range (w.natDegree + 1))).max' hset
    have hk_mem := Finset.max'_mem _ hset
    rw [Finset.mem_filter] at hk_mem
    obtain ⟨_, hmk, hwk⟩ := hk_mem
    have hk_max : ∀ v, k < v → m ∣ v ∨ w.coeff v = 0 := by
      intro v hkv
      by_contra! hcon
      have hv_le : v ≤ w.natDegree := Polynomial.le_natDegree_of_ne_zero hcon.2
      have hv_mem : v ∈ Finset.filter (fun k => ¬ m ∣ k ∧ w.coeff k ≠ 0)
          (Finset.range (w.natDegree + 1)) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hv_le), hcon⟩
      have := Finset.le_max' _ _ hv_mem
      omega
    let i₀ := a.natDegree
    have hcoeff_lhs : (expand R m b).coeff (i₀ * m + k) = 0 := by
      rw [Polynomial.coeff_expand hm, if_neg]
      intro hdiv
      exact hmk ((Nat.dvd_add_right ⟨i₀, by ring⟩).1 hdiv)
    have hcoeff_rhs : (expand R m a * w).coeff (i₀ * m + k) = a.leadingCoeff * w.coeff k := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (i₀ * m, k)]
      · rw [Polynomial.coeff_expand hm, if_pos ⟨i₀, by ring⟩,
          Nat.mul_div_cancel _ hm]
        rfl
      · rintro ⟨u, v⟩ huv hne
        have huv' : u + v = i₀ * m + k := Finset.HasAntidiagonal.mem_antidiagonal.1 huv
        by_cases hu : u = i₀ * m
        · exfalso; apply hne; ext <;> [exact hu; omega]
        · rw [Polynomial.coeff_expand hm]
          split_ifs with hmu
          · by_cases hgt : i₀ * m < u
            · have ha_zero : a.coeff (u / m) = 0 := by
                apply Polynomial.coeff_eq_zero_of_natDegree_lt
                rcases hmu with ⟨q, rfl⟩
                rw [mul_comm m q, Nat.mul_div_cancel _ hm]
                nlinarith
              rw [ha_zero, zero_mul]
            · have hvk : k < v := by omega
              rcases hk_max v hvk with hmv | hwv
              · exfalso
                apply hmk
                have hsum_dvd : m ∣ u + v := dvd_add hmu hmv
                rw [huv'] at hsum_dvd
                exact (Nat.dvd_add_right ⟨i₀, by ring⟩).1 hsum_dvd
              · rw [hwv, mul_zero]
          · rw [zero_mul]
      · intro hmem
        exfalso
        exact hmem (by simp)
    rw [hw, hcoeff_rhs] at hcoeff_lhs
    rcases mul_eq_zero.1 hcoeff_lhs with ha_lc | hw_k
    · exact ha0 (Polynomial.leadingCoeff_eq_zero.1 ha_lc)
    · exact hwk hw_k
  let w₀ : Polynomial R := ∑ i ∈ Finset.range (w.natDegree + 1),
    Polynomial.C (w.coeff (i * m)) * Polynomial.X ^ i
  have hw_eq : w = expand R m w₀ := by
    ext n
    rw [Polynomial.coeff_expand hm]
    split_ifs with hmn
    · rcases hmn with ⟨q, rfl⟩
      rw [mul_comm m q, Nat.mul_div_cancel _ hm]
      simp only [w₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hq : q < w.natDegree + 1
      · rw [Finset.sum_eq_single q]
        · simp [mul_comm]
        · intro b _ hbq; simp [hbq.symm]
        · intro hmem; exact absurd (Finset.mem_range.2 hq) hmem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by nlinarith), Finset.sum_eq_zero]
        intro b hb
        rw [Finset.mem_range] at hb
        have hne : q ≠ b := by omega
        simp [hne]
    · exact hw_coeff n hmn
  refine ⟨w₀, ?_⟩
  rw [hw_eq, ← map_mul] at hw
  ext n
  have h1 := congrArg (fun p : Polynomial R => p.coeff (n * m)) hw
  rw [Polynomial.coeff_expand hm, if_pos ⟨n, by ring⟩, Nat.mul_div_cancel _ hm,
    Polynomial.coeff_expand hm, if_pos ⟨n, by ring⟩, Nat.mul_div_cancel _ hm] at h1
  exact h1

private lemma polynomial_pow_char_eq_expand {K : Type*} [CommRing K] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP K p] (Q : Polynomial K) :
    Q ^ p = expand K p (Q.map (frobenius K p)) := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [add_pow_char, map_add, ha, hb]
  | monomial n a =>
    simp [mul_comm n p, frobenius_def, expand_monomial]

private lemma polynomial_coeff_pow_char {K : Type*} [CommRing K] (p : ℕ) [hp : Fact (Nat.Prime p)]
    [CharP K p] (Q : Polynomial K) (m : ℕ) :
    (Q ^ p).coeff m = if p ∣ m then (Q.coeff (m / p)) ^ p else 0 := by
  rw [polynomial_pow_char_eq_expand p Q, Polynomial.coeff_expand hp.out.pos]
  split_ifs
  · simp [frobenius_def]
  · rfl

private lemma powerSeries_coeff_pow_char {K : Type*} [Field K] (p : ℕ) [hp : Fact (Nat.Prime p)]
    [CharP K p] (f : PowerSeries K) (m : ℕ) :
    PowerSeries.coeff m (f ^ p) = if p ∣ m then (PowerSeries.coeff (m / p) f) ^ p else 0 := by
  let Q : Polynomial K := PowerSeries.trunc (m + 1) f
  have hdiff : ∃ g : PowerSeries K, f - Q.toPowerSeries = PowerSeries.X ^ (m + 1) * g := by
    refine ⟨PowerSeries.mk (fun n => PowerSeries.coeff (n + (m + 1)) f), ?_⟩
    ext n
    simp only [map_sub, PowerSeries.coeff_X_pow_mul']
    have hQc : PowerSeries.coeff n Q.toPowerSeries = Q.coeff n :=
      PowerSeries.coeff_mk n Q.coeff
    rw [hQc]
    by_cases hn : m + 1 ≤ n
    · have hQ0 : Q.coeff n = 0 := by
        rw [PowerSeries.coeff_trunc]
        exact if_neg (by omega)
      rw [hQ0, sub_zero, if_pos hn, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
    · have hQn : Q.coeff n = PowerSeries.coeff n f := by
        rw [PowerSeries.coeff_trunc]
        exact if_pos (by omega)
      rw [hQn, sub_self, if_neg hn]
  rcases hdiff with ⟨g, hg⟩
  have hfp : f ^ p - Q.toPowerSeries ^ p = PowerSeries.X ^ ((m + 1) * p) * g ^ p := by
    have h1 : (f - Q.toPowerSeries) ^ p = f ^ p - Q.toPowerSeries ^ p := by
      have : CharP (PowerSeries K) p := ⟨fun n => by
        rw [← map_natCast PowerSeries.C, ← map_zero PowerSeries.C, PowerSeries.C_injective.eq_iff]
        exact CharP.cast_eq_zero_iff K p n⟩
      exact sub_pow_char f Q.toPowerSeries
    rw [← h1, hg, mul_pow, ← pow_mul]
  have hm_lt : m < (m + 1) * p := by
    have := hp.out.one_lt
    nlinarith
  have hcoeff_eq : PowerSeries.coeff m (f ^ p) = PowerSeries.coeff m (Q.toPowerSeries ^ p) := by
    have := congrArg (PowerSeries.coeff m) hfp
    rw [map_sub, PowerSeries.coeff_X_pow_mul'] at this
    rw [if_neg (by omega)] at this
    exact sub_eq_zero.1 this
  rw [hcoeff_eq, ← Polynomial.coe_pow]
  have hQp : PowerSeries.coeff m (Q ^ p).toPowerSeries = (Q ^ p).coeff m :=
    PowerSeries.coeff_mk m (Q ^ p).coeff
  rw [hQp, polynomial_coeff_pow_char p Q m]
  split_ifs with hpm
  · have hdiv_lt : m / p < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m p)
    have hQc' : Q.coeff (m / p) = PowerSeries.coeff (m / p) f := by
      rw [PowerSeries.coeff_trunc, if_pos hdiv_lt]
    rw [hQc']
  · rfl

private lemma exists_mem_frobenius_dvd_of_separable_dvd_expand {M : Type*} [Field M] (p : ℕ)
    [hp : Fact (Nat.Prime p)] [CharP M p] {u₀ h : Polynomial M}
    (hu₀_irr : Irreducible u₀) (hu₀_sep : u₀.Separable)
    {m : ℕ} (hm : 1 ≤ m) (hdvd : u₀ ∣ expand M (p ^ m) h) :
    ∃ s : Polynomial M, s ∣ h ∧ 1 ≤ s.natDegree ∧
      ∀ i, s.coeff i ∈ Set.range (frobenius M p) := by
  have : Fact (Irreducible u₀) := ⟨hu₀_irr⟩
  let E := AdjoinRoot u₀
  let γ : E := AdjoinRoot.root u₀
  have hu₀_ne : u₀ ≠ 0 := hu₀_irr.ne_zero
  have hγ_int : IsIntegral M γ := AdjoinRoot.isIntegral_root hu₀_ne
  let α : E := γ ^ (p ^ m)
  have hα_int : IsIntegral M α := hγ_int.pow _
  have hα_root : Polynomial.aeval α h = 0 := by
    have h1 : Polynomial.aeval γ (expand M (p ^ m) h) = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [α, Polynomial.expand_aeval] using h1
  have hCharE : CharP E p := ⟨fun n => by
    have h0 : (n : E) = (algebraMap M E) (n : M) := (map_natCast _ _).symm
    rw [h0, ← map_zero (algebraMap M E), (algebraMap M E).injective.eq_iff]
    exact CharP.cast_eq_zero_iff M p n⟩
  let F : IntermediateField M E := IntermediateField.adjoin M {α}
  have hγ_mem : γ ∈ F := by
    let P := minpoly F γ
    have hP_dvd1 : P.map (algebraMap F E) ∣ (X - C γ) ^ (p ^ m) := by
      have hsub : (X ^ (p ^ m) - C (⟨α, IntermediateField.subset_adjoin M {α} rfl⟩ : F) :
          Polynomial F).map (algebraMap F E) = (X - C γ) ^ (p ^ m) := by
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        change X ^ (p ^ m) - C (γ ^ (p ^ m)) = (X - C γ) ^ (p ^ m)
        rw [map_pow, sub_pow_char_pow]
      rw [← hsub]
      apply Polynomial.map_dvd
      apply minpoly.dvd
      simp [α]
    have hP_sep : (P.map (algebraMap F E)).Separable := by
      rw [Polynomial.separable_map]
      have huF : (u₀.map (algebraMap M F)).Separable := (Polynomial.separable_map _).2 hu₀_sep
      apply huF.of_dvd
      apply minpoly.dvd
      have hγ_root : Polynomial.aeval γ u₀ = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simpa [Polynomial.aeval_map_algebraMap] using hγ_root
    have hP_deg_le : (P.map (algebraMap F E)).natDegree ≤ 1 := by
      have hsq : Squarefree (P.map (algebraMap F E)) := hP_sep.squarefree
      have hlin : Irreducible (X - C γ) := Polynomial.irreducible_X_sub_C γ
      obtain ⟨k, _, hk⟩ := (dvd_prime_pow hlin.prime _).1 hP_dvd1
      have hk1 : k ≤ 1 := by
        by_contra! hk2
        have h2dvd : (X - C γ) * (X - C γ) ∣ P.map (algebraMap F E) := by
          rw [← sq]
          exact dvd_trans (pow_dvd_pow _ hk2) hk.symm.dvd
        exact hlin.not_isUnit (hsq _ h2dvd)
      have hne0 : (X - C γ) ^ k ≠ 0 := pow_ne_zero _ hlin.ne_zero
      have hdeg := Polynomial.natDegree_le_of_dvd hk.dvd hne0
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
      omega
    have hP_deg1 : P.natDegree = 1 := by
      have hpos : 0 < P.natDegree := minpoly.natDegree_pos (hγ_int.tower_top)
      rw [Polynomial.natDegree_map] at hP_deg_le
      omega
    obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 hP_deg1
    have hx' : (x : E) = γ := hx
    exact hx' ▸ x.2
  have haeval_frob : ∀ (f : M →+* E) (Q : Polynomial M) (x : E),
      (∀ r : M, f r = (algebraMap M E r) ^ p) →
      Polynomial.eval₂ f (x ^ p) Q = (Polynomial.aeval x Q) ^ p := by
    intro f Q x hf
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => simp [eval₂_add, map_add, add_pow_char, ha, hb]
    | monomial n a =>
      simp only [eval₂_monomial, aeval_monomial, hf, mul_pow, ← pow_mul, mul_comm n p]
  have hα_in_Fpαp : ∃ Q : Polynomial M,
      Polynomial.eval₂ ((algebraMap M E).comp (frobenius M p)) (α ^ p) Q = α := by
    have hβ_mem : γ ^ (p ^ (m - 1)) ∈ F := Subalgebra.pow_mem F.toSubalgebra hγ_mem _
    have hmem : γ ^ (p ^ (m - 1)) ∈ Algebra.adjoin M {α} := by
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    rcases hmem with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have hQ' : Polynomial.aeval α Q = γ ^ (p ^ (m - 1)) := hQ
    rw [haeval_frob ((algebraMap M E).comp (frobenius M p)) Q α
      (fun r => by simp [frobenius_def, map_pow])]
    rw [hQ', ← pow_mul, ← pow_succ, Nat.sub_add_cancel hm]
  let s := minpoly M α
  have hs_dvd : s ∣ h := minpoly.dvd M α hα_root
  have hs_deg : 1 ≤ s.natDegree := minpoly.natDegree_pos hα_int
  refine ⟨s, hs_dvd, hs_deg, ?_⟩
  rcases hα_in_Fpαp with ⟨Q, hQ⟩
  let φ : M →+* E := (algebraMap M E).comp (frobenius M p)
  let FpE : Subfield E := φ.fieldRange
  let e : M ≃+* FpE := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun x y h => φ.injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
  let s_p : Polynomial FpE := s.map e.toRingHom
  have hs_p_irr : Irreducible s_p := by
    have hirr : Irreducible s := minpoly.irreducible hα_int
    refine ⟨fun hu => hirr.not_isUnit ?_, fun a b hab => ?_⟩
    · have := hu.map (Polynomial.mapEquiv e.symm).toRingHom
      simpa [s_p, Polynomial.map_map] using this
    · have h1 := congrArg (Polynomial.map e.symm.toRingHom) hab
      simp only [s_p, Polynomial.map_map, Polynomial.map_mul] at h1
      have hid : (e.symm.toRingHom.comp e.toRingHom) = RingHom.id M := by
        ext x; exact e.symm_apply_apply x
      rw [hid, Polynomial.map_id] at h1
      rcases hirr.isUnit_or_isUnit h1 with ha | hb
      · left; simpa [Polynomial.map_map] using ha.map (Polynomial.mapEquiv e).toRingHom
      · right; simpa [Polynomial.map_map] using hb.map (Polynomial.mapEquiv e).toRingHom
  have hs_p_monic : s_p.Monic := (minpoly.monic hα_int).map e.toRingHom
  have hs_p_root : Polynomial.aeval (α ^ p) s_p = 0 := by
    have hs_root : Polynomial.aeval α s = 0 := minpoly.aeval M α
    have hpow : (Polynomial.aeval α s) ^ p = 0 := by rw [hs_root, zero_pow hp.out.ne_zero]
    rw [← hpow]
    change Polynomial.eval₂ (algebraMap FpE E) (α ^ p) (s.map e.toRingHom) = _
    rw [Polynomial.eval₂_map]
    exact haeval_frob ((algebraMap FpE E).comp e.toRingHom) s α (fun r => by
      change φ r = (algebraMap M E r) ^ p
      simp [φ, frobenius_def, map_pow])
  have hαp_int : IsIntegral FpE (α ^ p) := ⟨s_p, hs_p_monic, hs_p_root⟩
  have hs_p_min : minpoly FpE (α ^ p) = s_p :=
    (minpoly.eq_of_irreducible_of_monic hs_p_irr hs_p_root hs_p_monic).symm
  let F1 : IntermediateField FpE E := IntermediateField.adjoin FpE {α ^ p}
  have hα_mem_F1 : α ∈ F1 := by
    rw [← hQ]
    have heq : (algebraMap M E).comp (frobenius M p) = (algebraMap FpE E).comp e.toRingHom := by
      ext r; rfl
    rw [heq, ← Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    refine F1.sum_mem fun i _ => F1.mul_mem ?_ ?_
    · exact F1.algebraMap_mem _
    · exact Subalgebra.pow_mem F1.toSubalgebra (IntermediateField.subset_adjoin FpE {α ^ p} rfl) i
  have hα_int_FpE : IsIntegral FpE α :=
    ⟨expand FpE p s_p, hs_p_monic.expand hp.out.pos, by
      rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact hs_p_root⟩
  let F2 : IntermediateField FpE E := IntermediateField.adjoin FpE {α}
  have hF12 : F1 = F2 := le_antisymm
    (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2
      (Subalgebra.pow_mem F2.toSubalgebra (IntermediateField.subset_adjoin FpE {α} rfl) p)))
    (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hα_mem_F1))
  have hdeg_eq : (minpoly FpE α).natDegree = s.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hα_int_FpE
    have h2 := IntermediateField.adjoin.finrank hαp_int
    change Module.finrank FpE F2 = (minpoly FpE α).natDegree at h1
    change Module.finrank FpE F1 = (minpoly FpE (α ^ p)).natDegree at h2
    rw [← hF12, h2, hs_p_min] at h1
    rw [← h1, Polynomial.natDegree_map]
  let t := minpoly FpE α
  let tM : Polynomial M := t.map ((frobenius M p).comp e.symm.toRingHom)
  have htM_monic : tM.Monic := (minpoly.monic hα_int_FpE).map _
  have htM_root : Polynomial.aeval α tM = 0 := by
    have h_hom : (algebraMap M E).comp ((frobenius M p).comp e.symm.toRingHom) = algebraMap FpE E := by
      ext ⟨y, x, rfl⟩
      have h1 : (⟨φ x, x, rfl⟩ : FpE) = e x := rfl
      change φ (e.symm (e x)) = φ x
      rw [e.symm_apply_apply]
    change Polynomial.eval₂ (algebraMap M E) α (t.map _) = 0
    rw [Polynomial.eval₂_map, h_hom]
    exact minpoly.aeval FpE α
  have hs_eq_tM : s = tM := by
    have hdvd : s ∣ tM := minpoly.dvd M α htM_root
    have hdeg : tM.natDegree = s.natDegree := by
      rw [Polynomial.natDegree_map, hdeg_eq]
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hα_int) htM_monic
      (Polynomial.associated_of_dvd_of_natDegree_le hdvd htM_monic.ne_zero hdeg.le)
  intro i
  rw [hs_eq_tM, Polynomial.coeff_map]
  exact ⟨e.symm (t.coeff i), rfl⟩

private lemma exists_pow_linear_combo_ratFunc_of_laurent {K : Type*} [Field K] (p : ℕ)
    [hp : Fact (Nat.Prime p)] [CharP K p] {D K₀ : ℕ}
    (m : Fin D → LaurentSeries K) (hm_ne : ∃ i, m i ≠ 0)
    (c : Fin D → Fin K₀ → RatFunc K)
    (hsum : ∀ k : Fin K₀, ∑ i : Fin D, m i ^ p * ratFuncToLaurent K (c i k) = 0) :
    ∃ l : Fin D → RatFunc K, (∃ i, l i ≠ 0) ∧
      ∀ k : Fin K₀, ∑ i : Fin D, l i ^ p * c i k = 0 := by
  classical
  have hCharL : CharP (RatFunc K) p := inferInstance
  have hCharPS : CharP (PowerSeries K) p := ⟨fun n => by
    rw [← map_natCast PowerSeries.C, ← map_zero PowerSeries.C, PowerSeries.C_injective.eq_iff]
    exact CharP.cast_eq_zero_iff K p n⟩
  -- 1. Clear denominators of m
  obtain ⟨dM, hdM⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (PowerSeries K)) (Finset.univ.image m)
  let a' : Fin D → PowerSeries K := fun i =>
    Classical.choose (hdM (m i) (Finset.mem_image_of_mem m (Finset.mem_univ i)))
  have ha' : ∀ i, algebraMap (PowerSeries K) (LaurentSeries K) (a' i) =
      algebraMap (PowerSeries K) (LaurentSeries K) (dM : PowerSeries K) * m i := fun i =>
    (Classical.choose_spec (hdM (m i) (Finset.mem_image_of_mem m (Finset.mem_univ i)))).trans
      (Algebra.smul_def (dM : PowerSeries K) (m i))
  have ha'_ne : ∃ i, a' i ≠ 0 := by
    rcases hm_ne with ⟨i, hi⟩
    refine ⟨i, fun h0 => ?_⟩
    have hmul : algebraMap (PowerSeries K) (LaurentSeries K) (dM : PowerSeries K) * m i = 0 := by
      rw [← ha' i, h0, map_zero]
    rcases mul_eq_zero.1 hmul with hd0 | hm0
    · rw [← map_zero (algebraMap (PowerSeries K) (LaurentSeries K)),
        (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).eq_iff] at hd0
      exact nonZeroDivisors.coe_ne_zero dM hd0
    · exact hi hm0
  -- 2. Clear denominators of c
  obtain ⟨dP, hdP⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Polynomial K)) (Finset.univ.image (fun ik : Fin D × Fin K₀ => c ik.1 ik.2))
  let P : Fin D → Fin K₀ → Polynomial K := fun i k =>
    Classical.choose (hdP (c i k) (Finset.mem_image_of_mem (fun ik : Fin D × Fin K₀ => c ik.1 ik.2) (Finset.mem_univ (i, k))))
  have hP : ∀ i k, algebraMap (Polynomial K) (RatFunc K) (P i k) =
      algebraMap (Polynomial K) (RatFunc K) (dP : Polynomial K) * c i k := fun i k =>
    (Classical.choose_spec (hdP (c i k) (Finset.mem_image_of_mem _ (Finset.mem_univ (i, k))))).trans
      (Algebra.smul_def (dP : Polynomial K) (c i k))
  have hdP_ne : algebraMap (Polynomial K) (RatFunc K) (dP : Polynomial K) ≠ 0 := by
    intro h0
    rw [← map_zero (algebraMap (Polynomial K) (RatFunc K)),
      (IsFractionRing.injective (Polynomial K) (RatFunc K)).eq_iff] at h0
    exact nonZeroDivisors.coe_ne_zero dP h0
  have hsum_PS : ∀ k : Fin K₀, ∑ i : Fin D, a' i ^ p * (P i k).toPowerSeries = 0 := by
    intro k
    apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    rw [map_zero, map_sum]
    have hmul : ∑ i : Fin D, algebraMap (PowerSeries K) (LaurentSeries K) (a' i ^ p * (P i k).toPowerSeries) =
        (algebraMap (PowerSeries K) (LaurentSeries K) (dM : PowerSeries K)) ^ p *
          ratFuncToLaurent K (algebraMap (Polynomial K) (RatFunc K) (dP : Polynomial K)) *
          ∑ i : Fin D, m i ^ p * ratFuncToLaurent K (c i k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, ha' i, ← ratFuncToLaurent_algebraMap, hP i k, map_mul, mul_pow]
      ring
    rw [hmul, hsum k, mul_zero]
  -- 3. Decompose P i k over an FpK-basis of the finite span of its coefficients
  let FpK : Subfield K := (frobenius K p).fieldRange
  let M_deg : ℕ := Finset.univ.sup (fun ik : Fin D × Fin K₀ => (P ik.1 ik.2).natDegree)
  let S : Finset K := Finset.univ.biUnion fun ik : Fin D × Fin K₀ =>
    (Finset.range (M_deg + 1)).image (fun d => (P ik.1 ik.2).coeff d)
  let W : Submodule FpK K := Submodule.span FpK (S : Set K)
  have : Module.Finite FpK W := Module.Finite.span_of_finite FpK S.finite_toSet
  let B := Module.finBasis FpK W
  have hS_mem : ∀ i k d, d ≤ M_deg → (P i k).coeff d ∈ W := fun i k d hd => by
    apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨(i, k), Finset.mem_univ _, Finset.mem_image.2 ⟨d, Finset.mem_range.2 (by omega), rfl⟩⟩
  let ι := Fin (Module.finrank FpK W)
  have h_ex : ∀ i k j d (hd : d ≤ M_deg), ∃ z : K, frobenius K p z =
      ((B.repr ⟨(P i k).coeff d, hS_mem i k d hd⟩ j : FpK) : K) := fun i k j d hd => by
    rcases (B.repr ⟨(P i k).coeff d, hS_mem i k d hd⟩ j).2 with ⟨z, hz⟩
    exact ⟨z, hz⟩
  let α_coeff : Fin D → Fin K₀ → ι → ℕ → K := fun i k j d =>
    if hd : d ≤ M_deg then Classical.choose (h_ex i k j d hd) else 0
  have hα_pow : ∀ i k j d (hd : d ≤ M_deg), (α_coeff i k j d) ^ p =
      ((B.repr ⟨(P i k).coeff d, hS_mem i k d hd⟩ j : FpK) : K) := fun i k j d hd => by
    simp only [α_coeff, dif_pos hd]
    rw [← frobenius_def]
    exact Classical.choose_spec (h_ex i k j d hd)
  let R : Fin D → Fin K₀ → ι → Fin p → Polynomial K := fun i k j s =>
    ∑ q ∈ Finset.range (M_deg + 1),
      Polynomial.C (α_coeff i k j (q * p + s.1)) * Polynomial.X ^ q
  have hP_decomp : ∀ i k, P i k = ∑ j : ι, ∑ s : Fin p,
      Polynomial.C (B j : K) * Polynomial.X ^ (s : ℕ) * (R i k j s) ^ p := by
    intro i k
    ext n
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ (j : ι) (s : Fin p),
        (Polynomial.C (B j : K) * Polynomial.X ^ (s : ℕ) * (R i k j s) ^ p).coeff n =
        if s.1 = n % p ∧ n / p < M_deg + 1 then
          (B j : K) * (α_coeff i k j n) ^ p
        else 0 := by
      intro j s
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hsn hs
      · rw [polynomial_coeff_pow_char p]
        have hdiv_add : n / p * p + n % p = n := Nat.div_add_mod' n p
        have hpm_iff : ∀ (hpm : p ∣ n - s.1), s.1 = n % p ∧ (n - s.1) / p = n / p := by
          rintro ⟨q, hq⟩
          have hn_eq : n = p * q + s.1 := by rw [← hq, Nat.sub_add_cancel hsn]
          have hs_eq : n % p = s.1 := by
            conv_lhs => rw [hn_eq, mul_comm p q]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2]
          have hq_eq : n / p = q := by
            conv_lhs => rw [hn_eq]
            rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt s.2, add_zero]
          rw [hq, Nat.mul_div_cancel_left _ hp.out.pos]
          exact ⟨hs_eq.symm, hq_eq.symm⟩
        split_ifs with hpm
        · obtain ⟨hs_eq, hdiv_eq⟩ := hpm_iff hpm
          rw [hdiv_eq]
          simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          have hlt : n / p < M_deg + 1 := hs.2
          rw [Finset.sum_eq_single (n / p)]
          · have hmul_add : n / p * p + s.1 = n := by rw [hs_eq, hdiv_add]
            simp [hmul_add]
          · intro q _ hqn; simp [hqn.symm]
          · intro hmem; exact absurd (Finset.mem_range.2 hlt) hmem
        · exfalso
          apply hpm
          refine ⟨n / p, ?_⟩
          rw [mul_comm p (n / p), hs.1]
          omega
      · rw [polynomial_coeff_pow_char p]
        split_ifs with hpm
        · have hn_eq : ∃ q, n = p * q + s.1 ∧ (n - s.1) / p = q := by
            rcases hpm with ⟨q, hq⟩
            refine ⟨q, by rw [← hq, Nat.sub_add_cancel hsn], ?_⟩
            rw [hq, Nat.mul_div_cancel_left _ hp.out.pos]
          rcases hn_eq with ⟨q, hn_eq, hdiv_eq⟩
          have hs_eq : s.1 = n % p := by
            conv_rhs => rw [hn_eq, mul_comm p q]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2]
          have hq_eq : q = n / p := by
            conv_rhs => rw [hn_eq]
            rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt s.2, add_zero]
          have hge : ¬ (n / p < M_deg + 1) := fun h => hs ⟨hs_eq, h⟩
          rw [hdiv_eq, hq_eq]
          simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_zero]
          · rw [zero_pow hp.out.ne_zero, mul_zero]
          · intro q' hq'
            rw [Finset.mem_range] at hq'
            have hne : q' ≠ n / p := fun h => hge (h ▸ hq')
            rw [if_neg (by simpa using hne.symm)]
        · simp
      · exfalso
        have : s.1 < p := s.2
        have : n / p = 0 := Nat.div_eq_of_lt (by omega)
        have : n % p = n := Nat.mod_eq_of_lt (by omega)
        omega
      · simp
    simp_rw [Polynomial.finsetSum_coeff, hterm]
    by_cases hn : n ≤ M_deg
    · have hn_div : n / p < M_deg + 1 := Nat.lt_succ_of_le ((Nat.div_le_self n p).trans hn)
      let s₀ : Fin p := ⟨n % p, Nat.mod_lt n hp.out.pos⟩
      have hs₀ : ∀ j : ι, ∑ s : Fin p, (if s.1 = n % p ∧ n / p < M_deg + 1 then
          (B j : K) * (α_coeff i k j n) ^ p else 0) =
          (B j : K) * (α_coeff i k j n) ^ p := fun j => by
        rw [Finset.sum_eq_single s₀]
        · rw [if_pos ⟨rfl, hn_div⟩]
        · intro s _ hs; rw [if_neg]; rintro ⟨h1, _⟩; exact hs (Fin.ext h1)
        · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
      simp_rw [hs₀, hα_pow i k _ n hn]
      have hrepr := B.sum_repr ⟨(P i k).coeff n, hS_mem i k n hn⟩
      have hval := congrArg (fun x : W => (x : K)) hrepr
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      dsimp only at hval
      have hsmul : ∀ (r : FpK) (x : W), ((r • x : W) : K) = (x : K) * (r : K) :=
        fun r x => mul_comm (r : K) (x : K)
      conv_lhs => rw [← hval]
      exact Finset.sum_congr rfl fun j _ => hsmul _ _
    · have hle_deg : (P i k).natDegree ≤ M_deg :=
        Finset.le_sup (f := fun ik : Fin D × Fin K₀ => (P ik.1 ik.2).natDegree) (Finset.mem_univ (i, k))
      have hcoeff0 : (P i k).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hα0 : ∀ j, α_coeff i k j n = 0 := fun j => by simp [α_coeff, hn]
      simp [hcoeff0, hα0, zero_pow hp.out.ne_zero]
  -- 4. Substitute into hsum_PS and extract coefficients
  let U : Fin K₀ → ι → Fin p → PowerSeries K := fun k j s =>
    ∑ i : Fin D, a' i * (R i k j s).toPowerSeries
  have hU_zero : ∀ k j s, U k j s = 0 := by
    intro k j s
    ext q
    rw [map_zero]
    have hcoeff_sum : PowerSeries.coeff (q * p + s.1)
        (∑ i : Fin D, a' i ^ p * (P i k).toPowerSeries) = 0 := by
      rw [hsum_PS k, map_zero]
    have hdecomp_PS : (∑ i : Fin D, a' i ^ p * (P i k).toPowerSeries) =
        ∑ j' : ι, ∑ s' : Fin p, PowerSeries.C (B j' : K) * PowerSeries.X ^ (s' : ℕ) * (U k j' s') ^ p := by
      have hP_PS : ∀ i, (P i k).toPowerSeries = ∑ j' : ι, ∑ s' : Fin p,
          PowerSeries.C (B j' : K) * PowerSeries.X ^ (s' : ℕ) * ((R i k j' s').toPowerSeries) ^ p := by
        intro i
        have h1 : (P i k).toPowerSeries = Polynomial.coeToPowerSeries.ringHom (P i k) := rfl
        rw [h1, hP_decomp i k]
        simp only [map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun s' _ => ?_
        have hC : Polynomial.coeToPowerSeries.ringHom (Polynomial.C (B j' : K)) =
            PowerSeries.C (B j' : K) := Polynomial.coe_C _
        have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial K) =
            PowerSeries.X := Polynomial.coe_X
        rw [hC, hX]
        rfl
      calc ∑ i : Fin D, a' i ^ p * (P i k).toPowerSeries
          = ∑ i : Fin D, ∑ j' : ι, ∑ s' : Fin p,
              PowerSeries.C (B j' : K) * PowerSeries.X ^ (s' : ℕ) *
                (a' i * (R i k j' s').toPowerSeries) ^ p := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hP_PS i, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [mul_pow, mul_left_comm]
        _ = ∑ j' : ι, ∑ s' : Fin p, PowerSeries.C (B j' : K) * PowerSeries.X ^ (s' : ℕ) * (U k j' s') ^ p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => ?_
            dsimp only [U]
            rw [sum_pow_char, Finset.mul_sum]
    rw [hdecomp_PS, map_sum] at hcoeff_sum
    have hinner : ∀ (j' : ι) (s' : Fin p),
        PowerSeries.coeff (q * p + s.1)
          (PowerSeries.C (B j' : K) * PowerSeries.X ^ (s' : ℕ) * (U k j' s') ^ p) =
        if s' = s then (B j' : K) * (PowerSeries.coeff q (U k j' s)) ^ p else 0 := by
      intro j' s'
      by_cases hs' : s' = s
      · rw [hs', if_pos rfl, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          if_pos (by omega)]
        have hdvd : p ∣ q * p + s.1 - s.1 := ⟨q, by rw [Nat.add_sub_cancel, mul_comm]⟩
        rw [powerSeries_coeff_pow_char p, if_pos hdvd, Nat.add_sub_cancel,
          Nat.mul_div_cancel _ hp.out.pos]
      · rw [if_neg hs', mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · rw [powerSeries_coeff_pow_char p]
          split_ifs with hpm
          · exfalso
            apply hs'
            ext
            rcases le_total s'.1 s.1 with hle_s | hle_s
            · have hdiff : q * p + s.1 - s'.1 = q * p + (s.1 - s'.1) := by omega
              rw [hdiff] at hpm
              have hdvd_s : p ∣ s.1 - s'.1 := (Nat.dvd_add_right ⟨q, by ring⟩).1 hpm
              have hlt_s : s.1 - s'.1 < p := by omega
              have h0 := Nat.eq_zero_of_dvd_of_lt hdvd_s hlt_s
              omega
            · have hq_pos : 1 ≤ q := by
                by_contra hq0
                have : q = 0 := by omega
                subst this
                have : s.1 < s'.1 := Nat.lt_of_le_of_ne hle_s (fun h => hs' (Fin.ext h.symm))
                omega
              have hdiff : q * p + s.1 - s'.1 = (q - 1) * p + (p + s.1 - s'.1) := by
                have : q * p = (q - 1) * p + p := by
                  conv_lhs => rw [← Nat.sub_add_cancel hq_pos, Nat.add_mul, one_mul]
                omega
              rw [hdiff] at hpm
              have hdvd_s : p ∣ p + s.1 - s'.1 := (Nat.dvd_add_right ⟨q - 1, by ring⟩).1 hpm
              have hlt_s : p + s.1 - s'.1 < p := by
                have : s.1 < s'.1 := Nat.lt_of_le_of_ne hle_s (fun h => hs' (Fin.ext h.symm))
                omega
              have h0 := Nat.eq_zero_of_dvd_of_lt hdvd_s hlt_s
              have : s.1 < s'.1 := Nat.lt_of_le_of_ne hle_s (fun h => hs' (Fin.ext h.symm))
              omega
          · rw [mul_zero]
        · rw [mul_zero]
    simp_rw [map_sum, hinner, Finset.sum_ite_eq', Finset.mem_univ, if_pos] at hcoeff_sum
    have hlin : LinearIndependent FpK (fun j' : ι => ((B j' : W) : K)) := by
      have h1 := B.linearIndependent
      exact h1.map' W.subtype (Submodule.ker_subtype W)
    have hcoeff_mem : ∀ j' : ι, ((PowerSeries.coeff q (U k j' s)) ^ p) ∈ FpK := fun j' =>
      ⟨PowerSeries.coeff q (U k j' s), frobenius_def _ _⟩
    have hsmul : ∀ (r : FpK) (x : K), r • x = (r : K) * x := fun _ _ => rfl
    have hlin_sum : ∑ j' : ι, (⟨(PowerSeries.coeff q (U k j' s)) ^ p, hcoeff_mem j'⟩ : FpK) •
        ((B j' : W) : K) = 0 := by
      rw [← hcoeff_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [hsmul]
      exact mul_comm _ _
    have hzero := (linearIndependent_iff'.1 hlin) Finset.univ _ hlin_sum j (Finset.mem_univ j)
    have hpow0 : (PowerSeries.coeff q (U k j s)) ^ p = 0 := congrArg Subtype.val hzero
    exact eq_zero_of_pow_eq_zero hpow0
  -- 5. Linear algebra over L = RatFunc K using Matrix left inverse
  let A : Matrix (Fin K₀ × ι × Fin p) (Fin D) (RatFunc K) :=
    Matrix.of fun ⟨k, j, s⟩ i => algebraMap (Polynomial K) (RatFunc K) (R i k j s)
  let v : Fin D → LaurentSeries K := fun i =>
    algebraMap (PowerSeries K) (LaurentSeries K) (a' i)
  have hv_ne : v ≠ 0 := by
    rcases ha'_ne with ⟨i, hi⟩
    intro h0
    have := congrFun h0 i
    exact hi ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) (by simpa [v] using this))
  have hAv : (A.map (ratFuncToLaurent K)).mulVec v = 0 := by
    funext ⟨k, j, s⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply,
      ratFuncToLaurent_algebraMap, v, Pi.zero_apply]
    simp_rw [← map_mul, ← map_sum]
    have hsum0 : ∑ i : Fin D, (R i k j s).toPowerSeries * a' i = 0 := by
      rw [← hU_zero k j s]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum0, map_zero]
  have hker : ∃ l : Fin D → RatFunc K, l ≠ 0 ∧ A.mulVec l = 0 := by
    by_contra! hno
    have hinj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro l hl
      by_contra hl0
      exact hno l hl0 (by simpa [Matrix.mulVecLin_apply] using hl)
    obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
    let Bmat := LinearMap.toMatrix' g
    have hBA : Bmat * A = 1 := by
      ext i j
      have h1 : (Bmat * A) i j = (Bmat.mulVec (fun r => A r j)) i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have h2 : Bmat.mulVec (fun r => A r j) = g (A.mulVecLin (Pi.single j 1)) := by
        rw [LinearMap.toMatrix'_mulVec, Matrix.mulVecLin_apply, Matrix.mulVec_single]
        simp only [Matrix.col, MulOpposite.op_one, one_smul]
        rfl
      have h3 : g (A.mulVecLin (Pi.single j 1)) = Pi.single j 1 := by
        exact congrArg (fun f => f (Pi.single j 1)) hg
      rw [h1, h2, h3, Pi.single_apply, Matrix.one_apply, eq_comm]
    have hBA_M : (Bmat.map (ratFuncToLaurent K)) * (A.map (ratFuncToLaurent K)) = 1 := by
      have := congrArg (Matrix.map · (ratFuncToLaurent K)) hBA
      simpa [Matrix.map_mul, Matrix.map_one] using this
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin D) (Fin D) (LaurentSeries K)).mulVec v := (Matrix.one_mulVec v).symm
        _ = ((Bmat.map (ratFuncToLaurent K)) * (A.map (ratFuncToLaurent K))).mulVec v := by rw [hBA_M]
        _ = (Bmat.map (ratFuncToLaurent K)).mulVec ((A.map (ratFuncToLaurent K)).mulVec v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hAv, Matrix.mulVec_zero]
    exact hv_ne hv0
  rcases hker with ⟨l, hl0, hAl⟩
  refine ⟨l, Function.ne_iff.1 hl0, fun k => ?_⟩
  apply mul_left_cancel₀ hdP_ne
  rw [mul_zero, Finset.mul_sum]
  have h1 : ∑ i : Fin D, algebraMap (Polynomial K) (RatFunc K) (dP : Polynomial K) * (l i ^ p * c i k) =
      ∑ i : Fin D, l i ^ p * algebraMap (Polynomial K) (RatFunc K) (P i k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i k]
    ring
  rw [h1]
  have h2 : ∑ i : Fin D, l i ^ p * algebraMap (Polynomial K) (RatFunc K) (P i k) =
      ∑ j : ι, ∑ s : Fin p,
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (B j : K) * Polynomial.X ^ (s : ℕ)) *
        (∑ i : Fin D, l i * algebraMap (Polynomial K) (RatFunc K) (R i k j s)) ^ p := by
    have hP_L : ∀ i, algebraMap (Polynomial K) (RatFunc K) (P i k) =
        ∑ j : ι, ∑ s : Fin p,
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (B j : K) * Polynomial.X ^ (s : ℕ)) *
          (algebraMap (Polynomial K) (RatFunc K) (R i k j s)) ^ p := fun i => by
      conv_lhs => rw [hP_decomp i k]
      simp only [map_sum, map_mul, map_pow]
    simp_rw [hP_L, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    ring
  rw [h2]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
  have hrow := congrFun hAl (k, j, s)
  simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hrow
  have hrow' : ∑ i : Fin D, l i * algebraMap (Polynomial K) (RatFunc K) (R i k j s) = 0 := by
    rw [← hrow]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hrow', zero_pow hp.out.ne_zero, mul_zero]

private lemma natDegree_expand_eq {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (hm : 0 < m) (f : Polynomial R) :
    (expand R m f).natDegree = f.natDegree * m := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [Polynomial.coeff_expand hm]
      split_ifs with hmn
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rcases hmn with ⟨q, rfl⟩
        rw [mul_comm m q, Nat.mul_div_cancel _ hm]
        nlinarith
      · rfl
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_expand hm, if_pos ⟨f.natDegree, by ring⟩,
        Nat.mul_div_cancel _ hm]
      exact Polynomial.leadingCoeff_ne_zero.2 hf0

private lemma isUnit_of_isUnit_expand {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {a : Polynomial F} (ha : IsUnit (expand F m a)) : IsUnit a := by
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at ha
    exact not_isUnit_zero ha
  have hdeg0 : (expand F m a).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit ha
  rw [natDegree_expand_eq hm a] at hdeg0
  have ha_deg : a.natDegree = 0 := (mul_eq_zero.1 hdeg0).resolve_right hm.ne'
  have hc0 : a.coeff 0 ≠ 0 := fun h =>
    ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, h, map_zero])
  rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
  exact (isUnit_iff_ne_zero.2 hc0).map Polynomial.C

private lemma irreducible_of_irreducible_expand {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {a : Polynomial F} (hirr : Irreducible (expand F m a)) : Irreducible a := by
  refine ⟨fun hu => hirr.not_isUnit (hu.map (expand F m).toRingHom), fun {x y} hxy => ?_⟩
  have hmul : expand F m a = expand F m x * expand F m y := by rw [hxy, map_mul]
  rcases hirr.isUnit_or_isUnit hmul with hx | hy
  · exact Or.inl (isUnit_of_isUnit_expand hm hx)
  · exact Or.inr (isUnit_of_isUnit_expand hm hy)

private lemma squarefree_map_of_irreducible_ratFunc {K : Type*} [Field K]
    {q : Polynomial (RatFunc K)} (hq : Irreducible q) :
    Squarefree (q.map (ratFuncToLaurent K)) := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp_prime | rfl
  · have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have hCharL : CharP (RatFunc K) p := inferInstance
    have hCharM : CharP (LaurentSeries K) p := ⟨fun n => by
      have h0 : (n : LaurentSeries K) = ratFuncToLaurent K (n : RatFunc K) := (map_natCast _ _).symm
      rw [h0, ← map_zero (ratFuncToLaurent K), (ratFuncToLaurent K).injective.eq_iff]
      exact CharP.cast_eq_zero_iff (RatFunc K) p n⟩
    obtain ⟨n, g, hg_sep, hqg⟩ := Polynomial.exists_separable_of_irreducible p hq hp_prime.ne_zero
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, expand_one] at hqg
      rw [← hqg]
      exact ((Polynomial.separable_map _).2 hg_sep).squarefree
    · by_contra hnsq
      have hM_ne : q.map (ratFuncToLaurent K) ≠ 0 :=
        Polynomial.map_ne_zero hq.ne_zero
      obtain ⟨u, hu_irr, hu_dvd⟩ : ∃ u : Polynomial (LaurentSeries K),
          Irreducible u ∧ u * u ∣ q.map (ratFuncToLaurent K) := by
        rw [Squarefree] at hnsq
        push Not at hnsq
        rcases hnsq with ⟨x, hx_dvd, hx_nu⟩
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_mul, zero_dvd_iff] at hx_dvd
          exact hM_ne hx_dvd
        obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hx_nu hx0
        exact ⟨u, hu_irr, (mul_dvd_mul hu_dvd hu_dvd).trans hx_dvd⟩
      obtain ⟨k, u₀, hu₀_sep, hu_eq⟩ := Polynomial.exists_separable_of_irreducible p hu_irr hp_prime.ne_zero
      have hu₀_irr : Irreducible u₀ :=
        irreducible_of_irreducible_expand (pow_pos hp_prime.pos k) (hu_eq.symm ▸ hu_irr)
      by_cases hkn : n ≤ k
      · have hdvd1 : expand (LaurentSeries K) (p ^ n) ((expand (LaurentSeries K) (p ^ (k - n)) u₀) ^ 2) ∣
            expand (LaurentSeries K) (p ^ n) (g.map (ratFuncToLaurent K)) := by
          rw [map_pow, ← Polynomial.expand_mul, ← pow_add, Nat.add_sub_of_le hkn, hu_eq, sq]
          rw [← hqg, Polynomial.map_expand] at hu_dvd
          exact hu_dvd
        have hdvd2 : (expand (LaurentSeries K) (p ^ (k - n)) u₀) ^ 2 ∣ g.map (ratFuncToLaurent K) :=
          dvd_of_expand_dvd_expand (pow_pos hp_prime.pos n) hdvd1
        have hgsq : Squarefree (g.map (ratFuncToLaurent K)) :=
          ((Polynomial.separable_map _).2 hg_sep).squarefree
        have hunit := hgsq (expand (LaurentSeries K) (p ^ (k - n)) u₀) (by rwa [← sq])
        have hu_unit : IsUnit u := by
          rw [← hu_eq]
          exact (isUnit_of_isUnit_expand (pow_pos hp_prime.pos (k - n)) hunit).map
            ((expand (LaurentSeries K) (p ^ k) :
              Polynomial (LaurentSeries K) →+* Polynomial (LaurentSeries K)))
        exact hu_irr.not_isUnit hu_unit
      · have hmk : 1 ≤ n - k := by omega
        have hu₀_dvd : u₀ ∣ expand (LaurentSeries K) (p ^ (n - k)) (g.map (ratFuncToLaurent K)) := by
          have hdvd1 : expand (LaurentSeries K) (p ^ k) u₀ ∣
              expand (LaurentSeries K) (p ^ k)
                (expand (LaurentSeries K) (p ^ (n - k)) (g.map (ratFuncToLaurent K))) := by
            rw [← Polynomial.expand_mul, ← pow_add, Nat.add_sub_of_le (le_of_not_ge hkn), hu_eq]
            rw [← hqg, Polynomial.map_expand] at hu_dvd
            exact (dvd_mul_left _ _).trans hu_dvd
          exact dvd_of_expand_dvd_expand (pow_pos hp_prime.pos k) hdvd1
        obtain ⟨s, hs_dvd, hs_deg, hs_frob⟩ :=
          exists_mem_frobenius_dvd_of_separable_dvd_expand p hu₀_irr hu₀_sep hmk hu₀_dvd
        rcases hs_dvd with ⟨t, ht⟩
        let s₀ : Polynomial (LaurentSeries K) :=
          ∑ i ∈ Finset.range (s.natDegree + 1),
            Polynomial.C (Classical.choose (hs_frob i)) * Polynomial.X ^ i
        have hs₀_pow : s₀ ^ p = expand (LaurentSeries K) p s := by
          rw [polynomial_pow_char_eq_expand p s₀]
          congr 1
          refine Polynomial.ext fun i => ?_
          rw [Polynomial.coeff_map]
          simp only [s₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          by_cases hi : i < s.natDegree + 1
          · rw [Finset.sum_eq_single i]
            · simp only [ite_true]; exact Classical.choose_spec (hs_frob i)
            · intro b _ hbi; simp [hbi.symm]
            · intro hmem; exact absurd (Finset.mem_range.2 hi) hmem
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
            · rw [map_zero]
            · intro b hb
              rw [Finset.mem_range] at hb
              have hne : i ≠ b := by omega
              simp [hne]
        let w : Polynomial (LaurentSeries K) := s₀ * expand (LaurentSeries K) p t
        let f₁ : Polynomial (RatFunc K) := expand (RatFunc K) p g
        have hf₁_irr : Irreducible f₁ := by
          have hqf₁ : expand (RatFunc K) (p ^ (n - 1)) f₁ = q := by
            rw [← hqg, ← Polynomial.expand_mul, ← pow_succ, Nat.sub_add_cancel hn]
          exact irreducible_of_irreducible_expand (pow_pos hp_prime.pos (n - 1)) (hqf₁.symm ▸ hq)
        have hgm0 : g.map (ratFuncToLaurent K) ≠ 0 :=
          Polynomial.map_ne_zero hg_sep.ne_zero
        have hs0 : s ≠ 0 := fun h0 => hgm0 (by rw [ht, h0, zero_mul])
        have ht0 : t ≠ 0 := fun h0 => hgm0 (by rw [ht, h0, mul_zero])
        have hs₀0 : s₀ ≠ 0 := fun h0 => by
          have h1 : expand (LaurentSeries K) p s = 0 := by
            rw [← hs₀_pow, h0, zero_pow hp_prime.ne_zero]
          exact (Polynomial.expand_ne_zero hp_prime.pos).2 hs0 h1
        have hw_ne : w ≠ 0 :=
          mul_ne_zero hs₀0 ((Polynomial.expand_ne_zero hp_prime.pos).2 ht0)
        have hw_deg : w.natDegree < (f₁.map (ratFuncToLaurent K)).natDegree := by
          have hs₀_deg : s₀.natDegree ≤ s.natDegree := by
            refine (Polynomial.natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun i hi => ?_⟩
            rw [Finset.mem_range] at hi
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
          have hw_le : w.natDegree ≤ s.natDegree + t.natDegree * p := by
            refine (Polynomial.natDegree_mul_le).trans ?_
            rw [natDegree_expand_eq hp_prime.pos t]
            omega
          have hf₁_deg : (f₁.map (ratFuncToLaurent K)).natDegree = (s.natDegree + t.natDegree) * p := by
            rw [Polynomial.natDegree_map_eq_of_injective (ratFuncToLaurent K).injective,
              natDegree_expand_eq hp_prime.pos g,
              ← Polynomial.natDegree_map_eq_of_injective (ratFuncToLaurent K).injective (p := g),
              ht, Polynomial.natDegree_mul hs0 ht0]
          have hds_lt : s.natDegree < s.natDegree * p := by
            have : 1 * s.natDegree < p * s.natDegree :=
              Nat.mul_lt_mul_of_pos_right hp_prime.one_lt hs_deg
            linarith
          have hmul_eq : (s.natDegree + t.natDegree) * p = s.natDegree * p + t.natDegree * p :=
            Nat.add_mul s.natDegree t.natDegree p
          rw [hf₁_deg, hmul_eq]
          omega
        have hdiv : f₁.map (ratFuncToLaurent K) ∣ w ^ p := by
          rw [Polynomial.map_expand, ht, map_mul, mul_pow, hs₀_pow]
          have htp : expand (LaurentSeries K) p t * (expand (LaurentSeries K) p t) ^ (p - 1) =
              (expand (LaurentSeries K) p t) ^ p := by
            rw [← pow_succ', Nat.sub_add_cancel hp_prime.pos]
          refine ⟨(expand (LaurentSeries K) p t) ^ (p - 1), ?_⟩
          rw [mul_assoc, htp]
        let D := f₁.natDegree
        have hD_pos : 0 < D := hf₁_irr.natDegree_pos
        let quot : Fin D → Polynomial (RatFunc K) := fun i => (Polynomial.X ^ (i.1 * p)) / f₁
        let rem : Fin D → Polynomial (RatFunc K) := fun i => (Polynomial.X ^ (i.1 * p)) % f₁
        have hdiv_mod : ∀ i : Fin D, Polynomial.X ^ (i.1 * p) = f₁ * quot i + rem i := fun i =>
          (EuclideanDomain.div_add_mod (Polynomial.X ^ (i.1 * p)) f₁).symm
        have hrem_deg : ∀ i : Fin D, (rem i).natDegree < D := fun i => by
          by_cases hr0 : rem i = 0
          · simpa [hr0] using hD_pos
          · have hlt := Polynomial.degree_mod_lt (Polynomial.X ^ (i.1 * p)) hf₁_irr.ne_zero
            have hdeg : (rem i).degree < (D : WithBot ℕ) :=
              hlt.trans_eq (Polynomial.degree_eq_natDegree hf₁_irr.ne_zero)
            exact (Polynomial.natDegree_lt_iff_degree_lt hr0).2 hdeg
        let c : Fin D → Fin D → RatFunc K := fun i k => (rem i).coeff k.1
        have hm_sum : ∀ k : Fin D,
            ∑ i : Fin D, w.coeff i.1 ^ p * ratFuncToLaurent K (c i k) = 0 := by
          have hw_sum : w = ∑ i : Fin D, Polynomial.C (w.coeff i.1) * Polynomial.X ^ i.1 := by
            rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (w.coeff i) * Polynomial.X ^ i) D]
            have hsum := Polynomial.as_sum_range' w D ?_
            · simp only [← Polynomial.C_mul_X_pow_eq_monomial] at hsum
              exact hsum
            · rwa [Polynomial.natDegree_map_eq_of_injective (ratFuncToLaurent K).injective] at hw_deg
          have hw_pow : w ^ p = ∑ i : Fin D,
              Polynomial.C (w.coeff i.1 ^ p) * Polynomial.X ^ (i.1 * p) := by
            conv_lhs => rw [hw_sum, sum_pow_char]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i.1 p]
          have hrem_sum_dvd : f₁.map (ratFuncToLaurent K) ∣
              ∑ i : Fin D, Polynomial.C (w.coeff i.1 ^ p) *
                (rem i).map (ratFuncToLaurent K) := by
            have hdecomp : w ^ p = f₁.map (ratFuncToLaurent K) *
                (∑ i : Fin D, Polynomial.C (w.coeff i.1 ^ p) * (quot i).map (ratFuncToLaurent K)) +
                ∑ i : Fin D, Polynomial.C (w.coeff i.1 ^ p) * (rem i).map (ratFuncToLaurent K) := by
              rw [hw_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hmap := congrArg (Polynomial.map (ratFuncToLaurent K)) (hdiv_mod i)
              simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hmap
              rw [hmap]
              ring
            exact (dvd_add_right (dvd_mul_right _ _)).1 (hdecomp ▸ hdiv)
          have hrem_sum_deg : (∑ i : Fin D, Polynomial.C (w.coeff i.1 ^ p) *
              (rem i).map (ratFuncToLaurent K)).natDegree <
              (f₁.map (ratFuncToLaurent K)).natDegree := by
            rw [Polynomial.natDegree_map_eq_of_injective (ratFuncToLaurent K).injective]
            refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
            rw [Finset.fold_max_lt]
            refine ⟨hD_pos, fun i _ => ?_⟩
            refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
            exact (Polynomial.natDegree_map_le).trans_lt (hrem_deg i)
          have hrem_sum_zero : ∑ i : Fin D, Polynomial.C (w.coeff i.1 ^ p) *
              (rem i).map (ratFuncToLaurent K) = 0 :=
            Polynomial.eq_zero_of_dvd_of_natDegree_lt hrem_sum_dvd hrem_sum_deg
          intro k
          have hk := congrArg (fun p : Polynomial (LaurentSeries K) => p.coeff k.1) hrem_sum_zero
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_map, Polynomial.coeff_zero] at hk
          exact hk
        obtain ⟨l, hl_ne, hl_sum⟩ := exists_pow_linear_combo_ratFunc_of_laurent p
          (fun i => w.coeff i.1) (by
            have hw_lt : w.natDegree < D := by
              rwa [Polynomial.natDegree_map_eq_of_injective (ratFuncToLaurent K).injective] at hw_deg
            exact ⟨⟨w.natDegree, hw_lt⟩, Polynomial.leadingCoeff_ne_zero.2 hw_ne⟩)
          c hm_sum
        let v : Polynomial (RatFunc K) := ∑ i : Fin D, Polynomial.C (l i) * Polynomial.X ^ i.1
        have hv_ne : v ≠ 0 := by
          rcases hl_ne with ⟨i, hi⟩
          intro h0
          have hcoeff := congrArg (fun p : Polynomial (RatFunc K) => p.coeff i.1) h0
          simp only [v, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
          rw [Finset.sum_eq_single i] at hcoeff
          · simp [hi] at hcoeff
          · intro b _ hbi; simp [Fin.val_ne_of_ne hbi.symm]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        have hv_deg : v.natDegree < D := by
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          exact ⟨hD_pos, fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.2⟩
        have hfv_dvd : f₁ ∣ v ^ p := by
          have hv_pow : v ^ p = ∑ i : Fin D, Polynomial.C (l i ^ p) * Polynomial.X ^ (i.1 * p) := by
            conv_lhs => rw [show v = ∑ i : Fin D, Polynomial.C (l i) * Polynomial.X ^ i.1 from rfl, sum_pow_char]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i.1 p]
          have hrem_v_zero : ∑ i : Fin D, Polynomial.C (l i ^ p) * rem i = 0 := by
            ext k
            rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
            simp only [Polynomial.coeff_C_mul]
            by_cases hk : k < D
            · exact hl_sum ⟨k, hk⟩
            · exact Finset.sum_eq_zero fun i _ => by
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hrem_deg i; omega), mul_zero]
          refine ⟨∑ i : Fin D, Polynomial.C (l i ^ p) * quot i, ?_⟩
          rw [hv_pow, Finset.mul_sum]
          conv_lhs =>
            arg 2; ext i
            rw [hdiv_mod i, mul_add]
          rw [Finset.sum_add_distrib, hrem_v_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hfv_dvd1 : f₁ ∣ v := hf₁_irr.prime.dvd_of_dvd_pow hfv_dvd
        have hdeg_le := Polynomial.natDegree_le_of_dvd hfv_dvd1 hv_ne
        omega
  · have : CharZero K := CharP.charP_to_charZero K
    have : CharZero (RatFunc K) := inferInstance
    exact ((Polynomial.separable_map _).2 hq.separable).squarefree

private lemma squarefree_map_of_squarefree_ratFunc {K : Type*} [Field K]
    {f : Polynomial (RatFunc K)} (hsq : Squarefree f) :
    Squarefree (f.map (ratFuncToLaurent K)) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases huf : IsUnit f
    · exact (huf.map (Polynomial.mapRingHom (ratFuncToLaurent K))).squarefree
    · obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor huf hsq.ne_zero
      rcases hq_dvd with ⟨g, rfl⟩
      have hrel : IsRelPrime q g := (squarefree_mul_iff.1 hsq).1
      have hgsq : Squarefree g := hsq.of_mul_right
      have hqsq : Squarefree (q.map (ratFuncToLaurent K)) := squarefree_map_of_irreducible_ratFunc hq_irr
      have hq_deg : 1 ≤ q.natDegree := hq_irr.natDegree_pos
      have hg_ne : g ≠ 0 := hgsq.ne_zero
      have hg_deg : g.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hq_irr.ne_zero hg_ne]
        omega
      have hgsq_M : Squarefree (g.map (ratFuncToLaurent K)) := ih g.natDegree hg_deg hgsq rfl
      have hcop : IsCoprime q g := hrel.isCoprime
      have hcop_M : IsCoprime (q.map (ratFuncToLaurent K)) (g.map (ratFuncToLaurent K)) :=
        hcop.map (Polynomial.mapRingHom (ratFuncToLaurent K))
      rw [Polynomial.map_mul]
      exact squarefree_mul_iff.2 ⟨hcop_M.isRelPrime, hqsq, hgsq_M⟩

theorem OMA.solution : type_of% @OMA.S_mo_287713.main := by
  classical
  intro K _ g hg
  have hdecomp : g = Polynomial.C g.content * g.primPart := g.eq_C_content_mul_primPart
  have hg_cont_sq : Squarefree g.content := by
    have hC_sq : Squarefree (Polynomial.C g.content) :=
      Squarefree.of_mul_left (by rwa [← hdecomp])
    intro x hx
    have hCx : IsUnit (Polynomial.C x) :=
      hC_sq (Polynomial.C x) (by
        rcases hx with ⟨z, hz⟩
        exact ⟨Polynomial.C z, by rw [hz, Polynomial.C_mul, Polynomial.C_mul]⟩)
    exact (Polynomial.isUnit_C (x := x)).1 hCx
  have hg_prim_sq : Squarefree g.primPart :=
    Squarefree.of_mul_right (by rwa [← hdecomp])
  have hcont_PS : Squarefree g.content.toPowerSeries :=
    squarefree_toPowerSeries_of_squarefree hg_cont_sq
  have hC_cont_PS : Squarefree (Polynomial.C g.content.toPowerSeries) := by
    intro y hy
    have hdeg0 : y.natDegree = 0 := by
      have hc0 : g.content.toPowerSeries ≠ 0 := hcont_PS.ne_zero
      have hdvd : y ∣ Polynomial.C g.content.toPowerSeries := (dvd_mul_right _ _).trans hy
      have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.2 hc0)
      rw [Polynomial.natDegree_C] at hle
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hy ⊢
    have h1 : y.coeff 0 * y.coeff 0 ∣ g.content.toPowerSeries := by
      rcases hy with ⟨z, hz⟩
      have h0 := congrArg (fun p : Polynomial (PowerSeries K) => p.coeff 0) hz
      simp only [← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero] at h0
      exact ⟨z.coeff 0, h0⟩
    exact (hcont_PS _ h1).map Polynomial.C
  have hprim_PS : (g.primPart.map Polynomial.coeToPowerSeries.ringHom).IsPrimitive :=
    isPrimitive_map_toPowerSeries g.isPrimitive_primPart
  have hprim_rat : Squarefree (g.primPart.map (algebraMap (Polynomial K) (RatFunc K))) :=
    squarefree_map_fraction_of_isPrimitive g.isPrimitive_primPart hg_prim_sq
  have hprim_laur : Squarefree ((g.primPart.map Polynomial.coeToPowerSeries.ringHom).map
      (algebraMap (PowerSeries K) (LaurentSeries K))) := by
    rw [Polynomial.map_map]
    have hcomp : (algebraMap (PowerSeries K) (LaurentSeries K)).comp Polynomial.coeToPowerSeries.ringHom =
        (ratFuncToLaurent K).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact (ratFuncToLaurent_algebraMap p).symm
    rw [hcomp, ← Polynomial.map_map]
    exact squarefree_map_of_squarefree_ratFunc hprim_rat
  have hprim_PS_sq : Squarefree (g.primPart.map Polynomial.coeToPowerSeries.ringHom) :=
    squarefree_of_isPrimitive_of_squarefree_map_fraction hprim_PS hprim_laur
  have hrel : IsRelPrime (Polynomial.C g.content.toPowerSeries)
      (g.primPart.map Polynomial.coeToPowerSeries.ringHom) :=
    isRelPrime_C_of_isPrimitive hcont_PS.ne_zero hprim_PS
  rw [hdecomp, Polynomial.map_mul, Polynomial.map_C]
  exact squarefree_mul_iff.2 ⟨hrel, hC_cont_PS, hprim_PS_sq⟩
