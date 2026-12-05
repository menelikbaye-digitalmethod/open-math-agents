import OMAStatements.S_aist_apn_x3_trace_ccz_permutation

-- Reduction aist-apn-x3-trace-ccz-permutation.R1 of Is x³ + a⁻¹Tr(a³x⁹) never CCZ-equivalent to a permutation in even dimension?
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_apn_x3_trace_ccz_permutation_R1

private lemma tr_sq (n : ℕ) (x : GaloisField 2 n) :
    (OMA.S_aist_apn_x3_trace_ccz_permutation.tr n x) ^ 2 =
      OMA.S_aist_apn_x3_trace_ccz_permutation.tr n (x ^ 2) := by
  simp only [OMA.S_aist_apn_x3_trace_ccz_permutation.tr]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
  have hf : ∀ y : GaloisField 2 n, y ^ 2 = frobenius (GaloisField 2 n) 2 y := fun _ => rfl
  rw [hf, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x ^ (Nat.card (ZMod 2) ^ i)) ^ 2 = (x ^ 2) ^ (Nat.card (ZMod 2) ^ i)
  rw [← pow_mul, mul_comm, pow_mul]

private lemma tr_two_one :
    OMA.S_aist_apn_x3_trace_ccz_permutation.tr 2 1 = 0 := by
  rw [OMA.S_aist_apn_x3_trace_ccz_permutation.tr,
    FiniteField.algebraMap_trace_eq_sum_pow,
    GaloisField.finrank 2 (by norm_num)]
  simp only [one_pow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    CharTwo.add_self_eq_zero]

private lemma tr_zero (n : ℕ) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.tr n 0 = 0 := by
  simp [OMA.S_aist_apn_x3_trace_ccz_permutation.tr]

private lemma affine_apply_eq_linear_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (A : AffineEquiv (ZMod 2) V V) (p : V) :
    A p = A.linear p + A 0 := by
  have h := A.toAffineMap.map_vadd 0 p
  simpa [vadd_eq_add] using h

private lemma four_nsmul_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    (4 : ℕ) • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 4 v]
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [h4, zero_smul]

private lemma case_n_eq_two (a : GaloisField 2 2) (ha : a ≠ 0) :
    ¬ ∃ g : GaloisField 2 2 → GaloisField 2 2,
      OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv 2
        (OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a) g ∧ Function.Bijective g := by
  classical
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have hpow3 : ∀ x : GaloisField 2 2, x ≠ 0 → x ^ 3 = 1 := by
    intro x hx
    have h := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hcard] at h
    exact h
  have hFa : ∀ x : GaloisField 2 2,
      OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x = if x = 0 then 0 else 1 := by
    intro x
    unfold OMA.S_aist_apn_x3_trace_ccz_permutation.F
    by_cases hx : x = 0
    · simp [hx, tr_zero]
    · have hx3 : x ^ 3 = 1 := hpow3 x hx
      have ha3 : a ^ 3 = 1 := hpow3 a ha
      have hx9 : x ^ 9 = 1 := by
        rw [show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, hx3, one_pow]
      rw [if_neg hx]
      simp [hx3, ha3, hx9, tr_two_one]
  have hsum_id : ∑ x : GaloisField 2 2, x = 0 := by
    have hex : ∃ c : GaloisField 2 2, c ≠ 0 ∧ c ≠ 1 := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := by
        intro x _
        by_cases hx0 : x = 0
        · simp [hx0]
        · simp [h x hx0]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard] at hle
      have hle2 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
      omega
    rcases hex with ⟨c, hc0, hc1⟩
    have hmul : c * ∑ x : GaloisField 2 2, x = ∑ x : GaloisField 2 2, x := by
      rw [Finset.mul_sum]
      exact Fintype.sum_bijective (fun x => c * x) (Equiv.mulLeft₀ c hc0).bijective _ _
        (fun _ => rfl)
    have hsub0 : (c - 1) * ∑ x : GaloisField 2 2, x = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hc1)
  have hsum_Fa : ∑ x : GaloisField 2 2, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x = 1 := by
    simp_rw [hFa]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hfilt : (Finset.univ.filter (fun x : GaloisField 2 2 => ¬ x = 0)).card = 3 := by
      have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (GaloisField 2 2)))
        (p := fun x => x = 0)
      have h1 : (Finset.univ.filter (fun x : GaloisField 2 2 => x = 0)).card = 1 := by
        have heq : Finset.univ.filter (fun x : GaloisField 2 2 => x = 0) = {0} := by
          ext x
          simp
        rw [heq, Finset.card_singleton]
      rw [Finset.card_univ, hcard, h1] at hcompl
      omega
    rw [hfilt]
    rw [show (3 : ℕ) • (1 : GaloisField 2 2) = (2 : ℕ) • (1 : GaloisField 2 2) + 1 by
      rw [succ_nsmul]]
    have h2 : (2 : ℕ) • (1 : GaloisField 2 2) = 0 := by
      rw [two_nsmul, CharTwo.add_self_eq_zero]
    rw [h2, zero_add]
  rintro ⟨g, ⟨A, hA⟩, hg⟩
  have hAg : ∀ x : GaloisField 2 2,
      (A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)).2 =
        g (A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)).1 := by
    intro x
    have hmem : A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x) ∈
        OMA.S_aist_apn_x3_trace_ccz_permutation.graph 2 g := by
      rw [← hA]
      exact ⟨(x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x), rfl, rfl⟩
    exact hmem
  let σ : GaloisField 2 2 → GaloisField 2 2 :=
    fun x => (A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)).1
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    have hpair : A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x) =
        A (y, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a y) := by
      ext
      · exact hxy
      · rw [hAg x, hAg y]
        exact congrArg g hxy
    have hpre := A.injective hpair
    exact congrArg Prod.fst hpre
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  have hsum_A_zero : ∑ x : GaloisField 2 2,
      A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x) = (0, 0) := by
    have h1 : ∑ x : GaloisField 2 2,
        (A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)).1 = 0 :=
      (Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)).trans hsum_id
    have h2 : ∑ x : GaloisField 2 2,
        (A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)).2 = 0 := by
      have hrew : (∑ x : GaloisField 2 2,
          (A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)).2) =
          ∑ x : GaloisField 2 2, g (σ x) := Finset.sum_congr rfl fun x _ => hAg x
      rw [hrew]
      exact (Fintype.sum_bijective (g ∘ σ) (hg.comp hσ_bij) _ _ (fun _ => rfl)).trans hsum_id
    ext
    · simpa [Prod.fst_sum] using h1
    · simpa [Prod.snd_sum] using h2
  have hsum_A_lin : ∑ x : GaloisField 2 2,
      A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x) = A.linear (0, 1) := by
    have hlin : (∑ x : GaloisField 2 2,
        A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)) =
        A.linear (∑ x : GaloisField 2 2, (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)) +
          Fintype.card (GaloisField 2 2) • A 0 := by
      have hsplit : (∑ x : GaloisField 2 2,
          A (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x)) =
          ∑ x : GaloisField 2 2,
            (A.linear (x, OMA.S_aist_apn_x3_trace_ccz_permutation.F 2 a x) + A 0) :=
        Finset.sum_congr rfl fun x _ => affine_apply_eq_linear_add A _
      rw [hsplit, Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ]
    rw [hlin, hcard, four_nsmul_eq_zero, add_zero]
    congr 1
    ext
    · simpa [Prod.fst_sum] using hsum_id
    · simpa [Prod.snd_sum] using hsum_Fa
  have hzero : A.linear (0, 1) = A.linear (0, 0) := by
    rw [← hsum_A_lin, hsum_A_zero]
    exact (map_zero A.linear).symm
  have hpair0 := A.linear.injective hzero
  have h10 : (1 : GaloisField 2 2) = 0 := congrArg Prod.snd hpair0
  exact one_ne_zero h10

private lemma ccz_symm {n : ℕ} {f g : GaloisField 2 n → GaloisField 2 n}
    (h : OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n f g) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n g f := by
  rcases h with ⟨A, hA⟩
  refine ⟨A.symm, ?_⟩
  rw [← hA, ← Set.image_comp]
  have hcomp : (A.symm ∘ A) = id := funext fun x => A.symm_apply_apply x
  rw [hcomp, Set.image_id]

private lemma ccz_trans {n : ℕ} {f g h : GaloisField 2 n → GaloisField 2 n}
    (h1 : OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n f g)
    (h2 : OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n g h) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n f h := by
  rcases h1 with ⟨A, hA⟩
  rcases h2 with ⟨B, hB⟩
  refine ⟨A.trans B, ?_⟩
  change (B ∘ A) '' OMA.S_aist_apn_x3_trace_ccz_permutation.graph n f =
    OMA.S_aist_apn_x3_trace_ccz_permutation.graph n h
  rw [Set.image_comp, hA, hB]

private lemma ccz_of_linearEquiv {n : ℕ} {f g : GaloisField 2 n → GaloisField 2 n}
    (e₁ e₂ : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n)
    (h : ∀ x, e₂ (f x) = g (e₁ x)) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n f g := by
  refine ⟨(e₁.prodCongr e₂).toAffineEquiv, ?_⟩
  ext ⟨u, v⟩
  simp only [Set.mem_image, OMA.S_aist_apn_x3_trace_ccz_permutation.graph, Set.mem_ofPred_eq,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.prodCongr_apply]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h1⟩
    dsimp only at hxy h1
    have hu : e₁ x = u := congrArg Prod.fst h1
    have hv : e₂ y = v := congrArg Prod.snd h1
    rw [← hv, hxy, ← hu, h x]
  · intro hv
    refine ⟨(e₁.symm u, f (e₁.symm u)), rfl, ?_⟩
    ext
    · simp
    · rw [h (e₁.symm u), e₁.apply_symm_apply, hv]

private lemma ccz_scale (n : ℕ) (a c : GaloisField 2 n) (hc : c ≠ 0) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a)
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n (c ^ 3 * a)) := by
  let e₁ : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n :=
    LinearEquiv.ofBijective
      { toFun := fun x => c⁻¹ * x
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun r x => by simp [Algebra.smul_def]; ring }
      (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)).bijective
  let e₂ : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n :=
    LinearEquiv.ofBijective
      { toFun := fun y => (c⁻¹) ^ 3 * y
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun r x => by simp [Algebra.smul_def]; ring }
      (Equiv.mulLeft₀ ((c⁻¹) ^ 3) (pow_ne_zero 3 (inv_ne_zero hc))).bijective
  refine ccz_of_linearEquiv e₁ e₂ fun x => ?_
  change (c⁻¹) ^ 3 * (x ^ 3 + a⁻¹ * OMA.S_aist_apn_x3_trace_ccz_permutation.tr n (a ^ 3 * x ^ 9)) =
    (c⁻¹ * x) ^ 3 + (c ^ 3 * a)⁻¹ *
      OMA.S_aist_apn_x3_trace_ccz_permutation.tr n ((c ^ 3 * a) ^ 3 * (c⁻¹ * x) ^ 9)
  have harg : (c ^ 3 * a) ^ 3 * (c⁻¹ * x) ^ 9 = a ^ 3 * x ^ 9 := by
    calc
      (c ^ 3 * a) ^ 3 * (c⁻¹ * x) ^ 9
          = (c * c⁻¹) ^ 9 * (a ^ 3 * x ^ 9) := by ring
      _ = a ^ 3 * x ^ 9 := by rw [mul_inv_cancel₀ hc, one_pow, one_mul]
  rw [harg, mul_add, ← mul_pow, mul_inv, inv_pow, ← mul_assoc]

private lemma ccz_frobenius (n : ℕ) (a : GaloisField 2 n) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a)
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n (a ^ 2)) := by
  have hfrob_inj : Function.Injective (fun x : GaloisField 2 n => x ^ 2) := by
    intro x y hxy
    dsimp only at hxy
    have h0 : (x - y) ^ 2 = 0 := by
      have hadd : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_char x y 2
      have hsub : x - y = x + y := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [hsub, hadd, hxy, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by rwa [← sq]))
  have hfrob_bij : Function.Bijective (fun x : GaloisField 2 n => x ^ 2) :=
    Finite.injective_iff_bijective.mp hfrob_inj
  let e : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n :=
    LinearEquiv.ofBijective
      { toFun := fun x => x ^ 2
        map_add' := fun x y => add_pow_char x y 2
        map_smul' := fun r x => by
          change (r • x) ^ 2 = r • x ^ 2
          rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card] }
      hfrob_bij
  refine ccz_of_linearEquiv e e fun x => ?_
  change (x ^ 3 + a⁻¹ * OMA.S_aist_apn_x3_trace_ccz_permutation.tr n (a ^ 3 * x ^ 9)) ^ 2 =
    (x ^ 2) ^ 3 + (a ^ 2)⁻¹ *
      OMA.S_aist_apn_x3_trace_ccz_permutation.tr n ((a ^ 2) ^ 3 * (x ^ 2) ^ 9)
  rw [add_pow_char, mul_pow, tr_sq, inv_pow]
  have hx : (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := by ring
  have harg : (a ^ 3 * x ^ 9) ^ 2 = (a ^ 2) ^ 3 * (x ^ 2) ^ 9 := by ring
  rw [hx, harg]

private lemma ccz_cube_eq_one (n : ℕ) (a c : GaloisField 2 n) (ha : a ≠ 0) (hc : c ^ 3 = a) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a)
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n 1) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hc
    exact ha hc.symm
  have h1 : (c⁻¹) ^ 3 * a = 1 := by
    rw [← hc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hc0)]
  rw [← h1]
  exact ccz_scale n a c⁻¹ (inv_ne_zero hc0)

private lemma ccz_noncube_equiv (n : ℕ) (a u : GaloisField 2 n)
    (ha : ∀ c : GaloisField 2 n, c ^ 3 ≠ a)
    (hu : ∀ c : GaloisField 2 n, c ^ 3 ≠ u) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a)
      (OMA.S_aist_apn_x3_trace_ccz_permutation.F n u) := by
  have ha0 : a ≠ 0 := fun h => ha 0 (by simp [h])
  have hu0 : u ≠ 0 := fun h => hu 0 (by simp [h])
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha0))
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 u hu0))
  have hr3 : r % 3 ≠ 0 := by
    intro hdiv
    refine ha ((g ^ (r / 3) : (GaloisField 2 n)ˣ) : GaloisField 2 n) ?_
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show r / 3 * ((3 : ℕ) : ℤ) = r by omega, hr, Units.val_mk0]
  have hs3 : s % 3 ≠ 0 := by
    intro hdiv
    refine hu ((g ^ (s / 3) : (GaloisField 2 n)ˣ) : GaloisField 2 n) ?_
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show s / 3 * ((3 : ℕ) : ℤ) = s by omega, hs, Units.val_mk0]
  by_cases hmod : r % 3 = s % 3
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, s - r = 3 * k := ⟨(s - r) / 3, by omega⟩
    let c : GaloisField 2 n := ((g ^ k : (GaloisField 2 n)ˣ) : GaloisField 2 n)
    have hc0 : c ≠ 0 := Units.ne_zero _
    have hcu : c ^ 3 * a = u := by
      have hunit : (g ^ k) ^ 3 * Units.mk0 a ha0 = Units.mk0 u hu0 := by
        rw [← hr, ← hs, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1
        push_cast
        linarith
      exact congrArg Units.val hunit
    rw [← hcu]
    exact ccz_scale n a c hc0
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, s - 2 * r = 3 * k := by
      have hr12 : r % 3 = 1 ∨ r % 3 = 2 := by omega
      have hs12 : s % 3 = 1 ∨ s % 3 = 2 := by omega
      refine ⟨(s - 2 * r) / 3, ?_⟩
      rcases hr12 with hr1 | hr2 <;> rcases hs12 with hs1 | hs2 <;> omega
    let c : GaloisField 2 n := ((g ^ k : (GaloisField 2 n)ˣ) : GaloisField 2 n)
    have hc0 : c ≠ 0 := Units.ne_zero _
    have hcu : c ^ 3 * a ^ 2 = u := by
      have hunit : (g ^ k) ^ 3 * (Units.mk0 a ha0) ^ 2 = Units.mk0 u hu0 := by
        rw [← hr, ← hs, ← zpow_natCast (g ^ k), ← zpow_mul, ← zpow_natCast (g ^ r), ← zpow_mul,
          ← zpow_add]
        congr 1
        push_cast
        linarith
      exact congrArg Units.val hunit
    exact ccz_trans (ccz_frobenius n a) (by rw [← hcu]; exact ccz_scale n (a ^ 2) c hc0)

private lemma neg_one_pow_zmod2_add (s t : ZMod 2) :
    (-1 : ℤ) ^ (s + t).val = (-1 : ℤ) ^ s.val * (-1 : ℤ) ^ t.val := by
  fin_cases s <;> fin_cases t <;> decide

private lemma sum_neg_one_trace_eq_zero {n : ℕ} (a : GaloisField 2 n) (ha : a ≠ 0) :
    let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
    ∑ x : GaloisField 2 n, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * x)).val = 0 := by
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hnondeg := (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n)).1 a
  have hex : ∃ b : GaloisField 2 n, Algebra.trace (ZMod 2) (GaloisField 2 n) (a * b) ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (hnondeg fun b => by simpa [Algebra.traceForm_apply] using h b)
  rcases hex with ⟨b, hb⟩
  have hb1 : Algebra.trace (ZMod 2) (GaloisField 2 n) (a * b) = 1 := by
    generalize Algebra.trace (ZMod 2) (GaloisField 2 n) (a * b) = t at hb ⊢
    fin_cases t
    · exact (hb rfl).elim
    · rfl
  have hshift :
      (∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * x)).val) =
      ∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * (x + b))).val :=
    (Fintype.sum_bijective (fun x => x + b) (Equiv.addRight b).bijective _ _ (fun _ => rfl)).symm
  have hneg :
      (∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * (x + b))).val) =
      -(∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * x)).val) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_add, map_add, hb1, neg_one_pow_zmod2_add]
    have h1 : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide
    rw [h1]
    ring
  linarith

private lemma exists_walsh_zero_subspaces_of_ccz_perm {n : ℕ} (hn : 0 < n)
    {f g : GaloisField 2 n → GaloisField 2 n}
    (hccz : OMA.S_aist_apn_x3_trace_ccz_permutation.CCZEquiv n f g)
    (hg : Function.Bijective g) :
    ∃ U V : Submodule (ZMod 2) (GaloisField 2 n × GaloisField 2 n),
      IsCompl U V ∧
      Module.finrank (ZMod 2) U = n ∧
      Module.finrank (ZMod 2) V = n ∧
      ∀ p : GaloisField 2 n × GaloisField 2 n, (p ∈ U ∨ p ∈ V) → p ≠ 0 →
        ∑ᶠ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (p.1 * x + p.2 * f x)).val = 0 := by
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  rcases hccz with ⟨A, hA⟩
  -- Build the nondegenerate trace pairing on K × K →ₗ[ZMod 2] Dual (ZMod 2) (K × K)
  let φ : (GaloisField 2 n × GaloisField 2 n) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (GaloisField 2 n × GaloisField 2 n) :=
    { toFun := fun w =>
        { toFun := fun q => Algebra.trace (ZMod 2) (GaloisField 2 n) (w.1 * q.1 + w.2 * q.2)
          map_add' := fun q₁ q₂ => by
            simp only [Prod.fst_add, Prod.snd_add, mul_add]
            rw [← map_add]
            congr 1
            ring
          map_smul' := fun r q => by
            simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_add,
              LinearMap.map_smul, RingHom.id_apply] }
      map_add' := fun w₁ w₂ => by
        apply LinearMap.ext
        intro q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
          Prod.snd_add, add_mul]
        rw [← map_add]
        congr 1
        ring
      map_smul' := fun r w => by
        apply LinearMap.ext
        intro q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, smul_mul_assoc, ← smul_add, LinearMap.map_smul, RingHom.id_apply] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hnondeg := (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n)).1
    have hw1 : w.1 = 0 := hnondeg w.1 fun x => by
      have hx := LinearMap.congr_fun hw (x, 0)
      simpa [φ, Algebra.traceForm_apply] using hx
    have hw2 : w.2 = 0 := hnondeg w.2 fun y => by
      have hy := LinearMap.congr_fun hw (0, y)
      simpa [φ, Algebra.traceForm_apply] using hy
    exact Prod.ext hw1 hw2
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hφ_inj⟩
  let Φ : (GaloisField 2 n × GaloisField 2 n) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (GaloisField 2 n × GaloisField 2 n) :=
    LinearEquiv.ofBijective φ hφ_bij
  let M : (GaloisField 2 n × GaloisField 2 n) ≃ₗ[ZMod 2]
      (GaloisField 2 n × GaloisField 2 n) :=
    Φ.trans (A.linear.dualMap.trans Φ.symm)
  have hM_adj : ∀ w q : GaloisField 2 n × GaloisField 2 n,
      Algebra.trace (ZMod 2) (GaloisField 2 n) ((M w).1 * q.1 + (M w).2 * q.2) =
        Algebra.trace (ZMod 2) (GaloisField 2 n) (w.1 * (A.linear q).1 + w.2 * (A.linear q).2) := by
    intro w q
    have h : Φ (M w) q = (A.linear.dualMap (Φ w)) q := by
      simp [M]
    simpa [Φ, φ, LinearEquiv.dualMap_apply] using h
  -- Coordinate subspaces U₀ = K × {0} and V₀ = {0} × K
  let U₀ : Submodule (ZMod 2) (GaloisField 2 n × GaloisField 2 n) :=
    LinearMap.range (LinearMap.inl (ZMod 2) (GaloisField 2 n) (GaloisField 2 n))
  let V₀ : Submodule (ZMod 2) (GaloisField 2 n × GaloisField 2 n) :=
    LinearMap.range (LinearMap.inr (ZMod 2) (GaloisField 2 n) (GaloisField 2 n))
  have hcompl0 : IsCompl U₀ V₀ := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
      simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq] at hx' hy'
      simp [← hx'.2, ← hy'.1]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, y⟩ _
      have hdecomp : (x, y) = (x, 0) + (0, y) := by simp
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩
  have hfinU0 : Module.finrank (ZMod 2) U₀ = n := by
    have hinj : Function.Injective (LinearMap.inl (ZMod 2) (GaloisField 2 n) (GaloisField 2 n)) :=
      fun x y h => congrArg Prod.fst h
    rw [LinearMap.finrank_range_of_inj hinj, GaloisField.finrank 2 hn.ne']
  have hfinV0 : Module.finrank (ZMod 2) V₀ = n := by
    have hinj : Function.Injective (LinearMap.inr (ZMod 2) (GaloisField 2 n) (GaloisField 2 n)) :=
      fun x y h => congrArg Prod.snd h
    rw [LinearMap.finrank_range_of_inj hinj, GaloisField.finrank 2 hn.ne']
  -- Push forward by M
  refine ⟨U₀.map M.toLinearMap, V₀.map M.toLinearMap, ?_, ?_, ?_, ?_⟩
  · rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro p ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, h12⟩⟩
      have heq : w₁ = w₂ := M.injective h12.symm
      subst heq
      have hbot : w₁ ∈ U₀ ⊓ V₀ := ⟨hw₁, hw₂⟩
      rw [hcompl0.inf_eq_bot] at hbot
      simp at hbot
      simp [hbot]
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      have hmem : M.symm p ∈ U₀ ⊔ V₀ := by rw [hcompl0.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
      have hp : p = M u + M v := by
        rw [← map_add, huv, M.apply_symm_apply]
      rw [hp]
      exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  · rw [LinearEquiv.finrank_map_eq, hfinU0]
  · rw [LinearEquiv.finrank_map_eq, hfinV0]
  · -- Graph bijection σ : x ↦ (A (x, f x)).1
    have hAg : ∀ x : GaloisField 2 n, (A (x, f x)).2 = g (A (x, f x)).1 := by
      intro x
      have hmem : A (x, f x) ∈ OMA.S_aist_apn_x3_trace_ccz_permutation.graph n g := by
        rw [← hA]
        exact ⟨(x, f x), rfl, rfl⟩
      exact hmem
    let σ : GaloisField 2 n → GaloisField 2 n := fun x => (A (x, f x)).1
    have hσ_inj : Function.Injective σ := by
      intro x y hxy
      have hpair : A (x, f x) = A (y, f y) := by
        ext
        · exact hxy
        · rw [hAg x, hAg y]
          exact congrArg g hxy
      exact congrArg Prod.fst (A.injective hpair)
    have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    -- Character identity for p = M w
    have hwalsh : ∀ w : GaloisField 2 n × GaloisField 2 n,
        (∑ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
            ((M w).1 * x + (M w).2 * f x)).val) =
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
          (w.1 * (A 0).1 + w.2 * (A 0).2)).val *
        ∑ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
            (w.1 * σ x + w.2 * g (σ x))).val := by
      intro w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hM_adj w (x, f x)]
      have hlin : A.linear (x, f x) = A (x, f x) + A 0 := by
        have h := affine_apply_eq_linear_add A (x, f x)
        have hadd := congrArg (· + A 0) h
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
        exact hadd.symm
      have hpair_eq : A (x, f x) = (σ x, g (σ x)) := Prod.ext rfl (hAg x)
      rw [hlin, hpair_eq]
      simp only [Prod.fst_add, Prod.snd_add, mul_add]
      have hre : w.1 * σ x + w.1 * (A 0).1 + (w.2 * g (σ x) + w.2 * (A 0).2) =
          (w.1 * (A 0).1 + w.2 * (A 0).2) + (w.1 * σ x + w.2 * g (σ x)) := by ring
      rw [hre, map_add, neg_one_pow_zmod2_add]
    intro p hp hp0
    rw [finsum_eq_sum_of_fintype]
    rcases hp with hpU | hpV
    · rcases hpU with ⟨w, ⟨a, rfl⟩, rfl⟩
      have ha0 : a ≠ 0 := by
        intro h0
        apply hp0
        simp [h0]
      change ∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
          ((M (LinearMap.inl (ZMod 2) (GaloisField 2 n) (GaloisField 2 n) a)).1 * x +
            (M (LinearMap.inl (ZMod 2) (GaloisField 2 n) (GaloisField 2 n) a)).2 * f x)).val = 0
      rw [hwalsh (LinearMap.inl (ZMod 2) (GaloisField 2 n) (GaloisField 2 n) a)]
      simp only [LinearMap.inl_apply, zero_mul, add_zero]
      have hsum : (∑ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * σ x)).val) =
          ∑ y : GaloisField 2 n,
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (a * y)).val :=
        Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)
      rw [hsum, sum_neg_one_trace_eq_zero a ha0, mul_zero]
    · rcases hpV with ⟨w, ⟨b, rfl⟩, rfl⟩
      have hb0 : b ≠ 0 := by
        intro h0
        apply hp0
        simp [h0]
      change ∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
          ((M (LinearMap.inr (ZMod 2) (GaloisField 2 n) (GaloisField 2 n) b)).1 * x +
            (M (LinearMap.inr (ZMod 2) (GaloisField 2 n) (GaloisField 2 n) b)).2 * f x)).val = 0
      rw [hwalsh (LinearMap.inr (ZMod 2) (GaloisField 2 n) (GaloisField 2 n) b)]
      simp only [LinearMap.inr_apply, zero_mul, zero_add]
      have hsum : (∑ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (b * g (σ x))).val) =
          ∑ y : GaloisField 2 n,
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (b * y)).val :=
        Fintype.sum_bijective (g ∘ σ) (hg.comp hσ_bij) _ _ (fun _ => rfl)
      rw [hsum, sum_neg_one_trace_eq_zero b hb0, mul_zero]

def H1 : Prop :=
  ∀ k : ℕ, ∀ a : GaloisField 2 (4 * (k + 1)), a ≠ 0 →
    ¬ ∃ U V : Submodule (ZMod 2) (GaloisField 2 (4 * (k + 1)) × GaloisField 2 (4 * (k + 1))),
        IsCompl U V ∧
        Module.finrank (ZMod 2) U = 4 * (k + 1) ∧
        Module.finrank (ZMod 2) V = 4 * (k + 1) ∧
        ∀ p : GaloisField 2 (4 * (k + 1)) × GaloisField 2 (4 * (k + 1)),
          (p ∈ U ∨ p ∈ V) → p ≠ 0 →
          ∑ᶠ x : GaloisField 2 (4 * (k + 1)),
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 (4 * (k + 1)))
              (p.1 * x + p.2 *
                OMA.S_aist_apn_x3_trace_ccz_permutation.F (4 * (k + 1)) a x)).val = 0

def H2 : Prop :=
  ∀ k : ℕ,
    ¬ ∃ U V : Submodule (ZMod 2) (GaloisField 2 (4 * k + 6) × GaloisField 2 (4 * k + 6)),
        IsCompl U V ∧
        Module.finrank (ZMod 2) U = 4 * k + 6 ∧
        Module.finrank (ZMod 2) V = 4 * k + 6 ∧
        ∀ p : GaloisField 2 (4 * k + 6) × GaloisField 2 (4 * k + 6),
          (p ∈ U ∨ p ∈ V) → p ≠ 0 →
          ∑ᶠ x : GaloisField 2 (4 * k + 6),
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 (4 * k + 6))
              (p.1 * x + p.2 *
                OMA.S_aist_apn_x3_trace_ccz_permutation.F (4 * k + 6) 1 x)).val = 0

def H3 : Prop :=
  ∀ k : ℕ, ∃ u : GaloisField 2 (4 * k + 6),
    (∀ c : GaloisField 2 (4 * k + 6), c ^ 3 ≠ u) ∧
    ¬ ∃ U V : Submodule (ZMod 2) (GaloisField 2 (4 * k + 6) × GaloisField 2 (4 * k + 6)),
        IsCompl U V ∧
        Module.finrank (ZMod 2) U = 4 * k + 6 ∧
        Module.finrank (ZMod 2) V = 4 * k + 6 ∧
        ∀ p : GaloisField 2 (4 * k + 6) × GaloisField 2 (4 * k + 6),
          (p ∈ U ∨ p ∈ V) → p ≠ 0 →
          ∑ᶠ x : GaloisField 2 (4 * k + 6),
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 (4 * k + 6))
              (p.1 * x + p.2 *
                OMA.S_aist_apn_x3_trace_ccz_permutation.F (4 * k + 6) u x)).val = 0

theorem main :
    H1 → H2 → H3 → type_of% @OMA.S_aist_apn_x3_trace_ccz_permutation.main := by
  intro h1 h2 h3 n hn heven a ha
  rcases heven with ⟨m, hm⟩
  by_cases hm1 : m = 1
  · have hn2 : n = 2 := by omega
    subst hn2
    exact case_n_eq_two a ha
  · by_cases hmod : m % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * (k + 1) := ⟨m / 2 - 1, by omega⟩
      subst hk
      rintro ⟨g, hccz, hg⟩
      exact h1 k a ha (exists_walsh_zero_subspaces_of_ccz_perm (by omega) hccz hg)
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 6 := ⟨(m - 3) / 2, by omega⟩
      subst hk
      rintro ⟨g, hccz, hg⟩
      by_cases hcube : ∃ c : GaloisField 2 (4 * k + 6), c ^ 3 = a
      · rcases hcube with ⟨c, hc⟩
        have hccz1 := ccz_trans (ccz_symm (ccz_cube_eq_one (4 * k + 6) a c ha hc)) hccz
        exact h2 k (exists_walsh_zero_subspaces_of_ccz_perm (by omega) hccz1 hg)
      · push Not at hcube
        rcases h3 k with ⟨u, hu_nc, hu_no⟩
        have hcczu := ccz_trans (ccz_symm (ccz_noncube_equiv (4 * k + 6) a u hcube hu_nc)) hccz
        exact hu_no (exists_walsh_zero_subspaces_of_ccz_perm (by omega) hcczu hg)

end OMA.R_aist_apn_x3_trace_ccz_permutation_R1
