import OMAStatements.S_mo_405894

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial

namespace MO405894

private lemma exists_pow_eq_one_of_finite {F R : Type*} [Field F] [Field R] [Algebra F R]
    (S : Subalgebra F R) [Finite S] {x : R} (hx : x ∈ S) (hx0 : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  let f : ℕ → S := fun k => ⟨x ^ k, S.pow_mem hx k⟩
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : x ^ i = x ^ j := congrArg Subtype.val hfeq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 : x ^ i * x ^ (j - i) = x ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
    exact mul_left_cancel₀ (pow_ne_zero i hx0) h1
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    have h1 : x ^ j * x ^ (i - j) = x ^ j * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, ← heq]
    exact mul_left_cancel₀ (pow_ne_zero j hx0) h1

private lemma isIntegral_of_pow_eq_one {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {x : A} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : IsIntegral R x := by
  refine ⟨X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
  simp [hx]

private lemma isSepClosed_imp {K : Type*} [Field K] [IsSepClosed K] :
    ∀ f : Polynomial K, Irreducible f →
      ∃ n : ℕ, 0 < n ∧ ∃ a : K, f ∣ X ^ n + C a := by
  intro f hf
  have hchar := CharP.char_is_prime_or_zero K (ringChar K)
  rcases hchar with hp | h0
  · set p := ringChar K
    have : CharP K p := ⟨ringChar.spec K⟩
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨n, g, hg_sep, hfg⟩ :=
      Polynomial.exists_separable_of_irreducible p hf hp.ne_zero
    have hg_natdeg : g.natDegree ≠ 0 := by
      intro hdeg0
      have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hf_eq : f = C (g.coeff 0) := by
        rw [← hfg]
        conv_lhs => rw [hg_eq]
        exact Polynomial.expand_C (p ^ n) (g.coeff 0)
      have hdeg := hf.natDegree_pos
      rw [hf_eq, Polynomial.natDegree_C] at hdeg
      exact lt_irrefl 0 hdeg
    have hg_ne0 : g ≠ 0 := by
      intro hg0
      subst hg0
      exact hg_natdeg rfl
    have hg_deg : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hg_ne0]
      exact_mod_cast hg_natdeg
    obtain ⟨r, hr⟩ := IsSepClosed.exists_root g hg_deg hg_sep
    have hdvd_g : X - C r ∣ g := Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨q, hq⟩ := hdvd_g
    have hdvd_f : expand K (p ^ n) (X - C r) ∣ f :=
      ⟨expand K (p ^ n) q, by rw [← map_mul, ← hq, hfg]⟩
    have hexp : expand K (p ^ n) (X - C r) = X ^ (p ^ n) - C r := by
      rw [map_sub, Polynomial.expand_X, Polynomial.expand_C]
    rw [hexp] at hdvd_f
    have hqn_pos : 0 < p ^ n := pow_pos hp.pos n
    have hnot_unit : ¬ IsUnit (X ^ (p ^ n) - C r) := by
      intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_pow_sub_C] at hdeg0
      omega
    obtain ⟨u, hu⟩ := hdvd_f
    have hu_unit : IsUnit u := (hf.isUnit_or_isUnit hu).resolve_left hnot_unit
    refine ⟨p ^ n, hqn_pos, -r, ?_⟩
    rw [show X ^ (p ^ n) + C (-r) = X ^ (p ^ n) - C r by
      rw [map_neg, sub_eq_add_neg]]
    obtain ⟨u', hu'⟩ := hu_unit
    refine ⟨(u'⁻¹ : K[X]ˣ), ?_⟩
    rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]
  · have : CharP K 0 := h0 ▸ ⟨ringChar.spec K⟩
    have : CharZero K := CharP.charP_to_charZero K
    have hf_sep : f.Separable := hf.separable
    have hf_deg : f.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hf.natDegree_pos.ne'
    obtain ⟨r, hr⟩ := IsSepClosed.exists_root f hf_deg hf_sep
    have hdvd : X - C r ∣ f := Polynomial.dvd_iff_isRoot.mpr hr
    have hnot_unit : ¬ IsUnit (X - C r) := by
      intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at hdeg0
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hf.isUnit_or_isUnit hu).resolve_left hnot_unit
    refine ⟨1, one_pos, -r, ?_⟩
    rw [pow_one, show X + C (-r) = X - C r by simp [sub_eq_add_neg]]
    obtain ⟨u', hu'⟩ := hu_unit
    refine ⟨(u'⁻¹ : K[X]ˣ), ?_⟩
    rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]

private lemma prime_rootsOfUnity_imp {K : Type*} [Field K]
    (p : ℕ) (hp : Nat.Prime p) (hchar : CharP K p)
    (hroot : ∀ x : K, x ≠ 0 → ∃ m : ℕ, 0 < m ∧ x ^ m = 1) :
    ∀ f : Polynomial K, Irreducible f →
      ∃ n : ℕ, 0 < n ∧ ∃ a : K, f ∣ X ^ n + C a := by
  intro f hf
  by_cases hX : f ∣ X
  · exact ⟨1, one_pos, 0, by simpa using hX⟩
  · let L := AlgebraicClosure K
    have hfL_deg : (f.map (algebraMap K L)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap K L).injective,
        Polynomial.degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hf.natDegree_pos.ne'
    obtain ⟨α, hα_rootL⟩ := IsAlgClosed.exists_root (f.map (algebraMap K L)) hfL_deg
    have hα_root : aeval α f = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hα_rootL
    have hα0 : α ≠ 0 := by
      intro h0
      subst h0
      have hf0 : f.IsRoot 0 := by
        apply (algebraMap K L).injective
        change (algebraMap K L) (f.eval 0) = (algebraMap K L) 0
        rw [map_zero, ← Polynomial.eval_map_apply, map_zero]
        exact hα_rootL
      have hX_dvd_f : X ∣ f := by
        simpa using Polynomial.dvd_iff_isRoot.mpr hf0
      have hX_nu : ¬ IsUnit (X : K[X]) := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at this
      obtain ⟨u, hu⟩ := hX_dvd_f
      have hu_unit : IsUnit u := (hf.isUnit_or_isUnit hu).resolve_left hX_nu
      apply hX
      obtain ⟨u', hu'⟩ := hu_unit
      refine ⟨(u'⁻¹ : K[X]ˣ), ?_⟩
      rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have : CharP K p := hchar
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    let : Algebra (ZMod p) K := ZMod.algebra K p
    have : Algebra.IsIntegral (ZMod p) K := by
      refine ⟨fun x => ?_⟩
      by_cases hx : x = 0
      · subst hx; exact isIntegral_zero
      · obtain ⟨m, hm, hxm⟩ := hroot x hx
        exact isIntegral_of_pow_eq_one hm hxm
    have hintα_K : IsIntegral K α := by
      refine ⟨C (f.leadingCoeff⁻¹) * f, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero)]
      · rw [Polynomial.eval₂_mul, show eval₂ (algebraMap K L) α f = 0 from hα_root, mul_zero]
    have hintα : IsIntegral (ZMod p) α := isIntegral_trans (R := ZMod p) (A := K) α hintα_K
    let S : Subalgebra (ZMod p) L := Algebra.adjoin (ZMod p) {α}
    have : Module.Finite (ZMod p) S :=
      Algebra.finite_adjoin_simple_of_isIntegral hintα
    have : Finite S := Module.finite_of_finite (ZMod p)
    obtain ⟨n, hn, hαn⟩ := exists_pow_eq_one_of_finite S (Algebra.subset_adjoin rfl) hα0
    have hmin_dvd_f : minpoly K α ∣ f := minpoly.dvd K α hα_root
    have hmin_nu : ¬ IsUnit (minpoly K α) := (minpoly.irreducible hintα_K).not_isUnit
    obtain ⟨u, hu⟩ := hmin_dvd_f
    have hu_unit : IsUnit u := (hf.isUnit_or_isUnit hu).resolve_left hmin_nu
    have hf_dvd_min : f ∣ minpoly K α := by
      obtain ⟨u', hu'⟩ := hu_unit
      refine ⟨(u'⁻¹ : K[X]ˣ), ?_⟩
      rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]
    have hmin_dvd_bin : minpoly K α ∣ X ^ n + C (-1) := by
      apply minpoly.dvd K α
      simp [hαn]
    exact ⟨n, hn, -1, dvd_trans hf_dvd_min hmin_dvd_bin⟩

private lemma exists_irred_sep_of_not_isSepClosed {K : Type*} [Field K] (h : ¬ IsSepClosed K) :
    ∃ g : Polynomial K, Irreducible g ∧ g.Separable ∧ 2 ≤ g.natDegree := by
  by_contra hall
  push Not at hall
  apply h
  apply IsSepClosed.of_exists_root
  intro p _ hirr hsep
  have hg_deg_lt : p.natDegree < 2 := hall p hirr hsep
  have hg_deg_pos : 0 < p.natDegree := hirr.natDegree_pos
  have hg_deg1 : p.natDegree = 1 := by omega
  exact Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hg_deg1, Nat.cast_one])

private lemma comp_X_add_C_irreducible {K : Type*} [Field K] {g : Polynomial K}
    (hg : Irreducible g) (c : K) : Irreducible (g.comp (X + C c)) := by
  let e : K[X] ≃+* K[X] :=
    { toFun := fun p => p.comp (X + C c)
      invFun := fun p => p.comp (X - C c)
      left_inv := fun p => by
        dsimp only
        rw [Polynomial.comp_assoc]
        simp [Polynomial.add_comp]
      right_inv := fun p => by
        dsimp only
        rw [Polynomial.comp_assoc]
        simp [Polynomial.sub_comp]
      map_mul' := fun p q => Polynomial.mul_comp p q (X + C c)
      map_add' := fun _ _ => Polynomial.add_comp }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hg

private lemma monic_eval_unbounded (P : Polynomial ℚ) (hmon : P.Monic) (hdeg : 0 < P.natDegree)
    (B : ℚ) : ∃ n : ℕ, B < P.eval (n : ℚ) := by
  have htend : Filter.Tendsto (fun x : ℚ => P.eval x) Filter.atTop Filter.atTop := by
    apply Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
    · rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
      exact Nat.cast_pos.mpr hdeg
    · rw [hmon.leadingCoeff]
      exact zero_le_one
  have hev := htend.eventually_gt_atTop B
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨Nat.ceil (max M 0), hM _ ?_⟩
  exact le_trans (le_max_left M 0) (Nat.le_ceil (max M 0))

private lemma exists_norm_poly {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (β : E) :
    ∃ P : Polynomial ℚ, P.Monic ∧ 0 < P.natDegree ∧
      ∀ q : ℚ, P.eval q = Algebra.norm ℚ (algebraMap ℚ E q - β) := by
  let b := Module.finBasis ℚ E
  let M := Algebra.leftMulMatrix b β
  refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_, fun q => ?_⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    simp only [Fintype.card_fin]
    exact Module.finrank_pos
  · rw [Matrix.charpoly]
    have heval : (Matrix.charmatrix M).det.eval q =
        ((Matrix.charmatrix M).map (Polynomial.evalRingHom q)).det := by
      change (Polynomial.evalRingHom q) (Matrix.charmatrix M).det = _
      exact RingHom.map_det (Polynomial.evalRingHom q) (Matrix.charmatrix M)
    rw [heval]
    have hmat : (Matrix.charmatrix M).map (Polynomial.evalRingHom q) =
        Algebra.leftMulMatrix b (algebraMap ℚ E q - β) := by
      rw [map_sub, AlgHom.commutes]
      ext i j
      simp only [Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
        Matrix.sub_apply, Matrix.algebraMap_matrix_apply, map_sub]
      change (if i = j then X else 0).eval q - (C (M i j)).eval q =
        (if i = j then q else 0) - M i j
      split_ifs <;> simp
    rw [hmat, Algebra.norm_eq_matrix_det b]

private lemma imp_isSepClosed_or_prime {K : Type*} [Field K]
    (H : ∀ f : Polynomial K, Irreducible f → ∃ n : ℕ, 0 < n ∧ ∃ a : K, f ∣ X ^ n + C a) :
    IsSepClosed K ∨
      (∃ p : ℕ, Nat.Prime p ∧ CharP K p ∧ ∀ x : K, x ≠ 0 → ∃ m : ℕ, 0 < m ∧ x ^ m = 1) := by
  classical
  by_cases hsc : IsSepClosed K
  · exact Or.inl hsc
  · right
    obtain ⟨g, hg_irr, hg_sep, hg_deg⟩ := exists_irred_sep_of_not_isSepClosed hsc
    let L := AlgebraicClosure K
    let gL := g.map (algebraMap K L)
    have hgL_splits : gL.Splits := IsAlgClosed.splits gL
    have hgL_deg : gL.natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective g
    have hgL_card : gL.roots.card = g.natDegree := by
      rw [← hgL_deg]
      exact (Polynomial.Splits.natDegree_eq_card_roots hgL_splits).symm
    have hgL_sep : gL.Separable := hg_sep.map
    have hgL_nodup : gL.roots.Nodup := Polynomial.nodup_roots hgL_sep
    have hcard_pos : 0 < gL.roots.card := by omega
    obtain ⟨α, hα_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    have hcard_erase : 0 < (gL.roots.erase α).card := by
      have hadd := Multiset.card_erase_add_one hα_mem
      omega
    obtain ⟨β, hβ_erase⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_erase
    have hβ_mem : β ∈ gL.roots := Multiset.mem_of_mem_erase hβ_erase
    have hαβ : α ≠ β := by
      intro heq
      subst heq
      have hle := Multiset.nodup_iff_count_le_one.mp hgL_nodup α
      have h1 := Multiset.count_pos.mpr hβ_erase
      rw [Multiset.count_erase_self] at h1
      omega
    have hgL0 : gL ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hgL_deg, Polynomial.natDegree_zero] at this
      omega
    have hα_root : aeval α g = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hgL0).mp hα_mem
    have hβ_root : aeval β g = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hgL0).mp hβ_mem
    have hnot_K_β : ∀ c : K, algebraMap K L c ≠ β := by
      intro c hc
      have hroot_c : g.IsRoot c := by
        apply (algebraMap K L).injective
        change (algebraMap K L) (g.eval c) = (algebraMap K L) 0
        rw [map_zero, ← Polynomial.eval_map_apply, hc]
        exact (Polynomial.mem_roots hgL0).mp hβ_mem
      have hdvd : X - C c ∣ g := Polynomial.dvd_iff_isRoot.mpr hroot_c
      have hnu : ¬ IsUnit (X - C c) := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at this
      obtain ⟨u, hu⟩ := hdvd
      have hu_unit : IsUnit u := (hg_irr.isUnit_or_isUnit hu).resolve_left hnu
      have hdeg1 : g.natDegree = 1 := by
        rw [hu, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hu_unit.ne_zero,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu_unit]
      omega
    let ζ : K → L := fun c => (α - algebraMap K L c) / (β - algebraMap K L c)
    have hβ_sub_ne : ∀ c : K, β - algebraMap K L c ≠ 0 := fun c =>
      sub_ne_zero.mpr (Ne.symm (hnot_K_β c))
    have hζ_pow : ∀ c : K, ∃ n : ℕ, 0 < n ∧ (ζ c) ^ n = 1 := by
      intro c
      have hgc_irr : Irreducible (g.comp (X + C c)) := comp_X_add_C_irreducible hg_irr c
      obtain ⟨n, hn, a, hdvd⟩ := H (g.comp (X + C c)) hgc_irr
      obtain ⟨q, hq⟩ := hdvd
      have heval_α : (α - algebraMap K L c) ^ n + algebraMap K L a = 0 := by
        have h1 : aeval (α - algebraMap K L c) (g.comp (X + C c)) = 0 := by
          rw [Polynomial.aeval_comp]
          simp [hα_root]
        have h2 := congrArg (aeval (α - algebraMap K L c)) hq
        simp only [map_add, map_pow, aeval_X, aeval_C, map_mul, h1, zero_mul] at h2
        exact h2
      have heval_β : (β - algebraMap K L c) ^ n + algebraMap K L a = 0 := by
        have h1 : aeval (β - algebraMap K L c) (g.comp (X + C c)) = 0 := by
          rw [Polynomial.aeval_comp]
          simp [hβ_root]
        have h2 := congrArg (aeval (β - algebraMap K L c)) hq
        simp only [map_add, map_pow, aeval_X, aeval_C, map_mul, h1, zero_mul] at h2
        exact h2
      have hpow_eq : (α - algebraMap K L c) ^ n = (β - algebraMap K L c) ^ n := by
        linear_combination heval_α - heval_β
      refine ⟨n, hn, ?_⟩
      simp only [ζ, div_pow, hpow_eq]
      exact div_self (pow_ne_zero n (hβ_sub_ne c))
    have hζ_ne_one : ∀ c : K, ζ c ≠ 1 := by
      intro c h1
      have h2 := (div_eq_one_iff_eq (hβ_sub_ne c)).mp h1
      exact hαβ (sub_left_inj.mp h2)
    have hζ01 : ζ 0 ≠ ζ 1 := by
      intro h01
      have hβ0 : β ≠ 0 := by simpa using hβ_sub_ne 0
      have hβ1 : β - 1 ≠ 0 := by simpa using hβ_sub_ne 1
      have h0 : ζ 0 = α / β := by simp [ζ]
      have h1 : ζ 1 = (α - 1) / (β - 1) := by simp [ζ]
      rw [h0, h1, div_eq_div_iff hβ0 hβ1] at h01
      apply hαβ
      linear_combination -h01
    have hβ_eq : β = (1 - ζ 1) / (ζ 0 - ζ 1) := by
      have hβ0 : β ≠ 0 := by simpa using hβ_sub_ne 0
      have hβ1 : β - 1 ≠ 0 := by simpa using hβ_sub_ne 1
      have h0 : ζ 0 * β = α := by simp [ζ, div_mul_cancel₀ _ hβ0]
      have h1 : ζ 1 * (β - 1) = α - 1 := by simp [ζ, div_mul_cancel₀ _ hβ1]
      rw [eq_div_iff (sub_ne_zero.mpr hζ01)]
      linear_combination h0 - h1
    have hα_eq : α = ζ 0 * β := by
      have hβ0 : β ≠ 0 := by simpa using hβ_sub_ne 0
      simp [ζ, div_mul_cancel₀ _ hβ0]
    have hc_eq : ∀ c : K, algebraMap K L c = (ζ c * β - α) / (ζ c - 1) := by
      intro c
      have hcmul : ζ c * (β - algebraMap K L c) = α - algebraMap K L c := by
        simp [ζ, div_mul_cancel₀ _ (hβ_sub_ne c)]
      rw [eq_div_iff (sub_ne_zero.mpr (hζ_ne_one c))]
      linear_combination -hcmul
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
    · refine ⟨ringChar K, hp, ⟨ringChar.spec K⟩, fun c hc => ?_⟩
      set p := ringChar K
      have : Fact (Nat.Prime p) := ⟨hp⟩
      have : CharP K p := ⟨ringChar.spec K⟩
      have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      let : Algebra (ZMod p) L := ZMod.algebra L p
      let E : IntermediateField (ZMod p) L := IntermediateField.adjoin (ZMod p) {ζ 0, ζ 1, ζ c}
      have hint_set : ∀ x ∈ ({ζ 0, ζ 1, ζ c} : Set L), IsIntegral (ZMod p) x := by
        rintro x (rfl | rfl | rfl)
        · obtain ⟨n, hn, hpow⟩ := hζ_pow 0; exact isIntegral_of_pow_eq_one hn hpow
        · obtain ⟨n, hn, hpow⟩ := hζ_pow 1; exact isIntegral_of_pow_eq_one hn hpow
        · obtain ⟨n, hn, hpow⟩ := hζ_pow c; exact isIntegral_of_pow_eq_one hn hpow
      have : FiniteDimensional (ZMod p) E :=
        IntermediateField.finiteDimensional_adjoin (by
          intro x hx
          exact hint_set x hx)
      have : Finite E := Module.finite_of_finite (ZMod p)
      have hz0 : ζ 0 ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      have hz1 : ζ 1 ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      have hzc : ζ c ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      have hβE : β ∈ E := by
        rw [hβ_eq]
        exact E.div_mem (E.sub_mem E.one_mem hz1) (E.sub_mem hz0 hz1)
      have hαE : α ∈ E := by
        rw [hα_eq]
        exact E.mul_mem hz0 hβE
      have hcE : algebraMap K L c ∈ E := by
        rw [hc_eq c]
        exact E.div_mem (E.sub_mem (E.mul_mem hzc hβE) hαE) (E.sub_mem hzc E.one_mem)
      have hcL0 : algebraMap K L c ≠ 0 := by
        simpa using (algebraMap K L).injective.ne hc
      obtain ⟨m, hm, hpow⟩ := exists_pow_eq_one_of_finite E.toSubalgebra hcE hcL0
      refine ⟨m, hm, (algebraMap K L).injective ?_⟩
      simpa using hpow
    · exfalso
      have : CharP K 0 := hp0 ▸ ⟨ringChar.spec K⟩
      have : CharZero K := CharP.charP_to_charZero K
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
      let E : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ 0, ζ 1}
      have hint_set : ∀ x ∈ ({ζ 0, ζ 1} : Set L), IsIntegral ℚ x := by
        rintro x (rfl | rfl)
        · obtain ⟨n, hn, hpow⟩ := hζ_pow 0; exact isIntegral_of_pow_eq_one hn hpow
        · obtain ⟨n, hn, hpow⟩ := hζ_pow 1; exact isIntegral_of_pow_eq_one hn hpow
      have : FiniteDimensional ℚ E :=
        IntermediateField.finiteDimensional_adjoin (fun x hx => hint_set x hx)
      have hz0 : ζ 0 ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      have hz1 : ζ 1 ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      have hβE : β ∈ E := by
        rw [hβ_eq]
        exact E.div_mem (E.sub_mem E.one_mem hz1) (E.sub_mem hz0 hz1)
      have hαE : α ∈ E := by
        rw [hα_eq]
        exact E.mul_mem hz0 hβE
      let α' : E := ⟨α, hαE⟩
      let β' : E := ⟨β, hβE⟩
      obtain ⟨P, hP_mon, hP_deg, hP_eq⟩ := exists_norm_poly β'
      obtain ⟨n, hn⟩ := monic_eval_unbounded P hP_mon hP_deg |Algebra.norm ℚ (β' - α')|
      have hP_eval : P.eval (n : ℚ) = Algebra.norm ℚ ((n : E) - β') := by
        simpa using hP_eq (n : ℚ)
      have hden_pos : 0 < Algebra.norm ℚ ((n : E) - β') := by
        rw [← hP_eval]
        exact lt_of_le_of_lt (abs_nonneg _) hn
      have hnum_ne : Algebra.norm ℚ (β' - α') ≠ 0 := by
        rw [ne_eq, Algebra.norm_eq_zero_iff]
        intro h0
        apply hαβ
        have : β - α = 0 := congrArg Subtype.val h0
        exact (sub_eq_zero.mp this).symm
      let w : E := (β' - α') / ((n : E) - β')
      have hw_val : (w : L) = ζ (n : K) - 1 := by
        have hbn : β - (n : L) ≠ 0 := by
          simpa using hβ_sub_ne (n : K)
        have hnb : (n : L) - β ≠ 0 := by
          intro h0
          exact hbn (by linear_combination -h0)
        change (β - α) / ((n : L) - β) = (α - algebraMap K L (n : K)) / (β - algebraMap K L (n : K)) - 1
        rw [map_natCast]
        have h1 : (β - α) / ((n : L) - β) = (α - β) / (β - (n : L)) := by
          rw [div_eq_div_iff hnb hbn]; ring
        have h2 : (α - (n : L)) / (β - (n : L)) - 1 = (α - β) / (β - (n : L)) := by
          rw [sub_eq_iff_eq_add, ← div_self hbn, ← add_div, div_eq_div_iff hbn hbn]; ring
        rw [h1, h2]
      have hw_int_L : IsIntegral ℤ (w : L) := by
        rw [hw_val]
        obtain ⟨m, hm, hpow⟩ := hζ_pow (n : K)
        exact IsIntegral.sub (isIntegral_of_pow_eq_one hm hpow) isIntegral_one
      have hw_int : IsIntegral ℤ w := by
        exact (isIntegral_algebraMap_iff E.val.injective).mp hw_int_L
      have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ w) :=
        Algebra.isIntegral_norm ℚ hw_int
      obtain ⟨k, hk_alg⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
      have hk : (k : ℚ) = Algebra.norm ℚ w := by simpa using hk_alg
      have hsub_ne : (n : E) - β' ≠ 0 := by
        intro h0
        rw [h0, Algebra.norm_zero] at hden_pos
        exact lt_irrefl 0 hden_pos
      have hnorm_w : Algebra.norm ℚ w = Algebra.norm ℚ (β' - α') / Algebra.norm ℚ ((n : E) - β') := by
        rw [eq_div_iff hden_pos.ne', ← map_mul]
        congr 1
        exact div_mul_cancel₀ _ hsub_ne
      have hk_ne : k ≠ 0 := by
        intro hk0
        have : Algebra.norm ℚ w = 0 := by rw [← hk, hk0, Int.cast_zero]
        rw [hnorm_w, div_eq_zero_iff] at this
        rcases this with h1 | h2
        · exact hnum_ne h1
        · linarith
      have hk_abs : |(k : ℚ)| < 1 := by
        rw [hk, hnorm_w, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, ← hP_eval]
        exact hn
      have hk_abs_int : |k| < 1 := by
        have : ((|k| : ℤ) : ℚ) < (1 : ℚ) := by simpa [Int.cast_abs] using hk_abs
        exact_mod_cast this
      rw [abs_lt] at hk_abs_int
      omega

end MO405894

theorem OMA.solution : type_of% @OMA.S_mo_405894.main := by
  intro K _
  constructor
  · exact MO405894.imp_isSepClosed_or_prime
  · rintro (hsc | ⟨p, hp, hchar, hroot⟩)
    · exact @MO405894.isSepClosed_imp K _ hsc
    · exact MO405894.prime_rootsOfUnity_imp p hp hchar hroot
