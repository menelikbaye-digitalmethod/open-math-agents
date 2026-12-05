import OMAStatements.S_mo_95938

-- Problem: is a henselian field algebraic over a complete subfield? (MathOverflow 95938)
-- Upstream: formal-conjectures statements/mo-95938.lean (declaration OMA.S_mo_95938.main)
-- Credit: @yhay81
-- Disproof: K = the algebraic numbers inside Q_3 is the fraction field of the henselian DVR
-- R = K ∩ Z_3 (Hensel's lemma in Z_3 gives a root that is algebraic over Q, hence in R).
-- K is countable, but a complete DVR is uncountable (sums of 0/1 multiples of powers of a
-- uniformizer are pairwise distinct), so no subfield of K is the fraction field of one.

namespace OMA.P95938

open OMA.S_mo_95938 Polynomial

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The algebraic numbers inside `ℚ_[3]`. -/
abbrev KT : Type := ↥(algebraicClosure ℚ ℚ_[3])

instance algKT : Algebra.IsAlgebraic ℚ KT := algebraicClosure.isAlgebraic ℚ ℚ_[3]

theorem KT_countable : Countable KT := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ KT
  exact Cardinal.mk_le_aleph0_iff.1 (h.trans (by simp))

/-- The algebraic `3`-adic integers. -/
def RS : Subring KT where
  carrier := {x | ‖((x : KT) : ℚ_[3])‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_add] at *
    exact (Padic.nonarchimedean _ _).trans (max_le ha hb)
  neg_mem' := by
    intro a ha
    simpa using ha
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb

abbrev R : Type := ↥RS

/-- The value of an element of `R` in `ℚ_[3]`. -/
noncomputable def valHom : R →+* ℚ_[3] := (algebraicClosure ℚ ℚ_[3]).val.toRingHom.comp RS.subtype

noncomputable abbrev val (x : R) : ℚ_[3] := valHom x

theorem val_norm (x : R) : ‖val x‖ ≤ 1 := x.2

theorem val_mul (x y : R) : val (x * y) = val x * val y := map_mul _ _ _
theorem val_one : val 1 = 1 := map_one _

theorem val_inj : Function.Injective val := by
  intro x y h
  apply Subtype.ext; apply Subtype.ext; exact h

theorem isUnit_of_norm (x : R) (hx : ‖val x‖ = 1) : IsUnit x := by
  have hx0 : val x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hK0 : (x : KT) ≠ 0 := by
    intro h; apply hx0; show ((x : KT) : ℚ_[3]) = 0; rw [h]; rfl
  let y : R := ⟨(x : KT)⁻¹, by
    show ‖(((x : KT)⁻¹ : KT) : ℚ_[3])‖ ≤ 1
    rw [IntermediateField.coe_inv, norm_inv]
    change ‖val x‖⁻¹ ≤ 1
    rw [hx, inv_one]⟩
  refine IsUnit.of_mul_eq_one (b := y) ?_
  apply Subtype.ext
  show (x : KT) * (x : KT)⁻¹ = 1
  exact mul_inv_cancel₀ hK0

theorem norm_of_isUnit (x : R) (hx : IsUnit x) : ‖val x‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : val (u : R) * val (↑u⁻¹ : R) = 1 := by
    rw [← val_mul, Units.mul_inv, val_one]
  have a := val_norm u
  have b := val_norm (↑u⁻¹ : R)
  have h2 : ‖val (u : R)‖ * ‖val (↑u⁻¹ : R)‖ = 1 := by rw [← norm_mul, h1, norm_one]
  nlinarith [norm_nonneg (val (u : R)), norm_nonneg (val (↑u⁻¹ : R))]

theorem isUnit_iff (x : R) : IsUnit x ↔ ‖val x‖ = 1 := ⟨norm_of_isUnit x, isUnit_of_norm x⟩

theorem norm_lt_one (x : ℚ_[3]) (h : ‖x‖ < 1) : ‖x‖ ≤ 3⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Padic.norm_eq_zpow_neg_valuation hx] at h ⊢
  have h3 : (1 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  have hv : 0 < x.valuation := by
    by_contra hc
    push Not at hc
    have : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (-x.valuation) := one_le_zpow₀ h3.le (by omega)
    linarith
  calc ((3 : ℕ) : ℝ) ^ (-x.valuation) ≤ ((3 : ℕ) : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ h3.le (by omega)
    _ = 3⁻¹ := by norm_num

theorem norm_three : ‖val (3 : R)‖ = 3⁻¹ := by
  rw [show val (3 : R) = ((3 : ℕ) : ℚ_[3]) by simp only [val, map_ofNat]; norm_num]
  rw [Padic.norm_p]
  norm_num

theorem irr3 : Irreducible (3 : R) := by
  rw [irreducible_iff]
  constructor
  · rw [isUnit_iff, norm_three]; norm_num
  · intro a b hab
    have hn : ‖val a‖ * ‖val b‖ = 3⁻¹ := by rw [← norm_mul, ← val_mul, ← hab, norm_three]
    by_contra hc
    push Not at hc
    rw [isUnit_iff, isUnit_iff] at hc
    have ha := norm_lt_one _ (lt_of_le_of_ne (val_norm a) hc.1)
    have hb := norm_lt_one _ (lt_of_le_of_ne (val_norm b) hc.2)
    have := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
    rw [hn] at this
    norm_num at this

theorem factor (x : R) (hx : x ≠ 0) : ∃ n : ℕ, Associated ((3 : R) ^ n) x := by
  have hv0 : val x ≠ 0 := by
    intro h; apply hx; apply Subtype.ext; apply Subtype.ext; simpa [val, valHom] using h
  have hxK : (x : KT) ≠ 0 := by intro h; apply hx; exact Subtype.ext h
  have hnorm := Padic.norm_eq_zpow_neg_valuation hv0
  have h3 : (1 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  have hv : 0 ≤ (val x).valuation := by
    by_contra hc
    push Not at hc
    have : (1 : ℝ) < ((3 : ℕ) : ℝ) ^ (-(val x).valuation) := one_lt_zpow₀ h3 (by omega)
    have := val_norm x
    linarith
  refine ⟨(val x).valuation.toNat, ?_⟩
  set n := (val x).valuation.toNat with hn
  have hnv : (n : ℤ) = (val x).valuation := Int.toNat_of_nonneg hv
  -- the unit part
  have h3K : ((3 : KT) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnorm3 : ‖((3 : ℚ_[3]) ^ n)‖ = ((3 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
    have := Padic.norm_p_pow (p := 3) n
    simpa using this
  let u : R := ⟨(x : KT) / 3 ^ n, by
    show ‖(((x : KT) / 3 ^ n : KT) : ℚ_[3])‖ ≤ 1
    rw [IntermediateField.coe_div, norm_div, IntermediateField.coe_pow]
    have e : (((3 : KT) : ℚ_[3])) = 3 := rfl
    rw [e, hnorm3]
    change ‖val x‖ / _ ≤ 1
    rw [hnorm, ← hnv]
    rw [div_self (zpow_ne_zero _ (by norm_num))]⟩
  have hu : ‖val u‖ = 1 := by
    show ‖(((x : KT) / 3 ^ n : KT) : ℚ_[3])‖ = 1
    rw [IntermediateField.coe_div, norm_div, IntermediateField.coe_pow]
    have e : (((3 : KT) : ℚ_[3])) = 3 := rfl
    rw [e, hnorm3]
    change ‖val x‖ / _ = 1
    rw [hnorm, ← hnv]
    rw [div_self (zpow_ne_zero _ (by norm_num))]
  obtain ⟨w, hw⟩ := (isUnit_of_norm u hu)
  refine ⟨w, ?_⟩
  rw [hw]
  apply Subtype.ext
  show (3 : KT) ^ n * ((x : KT) / 3 ^ n) = x
  field_simp

instance dvrR : IsDiscreteValuationRing R :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨3, irr3, fun hx => factor _ hx⟩

/-- `R → ℤ_[3]`. -/
noncomputable def toZp : R →+* ℤ_[3] :=
  valHom.codRestrict (PadicInt.subring 3) (fun x => val_norm x)

theorem coe_toZp (x : R) : ((toZp x : ℤ_[3]) : ℚ_[3]) = val x := rfl

theorem norm_toZp (x : R) : ‖toZp x‖ = ‖val x‖ := by
  rw [PadicInt.norm_def, coe_toZp]

theorem coe_comp_toZp : (PadicInt.Coe.ringHom (p := 3)).comp toZp = valHom := by
  ext x; rfl

theorem valHom_inj : Function.Injective valHom := by
  intro x y h
  apply Subtype.ext; apply Subtype.ext; exact h

theorem mem_max_iff (x : R) : x ∈ IsLocalRing.maximalIdeal R ↔ ‖val x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff]
  constructor
  · intro h; exact lt_of_le_of_ne (val_norm x) h
  · intro h h'; rw [h'] at h; exact lt_irrefl _ h

instance henR : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ := by
    let _ : Algebra R ℤ_[3] := toZp.toAlgebra
    rw [mem_max_iff] at h₁
    rw [isUnit_iff] at h₂
    have ha : f.aeval (toZp a₀) = toZp (f.eval a₀) :=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℤ_[3]) a₀ f
    have hd : f.derivative.aeval (toZp a₀) = toZp (f.derivative.eval a₀) :=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℤ_[3]) a₀ _
    have hnorm : ‖f.aeval (toZp a₀)‖ < ‖f.derivative.aeval (toZp a₀)‖ ^ 2 := by
      rw [ha, hd, norm_toZp, norm_toZp, h₂]; simpa using h₁
    obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hnorm
    rw [hd, norm_toZp, h₂] at hza
    -- `z` is algebraic over `ℚ`
    have hev : Polynomial.eval₂ valHom (z : ℚ_[3]) f = 0 := by
      have := congrArg (PadicInt.Coe.ringHom (p := 3)) hz
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at this
      rw [← coe_comp_toZp]
      exact this
    have halg : IsAlgebraic KT (z : ℚ_[3]) := by
      refine ⟨f.map RS.subtype, (hf.map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hev
    have hmem : (z : ℚ_[3]) ∈ algebraicClosure ℚ ℚ_[3] :=
      mem_algebraicClosure_iff.2 (halg.restrictScalars ℚ)
    let r : R := ⟨⟨(z : ℚ_[3]), hmem⟩, PadicInt.norm_le_one z⟩
    have hr : val r = (z : ℚ_[3]) := rfl
    refine ⟨r, ?_, ?_⟩
    · show f.eval r = 0
      apply valHom_inj
      rw [map_zero, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]
      rw [show valHom r = (z : ℚ_[3]) from hr]
      exact hev
    · rw [mem_max_iff]
      have : ‖val (r - a₀)‖ = ‖z - toZp a₀‖ := by
        rw [PadicInt.norm_def, PadicInt.coe_sub, coe_toZp]
        show ‖valHom (r - a₀)‖ = _
        rw [map_sub]
        rfl
      rw [this]
      exact hza

instance fracR : IsFractionRing R KT := by
  have : FaithfulSMul R KT :=
    (faithfulSMul_iff_algebraMap_injective R KT).2 Subtype.val_injective
  apply IsFractionRing.of_field
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, 1, by simp⟩
  have hz' : ((z : KT) : ℚ_[3]) ≠ 0 := by
    intro h; apply hz; exact Subtype.ext h
  set v := ((z : KT) : ℚ_[3]).valuation
  set n : ℕ := (-v).toNat
  have hnv : -v ≤ (n : ℤ) := Int.self_le_toNat _
  have h3 : (1 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  let x : R := ⟨(3 : KT) ^ n * z, by
    show ‖(((3 : KT) ^ n * z : KT) : ℚ_[3])‖ ≤ 1
    rw [IntermediateField.coe_mul, IntermediateField.coe_pow, norm_mul]
    have e : (((3 : KT) : ℚ_[3])) = 3 := rfl
    rw [e, Padic.norm_eq_zpow_neg_valuation hz']
    have := Padic.norm_p_pow (p := 3) n
    simp only [Nat.cast_ofNat] at this h3 ⊢
    rw [this, ← zpow_add₀ (by norm_num)]
    exact zpow_le_one_of_nonpos₀ h3.le (by omega)⟩
  let y : R := ⟨(3 : KT) ^ n, by
    show ‖(((3 : KT) ^ n : KT) : ℚ_[3])‖ ≤ 1
    rw [IntermediateField.coe_pow]
    have e : (((3 : KT) : ℚ_[3])) = 3 := rfl
    rw [e, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by
      have := Padic.norm_p (p := 3); simp only [Nat.cast_ofNat] at this; rw [this]; norm_num)⟩
  refine ⟨x, y, ?_⟩
  show z = ((3 : KT) ^ n * z) / (3 : KT) ^ n
  field_simp

theorem card_bool_fun : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp

section Uncountable

theorem smul_top_eq {S : Type} [CommRing S] (J : Ideal S) : (J • ⊤ : Submodule S S) = J := by
  rw [smul_eq_mul, Ideal.mul_top]

variable (S : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [hc : IsAdicComplete (IsLocalRing.maximalIdeal S) S]

theorem uncountable_complete : ¬ Countable S := by
  intro hS
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hI := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  set I := IsLocalRing.maximalIdeal S
  have hpow : ∀ n : ℕ, I ^ n = Ideal.span {ϖ ^ n} := by
    intro n; rw [hI, Ideal.span_singleton_pow]
  let sb : (ℕ → Bool) → ℕ → S := fun b n =>
    ∑ i ∈ Finset.range n, if b i then ϖ ^ i else 0
  have hcauchy : ∀ b : ℕ → Bool, ∀ {m n : ℕ}, m ≤ n →
      sb b m ≡ sb b n [SMOD (I ^ m • ⊤ : Submodule S S)] := by
    intro b m n hmn
    rw [SModEq.sub_mem, smul_top_eq, hpow, Ideal.mem_span_singleton]
    have : sb b m - sb b n = -∑ i ∈ Finset.Ico m n, if b i then ϖ ^ i else 0 := by
      simp only [sb]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [this, dvd_neg]
    apply Finset.dvd_sum
    intro i hi
    split_ifs
    · exact pow_dvd_pow ϖ (Finset.mem_Ico.1 hi).1
    · exact dvd_zero _
  have hlim : ∀ b : ℕ → Bool, ∃ L : S, ∀ n, sb b n ≡ L [SMOD (I ^ n • ⊤ : Submodule S S)] :=
    fun b => IsPrecomplete.prec' (sb b) (hcauchy b)
  choose Lf hLf using hlim
  have hinj : Function.Injective Lf := by
    intro b b' hbb
    by_contra hne
    have hex : ∃ i, b i ≠ b' i := by
      by_contra h; push Not at h; exact hne (funext h)
    classical
    let i := Nat.find hex
    have hi : b i ≠ b' i := Nat.find_spec hex
    have hlt : ∀ j < i, b j = b' j := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj h
    have h1 := hLf b (i + 1)
    have h2 := hLf b' (i + 1)
    rw [hbb] at h1
    have h3 : sb b (i + 1) - sb b' (i + 1) ∈ (I ^ (i + 1) • ⊤ : Submodule S S) := by
      rw [← SModEq.sub_mem]; exact h1.trans h2.symm
    rw [smul_top_eq, hpow, Ideal.mem_span_singleton] at h3
    have hdiff : sb b (i + 1) - sb b' (i + 1) =
        (if b i then ϖ ^ i else 0) - (if b' i then ϖ ^ i else 0) := by
      simp only [sb, Finset.sum_range_succ]
      have : ∑ x ∈ Finset.range i, (if b x then ϖ ^ x else 0) =
          ∑ x ∈ Finset.range i, (if b' x then ϖ ^ x else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hlt j (Finset.mem_range.1 hj)]
      rw [this]; ring
    rw [hdiff] at h3
    have h4 : ϖ ^ (i + 1) ∣ ϖ ^ i := by
      cases hb : b i <;> cases hb' : b' i <;> rw [hb, hb'] at hi h3 <;> simp at hi h3
      all_goals first | exact dvd_neg.1 h3 | exact h3
    obtain ⟨c, hc'⟩ := h4
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    have : ϖ ^ i * (1 - ϖ * c) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hc']; ring
    rcases mul_eq_zero.1 this with h | h
    · exact hϖ0 (pow_eq_zero_iff'.1 h).1
    · exact hϖ.not_isUnit (IsUnit.of_mul_eq_one (b := c) (by linear_combination -h))
  have hcount : Countable (ℕ → Bool) := hinj.countable
  have hc2 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [card_bool_fun] at hc2
  exact Cardinal.aleph0_lt_continuum.not_ge hc2

end Uncountable

end OMA.P95938

open OMA.S_mo_95938 OMA.P95938 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95938.main) := by
  intro h
  have hK : IsHenselianField KT :=
    ⟨R, inferInstance, inferInstance, dvrR, henR, inferInstance, fracR⟩
  obtain ⟨L, ⟨S, _, _, _, _, _, hfr⟩, -⟩ := h KT hK
  have inj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have : Countable KT := KT_countable
  have hS : Countable S := inj.countable
  exact uncountable_complete S hS
