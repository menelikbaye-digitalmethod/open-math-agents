import OMAStatements.S_mo_271498

namespace OMA.P_mo_271498

open Classical

noncomputable def RSubring : Subring (PowerSeries ℂ) where
  carrier := {f | (PowerSeries.constantCoeff f).im = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Complex.mul_im] at ha hb ⊢
    rw [ha, hb]
    ring
  one_mem' := by simp
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  neg_mem' {a} ha := by simp_all

abbrev R := ↥RSubring

lemma mem_R_iff (f : PowerSeries ℂ) : f ∈ RSubring ↔ (PowerSeries.constantCoeff f).im = 0 := Iff.rfl

lemma mem_R_C_real (r : ℝ) : PowerSeries.C (r : ℂ) ∈ RSubring := by
  rw [mem_R_iff, PowerSeries.constantCoeff_C, Complex.ofReal_im]

noncomputable def xX : R :=
  ⟨PowerSeries.X, by rw [mem_R_iff, PowerSeries.constantCoeff_X, Complex.zero_im]⟩

lemma isUnit_iff_coeff0_ne_zero (x : R) :
    IsUnit x ↔ PowerSeries.constantCoeff x.1 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have hu : (u.1 : PowerSeries ℂ) * (u⁻¹.1 : PowerSeries ℂ) = 1 :=
      congrArg Subtype.val u.mul_inv
    have hc := congrArg PowerSeries.constantCoeff hu
    rw [map_mul, map_one, h, zero_mul] at hc
    exact one_ne_zero hc.symm
  · intro h
    have him : (PowerSeries.constantCoeff (x.1⁻¹)).im = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_inv, if_pos rfl]
      have hx0 : (PowerSeries.constantCoeff x.1).im = 0 := x.2
      rw [Complex.inv_im, hx0, neg_zero, zero_div]
    refine isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, him⟩, Subtype.ext ?_⟩
    exact PowerSeries.mul_inv_cancel x.1 h

instance : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    by_cases h : PowerSeries.constantCoeff x.1 = 0
    · right
      rw [isUnit_iff_coeff0_ne_zero]
      simp [h]
    · left
      exact (isUnit_iff_coeff0_ne_zero x).mpr h

lemma mem_max_iff (x : R) :
    x ∈ IsLocalRing.maximalIdeal R ↔ PowerSeries.constantCoeff x.1 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_coeff0_ne_zero, not_not]

lemma mem_max_pow_iff (d : ℕ) (x : R) :
    x ∈ (IsLocalRing.maximalIdeal R) ^ d ↔ ∀ j < d, PowerSeries.coeff j x.1 = 0 := by
  constructor
  · intro hx
    induction d generalizing x with
    | zero => intro j hj; omega
    | succ d ih =>
      rw [pow_succ'] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb j hj
        rw [mem_max_iff] at ha
        rw [Subring.coe_mul, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        rcases eq_or_ne uv.1 0 with h0 | hne
        · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
        · have hv : uv.2 < d := by omega
          rw [ih b hb uv.2 hv, mul_zero]
      · intro u v hu hv j hj
        change PowerSeries.coeff j (u.1 + v.1) = 0
        rw [map_add, hu j hj, hv j hj, add_zero]
  · intro h
    cases d with
    | zero => simp
    | succ d =>
      have hxX : xX ∈ IsLocalRing.maximalIdeal R := by
        rw [mem_max_iff]
        exact PowerSeries.constantCoeff_X
      let g : PowerSeries ℂ := PowerSeries.mk fun t => PowerSeries.coeff (t + (d + 1)) x.1
      let y : R := ⟨PowerSeries.X * g, by
        rw [mem_R_iff, map_mul, PowerSeries.constantCoeff_X, zero_mul, Complex.zero_im]⟩
      have hy : y ∈ IsLocalRing.maximalIdeal R := by
        rw [mem_max_iff]
        change PowerSeries.constantCoeff (PowerSeries.X * g) = 0
        rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
      have hxy : x = xX ^ d * y := by
        apply Subtype.ext
        ext j
        rw [Subring.coe_mul, SubmonoidClass.coe_pow]
        change PowerSeries.coeff j x.1 =
          PowerSeries.coeff j (PowerSeries.X ^ d * (PowerSeries.X * g))
        have hmul : PowerSeries.X ^ d * (PowerSeries.X * g) = PowerSeries.X ^ (d + 1) * g := by
          rw [← mul_assoc, ← pow_succ]
        rw [hmul, PowerSeries.coeff_X_pow_mul']
        split_ifs with hj
        · simp [g, Nat.sub_add_cancel hj]
        · exact h j (not_le.mp hj)
      rw [hxy, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hxX d) hy

lemma pow_succ_le_of_exists_coeff {I : Ideal R} {k : ℕ}
    (hI_le : ∀ g ∈ I, ∀ j < k, PowerSeries.coeff j g.1 = 0)
    (f₀ : R) (hf₀ : f₀ ∈ I) (hf₀k : PowerSeries.coeff k f₀.1 ≠ 0) :
    (IsLocalRing.maximalIdeal R) ^ (k + 1) ≤ I := by
  let u : PowerSeries ℂ := PowerSeries.mk fun t => PowerSeries.coeff (t + k) f₀.1
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [u] using hf₀k
  have hf₀_eq : f₀.1 = PowerSeries.X ^ k * u := by
    ext j
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hj
    · simp [u, Nat.sub_add_cancel hj]
    · exact hI_le f₀ hf₀ j (not_le.mp hj)
  intro y hy
  rw [mem_max_pow_iff] at hy
  let v : PowerSeries ℂ := PowerSeries.mk fun t => PowerSeries.coeff (t + (k + 1)) y.1
  have hy_eq : y.1 = PowerSeries.X ^ (k + 1) * v := by
    ext j
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hj
    · simp [v, Nat.sub_add_cancel hj]
    · exact hy j (not_le.mp hj)
  let q : R := ⟨PowerSeries.X * v * u⁻¹, by
    rw [mem_R_iff, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_mul,
      Complex.zero_im]⟩
  have hqf : y = q * f₀ := by
    apply Subtype.ext
    rw [Subring.coe_mul, hy_eq, hf₀_eq]
    dsimp [q]
    calc PowerSeries.X ^ (k + 1) * v
        = PowerSeries.X * v * (PowerSeries.X ^ k * (u⁻¹ * u)) := by
          rw [PowerSeries.inv_mul_cancel u hu0, mul_one]; ring
      _ = PowerSeries.X * v * u⁻¹ * (PowerSeries.X ^ k * u) := by ring
  rw [hqf]
  exact I.mul_mem_left q hf₀

lemma sandwich_ideal {I : Ideal R} (hI_ne : I ≠ ⊥) (hI_max : I ≤ IsLocalRing.maximalIdeal R) :
    ∃ k ≥ 1, ∃ f₀ ∈ I, PowerSeries.coeff k f₀.1 ≠ 0 ∧
      (IsLocalRing.maximalIdeal R) ^ (k + 1) ≤ I ∧ I ≤ (IsLocalRing.maximalIdeal R) ^ k := by
  have hex : ∃ k : ℕ, ∃ f ∈ I, PowerSeries.coeff k f.1 ≠ 0 := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
    have hf1 : f.1 ≠ 0 := fun h => hf0 (Subtype.ext h)
    obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k f.1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hf1 (PowerSeries.ext h)
    exact ⟨k, f, hf, hk⟩
  classical
  let k := Nat.find hex
  obtain ⟨f₀, hf₀, hf₀k⟩ := Nat.find_spec hex
  have hI_le : ∀ g ∈ I, ∀ j < k, PowerSeries.coeff j g.1 = 0 := by
    intro g hg j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨g, hg, hne⟩
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    change PowerSeries.coeff k f₀.1 ≠ 0 at hf₀k
    rw [hk0, PowerSeries.coeff_zero_eq_constantCoeff] at hf₀k
    exact hf₀k ((mem_max_iff f₀).mp (hI_max hf₀))
  refine ⟨k, hk1, f₀, hf₀, hf₀k, pow_succ_le_of_exists_coeff hI_le f₀ hf₀ hf₀k, ?_⟩
  intro g hg
  rw [mem_max_pow_iff]
  exact hI_le g hg

lemma max_pow_fg (d : ℕ) : ((IsLocalRing.maximalIdeal R) ^ d).FG := by
  cases d with
  | zero =>
    rw [pow_zero]
    exact ⟨{1}, by simp⟩
  | succ d =>
    let e0 : R := xX ^ (d + 1)
    let e1 : R := ⟨PowerSeries.C Complex.I * PowerSeries.X ^ (d + 1), by
      rw [mem_R_iff, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero d),
        mul_zero, Complex.zero_im]⟩
    have he0 : e0 ∈ (IsLocalRing.maximalIdeal R) ^ (d + 1) := by
      rw [mem_max_pow_iff]
      intro j hj
      change PowerSeries.coeff j (PowerSeries.X ^ (d + 1) : PowerSeries ℂ) = 0
      rw [PowerSeries.coeff_X_pow, if_neg hj.ne]
    have he1 : e1 ∈ (IsLocalRing.maximalIdeal R) ^ (d + 1) := by
      rw [mem_max_pow_iff]
      intro j hj
      change PowerSeries.coeff j (PowerSeries.C Complex.I * PowerSeries.X ^ (d + 1)) = 0
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg hj.ne]
    refine ⟨({e0, e1} : Finset R), le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro y hy
      rw [mem_max_pow_iff] at hy
      let v : PowerSeries ℂ := PowerSeries.mk fun t => PowerSeries.coeff (t + (d + 1)) y.1
      have hy_eq : y.1 = PowerSeries.X ^ (d + 1) * v := by
        ext j
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hj
        · simp [v, Nat.sub_add_cancel hj]
        · exact hy j (not_le.mp hj)
      let c := PowerSeries.constantCoeff v
      let q0 : R := ⟨PowerSeries.C (c.re : ℂ) + (v - PowerSeries.C c), by
        rw [mem_R_iff, map_add, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]
        change ((c.re : ℂ) + (c - c)).im = 0
        simp⟩
      let q1 : R := ⟨PowerSeries.C (c.im : ℂ), mem_R_C_real c.im⟩
      have hdecomp : y = q0 * e0 + q1 * e1 := by
        apply Subtype.ext
        change y.1 = q0.1 * e0.1 + q1.1 * e1.1
        rw [hy_eq]
        dsimp [q0, q1, e1]
        have he0_val : e0.1 = PowerSeries.X ^ (d + 1) := rfl
        rw [he0_val]
        have hc : (c.re : ℂ) + (c.im : ℂ) * Complex.I = c := Complex.re_add_im c
        calc PowerSeries.X ^ (d + 1) * v
            = PowerSeries.X ^ (d + 1) * (PowerSeries.C c + (v - PowerSeries.C c)) := by ring
          _ = PowerSeries.X ^ (d + 1) *
              (PowerSeries.C ((c.re : ℂ) + (c.im : ℂ) * Complex.I) + (v - PowerSeries.C c)) := by
              rw [hc]
          _ = (PowerSeries.C (c.re : ℂ) + (v - PowerSeries.C c)) * PowerSeries.X ^ (d + 1) +
              PowerSeries.C (c.im : ℂ) * (PowerSeries.C Complex.I * PowerSeries.X ^ (d + 1)) := by
              rw [map_add, map_mul]
              ring
      rw [hdecomp]
      exact Ideal.add_mem (Ideal.span (({e0, e1} : Finset R) : Set R))
        (Ideal.mul_mem_left _ q0 (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ q1 (Ideal.subset_span (by simp)))

lemma isNoetherianRing_R : IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases htop : I = ⊤
  · subst htop; exact ⟨{1}, by simp⟩
  by_cases hbot : I = ⊥
  · subst hbot; exact Submodule.fg_bot
  have hI_max : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal htop
  obtain ⟨k, _, _, _, _, hlow, hup⟩ := sandwich_ideal hbot hI_max
  let rCast : ℝ →+* R :=
    { toFun := fun r => ⟨PowerSeries.C (r : ℂ), mem_R_C_real r⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let S_ℂ : Submodule ℝ ℂ :=
    { carrier := {z | ∃ g ∈ I, PowerSeries.coeff k g.1 = z}
      add_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ =>
        ⟨g₁ + g₂, I.add_mem hg₁ hg₂, by simp [h₁, h₂]⟩
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      smul_mem' := fun r z ⟨g, hg, hz⟩ =>
        ⟨rCast r * g, I.mul_mem_left _ hg, by
          simp [rCast, Subring.coe_mul, hz]⟩ }
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian S_ℂ
  classical
  have hchoose : ∀ z ∈ T, ∃ g ∈ I, PowerSeries.coeff k g.1 = z := fun z hz => by
    have hzS : z ∈ S_ℂ := hT ▸ Submodule.subset_span hz
    exact hzS
  let gs : Finset R := T.attach.image fun z => (hchoose z.1 z.2).choose
  have hgs_sub : (gs : Set R) ⊆ I := by
    intro g hg
    simp only [gs, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists] at hg
    obtain ⟨z, hz, rfl⟩ := hg
    exact (hchoose z hz).choose_spec.1
  obtain ⟨M, hM⟩ := max_pow_fg (k + 1)
  refine ⟨gs ∪ M, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_union, Ideal.span_union, sup_le_iff]
    exact ⟨Ideal.span_le.mpr hgs_sub, hM ▸ hlow⟩
  · intro g hg
    have hgS : PowerSeries.coeff k g.1 ∈ S_ℂ := ⟨g, hg, rfl⟩
    rw [← hT, Submodule.mem_span_finset] at hgS
    obtain ⟨c, _, hc⟩ := hgS
    let g' : R := ∑ z ∈ T.attach, rCast (c z.1) * (hchoose z.1 z.2).choose
    have hg'_mem : g' ∈ Ideal.span (gs : Set R) := by
      refine Ideal.sum_mem _ fun z _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      simp only [gs, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨z.1, z.2, rfl⟩
    have hg'_coeff : PowerSeries.coeff k g'.1 = PowerSeries.coeff k g.1 := by
      rw [← hc]
      simp only [g', AddSubmonoidClass.coe_finsetSum, map_sum, Subring.coe_mul]
      dsimp [rCast]
      have hsum : ∀ (z : {x // x ∈ T}),
          PowerSeries.coeff k (PowerSeries.C (c z.1 : ℂ) * ((hchoose z.1 z.2).choose).1) =
            c z.1 • z.1 := by
        intro z
        rw [PowerSeries.coeff_C_mul, (hchoose z.1 z.2).choose_spec.2, Complex.real_smul]
      simp_rw [hsum]
      exact Finset.sum_attach T fun x => c x • x
    have hdiff : g - g' ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) := by
      rw [mem_max_pow_iff]
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · have hg'_in : g' ∈ I := Ideal.span_le.mpr hgs_sub hg'_mem
        rw [AddSubgroupClass.coe_sub, map_sub,
          (mem_max_pow_iff k g).mp (hup hg) j hlt,
          (mem_max_pow_iff k g').mp (hup hg'_in) j hlt, sub_self]
      · rw [AddSubgroupClass.coe_sub, map_sub, hg'_coeff, sub_self]
    have hdiff_span : g - g' ∈ Ideal.span (M : Set R) := hM ▸ hdiff
    have hg'_span : g' ∈ Ideal.span (gs ∪ M : Set R) :=
      Ideal.span_mono Set.subset_union_left hg'_mem
    have hdiff_span' : g - g' ∈ Ideal.span (gs ∪ M : Set R) :=
      Ideal.span_mono Set.subset_union_right hdiff_span
    simpa using Ideal.add_mem _ hdiff_span' hg'_span

lemma ringKrullDim_R : ringKrullDim R = 1 := by
  have hm_prime : (IsLocalRing.maximalIdeal R).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  have hm_ne : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro h
    have hx : xX ∈ IsLocalRing.maximalIdeal R := by
      rw [mem_max_iff]
      exact PowerSeries.constantCoeff_X
    rw [h, Ideal.mem_bot] at hx
    have : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℂ) = 0 := by
      simpa [xX] using congrArg (fun z : R => PowerSeries.coeff 1 z.1) hx
    simp at this
  have h1_le : (1 : WithBot ℕ∞) ≤ ringKrullDim R := by
    change ((1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R)
    rw [Order.le_krullDim_iff]
    refine ⟨⟨1, ![⟨⊥, Ideal.isPrime_bot⟩, ⟨IsLocalRing.maximalIdeal R, hm_prime⟩], ?_⟩, rfl⟩
    intro i
    fin_cases i
    exact lt_of_le_of_ne bot_le (fun h => hm_ne (congrArg PrimeSpectrum.asIdeal h).symm)
  have h_trichotomy : ∀ P : PrimeSpectrum R,
      P.asIdeal = ⊥ ∨ P.asIdeal = IsLocalRing.maximalIdeal R := by
    intro P
    by_cases hbot : P.asIdeal = ⊥
    · left; exact hbot
    · right
      have hP_max : P.asIdeal ≤ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal P.isPrime.ne_top
      obtain ⟨k, _, _, _, _, hlow, _⟩ := sandwich_ideal hbot hP_max
      exact le_antisymm hP_max (P.isPrime.le_of_pow_le hlow)
  have hle_1 : ringKrullDim R ≤ 1 := by
    classical
    let f : PrimeSpectrum R → Fin 2 := fun P => if P.asIdeal = ⊥ then 0 else 1
    have hf : StrictMono f := by
      intro P Q hPQ
      rcases h_trichotomy P with hP | hP <;> rcases h_trichotomy Q with hQ | hQ
      · exact absurd (PrimeSpectrum.ext (hP.trans hQ.symm)) hPQ.ne
      · simp [f, hP, hQ, hm_ne]
      · exfalso
        have hlt : P.asIdeal < Q.asIdeal := hPQ
        rw [hP, hQ] at hlt
        exact not_lt_of_ge bot_le hlt
      · exact absurd (PrimeSpectrum.ext (hP.trans hQ.symm)) hPQ.ne
    have hle : ringKrullDim R ≤ Order.krullDim (Fin 2) :=
      Order.krullDim_le_of_strictMono f hf
    have hfin : Order.krullDim (Fin 2) ≤ 1 := by
      by_contra hgt
      have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (Fin 2) := by
        rw [not_le] at hgt
        cases hk : Order.krullDim (Fin 2) with
        | bot => simp [hk] at hgt
        | coe a =>
          rw [hk] at hgt
          have ha : (1 : ℕ∞) < a := WithBot.coe_lt_coe.mp hgt
          have h2a : (2 : ℕ∞) ≤ a := by
            cases a with
            | top => exact le_top
            | coe m =>
              have hm : 1 < m := by exact_mod_cast ha
              exact_mod_cast hm
          exact WithBot.coe_le_coe.mpr h2a
      rw [Order.le_krullDim_iff] at h2
      obtain ⟨l, hl⟩ := h2
      have h01 : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ := l.step ⟨0, by omega⟩
      have h12 : l ⟨1, by omega⟩ < l ⟨2, by omega⟩ := l.step ⟨1, by omega⟩
      omega
    exact hle.trans hfin
  exact le_antisymm hle_1 h1_le

lemma isAdicComplete_R : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
  refine @IsAdicComplete.mk R _ (IsLocalRing.maximalIdeal R) R _ _ ⟨?_⟩ ⟨?_⟩
  · intro x hx
    apply Subtype.ext
    ext j
    have hmem : x ∈ (IsLocalRing.maximalIdeal R) ^ (j + 1) := by
      have h := hx (j + 1)
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h
      exact h
    exact (mem_max_pow_iff (j + 1) x).mp hmem j (Nat.lt_succ_self j)
  · intro f hf
    let L_ps : PowerSeries ℂ := PowerSeries.mk fun j => PowerSeries.coeff j (f (j + 1)).1
    have hL_im : (PowerSeries.constantCoeff L_ps).im = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      dsimp [L_ps]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff]
      exact (f 1).2
    let L : R := ⟨L_ps, hL_im⟩
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_max_pow_iff]
    intro j hj
    have hfn : f (j + 1) - f n ∈ (IsLocalRing.maximalIdeal R) ^ (j + 1) := by
      have h := hf (Nat.succ_le_of_lt hj)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      exact h
    have hcoeff : PowerSeries.coeff j (f (j + 1)).1 = PowerSeries.coeff j (f n).1 := by
      have h0 := (mem_max_pow_iff (j + 1) (f (j + 1) - f n)).mp hfn j (Nat.lt_succ_self j)
      rw [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero] at h0
      exact h0
    rw [AddSubgroupClass.coe_sub, map_sub, ← hcoeff]
    simp [L, L_ps]

lemma coeff_mul_of_mem_max_pow {d : ℕ} (r : R) {x : R}
    (hx : x ∈ (IsLocalRing.maximalIdeal R) ^ d) :
    PowerSeries.coeff d (r.1 * x.1) =
      PowerSeries.constantCoeff r.1 * PowerSeries.coeff d x.1 := by
  rw [PowerSeries.coeff_mul]
  have hx0 : ∀ j < d, PowerSeries.coeff j x.1 = 0 := (mem_max_pow_iff d x).mp hx
  rw [Finset.sum_eq_single (0, d)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro uv huv hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have huv1 : uv.1 ≠ 0 := by
      intro h0
      apply hne
      ext <;> [exact h0; omega]
    have hv : uv.2 < d := by omega
    rw [hx0 uv.2 hv, mul_zero]
  · intro h
    exfalso
    exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d))

lemma length_max_pow (d : ℕ) (hd : 1 ≤ d) :
    Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ d) = ((2 * d - 1 : ℕ) : ℕ∞) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [pow_one]
    simp only [mul_one, Nat.reduceSub]
    exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R, IsLocalRing.maximalIdeal.isMaximal R,
        ⟨LinearEquiv.refl R _⟩⟩)
  | succ d hd ih =>
    let m := IsLocalRing.maximalIdeal R
    let g : (R ⧸ m ^ (d + 1)) →ₗ[R] (R ⧸ m ^ d) :=
      Submodule.factor (Ideal.pow_le_pow_right (Nat.le_succ d))
    have hlen_add :
        Module.length R (R ⧸ m ^ (d + 1)) =
          Module.length R (LinearMap.ker g) + Module.length R (R ⧸ m ^ d) :=
      Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
        (LinearMap.ker g).injective_subtype (Submodule.factor_surjective _)
        (LinearMap.exact_subtype_ker_map g)
    let md : Submodule R R := m ^ d
    let q : md →ₗ[R] LinearMap.ker g :=
      { toFun := fun x => ⟨Ideal.Quotient.mk (m ^ (d + 1)) x.1, by
          change Submodule.mkQ (m ^ d) x.1 = 0
          exact (Submodule.Quotient.mk_eq_zero (m ^ d)).mpr x.2⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun r x => Subtype.ext (by
          change Submodule.Quotient.mk (p := m ^ (d + 1)) (r • x.1) =
            r • Submodule.Quotient.mk (p := m ^ (d + 1)) x.1
          rw [Submodule.Quotient.mk_smul]) }
    have hq_surj : Function.Surjective q := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx : x ∈ m ^ d := (Submodule.Quotient.mk_eq_zero (m ^ d)).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hK_equiv : (md ⧸ LinearMap.ker q) ≃ₗ[R] LinearMap.ker g :=
      LinearMap.quotKerEquivOfSurjective q hq_surj
    let π₀ : md →ₗ[R] (R ⧸ m) :=
      { toFun := fun x => Ideal.Quotient.mk m
          ⟨PowerSeries.C ((PowerSeries.coeff d x.1.1).im : ℂ),
            mem_R_C_real (PowerSeries.coeff d x.1.1).im⟩
        map_add' := fun x y => by
          rw [← map_add]
          congr 1
          apply Subtype.ext
          change PowerSeries.C (((PowerSeries.coeff d (x.1.1 + y.1.1)).im : ℂ)) =
            PowerSeries.C (((PowerSeries.coeff d x.1.1).im : ℂ)) +
              PowerSeries.C (((PowerSeries.coeff d y.1.1).im : ℂ))
          rw [map_add, Complex.add_im, Complex.ofReal_add, map_add]
        map_smul' := fun r x => by
          have hr_im : (PowerSeries.constantCoeff r.1).im = 0 := r.2
          have hcoeff : (PowerSeries.coeff d (r.1 * x.1.1)).im =
              (PowerSeries.constantCoeff r.1).re * (PowerSeries.coeff d x.1.1).im := by
            rw [coeff_mul_of_mem_max_pow r x.2, Complex.mul_im, hr_im, zero_mul, add_zero]
          change Ideal.Quotient.mk m ⟨PowerSeries.C ((PowerSeries.coeff d (r.1 * x.1.1)).im : ℂ), _⟩ =
            Ideal.Quotient.mk m r *
              Ideal.Quotient.mk m ⟨PowerSeries.C ((PowerSeries.coeff d x.1.1).im : ℂ), _⟩
          rw [← map_mul]
          symm
          rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_max_iff]
          rw [AddSubgroupClass.coe_sub, map_sub, Subring.coe_mul, map_mul,
            PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, hcoeff]
          apply Complex.ext
          · simp [Complex.mul_re, hr_im]
          · simp [Complex.mul_im, hr_im] }
    have hker_le : LinearMap.ker q ≤ LinearMap.ker π₀ := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hx1 : x.1 ∈ m ^ (d + 1) := by
        have := congrArg Subtype.val hx
        exact (Ideal.Quotient.eq_zero_iff_mem).mp this
      have hcd : PowerSeries.coeff d x.1.1 = 0 := (mem_max_pow_iff (d + 1) x.1).mp hx1 d (Nat.lt_succ_self d)
      dsimp [π₀]
      simp only [hcd, Complex.zero_im, Complex.ofReal_zero, map_zero]
      rfl
    let π : (md ⧸ LinearMap.ker q) →ₗ[R] (R ⧸ m) :=
      (LinearMap.ker q).liftQ π₀ hker_le
    have hπ_surj : Function.Surjective π := by
      have hd0 : d ≠ 0 := by omega
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      let a_ps : PowerSeries ℂ :=
        PowerSeries.C (((PowerSeries.constantCoeff r.1).re : ℂ) * Complex.I) * PowerSeries.X ^ d
      have ha_mem : a_ps ∈ RSubring := by
        show (PowerSeries.constantCoeff a_ps).im = 0
        dsimp [a_ps]
        rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hd0, mul_zero,
          Complex.zero_im]
      let a : R := ⟨a_ps, ha_mem⟩
      have ha : a ∈ md := by
        rw [show md = m ^ d from rfl, mem_max_pow_iff]
        intro j hj
        change PowerSeries.coeff j a_ps = 0
        dsimp [a_ps]
        rw [PowerSeries.coeff_C_mul_X_pow, if_neg hj.ne]
      refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
      change π₀ ⟨a, ha⟩ = Ideal.Quotient.mk m r
      dsimp [π₀]
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_max_iff]
      have hcd : PowerSeries.coeff d a.1 =
          ((PowerSeries.constantCoeff r.1).re : ℂ) * Complex.I := by
        change PowerSeries.coeff d a_ps = _
        dsimp [a_ps]
        rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
      have hr0 : ((PowerSeries.constantCoeff r.1).re : ℂ) = PowerSeries.constantCoeff r.1 := by
        apply Complex.ext
        · simp
        · exact r.2.symm
      rw [AddSubgroupClass.coe_sub, map_sub, PowerSeries.constantCoeff_C, hcd]
      simp [hr0]
    let xXd : R := xX ^ d
    have hxXd_d : PowerSeries.coeff d xXd.1 = 1 := by
      change PowerSeries.coeff d (PowerSeries.X ^ d : PowerSeries ℂ) = 1
      rw [PowerSeries.coeff_X_pow, if_pos rfl]
    have hxXd : xXd ∈ md := by
      rw [show md = m ^ d from rfl, mem_max_pow_iff]
      intro j hj
      change PowerSeries.coeff j (PowerSeries.X ^ d : PowerSeries ℂ) = 0
      rw [PowerSeries.coeff_X_pow, if_neg hj.ne]
    let ι₀ : R →ₗ[R] (md ⧸ LinearMap.ker q) :=
      { toFun := fun r => Submodule.Quotient.mk ⟨r * xXd, md.smul_mem r hxXd⟩
        map_add' := fun a b => by
          rw [← Submodule.Quotient.mk_add]
          congr 1
          apply Subtype.ext
          simp [add_mul]
        map_smul' := fun r a => by
          rw [← Submodule.Quotient.mk_smul]
          congr 1
          apply Subtype.ext
          simp [smul_eq_mul, mul_assoc] }
    have hm_le_ker : m ≤ LinearMap.ker ι₀ := by
      intro r hr
      rw [LinearMap.mem_ker]
      dsimp [ι₀]
      rw [Submodule.Quotient.mk_eq_zero]
      change q ⟨r * xXd, _⟩ = 0
      apply Subtype.ext
      change Ideal.Quotient.mk (m ^ (d + 1)) (r * xXd) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
      exact Ideal.mul_mem_mul hr hxXd
    let ι : (R ⧸ m) →ₗ[R] (md ⧸ LinearMap.ker q) := m.liftQ ι₀ hm_le_ker
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hy0 : q ⟨r * xXd, md.smul_mem r hxXd⟩ = 0 := by
        have := (Submodule.Quotient.mk_eq_zero _).mp hy
        exact this
      have hmem : r * xXd ∈ m ^ (d + 1) := (Ideal.Quotient.eq_zero_iff_mem).mp (congrArg Subtype.val hy0)
      have hcd := (mem_max_pow_iff (d + 1) (r * xXd)).mp hmem d (Nat.lt_succ_self d)
      rw [Subring.coe_mul, coeff_mul_of_mem_max_pow r hxXd] at hcd
      rw [hxXd_d, mul_one] at hcd
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_max_iff r).mpr hcd)
    have hexact : Function.Exact ι π := by
      rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro z hz
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective (p := LinearMap.ker q) z
        rw [LinearMap.mem_ker] at hz
        have him : (PowerSeries.coeff d x.1).im = 0 := by
          have hz' : (⟨PowerSeries.C ((PowerSeries.coeff d x.1).im : ℂ),
              mem_R_C_real (PowerSeries.coeff d x.1).im⟩ : R) ∈ m :=
            (Ideal.Quotient.eq_zero_iff_mem).mp hz
          rw [mem_max_iff, PowerSeries.constantCoeff_C] at hz'
          exact_mod_cast hz'
        let r : R := ⟨PowerSeries.C (PowerSeries.coeff d x.1), him⟩
        refine ⟨Ideal.Quotient.mk m r, ?_⟩
        change Submodule.Quotient.mk (p := LinearMap.ker q) ⟨r * xXd, _⟩ =
          Submodule.Quotient.mk (p := LinearMap.ker q) ⟨x, hx⟩
        rw [Submodule.Quotient.eq, LinearMap.mem_ker]
        change q ⟨r * xXd - x, _⟩ = 0
        apply Subtype.ext
        change Ideal.Quotient.mk (m ^ (d + 1)) (r * xXd - x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_max_pow_iff]
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · rw [AddSubgroupClass.coe_sub, map_sub,
            (mem_max_pow_iff d (r * xXd)).mp (md.smul_mem r hxXd) j hlt,
            (mem_max_pow_iff d x).mp hx j hlt, sub_self]
        · rw [AddSubgroupClass.coe_sub, map_sub, Subring.coe_mul, coeff_mul_of_mem_max_pow r hxXd,
            hxXd_d, mul_one]
          simp [r]
      · intro z hz
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hz
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [LinearMap.mem_ker]
        change π₀ ⟨r * xXd, md.smul_mem r hxXd⟩ = 0
        have hcd : PowerSeries.coeff d (r * xXd).1 = PowerSeries.constantCoeff r.1 := by
          rw [Subring.coe_mul, coeff_mul_of_mem_max_pow r hxXd, hxXd_d, mul_one]
        dsimp [π₀]
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_max_iff, PowerSeries.constantCoeff_C,
          ← Subring.coe_mul, hcd, r.2, Complex.ofReal_zero]
    have hlen1 : Module.length R (R ⧸ m) = 1 :=
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
        ⟨m, IsLocalRing.maximalIdeal.isMaximal R, ⟨LinearEquiv.refl R _⟩⟩)
    have hlen_quot : Module.length R (md ⧸ LinearMap.ker q) = 2 := by
      rw [Module.length_eq_add_of_exact ι π hι_inj hπ_surj hexact, hlen1]
      norm_num
    have hlen_K : Module.length R (LinearMap.ker g) = 2 := by
      rw [← hK_equiv.length_eq, hlen_quot]
    rw [hlen_add, hlen_K, ih]
    have hnat : 2 + (2 * d - 1) = 2 * (d + 1) - 1 := by omega
    norm_cast

end OMA.P_mo_271498

open OMA.P_mo_271498 in
theorem OMA.solution : type_of% @OMA.S_mo_271498.main := by
  refine ⟨R, inferInstance, inferInstance, isNoetherianRing_R, inferInstance,
    ringKrullDim_R, isAdicComplete_R, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨I, hI_prim, hI_fin, hI_tend⟩ := hN (2 * (N + 1) + 1) (by omega) |>.resolve_left (by omega)
  have hI_max : I ≤ IsLocalRing.maximalIdeal R := hI_prim.1
  have hI_ne : I ≠ ⊥ := by
    obtain ⟨n, hn⟩ := hI_prim.2
    intro hbot
    rw [hbot, le_bot_iff] at hn
    cases n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top] at hn
      have h1 : (1 : R) ∈ (⊥ : Ideal R) := hn ▸ trivial
      exact one_ne_zero h1
    | succ n =>
      have hx : (xX ^ (n + 1)) ∈ (IsLocalRing.maximalIdeal R) ^ (n + 1) := by
        rw [mem_max_pow_iff]
        intro j hj
        change PowerSeries.coeff j (PowerSeries.X ^ (n + 1) : PowerSeries ℂ) = 0
        rw [PowerSeries.coeff_X_pow, if_neg hj.ne]
      rw [hn, Ideal.mem_bot] at hx
      have h1 : PowerSeries.coeff (n + 1) (PowerSeries.X ^ (n + 1) : PowerSeries ℂ) = 0 := by
        simpa [xX] using congrArg (fun z : R => PowerSeries.coeff (n + 1) z.1) hx
      simp at h1
  obtain ⟨k, hk1, f₀, hf₀, hf₀k, _, hup⟩ := sandwich_ideal hI_ne hI_max
  have hpow_sandwich : ∀ n ≥ 1,
      (IsLocalRing.maximalIdeal R) ^ (n * k + 1) ≤ I ^ n ∧
      I ^ n ≤ (IsLocalRing.maximalIdeal R) ^ (n * k) := by
    intro n hn1
    constructor
    · have hf₀n : f₀ ^ n ∈ I ^ n := Ideal.pow_mem_pow hf₀ n
      have hf₀n_le : ∀ g ∈ I ^ n, ∀ j < n * k, PowerSeries.coeff j g.1 = 0 := by
        intro g hg j hj
        have hg_pow : g ∈ (IsLocalRing.maximalIdeal R) ^ (n * k) := by
          have : I ^ n ≤ ((IsLocalRing.maximalIdeal R) ^ k) ^ n := by
            clear hg j hj hf₀n hn1
            induction n with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ, pow_succ]
              exact Ideal.mul_mono ihm hup
          rw [← pow_mul, mul_comm k n] at this
          exact this hg
        exact (mem_max_pow_iff (n * k) g).mp hg_pow j hj
      have hf₀n_coeff : PowerSeries.coeff (n * k) (f₀ ^ n).1 ≠ 0 := by
        have hu : PowerSeries.coeff (n * k) (f₀.1 ^ n) = (PowerSeries.coeff k f₀.1) ^ n := by
          clear hf₀n hf₀n_le hn1
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Nat.succ_mul, pow_succ, pow_succ, PowerSeries.coeff_mul]
            rw [Finset.sum_eq_single (m * k, k)]
            · rw [ihm]
            · intro uv huv hne
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
              rcases lt_or_gt_of_ne (show uv.1 ≠ m * k from fun h0 => by
                apply hne; ext <;> [exact h0; omega]) with hlt | hgt
              · have hm_mem : f₀ ^ m ∈ (IsLocalRing.maximalIdeal R) ^ (m * k) := by
                  have h1 : f₀ ∈ (IsLocalRing.maximalIdeal R) ^ k := hup hf₀
                  have h2 : f₀ ^ m ∈ ((IsLocalRing.maximalIdeal R) ^ k) ^ m :=
                    Ideal.pow_mem_pow h1 m
                  rwa [← pow_mul, mul_comm k m] at h2
                rw [← SubmonoidClass.coe_pow,
                  (mem_max_pow_iff (m * k) (f₀ ^ m)).mp hm_mem uv.1 hlt, zero_mul]
              · have hv : uv.2 < k := by omega
                rw [(mem_max_pow_iff k f₀).mp (hup hf₀) uv.2 hv, mul_zero]
            · intro h
              exfalso
              exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
        simpa [SubmonoidClass.coe_pow, hu] using pow_ne_zero n hf₀k
      exact pow_succ_le_of_exists_coeff hf₀n_le (f₀ ^ n) hf₀n hf₀n_coeff
    · have : I ^ n ≤ ((IsLocalRing.maximalIdeal R) ^ k) ^ n := by
        clear hn1
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_succ]
          exact Ideal.mul_mono ihm hup
      rwa [← pow_mul, mul_comm k n] at this
  have hlen_bounds : ∀ n ≥ 1,
      2 * (n * k) - 1 ≤ (Module.length R (R ⧸ I ^ n)).toNat ∧
      (Module.length R (R ⧸ I ^ n)).toNat ≤ 2 * (n * k) + 1 := by
    intro n hn1
    obtain ⟨h1, h2⟩ := hpow_sandwich n hn1
    have hle1 : Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ (n * k)) ≤
        Module.length R (R ⧸ I ^ n) :=
      Module.length_le_of_surjective (Submodule.factor h2) (Submodule.factor_surjective _)
    have hle2 : Module.length R (R ⧸ I ^ n) ≤
        Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ (n * k + 1)) :=
      Module.length_le_of_surjective (Submodule.factor h1) (Submodule.factor_surjective _)
    rw [length_max_pow (n * k) (Nat.mul_pos hn1 hk1)] at hle1
    rw [length_max_pow (n * k + 1) (by omega)] at hle2
    have hne : Module.length R (R ⧸ I ^ n) ≠ ⊤ := hI_fin n
    obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hL] at hle1 hle2 ⊢
    simp only [ENat.toNat_natCast, Nat.cast_le] at hle1 hle2 ⊢
    omega
  have htend_2k : Filter.Tendsto
      (fun n : ℕ => ((Module.length R (R ⧸ I ^ n)).toNat : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((2 * k : ℕ) : ℝ)) := by
    have hlo : Filter.Tendsto (fun n : ℕ => (2 * (k : ℝ)) - 1 / (n : ℝ))
        Filter.atTop (nhds ((2 * k : ℕ) : ℝ)) := by
      have := tendsto_const_nhds (x := (2 * (k : ℝ))) |>.sub tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    have hhi : Filter.Tendsto (fun n : ℕ => (2 * (k : ℝ)) + 1 / (n : ℝ))
        Filter.atTop (nhds ((2 * k : ℕ) : ℝ)) := by
      have := tendsto_const_nhds (x := (2 * (k : ℝ))) |>.add tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcast : (2 * (n * k) - 1 : ℝ) ≤ ((Module.length R (R ⧸ I ^ n)).toNat : ℝ) := by
        have := (hlen_bounds n hn).1
        have hnk : 1 ≤ 2 * (n * k) := by nlinarith
        exact_mod_cast (by omega : 2 * (n * k) - 1 ≤ (Module.length R (R ⧸ I ^ n)).toNat)
      rw [le_div_iff₀ hn_pos]
      nlinarith [show (1 / (n : ℝ)) * (n : ℝ) = 1 from one_div_mul_cancel hn_pos.ne']
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcast : ((Module.length R (R ⧸ I ^ n)).toNat : ℝ) ≤ (2 * (n * k) + 1 : ℝ) := by
        exact_mod_cast (hlen_bounds n hn).2
      rw [div_le_iff₀ hn_pos]
      nlinarith [show (1 / (n : ℝ)) * (n : ℝ) = 1 from one_div_mul_cancel hn_pos.ne']
  have heq : ((2 * (N + 1) + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) :=
    tendsto_nhds_unique hI_tend htend_2k
  have heq_nat : 2 * (N + 1) + 1 = 2 * k := Nat.cast_injective heq
  omega
