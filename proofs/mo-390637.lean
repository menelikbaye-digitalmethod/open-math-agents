import OMAStatements.S_mo_390637

open MeasureTheory
open scoped FourierTransform ENNReal RealInnerProductSpace

namespace OMA.P_mo_390637

private abbrev V := EuclideanSpace ℝ (Fin 1)

private noncomputable def e0 : V := EuclideanSpace.single 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def freqPt (k : ℕ) : V := ((4 ^ k : ℕ) : ℝ) • e0

private lemma pow4_sidon_aux {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : 4 ^ a + 4 ^ b = 4 ^ c + 4 ^ d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      have h2 : 4 ^ (b + 1) ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) hlt
      have hpos : 0 < 4 ^ b := by positivity
      have h3 : 4 ^ a + 4 ^ b < 4 ^ (b + 1) := by
        rw [pow_succ]; omega
      exact (h3.trans_le (h2.trans (Nat.le_add_left _ _))).ne h
    · have h1 : 4 ^ c ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) hcd
      have h2 : 4 ^ (d + 1) ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hgt
      have hpos : 0 < 4 ^ d := by positivity
      have h3 : 4 ^ c + 4 ^ d < 4 ^ (d + 1) := by
        rw [pow_succ]; omega
      exact (h3.trans_le (h2.trans (Nat.le_add_left _ _))).ne h.symm
  subst hbd
  have hac : 4 ^ a = 4 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by norm_num : 1 < 4) hac, rfl⟩

private lemma pow4_sidon {a b c d : ℕ} (h : 4 ^ a + 4 ^ b = 4 ^ c + 4 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (pow4_sidon_aux hab hcd h)
  · exact Or.inr (pow4_sidon_aux hab hdc (by omega))
  · have := pow4_sidon_aux hba hcd (by omega); exact Or.inr ⟨this.2, this.1⟩
  · have := pow4_sidon_aux hba hdc (by omega); exact Or.inl ⟨this.2, this.1⟩

private noncomputable def bump0 : ContDiffBump (0 : V) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private noncomputable def shiftPhi (v : V) : SchwartzMap V ℂ :=
  ((bump0.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph
    (Homeomorph.subRight v)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp bump0.contDiff).comp (contDiff_id.sub contDiff_const))

private lemma shiftPhi_apply (v ξ : V) : shiftPhi v ξ = (bump0 (ξ - v) : ℂ) := rfl

private lemma shiftPhi_eq_zero_of_lt {v ξ : V} (h : 1 / 8 < ‖ξ - v‖) : shiftPhi v ξ = 0 := by
  rw [shiftPhi_apply]
  have hmem : ξ - v ∉ tsupport bump0 := by
    rw [bump0.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
    dsimp [bump0]
    linarith
  have h0 : bump0 (ξ - v) = 0 := by
    by_contra hne
    exact hmem (subset_tsupport _ hne)
  simp [h0]

private lemma tsupport_shiftPhi_subset (v : V) :
    tsupport (shiftPhi v : V → ℂ) ⊆ Metric.closedBall v (1 / 8) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  exact hξ (shiftPhi_eq_zero_of_lt (lt_of_not_ge hlt))

private noncomputable def phi0 : SchwartzMap V ℂ := shiftPhi 0
private noncomputable def gFun : SchwartzMap V ℂ := 𝓕⁻ phi0
private noncomputable def gSq : SchwartzMap V ℂ := SchwartzMap.smulLeftCLM ℂ (gFun : V → ℂ) gFun
private noncomputable def psi : SchwartzMap V ℂ := 𝓕 gSq

private lemma fourierInv_shiftPhi (v x : V) :
    (𝓕⁻ (shiftPhi v)) x = Real.fourierChar (⟪v, x⟫) • gFun x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  change ∫ ξ : V, Real.fourierChar (⟪ξ, x⟫) • (bump0 (ξ - v) : ℂ) = _
  rw [← integral_add_right_eq_self _ v]
  simp only [add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul, Circle.smul_def,
    Circle.coe_mul, smul_eq_mul]
  have hrew : (fun ξ : V => (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.fourierChar ⟪v, x⟫ : ℂ) *
      (bump0 ξ : ℂ)) =
      fun ξ : V => (Real.fourierChar ⟪v, x⟫ : ℂ) * ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * (bump0 ξ : ℂ)) := by
    ext ξ; ring
  rw [hrew, integral_const_mul]
  congr 1
  rw [gFun, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp [phi0, shiftPhi_apply, Circle.smul_def, smul_eq_mul]

private lemma fourier_mod_gSq (w ξ : V) :
    ∫ x : V, Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar (⟪w, x⟫) • gSq x) = psi (ξ - w) := by
  rw [psi, SchwartzMap.fourier_coe, Real.fourier_eq]
  congr 1; ext x
  rw [← mul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  rw [inner_sub_right, real_inner_comm w x]
  ring

private lemma psi_eq_zero_of_lt {ξ : V} (h : 1 / 4 < ‖ξ‖) : psi ξ = 0 := by
  rw [psi, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hgSq : ∀ x : V, gSq x = gFun x * gFun x := fun x => by
    simp [gSq, SchwartzMap.smulLeftCLM_apply_apply gFun.hasTemperateGrowth]
  simp_rw [hgSq]
  have hg_repr : ∀ x : V, gFun x = ∫ η : V, Real.fourierChar ⟪η, x⟫ • phi0 η := fun x => by
    rw [gFun, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hF_int : Integrable (fun p : V × V =>
      Real.fourierChar (-⟪p.1, ξ⟫) • (Real.fourierChar ⟪p.2, p.1⟫ • phi0 p.2 * gFun p.1))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : V × V =>
        Real.fourierChar (-⟪p.1, ξ⟫) • (Real.fourierChar ⟪p.2, p.1⟫ • phi0 p.2 * gFun p.1))
        (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    refine (gFun.integrable.norm.mul_prod phi0.integrable.norm).mono' hmeas ?_
    refine Filter.Eventually.of_forall fun p => ?_
    simp [mul_comm]
  have hstep1 : ∫ x : V, Real.fourierChar (-⟪x, ξ⟫) • (gFun x * gFun x) =
      ∫ x : V, ∫ η : V,
        Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪η, x⟫ • phi0 η * gFun x) := by
    congr 1; ext x
    simp_rw [Circle.smul_def, smul_eq_mul]
    conv_lhs => arg 2; arg 1; rw [hg_repr x]
    simp_rw [Circle.smul_def, smul_eq_mul]
    rw [← integral_mul_const, ← integral_const_mul]
  rw [hstep1, integral_integral_swap hF_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η => ?_)
  dsimp only [Pi.zero_apply]
  have hinner : ∫ x : V, Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪η, x⟫ • phi0 η * gFun x) =
      phi0 η * (𝓕 gFun) (ξ - η) := by
    have hrew : (fun x : V =>
        Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪η, x⟫ • phi0 η * gFun x)) =
        fun x : V => phi0 η * (Real.fourierChar (-⟪x, ξ - η⟫) • gFun x) := by
      ext x
      simp only [Circle.smul_def]
      have hadd : (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (Real.fourierChar ⟪η, x⟫ : ℂ) =
          (Real.fourierChar (-⟪x, ξ - η⟫) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2
        rw [inner_sub_right, real_inner_comm η x]
        ring
      calc (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * ((Real.fourierChar ⟪η, x⟫ : ℂ) * phi0 η * gFun x)
          = phi0 η * ((Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (Real.fourierChar ⟪η, x⟫ : ℂ) * gFun x) := by ring
        _ = phi0 η * ((Real.fourierChar (-⟪x, ξ - η⟫) : ℂ) * gFun x) := by rw [hadd]
    rw [hrew, integral_const_mul, SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [hinner]
  have hinv : 𝓕 gFun = phi0 := FourierInvPair.fourier_fourierInv_eq phi0
  rw [hinv]
  by_cases hη : 1 / 8 < ‖η‖
  · have h0 : phi0 η = 0 := by
      simpa [phi0] using shiftPhi_eq_zero_of_lt (v := 0) (ξ := η) (by simpa using hη)
    simp [h0]
  · push Not at hη
    have hdiff : 1 / 8 < ‖ξ - η‖ := by
      have htri : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
        simpa using norm_add_le (ξ - η) η
      linarith
    have h0 : phi0 (ξ - η) = 0 := by
      simpa [phi0] using shiftPhi_eq_zero_of_lt (v := 0) (ξ := ξ - η) (by simpa using hdiff)
    simp [h0]

private lemma eLpNorm_top_ge_enorm_zero (F : V → ℂ) (hF : Continuous F) :
    ‖F 0‖ₑ ≤ eLpNorm F ⊤ volume := by
  rw [eLpNorm_exponent_top]
  by_contra hlt
  push Not at hlt
  set U : Set V := {x | eLpNormEssSup F volume < ‖F x‖ₑ}
  have hU_open : IsOpen U := isOpen_lt continuous_const hF.enorm
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨0, hlt⟩
  have hU_zero : volume U = 0 := by
    have hae : ∀ᵐ x ∂volume, ‖F x‖ₑ ≤ eLpNormEssSup F volume := ae_le_eLpNormEssSup
    rw [ae_iff] at hae
    convert hae using 2
    ext x
    simp [U]
  exact hU_pos.ne' hU_zero

private lemma tsupport_finset_sum_subset {ι : Type*} (s : Finset ι) (F : ι → V → ℂ)
    (T : ι → Set V) (hT : ∀ i ∈ s, tsupport (F i) ⊆ T i) (hclosed : ∀ i ∈ s, IsClosed (T i)) :
    tsupport (fun x => ∑ i ∈ s, F i x) ⊆ ⋃ i ∈ s, T i := by
  refine closure_minimal ?_ (s.finite_toSet.isClosed_biUnion hclosed)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hmem
  apply hx
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hne
  exact hmem (Set.mem_biUnion hi (hT i hi (subset_tsupport _ hne)))

private noncomputable def phiN (N : ℕ) : SchwartzMap V ℂ :=
  ∑ k ∈ Finset.range N, shiftPhi (freqPt k)

private noncomputable def fFun (N : ℕ) : SchwartzMap V ℂ := 𝓕⁻ (phiN N)

private noncomputable def fSqFun (N : ℕ) : SchwartzMap V ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fFun N : V → ℂ) (fFun N)

private noncomputable def fSqHat (N : ℕ) : SchwartzMap V ℂ := 𝓕 (fSqFun N)

private lemma hint_sq (F : SchwartzMap V ℂ) : Integrable (fun x : V => ‖F x‖ ^ 2) volume :=
  (F.memLp 2 volume).norm.integrable_sq

private lemma fFun_apply (N : ℕ) (x : V) :
    fFun N x = ∑ k ∈ Finset.range N, Real.fourierChar (⟪freqPt k, x⟫) • gFun x := by
  change (𝓕⁻ (∑ k ∈ Finset.range N, shiftPhi (freqPt k))) x = _
  have hsum : 𝓕⁻ (∑ k ∈ Finset.range N, shiftPhi (freqPt k)) =
      ∑ k ∈ Finset.range N, 𝓕⁻ (shiftPhi (freqPt k)) := by
    induction Finset.range N using Finset.cons_induction with
    | empty =>
      ext y
      simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FourierInvAdd.fourierInv_add, ih]
  rw [hsum]
  simp only [sum_apply, fourierInv_shiftPhi]

private lemma fSqFun_apply (N : ℕ) (x : V) : fSqFun N x = fFun N x * fFun N x := by
  simp [fSqFun, SchwartzMap.smulLeftCLM_apply_apply (fFun N).hasTemperateGrowth]

private lemma fSqHat_apply (N : ℕ) (ξ : V) :
    fSqHat N ξ = ∑ p ∈ Finset.range N ×ˢ Finset.range N, psi (ξ - (freqPt p.1 + freqPt p.2)) := by
  rw [fSqHat, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hexpand : ∀ x : V,
      Real.fourierChar (-⟪x, ξ⟫) • fSqFun N x =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar (⟪freqPt p.1 + freqPt p.2, x⟫) • gSq x) := by
    intro x
    rw [fSqFun_apply N x, fFun_apply N x, Finset.sum_mul_sum, ← Finset.sum_product', Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Circle.smul_def, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul, gSq,
      SchwartzMap.smulLeftCLM_apply_apply gFun.hasTemperateGrowth]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun p _ => fourier_mod_gSq _ _
  · intro p _
    have hmeas : AEStronglyMeasurable (fun x : V =>
        Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar (⟪freqPt p.1 + freqPt p.2, x⟫) • gSq x))
        volume := by
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    refine gSq.integrable.norm.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    simp

private lemma fSqHat_norm_sq_le (N : ℕ) (ξ : V) :
    ‖fSqHat N ξ‖ ^ 2 ≤
      2 * ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2 := by
  rw [fSqHat_apply N ξ]
  let R := Finset.range N ×ˢ Finset.range N
  let S := R.filter fun p => psi (ξ - (freqPt p.1 + freqPt p.2)) ≠ 0
  have hsum_eq : ∑ p ∈ R, psi (ξ - (freqPt p.1 + freqPt p.2)) =
      ∑ p ∈ S, psi (ξ - (freqPt p.1 + freqPt p.2)) :=
    (Finset.sum_filter_ne_zero _).symm
  have hScard : S.card ≤ 2 := by
    rcases S.eq_empty_or_nonempty with hEmpty | ⟨p0, hp0⟩
    · simp [hEmpty]
    · have hsub : S ⊆ {p0, p0.swap} := by
        intro q hq
        have hp0_le : ‖ξ - (freqPt p0.1 + freqPt p0.2)‖ ≤ 1 / 4 := by
          by_contra hlt
          exact (Finset.mem_filter.mp hp0).2 (psi_eq_zero_of_lt (lt_of_not_ge hlt))
        have hq_le : ‖ξ - (freqPt q.1 + freqPt q.2)‖ ≤ 1 / 4 := by
          by_contra hlt
          exact (Finset.mem_filter.mp hq).2 (psi_eq_zero_of_lt (lt_of_not_ge hlt))
        have hdist : ‖(freqPt p0.1 + freqPt p0.2) - (freqPt q.1 + freqPt q.2)‖ ≤ 1 / 2 := by
          have hsub_eq : (freqPt p0.1 + freqPt p0.2) - (freqPt q.1 + freqPt q.2) =
              (ξ - (freqPt q.1 + freqPt q.2)) - (ξ - (freqPt p0.1 + freqPt p0.2)) := by abel
          rw [hsub_eq]
          calc ‖(ξ - (freqPt q.1 + freqPt q.2)) - (ξ - (freqPt p0.1 + freqPt p0.2))‖
              ≤ ‖ξ - (freqPt q.1 + freqPt q.2)‖ + ‖ξ - (freqPt p0.1 + freqPt p0.2)‖ :=
                norm_sub_le _ _
            _ ≤ 1 / 4 + 1 / 4 := add_le_add hq_le hp0_le
            _ = 1 / 2 := by norm_num
        have hnorm_eq : ‖(freqPt p0.1 + freqPt p0.2) - (freqPt q.1 + freqPt q.2)‖ =
            |((4 ^ p0.1 + 4 ^ p0.2 : ℕ) : ℝ) - ((4 ^ q.1 + 4 ^ q.2 : ℕ) : ℝ)| := by
          have hvec : (freqPt p0.1 + freqPt p0.2) - (freqPt q.1 + freqPt q.2) =
              (((4 ^ p0.1 + 4 ^ p0.2 : ℕ) : ℝ) - ((4 ^ q.1 + 4 ^ q.2 : ℕ) : ℝ)) • e0 := by
            simp only [freqPt, Nat.cast_add, ← add_smul, ← sub_smul]
          rw [hvec, norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
        rw [hnorm_eq] at hdist
        have hnat : 4 ^ p0.1 + 4 ^ p0.2 = 4 ^ q.1 + 4 ^ q.2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : ((4 ^ p0.1 + 4 ^ p0.2 : ℕ) : ℝ) + 1 ≤ ((4 ^ q.1 + 4 ^ q.2 : ℕ) : ℝ) := by
              exact_mod_cast hlt
            rw [abs_of_neg (by linarith)] at hdist
            linarith
          · have hle : ((4 ^ q.1 + 4 ^ q.2 : ℕ) : ℝ) + 1 ≤ ((4 ^ p0.1 + 4 ^ p0.2 : ℕ) : ℝ) := by
              exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)] at hdist
            linarith
        rcases pow4_sidon hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1.symm h2.symm))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h2.symm h1.symm)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc ‖∑ p ∈ R, psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2
      = ‖∑ p ∈ S, psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2 := by rw [hsum_eq]
    _ ≤ (∑ p ∈ S, ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (S.card : ℝ) * ∑ p ∈ S, ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 2 * ∑ p ∈ R, ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2 :=
        mul_le_mul (by exact_mod_cast hScard)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

private lemma fFun_L4_integral_le (N : ℕ) :
    ∫ x : V, ‖fFun N x‖ ^ 4 ≤ 2 * (N : ℝ) ^ 2 * ∫ ξ : V, ‖psi ξ‖ ^ 2 := by
  have h4eq : (fun x : V => ‖fFun N x‖ ^ 4) = fun x : V => ‖fSqFun N x‖ ^ 2 := by
    ext x
    rw [fSqFun_apply N x, norm_mul]
    ring
  rw [h4eq, ← SchwartzMap.integral_norm_sq_fourier (fSqFun N)]
  have h_int_rhs : Integrable (fun ξ : V =>
      2 * ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2)
      volume := by
    refine Integrable.const_mul ?_ 2
    refine integrable_finsetSum _ fun p _ => ?_
    exact (hint_sq psi).comp_sub_right (freqPt p.1 + freqPt p.2)
  change ∫ ξ : V, ‖fSqHat N ξ‖ ^ 2 ≤ _
  calc ∫ ξ : V, ‖fSqHat N ξ‖ ^ 2
      ≤ ∫ ξ : V, 2 * ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2 :=
        integral_mono (hint_sq (fSqHat N)) h_int_rhs (fSqHat_norm_sq_le N)
    _ = 2 * ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ∫ ξ : V, ‖psi (ξ - (freqPt p.1 + freqPt p.2))‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum]
        intro p _
        exact (hint_sq psi).comp_sub_right (freqPt p.1 + freqPt p.2)
    _ = 2 * ∑ _p ∈ Finset.range N ×ˢ Finset.range N, ∫ ξ : V, ‖psi ξ‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        exact integral_sub_right_eq_self (fun ξ => ‖psi ξ‖ ^ 2) _
    _ = 2 * (N : ℝ) ^ 2 * ∫ ξ : V, ‖psi ξ‖ ^ 2 := by
        simp [Finset.card_product]
        ring

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_390637.main) := by
  intro hmain
  set I0 : ℝ := ∫ ξ : V, bump0 ξ
  have hI0 : 0 < I0 := bump0.integral_pos
  set B : ℝ := (volume (Metric.closedBall (0 : V) (1 / 8))).toReal
  have hB_lt : volume (Metric.closedBall (0 : V) (1 / 8)) < ⊤ := measure_closedBall_lt_top
  have hB_nonneg : 0 ≤ B := ENNReal.toReal_nonneg
  set C : ℝ := ∫ ξ : V, ‖psi ξ‖ ^ 2
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * B * C / I0 ^ 4 + 1)
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ 2 * B * C / I0 ^ 4 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nonneg) hC_nonneg) (pow_nonneg hI0.le 4)
    linarith
  let E : Set V := ⋃ k ∈ Finset.range N, Metric.closedBall (freqPt k) (1 / 8)
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion _ fun _ _ => Metric.isClosed_closedBall.measurableSet
  have hE_supp : tsupport (𝓕 (fFun N : V → ℂ)) ⊆ E := by
    have hf_eq : 𝓕 (fFun N : V → ℂ) = (phiN N : V → ℂ) := by
      rw [← SchwartzMap.fourier_coe]
      exact congr_arg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq (phiN N))
    rw [hf_eq]
    have hPhi_coe : (phiN N : V → ℂ) = fun ξ => ∑ k ∈ Finset.range N, shiftPhi (freqPt k) ξ := by
      ext ξ
      simp [phiN]
    rw [hPhi_coe]
    exact tsupport_finset_sum_subset _ _ _
      (fun k _ => tsupport_shiftPhi_subset (freqPt k))
      (fun _ _ => Metric.isClosed_closedBall)
  have h_ineq := hmain 1 Nat.one_pos (fFun N) E hE_meas hE_supp 4 ⊤ (by norm_num) le_top
  have hexp : (1 / (4 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal : ℝ) = 1 / 4 := by norm_num
  rw [hexp] at h_ineq
  have hf0 : ‖fFun N 0‖ = (N : ℝ) * I0 := by
    rw [fFun_apply N 0]
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hg0 : gFun 0 = (I0 : ℂ) := by
      rw [gFun, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, phi0, shiftPhi_apply, sub_zero]
      exact Complex.ofRealCLM.integral_comp_comm bump0.integrable
    rw [hg0, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hI0.le]
  have hlhs : ENNReal.ofReal ((N : ℝ) * I0) ≤ eLpNorm (fFun N : V → ℂ) ⊤ volume := by
    rw [← hf0, ofReal_norm]
    exact eLpNorm_top_ge_enorm_zero (fFun N) (fFun N).continuous
  have hE_vol : volume E ≤ ENNReal.ofReal ((N : ℝ) * B) := by
    calc volume E ≤ ∑ k ∈ Finset.range N, volume (Metric.closedBall (freqPt k) (1 / 8)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _k ∈ Finset.range N, volume (Metric.closedBall (0 : V) (1 / 8)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Measure.addHaar_closedBall_center volume (freqPt k) (1 / 8)
      _ = (N : ℝ≥0∞) * volume (Metric.closedBall (0 : V) (1 / 8)) := by simp
      _ = ENNReal.ofReal ((N : ℝ) * B) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal hB_lt.ne]
  have hL4_le : eLpNorm (fFun N : V → ℂ) 4 volume ≤ ENNReal.ofReal (2 * (N : ℝ) ^ 2 * C) ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [h4]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have h4int : Integrable (fun x : V => ‖fFun N x‖ ^ 4) volume := by
      have h4eq : (fun x : V => ‖fFun N x‖ ^ 4) = fun x : V => ‖fSqFun N x‖ ^ 2 := by
        ext x; rw [fSqFun_apply N x, norm_mul]; ring
      rw [h4eq]
      exact hint_sq (fSqFun N)
    have hcast : (fun x : V => ‖fFun N x‖ₑ ^ (4 : ℝ)) = fun x : V => ENNReal.ofReal (‖fFun N x‖ ^ 4) := by
      ext x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      norm_cast
    rw [hcast, ← ofReal_integral_eq_lintegral_ofReal h4int
      (Filter.Eventually.of_forall fun x => pow_nonneg (norm_nonneg _) 4)]
    exact ENNReal.ofReal_le_ofReal (fFun_L4_integral_le N)
  have hcomb : ENNReal.ofReal ((N : ℝ) * I0) ≤
      ENNReal.ofReal ((N : ℝ) * B * (2 * (N : ℝ) ^ 2 * C)) ^ (1 / 4 : ℝ) := by
    calc ENNReal.ofReal ((N : ℝ) * I0)
        ≤ eLpNorm (fFun N : V → ℂ) ⊤ volume := hlhs
      _ ≤ (volume E) ^ (1 / 4 : ℝ) * eLpNorm (fFun N : V → ℂ) 4 volume := h_ineq
      _ ≤ ENNReal.ofReal ((N : ℝ) * B) ^ (1 / 4 : ℝ) *
            ENNReal.ofReal (2 * (N : ℝ) ^ 2 * C) ^ (1 / 4 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hE_vol (by norm_num)) hL4_le
      _ = (ENNReal.ofReal ((N : ℝ) * B) * ENNReal.ofReal (2 * (N : ℝ) ^ 2 * C)) ^ (1 / 4 : ℝ) :=
          (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm
      _ = ENNReal.ofReal ((N : ℝ) * B * (2 * (N : ℝ) ^ 2 * C)) ^ (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hN_pos.le hB_nonneg)]
  have hpow4 := ENNReal.rpow_le_rpow hcomb (by norm_num : (0 : ℝ) ≤ 4)
  rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one] at hpow4
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hN_pos.le hI0.le) (by norm_num)] at hpow4
  have h_rhs_nonneg : 0 ≤ (N : ℝ) * B * (2 * (N : ℝ) ^ 2 * C) :=
    mul_nonneg (mul_nonneg hN_pos.le hB_nonneg)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC_nonneg)
  have hreal : ((N : ℝ) * I0) ^ (4 : ℝ) ≤ (N : ℝ) * B * (2 * (N : ℝ) ^ 2 * C) :=
    (ENNReal.ofReal_le_ofReal_iff h_rhs_nonneg).mp hpow4
  have hreal' : ((N : ℝ) * I0) ^ 4 ≤ (N : ℝ) ^ 3 * (2 * B * C) := by
    have : ((N : ℝ) * I0) ^ (4 : ℝ) = ((N : ℝ) * I0) ^ (4 : ℕ) := by norm_cast
    rw [this] at hreal
    linarith
  have hI0_4 : 0 < I0 ^ 4 := pow_pos hI0 4
  have hN_mul : 2 * B * C < (N : ℝ) * I0 ^ 4 := by
    have h1 : 2 * B * C / I0 ^ 4 < (N : ℝ) := by linarith
    exact (div_lt_iff₀ hI0_4).mp h1
  have hN3_pos : 0 < (N : ℝ) ^ 3 := pow_pos hN_pos 3
  have hlt : (N : ℝ) ^ 3 * (2 * B * C) < (N : ℝ) ^ 3 * ((N : ℝ) * I0 ^ 4) :=
    mul_lt_mul_of_pos_left hN_mul hN3_pos
  have heq : (N : ℝ) ^ 3 * ((N : ℝ) * I0 ^ 4) = ((N : ℝ) * I0) ^ 4 := by ring
  exact (hreal'.trans_lt hlt).ne heq.symm

end OMA.P_mo_390637

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390637.main) := OMA.P_mo_390637.disproof_aux
