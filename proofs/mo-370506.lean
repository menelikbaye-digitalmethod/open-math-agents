import OMAStatements.S_mo_370506

open MeasureTheory Filter Complex
open scoped Topology ContDiff

section Proof

private noncomputable def bump0 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def ρ : ℝ → ℝ := bump0.normed volume

private noncomputable def h₁ (t : ℝ) : ℝ := ρ t + 2 * ρ (t - 1)

private noncomputable def hFn (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  h₁ (x ⟨0, hd⟩) * ∏ j ∈ Finset.univ.erase ⟨0, hd⟩, ρ (x j)

private noncomputable def fFn (d : ℕ) (hd : 1 ≤ d) : (Fin d → ℝ) → ℝ :=
  MeasureTheory.convolution (hFn d hd) (fun y => hFn d hd (-y))
    (ContinuousLinearMap.mul ℝ ℝ) volume

private noncomputable def phi (z : ℂ) : ℂ :=
  ∫ t : ℝ, (ρ t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))

private noncomputable def HFn (d : ℕ) (hd : 1 ≤ d) (z : ℂ) : ℂ :=
  ∫ y : Fin d → ℝ, (hFn d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))

private noncomputable def FFn (d : ℕ) (hd : 1 ≤ d) (z : ℂ) : ℂ :=
  ∫ x : Fin d → ℝ, (fFn d hd x : ℂ) * Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ))

private lemma rho_nonneg (t : ℝ) : 0 ≤ ρ t := bump0.nonneg_normed t

private lemma rho_contDiff : ContDiff ℝ ∞ ρ := bump0.contDiff_normed

private lemma rho_continuous : Continuous ρ := rho_contDiff.continuous

private lemma rho_compact : HasCompactSupport ρ := bump0.hasCompactSupport_normed

private lemma rho_integrable : Integrable ρ volume :=
  rho_continuous.integrable_of_hasCompactSupport rho_compact

private lemma rho_integral : ∫ t : ℝ, ρ t = 1 := bump0.integral_normed

private lemma rho_support : Function.support ρ = Metric.ball (0 : ℝ) (1 / 4) :=
  bump0.support_normed_eq

private lemma rho_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 4 ≤ |t|) : ρ t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support ρ := hne
  rw [rho_support, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  linarith

private lemma abs_ge_quarter_of_not_mem_Icc {t : ℝ} (ht : t ∉ Set.Icc (-2 : ℝ) 2) :
    1 / 4 ≤ |t| ∧ 1 / 4 ≤ |t - 1| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  constructor
  · rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

private lemma h1_contDiff : ContDiff ℝ ∞ h₁ :=
  rho_contDiff.add (contDiff_const.mul (rho_contDiff.comp (contDiff_id.sub contDiff_const)))

private lemma h1_eq_zero_of_not_mem_Icc {t : ℝ} (ht : t ∉ Set.Icc (-2 : ℝ) 2) : h₁ t = 0 := by
  obtain ⟨h1, h2⟩ := abs_ge_quarter_of_not_mem_Icc ht
  simp [h₁, rho_eq_zero_of_abs_ge h1, rho_eq_zero_of_abs_ge h2]

private lemma hFn_contDiff (d : ℕ) (hd : 1 ≤ d) : ContDiff ℝ ∞ (hFn d hd) := by
  refine (h1_contDiff.comp (contDiff_apply ℝ ℝ (⟨0, hd⟩ : Fin d))).mul ?_
  induction (Finset.univ.erase (⟨0, hd⟩ : Fin d)) using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (rho_contDiff.comp (contDiff_apply ℝ ℝ a)).mul ih

private lemma hFn_eq_zero_of_not_mem_box {d : ℕ} {hd : 1 ≤ d} {x : Fin d → ℝ}
    (hx : x ∉ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-2 : ℝ) 2)) : hFn d hd x = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  by_cases hj0 : j = ⟨0, hd⟩
  · subst hj0
    simp [hFn, h1_eq_zero_of_not_mem_Icc hj]
  · have hmem : j ∈ Finset.univ.erase ⟨0, hd⟩ := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
    have hr : ρ (x j) = 0 := rho_eq_zero_of_abs_ge (abs_ge_quarter_of_not_mem_Icc hj).1
    have hprod : (∏ i ∈ Finset.univ.erase ⟨0, hd⟩, ρ (x i)) = 0 :=
      Finset.prod_eq_zero hmem hr
    simp [hFn, hprod]

private lemma hFn_compact (d : ℕ) (hd : 1 ≤ d) : HasCompactSupport (hFn d hd) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (-2 : ℝ)) (b := 2))) ?_
  intro x hx
  by_contra hnot
  exact hx (hFn_eq_zero_of_not_mem_box hnot)

private lemma fFn_contDiff (d : ℕ) (hd : 1 ≤ d) : ContDiff ℝ ∞ (fFn d hd) := by
  have hneg_cont : Continuous (fun y : Fin d → ℝ => hFn d hd (-y)) :=
    (hFn_contDiff d hd).continuous.comp continuous_neg
  exact (hFn_compact d hd).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (hFn_contDiff d hd) hneg_cont.locallyIntegrable

private lemma fFn_compact (d : ℕ) (hd : 1 ≤ d) : HasCompactSupport (fFn d hd) := by
  have hneg_cs : HasCompactSupport (fun y : Fin d → ℝ => hFn d hd (-y)) :=
    (hFn_compact d hd).comp_homeomorph (Homeomorph.neg (Fin d → ℝ))
  exact (hFn_compact d hd).convolution (ContinuousLinearMap.mul ℝ ℝ) hneg_cs

private lemma fFn_eq (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ℝ) :
    fFn d hd x = ∫ y : Fin d → ℝ, hFn d hd y * hFn d hd (y - x) := by
  simp only [fFn, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', neg_sub]

private lemma fFn_pos_def (d : ℕ) (hd : 1 ≤ d) :
    ∀ (m : ℕ) (x : Fin m → Fin d → ℝ) (c : Fin m → ℂ),
      0 ≤ (∑ j : Fin m, ∑ k : Fin m, c j * star (c k) * (fFn d hd (x j - x k) : ℂ)).re := by
  intro m x c
  have hpair : ∀ j k : Fin m,
      (fFn d hd (x j - x k) : ℂ) =
        ∫ u : Fin d → ℝ, (hFn d hd (u - x j) : ℂ) * (hFn d hd (u - x k) : ℂ) := by
    intro j k
    rw [fFn_eq d hd (x j - x k)]
    have hshift : ∫ u : Fin d → ℝ, hFn d hd (u - x k) * hFn d hd (u - x j) =
        ∫ y : Fin d → ℝ, hFn d hd y * hFn d hd (y - (x j - x k)) := by
      have hsub : ∫ u : Fin d → ℝ, hFn d hd (u - x k) * hFn d hd ((u - x k) - (x j - x k)) =
          ∫ y : Fin d → ℝ, hFn d hd y * hFn d hd (y - (x j - x k)) :=
        MeasureTheory.integral_sub_right_eq_self
          (fun y => hFn d hd y * hFn d hd (y - (x j - x k))) (x k)
      refine Eq.trans (congrArg (fun φ => ∫ u, φ u) (funext fun u => ?_)) hsub
      have hux : (u - x k) - (x j - x k) = u - x j := by abel
      rw [hux]
    have hint_real : Integrable (fun u : Fin d → ℝ => hFn d hd (u - x k) * hFn d hd (u - x j))
        volume := by
      have hc1 : Continuous (fun u : Fin d → ℝ => hFn d hd (u - x k)) :=
        (hFn_contDiff d hd).continuous.comp (continuous_id.sub continuous_const)
      have hc2 : Continuous (fun u : Fin d → ℝ => hFn d hd (u - x j)) :=
        (hFn_contDiff d hd).continuous.comp (continuous_id.sub continuous_const)
      have hcs1 : HasCompactSupport (fun u : Fin d → ℝ => hFn d hd (u - x k)) :=
        (hFn_compact d hd).comp_homeomorph (Homeomorph.subRight (x k))
      exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs1.mul_right
    rw [← hshift, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_real]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    ring
  have hint : ∀ j k : Fin m, Integrable
      (fun u : Fin d → ℝ =>
        c j * star (c k) * ((hFn d hd (u - x j) : ℂ) * (hFn d hd (u - x k) : ℂ)))
      volume := by
    intro j k
    have hc1 : Continuous (fun u : Fin d → ℝ => (hFn d hd (u - x j) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((hFn_contDiff d hd).continuous.comp (continuous_id.sub continuous_const))
    have hc2 : Continuous (fun u : Fin d → ℝ => (hFn d hd (u - x k) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((hFn_contDiff d hd).continuous.comp (continuous_id.sub continuous_const))
    have hcs1 : HasCompactSupport (fun u : Fin d → ℝ => (hFn d hd (u - x j) : ℂ)) :=
      ((hFn_compact d hd).comp_left Complex.ofReal_zero).comp_homeomorph (Homeomorph.subRight (x j))
    exact ((hc1.mul hc2).const_mul _).integrable_of_hasCompactSupport
      (hcs1.mul_right.mul_left)
  have hsum_eq : (∑ j : Fin m, ∑ k : Fin m, c j * star (c k) * (fFn d hd (x j - x k) : ℂ)) =
      ∫ u : Fin d → ℝ, ∑ j : Fin m, ∑ k : Fin m,
        c j * star (c k) * ((hFn d hd (u - x j) : ℂ) * (hFn d hd (u - x k) : ℂ)) := by
    simp_rw [hpair, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun j _ =>
      (MeasureTheory.integral_finsetSum _ fun k _ => hint j k).symm]
    rw [← MeasureTheory.integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hint j k]
  have hint_sum : Integrable
      (fun u : Fin d → ℝ => ∑ j : Fin m, ∑ k : Fin m,
        c j * star (c k) * ((hFn d hd (u - x j) : ℂ) * (hFn d hd (u - x k) : ℂ)))
      volume :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
  rw [hsum_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_sum]
  refine integral_nonneg fun u => ?_
  dsimp only [Complex.reCLM_apply]
  have halg : (∑ j : Fin m, ∑ k : Fin m,
      c j * star (c k) * ((hFn d hd (u - x j) : ℂ) * (hFn d hd (u - x k) : ℂ))) =
      (∑ j : Fin m, c j * (hFn d hd (u - x j) : ℂ)) *
        star (∑ k : Fin m, c k * (hFn d hd (u - x k) : ℂ)) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [halg]
  simp only [Complex.star_def, Complex.mul_conj]
  exact Complex.normSq_nonneg _

private lemma HFn_eq (d : ℕ) (hd : 1 ≤ d) (z : ℂ) :
    HFn d hd z = (1 + 2 * Complex.exp (-Complex.I * z)) * phi z := by
  let factor (j : Fin d) (t : ℝ) : ℂ :=
    if j = ⟨0, hd⟩ then (h₁ t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))
    else (ρ t : ℂ)
  have hprod_eq : ∀ y : Fin d → ℝ,
      (hFn d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) =
      ∏ j : Fin d, factor j (y j) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun j => factor j (y j)) (Finset.mem_univ ⟨0, hd⟩)]
    have hf0 : factor ⟨0, hd⟩ (y ⟨0, hd⟩) =
        (h₁ (y ⟨0, hd⟩) : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) := by
      simp [factor]
    have hferase : (∏ j ∈ Finset.univ.erase ⟨0, hd⟩, factor j (y j)) =
        ∏ j ∈ Finset.univ.erase ⟨0, hd⟩, (ρ (y j) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [factor, Finset.ne_of_mem_erase hj]
    rw [hf0, hferase]
    simp only [hFn, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  have hHF : HFn d hd z = ∏ j : Fin d, ∫ t : ℝ, factor j t := by
    simp only [HFn, hprod_eq]
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  have hother : ∀ j ∈ Finset.univ, j ≠ (⟨0, hd⟩ : Fin d) → ∫ t : ℝ, factor j t = 1 := by
    intro j _ hj
    simp only [factor, if_neg hj]
    have hcoe : (∫ t : ℝ, (ρ t : ℂ)) = Complex.ofRealCLM (∫ t : ℝ, ρ t) :=
      (Complex.ofRealCLM.integral_comp_comm rho_integrable)
    rw [hcoe, rho_integral, Complex.ofRealCLM_apply, Complex.ofReal_one]
  rw [hHF, Finset.prod_eq_single ⟨0, hd⟩ hother (by simp)]
  simp only [factor, ↓reduceIte]
  have hint1 : Integrable (fun t : ℝ => (ρ t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) volume := by
    refine ((Complex.continuous_ofReal.comp rho_continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (rho_compact.comp_left Complex.ofReal_zero).mul_right
  have hint2 : Integrable
      (fun t : ℝ => 2 * (ρ (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) volume := by
    refine (((Complex.continuous_ofReal.comp (rho_continuous.comp (continuous_id.sub continuous_const))).const_mul 2).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (((rho_compact.comp_homeomorph (Homeomorph.subRight 1)).comp_left Complex.ofReal_zero).mul_left).mul_right
  have hsplit : (fun t : ℝ => (h₁ t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
      fun t => (ρ t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ)) +
        2 * (ρ (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ)) := by
    ext t
    simp only [h₁, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hsplit, integral_add hint1 hint2]
  have hshift : (∫ t : ℝ, 2 * (ρ (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
      2 * Complex.exp (-Complex.I * z) * phi z := by
    have hsub : (∫ t : ℝ, (ρ (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
        ∫ u : ℝ, (ρ u : ℂ) * Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ => (ρ u : ℂ) * Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ))) 1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [sub_add_cancel]
    have hre : (fun u : ℝ => (ρ u : ℂ) * Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ))) =
        fun u : ℝ => Complex.exp (-Complex.I * z) * ((ρ u : ℂ) * Complex.exp (-Complex.I * z * (u : ℂ))) := by
      ext u
      have hexp : Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * z * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    have hpull : (∫ t : ℝ, 2 * (ρ (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
        2 * ∫ t : ℝ, (ρ (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ)) := by
      simp_rw [mul_assoc, integral_const_mul]
    rw [hpull, hsub, hre, integral_const_mul]
    simp only [phi]
    ring
  rw [hshift]
  simp only [phi]
  ring

private lemma FFn_eq_HFn_mul (d : ℕ) (hd : 1 ≤ d) (z : ℂ) :
    FFn d hd z = HFn d hd z * HFn d hd (-z) := by
  let ψ : (Fin d → ℝ) × (Fin d → ℝ) → ℂ := fun p =>
    (hFn d hd p.2 : ℂ) * (hFn d hd (p.2 - p.1) : ℂ) *
      Complex.exp (-Complex.I * z * (p.1 ⟨0, hd⟩ : ℂ))
  have hψ_cont : Continuous ψ := by
    refine ((Complex.continuous_ofReal.comp ((hFn_contDiff d hd).continuous.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp ((hFn_contDiff d hd).continuous.comp
        (continuous_snd.sub continuous_fst)))).mul ?_
    exact Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply (⟨0, hd⟩ : Fin d)).comp continuous_fst)))
  have hψ_cs : HasCompactSupport ψ := by
    let B2 : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-2 : ℝ) 2)
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_univ_pi fun _ => isCompact_Icc (a := (-4 : ℝ)) (b := 4)).prod
        (isCompact_univ_pi fun _ => isCompact_Icc (a := (-2 : ℝ)) (b := 2))) ?_
    intro p hp
    by_contra hpB
    apply hp
    have hbox : p.2 ∉ B2 ∨ p.2 - p.1 ∉ B2 := by
      by_contra hboth
      push Not at hboth
      apply hpB
      refine ⟨fun j _ => ?_, hboth.1⟩
      have h1 := hboth.1 j (Set.mem_univ j)
      have h2 := hboth.2 j (Set.mem_univ j)
      rw [Set.mem_Icc] at h1 h2 ⊢
      simp only [Pi.sub_apply] at h2
      constructor <;> linarith
    rcases hbox with hy | hyx
    · simp [ψ, hFn_eq_zero_of_not_mem_box hy]
    · simp [ψ, hFn_eq_zero_of_not_mem_box hyx]
  have hψ_int : Integrable ψ (volume.prod volume) :=
    hψ_cont.integrable_of_hasCompactSupport hψ_cs
  have hFF : FFn d hd z = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, ψ (x, y) := by
    simp only [FFn, fFn_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hint_y : Integrable (fun y : Fin d → ℝ => hFn d hd y * hFn d hd (y - x)) volume := by
      have hc1 : Continuous (fun y : Fin d → ℝ => hFn d hd y) := (hFn_contDiff d hd).continuous
      have hc2 : Continuous (fun y : Fin d → ℝ => hFn d hd (y - x)) :=
        (hFn_contDiff d hd).continuous.comp (continuous_id.sub continuous_const)
      exact (hc1.mul hc2).integrable_of_hasCompactSupport (hFn_compact d hd).mul_right
    have hcoe : Complex.ofRealCLM (∫ y : Fin d → ℝ, hFn d hd y * hFn d hd (y - x)) =
        ∫ y : Fin d → ℝ, Complex.ofRealCLM (hFn d hd y * hFn d hd (y - x)) :=
      (Complex.ofRealCLM.integral_comp_comm hint_y).symm
    change Complex.ofRealCLM (∫ y : Fin d → ℝ, hFn d hd y * hFn d hd (y - x)) *
        Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ)) = ∫ y : Fin d → ℝ, ψ (x, y)
    rw [hcoe, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ψ, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  rw [hFF, MeasureTheory.integral_integral_swap hψ_int]
  have hinner : ∀ y : Fin d → ℝ, (∫ x : Fin d → ℝ, ψ (x, y)) =
      ((hFn d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) * HFn d hd (-z) := by
    intro y
    have hswap : (∫ x : Fin d → ℝ, ψ (x, y)) =
        ∫ w : Fin d → ℝ,
          ((hFn d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) *
            ((hFn d hd w : ℂ) * Complex.exp (-Complex.I * (-z) * (w ⟨0, hd⟩ : ℂ))) := by
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun w : Fin d → ℝ =>
          ((hFn d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) *
            ((hFn d hd w : ℂ) * Complex.exp (-Complex.I * (-z) * (w ⟨0, hd⟩ : ℂ))))
        volume y]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [ψ, Pi.sub_apply]
      have hexp : Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) *
          Complex.exp (-Complex.I * (-z) * ((y ⟨0, hd⟩ - x ⟨0, hd⟩ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (hFn d hd y : ℂ) * (hFn d hd (y - x) : ℂ) *
            Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ))
          = (hFn d hd y : ℂ) * (hFn d hd (y - x) : ℂ) *
              (Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) *
                Complex.exp (-Complex.I * (-z) * ((y ⟨0, hd⟩ - x ⟨0, hd⟩ : ℝ) : ℂ))) := by
            rw [hexp]
        _ = ((hFn d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) *
              ((hFn d hd (y - x) : ℂ) *
                Complex.exp (-Complex.I * (-z) * ((y ⟨0, hd⟩ - x ⟨0, hd⟩ : ℝ) : ℂ))) := by
            ring
    rw [hswap, integral_const_mul]
    rfl
  simp_rw [hinner, integral_mul_const]
  rfl

private lemma phi_differentiable (z : ℂ) : DifferentiableAt ℂ phi z := by
  let F : ℂ → ℝ → ℂ := fun w t => (ρ t : ℂ) * Complex.exp (-Complex.I * w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t =>
    (ρ t : ℂ) * ((-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * w * (t : ℂ)))
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (F w) volume := fun w =>
    ((Complex.continuous_ofReal.comp rho_continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hint0 : Integrable (F z) volume := by
    refine ((Complex.continuous_ofReal.comp rho_continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (rho_compact.comp_left Complex.ofReal_zero).mul_right
  have hmeas' : AEStronglyMeasurable (F' z) volume :=
    ((Complex.continuous_ofReal.comp rho_continuous).mul
      ((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
  have hbound : ∀ t : ℝ, ∀ w ∈ Metric.ball z 1,
      ‖F' w t‖ ≤ Real.exp (‖z‖ + 1) * ρ t := by
    intro t w hw
    by_cases ht : |t| < 1 / 4
    · have hwnorm : ‖w‖ ≤ ‖z‖ + 1 := by
        have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + 1 := by linarith
      have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      have hre : (-Complex.I * w * (t : ℂ)).re ≤ ‖z‖ + 1 := by
        calc (-Complex.I * w * (t : ℂ)).re
            ≤ ‖-Complex.I * w * (t : ℂ)‖ := Complex.re_le_norm _
          _ = ‖w‖ * ‖(t : ℂ)‖ := by simp
          _ ≤ (‖z‖ + 1) * 1 := by gcongr
          _ = ‖z‖ + 1 := by ring
      calc ‖F' w t‖
          = ‖(ρ t : ℂ)‖ * (‖-Complex.I * (t : ℂ)‖ * ‖Complex.exp (-Complex.I * w * (t : ℂ))‖) := by
            simp only [F', norm_mul]
        _ ≤ ρ t * (1 * Real.exp (‖z‖ + 1)) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (rho_nonneg t), Complex.norm_exp]
            gcongr
            · exact rho_nonneg t
            · simpa using ht1
        _ = Real.exp (‖z‖ + 1) * ρ t := by ring
    · have hrz : ρ t = 0 := rho_eq_zero_of_abs_ge (not_lt.mp ht)
      simp [F', hrz]
  have hdiff : ∀ t : ℝ, ∀ w ∈ Metric.ball z 1, HasDerivAt (fun u => F u t) (F' w t) w := by
    intro t w _
    have hid : HasDerivAt (fun u : ℂ => -Complex.I * u * (t : ℂ)) (-Complex.I * (t : ℂ)) w := by
      simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (-Complex.I)).mul_const (t : ℂ)
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using (hid.cexp).const_mul (ρ t : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall hmeas) hint0 hmeas' (Eventually.of_forall hbound)
    (rho_integrable.const_mul _) (Eventually.of_forall hdiff)).2.differentiableAt

private lemma phi_re_pos_of_sign (s ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    0 < (∫ t : ℝ, (ρ t : ℂ) * Complex.exp (((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ))).re := by
  have hint : Integrable
      (fun t : ℝ => (ρ t : ℂ) * Complex.exp (((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)))
      volume := by
    refine ((Complex.continuous_ofReal.comp rho_continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (rho_compact.comp_left Complex.ofReal_zero).mul_right
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  have hre_eq : (fun t : ℝ => Complex.reCLM ((ρ t : ℂ) *
      Complex.exp (((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)))) =
      fun t : ℝ => ρ t * Real.exp (s * t) * Real.cos (Real.pi * t) := by
    ext t
    have hw : ((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) =
        ((s * t : ℝ) : ℂ) + ((ε * (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [Complex.reCLM_apply]
    rw [hw]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    rcases hε with rfl | rfl <;> simp [Real.cos_neg, mul_assoc]
  rw [hre_eq]
  let ψ : ℝ → ℝ := fun t => ρ t * Real.exp (s * t) * Real.cos (Real.pi * t)
  have hψ_cont : Continuous ψ :=
    (rho_continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hψ_nonneg : 0 ≤ ψ := by
    intro t
    by_cases ht : |t| < 1 / 4
    · have hpi : Real.pi * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [abs_lt] at ht
        refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
      exact mul_nonneg (mul_nonneg (rho_nonneg t) (Real.exp_pos _).le)
        (Real.cos_pos_of_mem_Ioo hpi).le
    · simp [ψ, rho_eq_zero_of_abs_ge (not_lt.mp ht)]
  have hψ_cs : HasCompactSupport ψ := (rho_compact.mul_right).mul_right
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_cs
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hψ_nonneg hψ_int]
  refine hψ_cont.isOpen_support.measure_pos volume ⟨0, ?_⟩
  have h0_mem : (0 : ℝ) ∈ Function.support ρ := by
    rw [rho_support, Metric.mem_ball, dist_self]
    norm_num
  have hρ0 : ρ 0 ≠ 0 := h0_mem
  simp [ψ, hρ0]

private lemma phi_z0_ne_zero :
    let z₀ : ℂ := (Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)
    phi z₀ ≠ 0 ∧ phi (-z₀) ≠ 0 := by
  intro z₀
  constructor
  · have hpos := phi_re_pos_of_sign (-Real.log 2) (-1) (Or.inr rfl)
    have heq : phi z₀ = ∫ t : ℝ, (ρ t : ℂ) *
        Complex.exp ((((-Real.log 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have harg : -Complex.I * z₀ * (t : ℂ) =
          (((-Real.log 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
        calc -Complex.I * ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)) * (t : ℂ)
            = -Complex.I * (Real.pi : ℂ) * (t : ℂ) + Complex.I ^ 2 * (Real.log 2 : ℂ) * (t : ℂ) := by ring
          _ = (((-Real.log 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
      dsimp only
      rw [harg]
    rw [heq]
    intro hz
    rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := phi_re_pos_of_sign (Real.log 2) 1 (Or.inl rfl)
    have heq : phi (-z₀) = ∫ t : ℝ, (ρ t : ℂ) *
        Complex.exp ((((Real.log 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have harg : -Complex.I * (-z₀) * (t : ℂ) =
          (((Real.log 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
        calc -Complex.I * -((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)) * (t : ℂ)
            = Complex.I * (Real.pi : ℂ) * (t : ℂ) - Complex.I ^ 2 * (Real.log 2 : ℂ) * (t : ℂ) := by ring
          _ = (((Real.log 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
      dsimp only
      rw [harg]
    rw [heq]
    intro hz
    rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

private noncomputable def shearEquiv (E : Type*) [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableNeg E] : E × E ≃ᵐ E × E where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.1 + p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)

private lemma shear_measurePreserving {E : Type*} [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant] :
    MeasurePreserving (shearEquiv E) (μ.prod μ) (μ.prod μ) := by
  refine ⟨(shearEquiv E).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearEquiv E).measurable hs,
    Measure.prod_apply ((shearEquiv E).measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun y => ?_
  have hpre : Prod.mk y ⁻¹' (shearEquiv E ⁻¹' s) =
      (fun x : E => x - y) ⁻¹' (Prod.mk y ⁻¹' s) := by
    ext x; rfl
  rw [hpre, (measurePreserving_sub_right μ y).measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet]

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_370506.main := by
  intro d hd
  refine ⟨fFn d hd, fFn_contDiff d hd, fFn_compact d hd, fFn_pos_def d hd, ?_⟩
  rintro ⟨g, hg_int, hg_cs, hg_conv⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tsupport g, |x i₀| ≤ M := by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hg_cs.isCompact.exists_isMaxOn hne
        (continuous_abs.comp (continuous_apply i₀)).continuousOn
      exact ⟨max (|x₀ i₀|) 0, le_max_right _ _, fun x hx => le_trans (hmax hx) (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨M, hM0, hM⟩ := hbdd
  let G : ℂ → ℂ := fun z => ∫ x : Fin d → ℝ, g x * Complex.exp (-Complex.I * z * (x i₀ : ℂ))
  have hG_int : ∀ z : ℂ,
      Integrable (fun x : Fin d → ℝ => g x * Complex.exp (-Complex.I * z * (x i₀ : ℂ))) volume := by
    intro z
    refine Integrable.mono' (hg_int.norm.const_mul (Real.exp (‖z‖ * M))) ?_ ?_
    · exact hg_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i₀)))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport g
      · have hre : (-Complex.I * z * (x i₀ : ℂ)).re ≤ ‖z‖ * M := by
          calc (-Complex.I * z * (x i₀ : ℂ)).re
              ≤ ‖-Complex.I * z * (x i₀ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z‖ * ‖(x i₀ : ℂ)‖ := by simp
            _ ≤ ‖z‖ * M := by
              gcongr
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact hM x hx
        rw [norm_mul, Complex.norm_exp]
        rw [mul_comm (Real.exp (‖z‖ * M))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hgx]
  have hG_sq : ∀ z : ℂ, G z ^ 2 = FFn d hd z := by
    intro z
    let ψg : (Fin d → ℝ) → ℂ := fun x => g x * Complex.exp (-Complex.I * z * (x i₀ : ℂ))
    have hψg_int : Integrable ψg volume := hG_int z
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ψg p.1 * ψg p.2)
        (volume.prod volume) := hψg_int.mul_prod hψg_int
    have hshear_int : Integrable
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ψg p.1 * ψg (p.2 - p.1))
        (volume.prod volume) :=
      ((shear_measurePreserving (μ := (volume : Measure (Fin d → ℝ)))).integrable_comp_emb
        (shearEquiv (Fin d → ℝ)).measurableEmbedding).mpr hprod_int
    calc G z ^ 2
        = G z * G z := sq _
      _ = ∫ p : (Fin d → ℝ) × (Fin d → ℝ), ψg p.1 * ψg p.2 :=
          (MeasureTheory.integral_prod_mul ψg ψg).symm
      _ = ∫ p : (Fin d → ℝ) × (Fin d → ℝ), ψg p.1 * ψg (p.2 - p.1) :=
          ((shear_measurePreserving (μ := (volume : Measure (Fin d → ℝ)))).integral_comp'
            (fun p => ψg p.1 * ψg p.2)).symm
      _ = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, ψg y * ψg (x - y) :=
          MeasureTheory.integral_prod_symm _ hshear_int
      _ = FFn d hd z := by
          simp only [FFn]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          have hexp_eq : (fun y : Fin d → ℝ => ψg y * ψg (x - y)) =
              fun y => (g y * g (x - y)) * Complex.exp (-Complex.I * z * (x i₀ : ℂ)) := by
            ext y
            simp only [ψg]
            have hexp : Complex.exp (-Complex.I * z * (y i₀ : ℂ)) *
                Complex.exp (-Complex.I * z * ((x - y) i₀ : ℂ)) =
                Complex.exp (-Complex.I * z * (x i₀ : ℂ)) := by
              rw [← Complex.exp_add]
              congr 1
              simp only [Pi.sub_apply]
              push_cast
              ring
            calc (g y * Complex.exp (-Complex.I * z * (y i₀ : ℂ))) *
                  (g (x - y) * Complex.exp (-Complex.I * z * ((x - y) i₀ : ℂ)))
                = (g y * g (x - y)) *
                    (Complex.exp (-Complex.I * z * (y i₀ : ℂ)) *
                      Complex.exp (-Complex.I * z * ((x - y) i₀ : ℂ))) := by ring
              _ = (g y * g (x - y)) * Complex.exp (-Complex.I * z * (x i₀ : ℂ)) := by rw [hexp]
          rw [hexp_eq, integral_mul_const, hg_conv x]
  let z₀ : ℂ := (Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)
  have hG_diff : DifferentiableAt ℂ G z₀ := by
    let FG : ℂ → (Fin d → ℝ) → ℂ := fun w x => g x * Complex.exp (-Complex.I * w * (x i₀ : ℂ))
    let FG' : ℂ → (Fin d → ℝ) → ℂ := fun w x =>
      g x * ((-Complex.I * (x i₀ : ℂ)) * Complex.exp (-Complex.I * w * (x i₀ : ℂ)))
    have hmeas : ∀ w : ℂ, AEStronglyMeasurable (FG w) volume := fun w =>
      (hG_int w).aestronglyMeasurable
    have hmeas' : AEStronglyMeasurable (FG' z₀) volume :=
      hg_int.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i₀))).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i₀))))).aestronglyMeasurable
    have hbound : ∀ x : Fin d → ℝ, ∀ w ∈ Metric.ball z₀ 1,
        ‖FG' w x‖ ≤ (M * Real.exp ((‖z₀‖ + 1) * M)) * ‖g x‖ := by
      intro x w hw
      by_cases hx : x ∈ tsupport g
      · have hwnorm : ‖w‖ ≤ ‖z₀‖ + 1 := by
          have hd : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hxM : ‖(x i₀ : ℂ)‖ ≤ M := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hM x hx
        have hre : (-Complex.I * w * (x i₀ : ℂ)).re ≤ (‖z₀‖ + 1) * M := by
          calc (-Complex.I * w * (x i₀ : ℂ)).re
              ≤ ‖-Complex.I * w * (x i₀ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖w‖ * ‖(x i₀ : ℂ)‖ := by simp
            _ ≤ (‖z₀‖ + 1) * M := by gcongr
        calc ‖FG' w x‖
            = ‖g x‖ * (‖-Complex.I * (x i₀ : ℂ)‖ * ‖Complex.exp (-Complex.I * w * (x i₀ : ℂ))‖) := by
              simp only [FG', norm_mul]
          _ ≤ ‖g x‖ * (M * Real.exp ((‖z₀‖ + 1) * M)) := by
              rw [Complex.norm_exp]
              gcongr
              simpa using hxM
          _ = (M * Real.exp ((‖z₀‖ + 1) * M)) * ‖g x‖ := by ring
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [FG', hgx]
    have hdiff : ∀ x : Fin d → ℝ, ∀ w ∈ Metric.ball z₀ 1, HasDerivAt (fun u => FG u x) (FG' w x) w := by
      intro x w _
      have hid : HasDerivAt (fun u : ℂ => -Complex.I * u * (x i₀ : ℂ)) (-Complex.I * (x i₀ : ℂ)) w := by
        simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (-Complex.I)).mul_const (x i₀ : ℂ)
      simpa [FG, FG', mul_assoc, mul_left_comm, mul_comm] using (hid.cexp).const_mul (g x)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      (Eventually.of_forall hmeas) (hG_int z₀) hmeas' (Eventually.of_forall hbound)
      (hg_int.norm.const_mul _) (Eventually.of_forall hdiff)).2.differentiableAt
  have hexp_neg : Complex.exp (-Complex.I * z₀) = -(1 / 2 : ℂ) := by
    have harg : -Complex.I * z₀ = (-(Real.log 2 : ℂ)) + (-(Real.pi * Complex.I)) := by
      calc -Complex.I * ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ))
          = Complex.I ^ 2 * (Real.log 2 : ℂ) - (Real.pi : ℂ) * Complex.I := by ring
        _ = (-(Real.log 2 : ℂ)) + (-(Real.pi * Complex.I)) := by
            rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num),
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hexp_pos : Complex.exp (Complex.I * z₀) = -2 := by
    have harg : Complex.I * z₀ = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
      calc Complex.I * ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ))
          = -(Complex.I ^ 2) * (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by ring
        _ = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
            rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num), Complex.exp_pi_mul_I]
    norm_num
  have ha0 : (1 + 2 * Complex.exp (-Complex.I * z₀)) = 0 := by
    rw [hexp_neg]
    norm_num
  have hF0 : FFn d hd z₀ = 0 := by
    rw [FFn_eq_HFn_mul, HFn_eq, ha0, zero_mul, zero_mul]
  have hGz0 : G z₀ = 0 := by
    have hsq : G z₀ ^ 2 = 0 := by rw [hG_sq, hF0]
    exact sq_eq_zero_iff.mp hsq
  have hd_G2 : HasDerivAt (fun z => G z ^ 2) 0 z₀ := by
    have hmul : HasDerivAt (fun z => G z * G z) (deriv G z₀ * G z₀ + G z₀ * deriv G z₀) z₀ :=
      hG_diff.hasDerivAt.mul hG_diff.hasDerivAt
    have hzero : deriv G z₀ * G z₀ + G z₀ * deriv G z₀ = 0 := by simp [hGz0]
    simpa [sq, hzero] using hmul
  have hd_F : HasDerivAt (FFn d hd)
      (Complex.I * (phi z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * phi (-z₀)))) z₀ := by
    have hFeq : FFn d hd = fun z =>
        (1 + 2 * Complex.exp (-Complex.I * z)) *
          (phi z * ((1 + 2 * Complex.exp (Complex.I * z)) * phi (-z))) := by
      ext z
      rw [FFn_eq_HFn_mul, HFn_eq, HFn_eq]
      simp only [mul_neg]
      ring
    rw [hFeq]
    have ha_deriv : HasDerivAt (fun z => 1 + 2 * Complex.exp (-Complex.I * z)) Complex.I z₀ := by
      have hid : HasDerivAt (fun z : ℂ => -Complex.I * z) (-Complex.I) z₀ := by
        simpa using (hasDerivAt_id z₀).const_mul (-Complex.I)
      have hc := ((hid.cexp).const_mul (2 : ℂ)).const_add (1 : ℂ)
      have hval : 2 * (Complex.exp (-Complex.I * z₀) * -Complex.I) = Complex.I := by
        rw [hexp_neg]
        ring
      exact hc.congr_deriv hval
    have hb_diff : DifferentiableAt ℂ
        (fun z => phi z * ((1 + 2 * Complex.exp (Complex.I * z)) * phi (-z))) z₀ := by
      refine (phi_differentiable z₀).mul ?_
      refine DifferentiableAt.mul ?_ ?_
      · exact (differentiableAt_const _).add
          ((differentiableAt_const _).mul ((differentiableAt_id.const_mul Complex.I).cexp))
      · exact (phi_differentiable (-z₀)).comp z₀ differentiableAt_id.neg
    have hprod := ha_deriv.mul hb_diff.hasDerivAt
    have hval2 : Complex.I * (phi z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * phi (-z₀))) +
        (1 + 2 * Complex.exp (-Complex.I * z₀)) *
          deriv (fun z => phi z * ((1 + 2 * Complex.exp (Complex.I * z)) * phi (-z))) z₀ =
        Complex.I * (phi z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * phi (-z₀))) := by
      rw [ha0, zero_mul, add_zero]
    exact hval2 ▸ hprod
  have hFeqG : FFn d hd = fun z => G z ^ 2 := funext fun z => (hG_sq z).symm
  rw [hFeqG] at hd_F
  have heq0 : Complex.I * (phi z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * phi (-z₀))) = 0 :=
    hd_F.unique hd_G2
  obtain ⟨hphi1, hphi2⟩ := phi_z0_ne_zero
  have hb3 : 1 + 2 * Complex.exp (Complex.I * z₀) ≠ 0 := by
    rw [hexp_pos]
    norm_num
  rcases mul_eq_zero.mp heq0 with hI | hrest
  · exact Complex.I_ne_zero hI
  · rcases mul_eq_zero.mp hrest with h1 | hrest2
    · exact hphi1 h1
    · rcases mul_eq_zero.mp hrest2 with h3 | h2
      · exact hb3 h3
      · exact hphi2 h2
