import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2

/-! An upper bound for the corrected analytic order from a finite-interval
Mellin certificate. Separate the normalized Fricke relation from finding a
sign-allowed moment whose finite part is larger than its absolute tail. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1

open Filter Set MeasureTheory Asymptotics UpperHalfPlane
open scoped Topology

/-- A matched form has a Fricke reflection after scaling by a positive real factor. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ (c : ℝ) (e : ℕ), 0 < c ∧
      let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
      ∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t)

/-- On a finite interval a sign-allowed moment exceeds the absolute remainder. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
      ∃ T : ℝ, 1 < T ∧
        let U (t : ℝ) := (Real.log t)^j • F t
        (∫ t in Ioi T, ‖U t‖) < ‖∫ t in Ioc 1 T, U t‖

lemma scale_growth {F : ℝ → ℂ} {l l' : Filter ℝ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun t : ℝ => c*t) l' l) (hpos : ∀ᶠ t in l', 0 ≤ t) {r : ℝ}
    (h : F =O[l] (fun t : ℝ => t^r)) :
    (fun t : ℝ => F (c*t)) =O[l'] (fun t : ℝ => t^r) := by
  have h' := (h.comp_tendsto hm).congr' EventuallyEq.rfl <|
    hpos.mono fun t ht => Real.mul_rpow hc.le ht
  exact h'.trans (isBigO_const_mul_self (c^r) (fun t : ℝ => t^r) l')

lemma moment_derivative {F : ℝ → ℂ} (hF : LocallyIntegrableOn F (Ioi 0))
    (hTop : ∀ r : ℝ, F =O[atTop] (fun t : ℝ => t ^ r))
    (h₀ : ∀ r : ℝ, F =O[𝓝[>] 0] (fun t : ℝ => t ^ r)) (j : ℕ) :
    IntegrableOn (fun t => (Real.log t)^j • F t) (Ioi 0) ∧
      iteratedDeriv j (mellin F) 1 = ∫ t in Ioi (0 : ℝ), (Real.log t)^j • F t := by
  let G (j : ℕ) (t : ℝ) := (Real.log t)^j • F t
  have hG (k : ℕ) : LocallyIntegrableOn (G k) (Ioi 0) :=
    hF.continuousOn_smul isOpen_Ioi.isLocallyClosed ((Real.continuousOn_log.mono fun _ h => ne_of_gt h).pow k)
  have hgTop (k : ℕ) (r : ℝ) : G k =O[atTop] (fun t : ℝ => t^r) := by
    induction k generalizing r with
    | zero => simpa [G] using hTop r
    | succ k ih =>
      have h := isBigO_rpow_top_log_smul (a := 1-r) (b := -r) (by linarith) (ih (-(1-r)))
      simpa only [G, pow_succ', mul_smul, neg_neg] using h
  have hg₀ (k : ℕ) (r : ℝ) : G k =O[𝓝[>] 0] (fun t : ℝ => t^r) := by
    induction k generalizing r with
    | zero => simpa [G] using h₀ r
    | succ k ih =>
      have h := isBigO_rpow_zero_log_smul (a := -(r+1)) (b := -r) (by linarith) (ih (-(-(r+1))))
      simpa only [G, pow_succ', mul_smul, neg_neg] using h
  have hDer (k : ℕ) : iteratedDeriv k (mellin F) = mellin (G k) := by
    induction k with
    | zero => simp [G]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      have h := (mellin_hasDerivAt_of_isBigO_rpow (s := s) (hG k) (hgTop k (-(s.re+1)))
        (by linarith) (hg₀ k (-(s.re-1))) (by linarith)).2.deriv
      simpa only [G, pow_succ', mul_smul] using h
  refine ⟨?_, ?_⟩
  · have hm := mellinConvergent_of_isBigO_rpow (s := (1 : ℂ)) (hG j)
      (hgTop j (-2)) (by norm_num) (hg₀ j (-0)) (by norm_num)
    simpa [MellinConvergent, G] using hm
  · rw [hDer, mellin]
    simp [G]

lemma reflected_moment {F : ℝ → ℂ} {e j : ℕ}
    (hFE : ∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t))
    (hpar : j % 2 = e % 2)
    (hI : IntegrableOn (fun t => (Real.log t)^j • F t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), (Real.log t)^j • F t) = 2 * ∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t := by
  let U (t : ℝ) := (Real.log t)^j • F t
  let g := (Ioo (0 : ℝ) 1).indicator U
  let u := (Ioi (1 : ℝ)).indicator U
  have hsign : (-1 : ℂ)^j * (-1 : ℂ)^e = 1 := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, show (j+e)%2 = 0 by omega, pow_zero]
  have hsub := integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)
  have hEq : EqOn (fun t : ℝ => (|(-1 : ℝ)| * t^((-1 : ℝ)-1)) • g (t ^ (-1 : ℝ))) u (Ioi 0) := by
    intro t ht
    have htp : 0 < t := ht
    have hiff := inv_lt_one₀ htp
    by_cases h : 1 < t
    · have hmem : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr htp, hiff.mpr h⟩
      simp only [g, u, Real.rpow_neg_one, abs_neg, abs_one, one_mul, indicator_of_mem hmem,
        indicator_of_mem (mem_Ioi.mpr h), U, Real.log_inv, Complex.real_smul, Complex.ofReal_pow,
        Complex.ofReal_neg]
      rw [hFE t htp, show (-1 : ℝ)-1 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg htp.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
        neg_eq_neg_one_mul, mul_pow]
      calc
        _ = ((-1 : ℂ)^j * (-1 : ℂ)^e) * (((t : ℂ)^2)⁻¹ * (t : ℂ)^2) *
            (((Real.log t : ℝ) : ℂ)^j * F t) := by ring
        _ = _ := by rw [hsign, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr htp.ne')), one_mul, one_mul]
    · have hmem : t⁻¹ ∉ Ioo (0 : ℝ) 1 := fun hh => h (hiff.mp hh.2)
      simp [g, u, Real.rpow_neg_one, indicator_of_notMem hmem, notMem_Ioi.mpr (le_of_not_gt h)]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq] at hsub
  dsimp only [g, u] at hsub
  rw [setIntegral_indicator measurableSet_Ioo, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr Ioo_subset_Ioi_self, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)] at hsub
  change (∫ t in Ioi (0 : ℝ), U t) = _
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hd measurableSet_Ioi
    (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi zero_le_one)),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hsub, two_mul]

lemma nonzero_upper_of_tail {U : ℝ → ℂ} {T : ℝ} (hT : 1 < T)
    (hi : IntegrableOn U (Ioi 1)) (h : (∫ t in Ioi T, ‖U t‖) < ‖∫ t in Ioc 1 T, U t‖) :
    (∫ t in Ioi (1 : ℝ), U t) ≠ 0 := by
  intro hz
  have hdis : Disjoint (Ioc (1 : ℝ) T) (Ioi T) := disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy)
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union hdis measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hT.le))] at hz
  rw [add_eq_zero_iff_eq_neg.mp hz, norm_neg] at h
  exact h.not_ge (norm_integral_le_integral_norm U)

lemma scaled_moments {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    IntegrableOn (fun t => (Real.log t)^j • F t) (Ioi 0) ∧
      iteratedDeriv j (mellin F) 1 = ∫ t in Ioi (0 : ℝ), (Real.log t)^j • F t := by
  intro F
  let P := ModularForm.weakFEPair (two_pos : (0 : ℤ) < 2) f
  have hP := CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) f
  have hTop : Tendsto (fun t : ℝ => c*t) atTop atTop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have h₀ : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => c*t) := by fun_prop
      simpa only [mul_zero] using (h.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hc ht
  have hco : ContinuousOn F (Ioi 0) := by
    have hAxis : ContinuousOn (fun t : ℝ => f (ofComplex (Complex.I * (t : ℂ)))) (Ioi 0) :=
      (ModularFormClass.continuous f).comp_continuousOn continuousOn_ofComplex_I_mul
    have hscale : Continuous (fun t : ℝ => c*t) := by fun_prop
    exact hAxis.comp hscale.continuousOn (fun _ ht => mul_pos hc (mem_Ioi.mp ht))
  refine moment_derivative (hco.locallyIntegrableOn measurableSet_Ioi) (fun r => ?_) (fun r => ?_) j
  · exact scale_growth hc hTop (eventually_ge_atTop 0) (hP.hf_top r)
  · exact scale_growth hc h₀ (eventually_mem_nhdsWithin.mono fun t ht => (mem_Ioi.mp ht).le) (hP.hf_zero r)

lemma scaled_order {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {c : ℝ} (hc : 0 < c) :
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    AnalyticAt ℂ (mellin F) 1 ∧
      analyticOrderAt (mellin F) 1 = analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 := by
  intro F
  let Λ := ModularForm.Λ (two_pos : (0 : ℤ) < 2) f
  let u := fun z : ℂ => (c : ℂ)^(-z)
  let v := fun z : ℂ => 2 / Complex.Gammaℂ z
  have hΛ : AnalyticAt ℂ Λ 1 := (CuspForm.differentiable_Λ two_pos f).analyticAt 1
  have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hu : AnalyticAt ℂ u 1 := by
    simp only [u, Complex.cpow_def_of_ne_zero hne]
    fun_prop
  have hu₀ : u 1 ≠ 0 := by simp [u, Complex.cpow_def_of_ne_zero hne, Complex.exp_ne_zero]
  have hv : AnalyticAt ℂ v 1 := by
    apply Differentiable.analyticAt
    simpa only [v, div_eq_mul_inv] using Complex.differentiable_Gammaℂ_inv.const_mul 2
  have hv₀ : v 1 ≠ 0 := by simp [v, Complex.Gammaℂ_one, Real.pi_ne_zero]
  have he : mellin F = u * Λ := by
    funext s
    change mellin (fun t : ℝ => (fun y : ℝ => f (ofComplex (Complex.I * (y : ℂ)))) (c*t)) s = _
    rw [mellin_comp_mul_left (fun y : ℝ => f (ofComplex (Complex.I * (y : ℂ)))) s hc,
      ← CuspForm.Λ_eq_mellin two_pos f]
    rfl
  rw [he]
  refine ⟨hu.mul hΛ, ?_⟩
  change analyticOrderAt (u * Λ) 1 = analyticOrderAt (Λ * v) 1
  rw [analyticOrderAt_mul hu hΛ, analyticOrderAt_mul hΛ hv,
    hu.analyticOrderAt_eq_zero.mpr hu₀, hv.analyticOrderAt_eq_zero.mpr hv₀, zero_add, add_zero]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2.H4 := by
  intro h1 h2 E _ N _ f hm V
  obtain ⟨c,e,hc,hFE⟩ := h1 E N f hm
  obtain ⟨j,hj,hpar,T,hT,hgap⟩ := h2 E N f hm c e hc hFE
  change j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) at hj
  let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
  obtain ⟨hi,hd⟩ := scaled_moments f hc j
  have hUpper := nonzero_upper_of_tail hT (hi.mono_set (Ioi_subset_Ioi zero_le_one)) hgap
  have hNon : iteratedDeriv j (mellin F) 1 ≠ 0 := by
    rw [hd, reflected_moment hFE hpar hi]
    exact mul_ne_zero (by norm_num) hUpper
  obtain ⟨hAn,he⟩ := scaled_order f hc
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hLA : AnalyticAt ℂ L 1 := (CuspForm.differentiable_L two_pos f).analyticAt 1
  by_contra! hz
  have hl : ((j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hLA).mpr (fun k hk => hz k (by omega))
  have hs : ((j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (mellin F) 1 := he ▸ hl
  exact hNon ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hAn).mp hs j (Nat.lt_succ_self j))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1
