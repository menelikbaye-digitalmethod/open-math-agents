import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R3 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2
-- Weil's converse theorem (1967), proved here.
-- Credit: @ancientastronauttheorist
--
-- H1: absolute convergence of the L-series of E on Re s > 3/2; word for word the step
--     WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1, which has a merged proof.
-- H2: the Hasse-Weil functional equations for L(E, s) and for its twists by every nontrivial
--     Dirichlet character of prime conductor m not dividing N (conductor N m^2, root number
--     eps chi(-N) tau(chi)/tau(chi-bar)). PUBLISHED THEOREM: modularity (Wiles 1995, Taylor-Wiles
--     1995, Breuil-Conrad-Diamond-Taylor 2001) plus twisting of newforms (Atkin-Li 1978).
-- What main proves (Weil's argument):
--   1. Hecke: each functional equation is a Fricke-type transformation law of the q-series F
--      and of its twists (Mellin transform, Phragmen-Lindelof on a strip).
--   2. Gauss sums write the twisted q-series through translates of F; character orthogonality
--      and an explicit matrix identity in GL(2, R) turn the twisted laws into F|gamma - F
--      being invariant under a matrix depending on m.
--   3. Two primes m, r give an elliptic matrix of trace -2 + 4/(m r); by Niven's theorem this
--      trace is not that of a root of unity, and the order of vanishing at its fixed point
--      forces F|gamma = F.
--   4. Dirichlet's theorem on primes in arithmetic progressions puts every element of Gamma0(N)
--      in this shape, so F is Gamma0(N)-invariant; the Mellin transform then gives the
--      additive-twist functional equations asked for by the parent step.
-- The Mellin, Phragmen-Lindelof and kernel lemmas follow the merged parent reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1 (@carterleffen) and the sibling R2
-- (@tugayabdulla).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3

/-- Absolute convergence of the L-series on the half-plane `Re s > 3/2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ s : ℂ, 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- The Hasse-Weil functional equations for `L(E, s)` and for its twists by the nontrivial
Dirichlet characters of prime conductor `m` not dividing `N`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B) ∧
        (∀ s : ℂ, 3 / 2 < s.re → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
          (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)) ∧
        ∀ s : ℂ, Λ s = ε * Λ (2 - s)) ∧
      ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
        ∃ Λ : DirichletCharacter ℂ m → ℂ → ℂ, ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          Differentiable ℂ (Λ χ) ∧
          (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
          (∀ s : ℂ, 3 / 2 < s.re → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) s)) ∧
          ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
            ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1 hiding H1 H2 main
open Complex Filter Set MeasureTheory Function CongruenceSubgroup Matrix
  Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm Manifold

/- ## 1. Explicit slash formulas (tag SL) -/

theorem sl_det_val (g : GL (Fin 2) ℝ) {A B C D : ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![A, B; C, D]) :
    g.det.val = A * D - B * C := by
  rw [GeneralLinearGroup.val_det_apply, hg, det_fin_two_of]

theorem sl_sigma (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (z : ℂ) : σ g z = z := by
  unfold σ
  rw [if_pos hg]
  rfl

theorem slash_translate (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) (x : ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1]) (τ : ℍ) :
    (f ∣[(2 : ℤ)] g) τ = f (x +ᵥ τ) := by
  have hdet : g.det.val = 1 := by rw [sl_det_val g hg]; ring
  have hpos : 0 < g.det.val := by rw [hdet]; norm_num
  have hden : denom g τ = 1 := by simp [denom, hg]
  have hτ : g • τ = x +ᵥ τ := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hpos, coe_vadd, hden]
    simp [num, hg, add_comm]
  rw [ModularForm.slash_apply, sl_sigma g hpos, hτ, hden, hdet]
  simp

theorem slash_scalar (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) (c : ℝ) (hc : c ≠ 0)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![c, 0; 0, c]) :
    f ∣[(2 : ℤ)] g = f := by
  have hdet : g.det.val = c ^ 2 := by rw [sl_det_val g hg]; ring
  have hpos : 0 < g.det.val := by rw [hdet]; positivity
  ext τ
  have hden : denom g τ = c := by simp [denom, hg]
  have hτ : g • τ = τ := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hpos, hden]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    simp [num, hg]
    field_simp
  rw [ModularForm.slash_apply, sl_sigma g hpos, hτ, hden, hdet]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp [abs_of_nonneg (sq_nonneg c)]
  field_simp

theorem slash_fricke_vertical (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) (M : ℝ) (hM : 0 < M)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; M, 0]) (y : ℝ) (hy : 0 < y) :
    (f ∣[(2 : ℤ)] g) (vertical_ex.choose 0 y hy) =
      -f (vertical_ex.choose 0 (1 / (M * y)) (by positivity)) / ((M * y ^ 2 : ℝ) : ℂ) := by
  have hdet : g.det.val = M := by rw [sl_det_val g hg]; ring
  have hpos : 0 < g.det.val := by rw [hdet]; exact hM
  have hden : denom g (vertical_ex.choose 0 y hy) = M * y * I := by
    simp [denom, hg, coe_vertical]
    ring
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hτ : g • vertical_ex.choose 0 y hy = vertical_ex.choose 0 (1 / (M * y)) (by positivity) := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hpos, hden, coe_vertical, coe_vertical]
    simp [num, hg]
    field_simp
    simp [Complex.I_sq]
  rw [ModularForm.slash_apply, sl_sigma g hpos, hτ, hden, hdet]
  simp [abs_of_pos hM]
  field_simp
  simp [Complex.I_sq]

/- ## 2. Hecke's lemma for two sequences (tag HECKE2) -/

theorem kernel_eq_reflect_two {a a' : ℕ → ℂ} {b : ℝ} (ha0 : a 0 = 0) (ha0' : a' 0 = 0)
    (hb0 : 0 ≤ b) (hb2 : b ≤ 2) (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ b)
    (hS' : Summable fun n : ℕ ↦ ‖a' n‖ / (n : ℝ) ^ b) {q r₁ r₂ σ : ℝ} {Λ : ℂ → ℂ}
    (hq : 0 < q) (hσb : b < σ) (hσ1 : 1 < σ)
    (hdc : DiffContOnCl ℂ Λ (Complex.re ⁻¹' Ioo (2 - σ) σ))
    (hbd : ∃ M, ∀ s : ℂ, s.re ∈ Ioo (2 - σ) σ → ‖Λ s‖ ≤ M)
    (her : ∀ s : ℂ, s.re = σ → Λ s = completedAdditiveL_ex.choose a r₁ s)
    (hel : ∀ s : ℂ, s.re = 2 - σ →
      Λ s = -(q : ℂ) ^ (1 - s) * completedAdditiveL_ex.choose a' r₂ (2 - s))
    {y : ℝ} (hy : 0 < y) :
    additiveKernel_ex.choose a r₁ y =
      reflectKernel_ex.choose q (additiveKernel_ex.choose a' r₂) y := by
  -- port of the parent `additiveKernel_eq_reflectKernel_of_continuation` (@carterleffen),
  -- with the second sequence `a'` on the `r₂` side
  have hσ0 : 0 < σ := by linarith
  have hlt : 2 - σ < σ := by linarith
  have hcl : closure (Complex.re ⁻¹' Ioo (2 - σ) σ) = Complex.re ⁻¹' Icc (2 - σ) σ := by
    rw [closure_preimage_re, closure_Ioo hlt.ne]
  have hc : ContinuousOn Λ (Complex.re ⁻¹' Icc (2 - σ) σ) := hcl ▸ hdc.continuousOn
  have hd := hdc.differentiableOn
  -- the two edges are Mellin transforms
  have hF : ∀ s : ℂ, s.re = σ → Λ s = mellin (additiveKernel_ex.choose a r₁) s := fun s hs ↦ by
    rw [her s hs, mellin_additiveKernel ha0 hb0 hb2 hS r₁ (by rw [hs]; exact hσb)]
  have hG : ∀ s : ℂ, s.re = 2 - σ →
      Λ s = mellin (reflectKernel_ex.choose q (additiveKernel_ex.choose a' r₂)) s :=
    fun s hs ↦ by
      have h2 : b < (2 - s).re := by
        have : (2 - s).re = σ := by simp [hs]
        rw [this]
        exact hσb
      rw [hel s hs, mellin_reflectKernel hq, mellin_additiveKernel ha0' hb0 hb2 hS' r₂ h2]
  -- bounds on the edges
  obtain ⟨S, hS0, hSdef⟩ : ∃ S : ℝ, 0 ≤ S ∧
      S = (2 * π) ^ (-σ) * ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ σ :=
    ⟨_, mul_nonneg (by positivity) (tsum_nonneg fun n ↦ by positivity), rfl⟩
  obtain ⟨S', hS0', hSdef'⟩ : ∃ S' : ℝ, 0 ≤ S' ∧
      S' = (2 * π) ^ (-σ) * ∑' n : ℕ, ‖a' n‖ / (n : ℝ) ^ σ :=
    ⟨_, mul_nonneg (by positivity) (tsum_nonneg fun n ↦ by positivity), rfl⟩
  have hqσ : 0 ≤ q ^ (σ - 1) := Real.rpow_nonneg hq.le _
  have bR : ∀ s : ℂ, s.re = σ → ‖Λ s‖ ≤ S * ‖Complex.Gamma s‖ := fun s hs ↦ by
    rw [hSdef, her s hs]
    exact norm_completedAdditiveL_le ha0 hS r₁ hσb.le s hs
  have bL : ∀ s : ℂ, s.re = 2 - σ → ‖Λ s‖ ≤ q ^ (σ - 1) * S' * ‖Complex.Gamma (2 - s)‖ :=
    fun s hs ↦ by
      have h2 : (2 - s).re = σ := by simp [hs]
      have h3 : (1 - s).re = σ - 1 := by
        simp [hs]
        ring
      rw [hel s hs, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hq, h3,
        mul_assoc (q ^ (σ - 1)), hSdef']
      exact mul_le_mul_of_nonneg_left (norm_completedAdditiveL_le ha0' hS' r₂ hσb.le _ h2) hqσ
  -- vertical integrability on the edges
  have hGam := norm_Gamma_le_inv_one_add_sq hσ0
  have hmeas : ∀ σ' ∈ Icc (2 - σ) σ, Continuous fun t : ℝ ↦ Λ ((σ' : ℂ) + t * I) :=
    fun σ' h' ↦ hc.comp_continuous (by fun_prop) fun t ↦ by simpa using h'
  have h1 : VerticalIntegrable Λ σ := by
    show Integrable fun t : ℝ ↦ Λ ((σ : ℂ) + t * I)
    refine Integrable.mono'
      (g := fun t : ℝ ↦ S * (Real.Gamma (σ + 2) / min 1 (σ ^ 2) * (1 + t ^ 2)⁻¹))
      ((integrable_inv_one_add_sq.const_mul _).const_mul S)
      (hmeas σ ⟨hlt.le, le_rfl⟩).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hs : ((σ : ℂ) + t * I).re = σ := by simp
    have h3 := hGam _ hs
    have him : ((σ : ℂ) + t * I).im = t := by simp
    rw [him] at h3
    exact (bR _ hs).trans (mul_le_mul_of_nonneg_left h3 hS0)
  have h2 : VerticalIntegrable Λ (2 - σ) := by
    show Integrable fun t : ℝ ↦ Λ (((2 - σ : ℝ) : ℂ) + t * I)
    refine Integrable.mono'
      (g := fun t : ℝ ↦ q ^ (σ - 1) * S' * (Real.Gamma (σ + 2) / min 1 (σ ^ 2) * (1 + t ^ 2)⁻¹))
      ((integrable_inv_one_add_sq.const_mul _).const_mul _)
      (hmeas (2 - σ) ⟨le_rfl, hlt.le⟩).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hs : (((2 - σ : ℝ) : ℂ) + t * I).re = 2 - σ := by simp
    have hs' : (2 - (((2 - σ : ℝ) : ℂ) + t * I)).re = σ := by simp
    have h3 := hGam _ hs'
    have him : (2 - (((2 - σ : ℝ) : ℂ) + t * I)).im = -t := by simp
    rw [him, neg_sq] at h3
    exact (bL _ hs).trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hqσ hS0'))
  -- decay in the strip
  have hBR : ∀ s : ℂ, s.re = σ → ‖Λ s‖ * ‖s‖ ≤ S * Real.Gamma (σ + 1) := fun s hs ↦ by
    have h3 := norm_Gamma_mul_norm_le (s := s) (by rw [hs]; exact hσ0)
    rw [hs] at h3
    calc ‖Λ s‖ * ‖s‖ ≤ S * ‖Complex.Gamma s‖ * ‖s‖ :=
          mul_le_mul_of_nonneg_right (bR s hs) (norm_nonneg _)
      _ = S * (‖Complex.Gamma s‖ * ‖s‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hS0
  have hBL : ∀ s : ℂ, s.re = 2 - σ →
      ‖Λ s‖ * ‖s‖ ≤ q ^ (σ - 1) * S' * (Real.Gamma (σ + 1) + 2 * Real.Gamma σ) :=
    fun s hs ↦ by
      have hs' : (2 - s).re = σ := by simp [hs]
      have h3 := norm_Gamma_mul_norm_le (s := 2 - s) (by rw [hs']; exact hσ0)
      have h4 := norm_Gamma_le (s := 2 - s) (by rw [hs']; exact hσ0)
      rw [hs'] at h3 h4
      have h5 : ‖s‖ ≤ ‖2 - s‖ + 2 := by
        have h6 := norm_sub_le (2 : ℂ) (2 - s)
        simpa [add_comm] using h6
      have hK : 0 ≤ q ^ (σ - 1) * S' := mul_nonneg hqσ hS0'
      calc ‖Λ s‖ * ‖s‖ ≤ q ^ (σ - 1) * S' * ‖Complex.Gamma (2 - s)‖ * (‖2 - s‖ + 2) :=
            mul_le_mul (bL s hs) h5 (norm_nonneg _) (by positivity)
        _ = q ^ (σ - 1) * S' *
            (‖Complex.Gamma (2 - s)‖ * ‖2 - s‖ + 2 * ‖Complex.Gamma (2 - s)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  have hdecay := decay_of_bounded_strip hlt hdc hbd
    ⟨max (q ^ (σ - 1) * S' * (Real.Gamma (σ + 1) + 2 * Real.Gamma σ)) (S * Real.Gamma (σ + 1)),
      fun s hs ↦ by
        rcases hs with hs | hs
        · exact (hBL s hs).trans (le_max_left _ _)
        · exact (hBR s hs).trans (le_max_right _ _)⟩
  have hF' : MellinConvergent (additiveKernel_ex.choose a r₁) (σ : ℂ) :=
    mellinConvergent_additiveKernel ha0 hb0 hb2 hS r₁ (by simpa using hσb)
  have hG' : MellinConvergent (reflectKernel_ex.choose q (additiveKernel_ex.choose a' r₂))
      ((2 - σ : ℝ) : ℂ) :=
    mellinConvergent_reflectKernel hq _ _
      (mellinConvergent_additiveKernel ha0' hb0 hb2 hS' r₂ (by simpa using hσb))
  exact eq_of_mellin_strip hlt.le hF' hG' hc hd hF hG h1 h2 hdecay hy
    ((continuousOn_additiveKernel ha0 hb0 hb2 hS r₁).continuousAt (Ioi_mem_nhds hy))
    (continuousAt_reflectKernel hq (continuousOn_additiveKernel ha0' hb0 hb2 hS' r₂) hy)

/- ## 3. From a functional equation to a Fricke relation (tag FRICKE) -/

theorem slash_fricke_of_fe {a a' : ℕ → ℂ} (ha0 : a 0 = 0) (ha0' : a' 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ))
    (hS' : Summable fun n : ℕ ↦ ‖a' n‖ / (n : ℝ) ^ (7 / 4 : ℝ))
    {M : ℝ} (hM : 0 < M) {c : ℂ} (hc : c ≠ 0) {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    (hΦb : ∃ B : ℝ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 2 → ‖Φ s‖ ≤ B)
    (hΦs : ∀ s : ℂ, 3 / 2 < s.re → Φ s = (M : ℂ) ^ (s / 2) *
      (((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries a s))
    (hΨs : ∀ s : ℂ, 3 / 2 < s.re → Ψ s = (M : ℂ) ^ (s / 2) *
      (((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries a' s))
    (hfe : ∀ s : ℂ, Φ s = c * Ψ (2 - s))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; M, 0]) :
    qSeries_ex.choose a' ∣[(2 : ℤ)] W = (-c⁻¹) • qSeries_ex.choose a := by
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
  -- the reflected sequence `-c • a'`
  set a'' : ℕ → ℂ := fun n ↦ -c * a' n with ha''
  have ha0'' : a'' 0 = 0 := by simp [ha'', ha0']
  have hS'' : Summable fun n : ℕ ↦ ‖a'' n‖ / (n : ℝ) ^ (7 / 4 : ℝ) := by
    refine (hS'.mul_left ‖c‖).congr fun n ↦ ?_
    simp only [ha'', norm_mul, norm_neg]
    ring
  -- the completed twist at `0` is the completed L-series
  have hcomp0 : ∀ (b : ℕ → ℂ) (s : ℂ), completedAdditiveL_ex.choose b 0 s =
      ((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries b s := by
    intro b s
    rw [completedAdditiveL_eq]
    congr 2
    funext n
    simp
  have hcomp'' : ∀ s : ℂ, completedAdditiveL_ex.choose a'' 0 s =
      -c * completedAdditiveL_ex.choose a' 0 s := by
    intro s
    have h : a'' = (-c) • a' := by
      funext n
      simp [ha'']
    rw [hcomp0, hcomp0, h, LSeries_smul]
    ring
  -- the normalised function `M ^ (-s/2) Φ s`
  set Lam : ℂ → ℂ := fun s ↦ (M : ℂ) ^ (-s / 2) * Φ s with hLam
  have hLamd : Differentiable ℂ Lam := fun s ↦
    ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hM0)).mul (hΦ s)
  obtain ⟨B, hB⟩ := hΦb
  have hbd : ∃ C, ∀ s : ℂ, s.re ∈ Ioo (2 - 2 : ℝ) 2 → ‖Lam s‖ ≤ C := by
    refine ⟨(M ^ (-(1 : ℝ)) + M ^ (-(0 : ℝ))) * B, fun s hs ↦ ?_⟩
    have hs' : s.re ∈ Icc (0 : ℝ) 2 := by
      norm_num at hs
      exact ⟨hs.1.le, hs.2.le⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s hs')
    simp only [hLam, norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos hM]
    have hre : (-s / 2).re = -(s.re / 2) := by
      simp
      ring
    rw [hre]
    have h1 := rpow_neg_le_add hM (σ₂ := 0) (σ₁ := 1) (u := s.re / 2)
      (by linarith [hs'.1]) (by linarith [hs'.2])
    exact mul_le_mul h1 (hB s hs') (norm_nonneg _) (by positivity)
  have her : ∀ s : ℂ, s.re = 2 → Lam s = completedAdditiveL_ex.choose a 0 s := by
    intro s hs
    simp only [hLam]
    rw [hΦs s (by rw [hs]; norm_num), hcomp0, ← mul_assoc, ← cpow_add _ _ hM0]
    have h0 : -s / 2 + s / 2 = 0 := by ring
    rw [h0, cpow_zero, one_mul]
  have hel : ∀ s : ℂ, s.re = 2 - 2 →
      Lam s = -(M : ℂ) ^ (1 - s) * completedAdditiveL_ex.choose a'' 0 (2 - s) := by
    intro s hs
    have hs2 : 3 / 2 < (2 - s).re := by
      rw [sub_re, hs]
      norm_num
    simp only [hLam]
    rw [hfe s, hΨs (2 - s) hs2, hcomp'', hcomp0]
    have hpow : (M : ℂ) ^ (-s / 2) * (M : ℂ) ^ ((2 - s) / 2) = (M : ℂ) ^ (1 - s) := by
      rw [← cpow_add _ _ hM0]
      ring_nf
    rw [← hpow]
    ring
  -- Hecke's lemma for the pair `a`, `-c • a'`
  have hK'' : ∀ t : ℝ, additiveKernel_ex.choose a'' 0 t =
      -c * additiveKernel_ex.choose a' 0 t := by
    intro t
    rw [additiveKernel_ex.choose_spec, additiveKernel_ex.choose_spec, ← tsum_mul_left]
    congr 1
    funext n
    simp only [ha'']
    ring
  have hK : ∀ (y : ℝ), 0 < y → additiveKernel_ex.choose a 0 y =
      c * additiveKernel_ex.choose a' 0 (1 / (M * y)) / ((M * y ^ 2 : ℝ) : ℂ) := by
    intro y hy
    rw [kernel_eq_reflect_two ha0 ha0'' (by norm_num) (by norm_num) hS hS'' hM (by norm_num)
      (by norm_num) hLamd.diffContOnCl hbd her hel hy, reflectKernel_apply hM _ hy, hK'']
    ring
  -- conclude on the imaginary axis
  have hmd := qSeries_mdifferentiable (a := a) ha0 (by norm_num) (by norm_num) hS
  have hmd' := qSeries_mdifferentiable (a := a') ha0' (by norm_num) (by norm_num) hS'
  refine eq_of_eq_on_vertical (hmd'.slash 2 W) ?_ 0 fun y hy ↦ ?_
  · exact hmd.const_smul (-c⁻¹)
  rw [slash_fricke_vertical _ W M hM hW y hy, qSeries_vertical, Pi.smul_apply, qSeries_vertical,
    hK y hy, smul_eq_mul]
  field_simp

/- ## 4. Characters of prime modulus (tag GNZ) -/

theorem prime_char_facts {m : ℕ} [NeZero m] (hm : m.Prime) (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) : χ.IsPrimitive ∧ gaussSum χ ZMod.stdAddChar ≠ 0 := by
  have : Fact m.Prime := ⟨hm⟩
  refine ⟨?_, ?_⟩
  · rw [DirichletCharacter.isPrimitive_def]
    rcases hm.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h | h
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h) hχ
    · exact h
  · refine gaussSum_ne_zero_of_nontrivial ?_ hχ (ZMod.isPrimitive_stdAddChar m)
    rw [ZMod.card]
    exact_mod_cast hm.ne_zero

theorem twist_summable {a : ℕ → ℂ} {b : ℝ} (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ b)
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    Summable fun n : ℕ ↦ ‖χ (n : ZMod m) * a n‖ / (n : ℝ) ^ b := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hS
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

/- ## 5. The Fricke relations supplied by H2 (tag FRT) -/

theorem fricke_untwisted {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {N : ℕ} (hN : 0 < N)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ)
    (hΛb : ∃ B : ℝ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B)
    (hΛs : ∀ s : ℂ, 3 / 2 < s.re → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
      (((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries a s))
    (hfe : ∀ s : ℂ, Λ s = ε * Λ (2 - s))
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0]) :
    qSeries_ex.choose a ∣[(2 : ℤ)] W = (-ε) • qSeries_ex.choose a := by
  have hM : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h := slash_fricke_of_fe ha0 ha0 hS hS hM hε0 hΛ hΛb hΛs hΛs hfe W hW
  have hinv : ε⁻¹ = ε := by rcases hε with rfl | rfl <;> norm_num
  rw [h, hinv]

theorem fricke_twisted {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {N m : ℕ} [NeZero m]
    (hN : 0 < N) (hm : m.Prime) (hmN : ¬ m ∣ N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (Λ : DirichletCharacter ℂ m → ℂ → ℂ)
    (hΛ : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      Differentiable ℂ (Λ χ) ∧
      (∃ B : ℝ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
      (∀ s : ℂ, 3 / 2 < s.re → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
        (((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n : ℕ ↦ χ (n : ZMod m) * a n) s)) ∧
      ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
        ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s))
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (W : GL (Fin 2) ℝ)
    (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0]) :
    gaussSum χ⁻¹ ZMod.stdAddChar •
        (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * a n) ∣[(2 : ℤ)] W) =
      ((-ε) * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar) •
        qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * a n) := by
  have hχi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨hd, hb, hs, hfe0⟩ := hΛ χ⁻¹ hχi
  obtain ⟨-, -, hs', -⟩ := hΛ χ hχ
  simp only [inv_inv] at hfe0
  have hτ : gaussSum χ ZMod.stdAddChar ≠ 0 := (prime_char_facts hm χ hχ).2
  have hτi : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := (prime_char_facts hm χ⁻¹ hχi).2
  have hu : IsUnit (-(N : ZMod m)) := by
    have : Fact m.Prime := ⟨hm⟩
    refine IsUnit.neg ?_
    rw [isUnit_iff_ne_zero]
    intro h0
    exact hmN ((ZMod.natCast_eq_zero_iff N m).mp h0)
  have hχu : χ (-(N : ZMod m)) ≠ 0 := (hu.map χ).ne_zero
  have hχiv : χ⁻¹ (-(N : ZMod m)) = (χ (-(N : ZMod m)))⁻¹ := MulChar.inv_apply_eq_inv' χ _
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hc0 : ε * χ⁻¹ (-(N : ZMod m)) * gaussSum χ⁻¹ ZMod.stdAddChar /
      gaussSum χ ZMod.stdAddChar ≠ 0 := by
    rw [hχiv]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hε0 (inv_ne_zero hχu)) hτi) hτ
  have hfe : ∀ s : ℂ, Λ χ⁻¹ s = (ε * χ⁻¹ (-(N : ZMod m)) * gaussSum χ⁻¹ ZMod.stdAddChar /
      gaussSum χ ZMod.stdAddChar) * Λ χ (2 - s) := by
    intro s
    field_simp
    linear_combination hfe0 s
  have hM : (0 : ℝ) < (N : ℝ) * (m : ℝ) ^ 2 := by
    have := hm.pos
    positivity
  have h := slash_fricke_of_fe (a := fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * a n)
    (a' := fun n : ℕ ↦ χ (n : ZMod m) * a n) (by simp [ha0]) (by simp [ha0])
    (twist_summable hS χ⁻¹) (twist_summable hS χ) hM hc0 hd hb hs hs' hfe W hW
  rw [h, smul_smul]
  congr 1
  rw [hχiv]
  field_simp
  linear_combination hεε

/- ## 6. The twisted q-series as a Gauss sum of translates (tag GAUSS) -/

theorem gauss_qParam_vadd (x : ℝ) (τ : ℍ) (n : ℕ) :
    Periodic.qParam 1 ((x +ᵥ τ : ℍ) : ℂ) ^ n =
      cexp (2 * π * I * (n : ℂ) * (x : ℂ)) * Periodic.qParam 1 τ ^ n := by
  rw [UpperHalfPlane.coe_vadd]
  simp only [Periodic.qParam, ofReal_one, div_one]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem gauss_char_sum {m : ℕ} [NeZero m] (hm : m.Prime) (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (k : (ZMod m)ˣ → ℤ) (hk : ∀ w, ((k w : ℤ) : ZMod m) = (w : ZMod m)) (n : ℕ) :
    ∑ w : (ZMod m)ˣ, χ⁻¹ (w : ZMod m) *
        cexp (2 * π * I * (n : ℂ) * (((k w : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
      χ (n : ZMod m) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχ' : χ⁻¹ ≠ 1 := by
    intro h
    apply hχ
    rw [← inv_inv χ, h, inv_one]
  have hprim := (prime_char_facts hm χ⁻¹ hχ').1
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (n : ZMod m)
  rw [inv_inv] at h
  rw [← h, gaussSum]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne_zero
  refine Fintype.sum_of_injective (fun w : (ZMod m)ˣ ↦ (w : ZMod m)) Units.val_injective _ _
    ?_ ?_
  · intro x hx
    have hnu : ¬ IsUnit x := by
      rintro ⟨u, rfl⟩
      exact hx ⟨u, rfl⟩
    rw [MulChar.map_nonunit χ⁻¹ hnu, zero_mul]
  · intro w
    congr 1
    rw [AddChar.mulShift_apply, ← hk w]
    have hc : (n : ZMod m) * ((k w : ℤ) : ZMod m) = (((n : ℤ) * k w : ℤ) : ZMod m) := by
      push_cast
      rfl
    rw [hc, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp

theorem qSeries_twist {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {m : ℕ} [NeZero m]
    (hm : m.Prime) (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (k : (ZMod m)ˣ → ℤ) (hk : ∀ w, ((k w : ℤ) : ZMod m) = (w : ZMod m))
    (A : (ZMod m)ˣ → GL (Fin 2) ℝ)
    (hA : ∀ w, (A w : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (k w : ℝ) / (m : ℝ); 0, 1]) :
    gaussSum χ⁻¹ ZMod.stdAddChar • qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * a n) =
      ∑ w : (ZMod m)ˣ, χ⁻¹ (w : ZMod m) • (qSeries_ex.choose a ∣[(2 : ℤ)] A w) := by
  have hb0 : (0 : ℝ) ≤ 7 / 4 := by norm_num
  have hb2 : (7 / 4 : ℝ) ≤ 2 := by norm_num
  funext τ
  rw [Pi.smul_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum := qSeries_summable_norm ha0 hb0 hb2 hS τ
  have hR : ∀ w : (ZMod m)ˣ, χ⁻¹ (w : ZMod m) * (qSeries_ex.choose a ∣[(2 : ℤ)] A w) τ =
      ∑' n : ℕ, χ⁻¹ (w : ZMod m) *
        cexp (2 * π * I * (n : ℂ) * (((k w : ℝ) / (m : ℝ) : ℝ) : ℂ)) *
          (a n * Periodic.qParam 1 τ ^ n) := by
    intro w
    rw [slash_translate _ _ _ (hA w) τ, qSeries_ex.choose_spec, ← tsum_mul_left]
    congr 1
    funext n
    rw [gauss_qParam_vadd]
    ring
  rw [Finset.sum_congr rfl fun w _ ↦ hR w]
  rw [← Summable.tsum_finsetSum (fun w _ ↦ ?_)]
  · rw [qSeries_ex.choose_spec, ← tsum_mul_left]
    congr 1
    funext n
    rw [← Finset.sum_mul, gauss_char_sum hm χ hχ k hk n]
    ring
  · refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_additiveChar]
    have h1 := DirichletCharacter.norm_le_one χ⁻¹ (w : ZMod m)
    have h2 := norm_nonneg (a n * Periodic.qParam 1 τ ^ n)
    nlinarith

/- ## 7. Weil's twisted sum identity (tag OSUM) -/

theorem osum2_smul_slash {g : GL (Fin 2) ℝ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (c : ℂ) (f : ℍ → ℂ) : (c • f) ∣[(2 : ℤ)] g = c • (f ∣[(2 : ℤ)] g) := by
  rw [ModularForm.smul_slash]
  simp [σ, hg]

theorem osum2_sum_smul_slash {ι : Type*} [Fintype ι] {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (c : ι → ℂ) (f : ι → ℍ → ℂ) :
    (∑ i, c i • f i) ∣[(2 : ℤ)] g = ∑ i, c i • (f i ∣[(2 : ℤ)] g) := by
  rw [SlashAction.sum_slash]
  exact Finset.sum_congr rfl fun i _ ↦ osum2_smul_slash hg _ _

theorem osum2_sub_slash {G : Type*} [Monoid G] [SlashAction ℤ G (ℍ → ℂ)] (g : G)
    (f f' : ℍ → ℂ) : (f - f') ∣[(2 : ℤ)] g = f ∣[(2 : ℤ)] g - f' ∣[(2 : ℤ)] g := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ← sub_eq_add_neg]

theorem osum2_matrix {N m : ℕ} (hm : 0 < m) (u v r : ℤ) (hdet : (m : ℤ) * r - u * v * N = 1)
    (γ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -v; -(u * N), r])
    (A S WN A' WM : GL (Fin 2) ℝ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (v : ℝ) / (m : ℝ); 0, 1])
    (hS : (S : Matrix (Fin 2) (Fin 2) ℝ) = !![(m : ℝ), 0; 0, (m : ℝ)])
    (hWN : (WN : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0])
    (hA' : (A' : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (u : ℝ) / (m : ℝ); 0, 1])
    (hWM : (WM : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0]) :
    S * WN * mapGL ℝ γ * A = A' * WM := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hd : (m : ℝ) * r - u * v * N = 1 := by exact_mod_cast hdet
  have hγR : ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(m : ℝ), -(v : ℝ); -((u : ℝ) * N), r] := by
    ext i j
    rw [mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Matrix.map_apply, hγ]
    fin_cases i <;> fin_cases j <;> simp
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, hγR, hA, hS, hWN, hA', hWM]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    first | ring1 | linear_combination hd | linear_combination -hd

theorem osum2_phi_invol {M : Type*} [CommRing M] (nu w : Mˣ) :
    -(nu * -(nu * w)⁻¹)⁻¹ = w := by
  rw [mul_neg, inv_neg, neg_neg, _root_.mul_inv_rev, inv_inv, mul_comm nu w, mul_assoc,
    mul_inv_cancel, mul_one]

theorem osum2_u_cong {N m : ℕ} [NeZero m] (u v r : ℤ) (w nu : (ZMod m)ˣ)
    (hnu : (nu : ZMod m) = (N : ZMod m)) (hv : ((v : ℤ) : ZMod m) = (w : ZMod m))
    (hdet : (m : ℤ) * r - u * v * N = 1) :
    ((u : ℤ) : ZMod m) = ((-(nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m) := by
  have h1 := congrArg (fun z : ℤ ↦ (z : ZMod m)) hdet
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    zero_sub, Int.cast_one, hv] at h1
  have h2 : ((u : ℤ) : ZMod m) * ((nu * w : (ZMod m)ˣ) : ZMod m) = -1 := by
    rw [Units.val_mul, hnu]
    linear_combination -h1
  calc ((u : ℤ) : ZMod m)
      = ((u : ℤ) : ZMod m) * (((nu * w : (ZMod m)ˣ) : ZMod m) *
          (((nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m)) := by rw [Units.mul_inv, mul_one]
    _ = -1 * (((nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [← mul_assoc, h2]
    _ = ((-(nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [Units.val_neg, neg_one_mul]

theorem osum2_chi_phi {N m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (w nu : (ZMod m)ˣ)
    (hnu : (nu : ZMod m) = (N : ZMod m)) :
    χ⁻¹ ((-(nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m) = χ (-(N : ZMod m)) * χ (w : ZMod m) := by
  rw [MulChar.inv_apply_eq_inv', ← map_mul, ← hnu]
  have h : ((-(nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m) * (-(nu : ZMod m) * (w : ZMod m)) = 1 := by
    simp only [Units.val_neg, neg_mul, mul_neg, neg_neg]
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : χ ((-(nu * w)⁻¹ : (ZMod m)ˣ) : ZMod m) * χ (-(nu : ZMod m) * (w : ZMod m)) = 1 := by
    rw [← map_mul, h, map_one]
  exact inv_eq_of_mul_eq_one_right h2

theorem twisted_sum_eq_zero {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {N m : ℕ} [NeZero m]
    (hN : 0 < N) (hm : m.Prime) (hmN : ¬ m ∣ N) {εW : ℂ} (hε : εW ≠ 0)
    (hW : ∀ W : GL (Fin 2) ℝ, (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0] →
      qSeries_ex.choose a ∣[(2 : ℤ)] W = εW • qSeries_ex.choose a)
    (hWχ : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0] →
      gaussSum χ⁻¹ ZMod.stdAddChar •
          (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * a n) ∣[(2 : ℤ)] W) =
        (εW * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar) •
          qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * a n))
    (u v r : (ZMod m)ˣ → ℤ) (hv : ∀ w, ((v w : ℤ) : ZMod m) = (w : ZMod m))
    (hdet : ∀ w, (m : ℤ) * r w - u w * v w * N = 1)
    (γ : (ZMod m)ˣ → SL(2, ℤ))
    (hγ : ∀ w, (γ w : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -(v w); -(u w * N), r w])
    (A : (ZMod m)ˣ → GL (Fin 2) ℝ)
    (hA : ∀ w, (A w : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (v w : ℝ) / (m : ℝ); 0, 1])
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∑ w : (ZMod m)ˣ, χ (w : ZMod m) •
      ((qSeries_ex.choose a ∣[(2 : ℤ)] γ w - qSeries_ex.choose a) ∣[(2 : ℤ)] A w) = 0 := by
  classical
  have : Fact m.Prime := ⟨hm⟩
  set F := qSeries_ex.choose a with hF
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne_zero
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨S, hSm⟩ : ∃ S : GL (Fin 2) ℝ,
      (S : Matrix (Fin 2) (Fin 2) ℝ) = !![(m : ℝ), 0; 0, (m : ℝ)] :=
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (by simp [det_fin_two, hm0]), rfl⟩
  obtain ⟨WN, hWN⟩ : ∃ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0] :=
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (by simp [det_fin_two, hNpos.ne']), rfl⟩
  obtain ⟨WM, hWM⟩ : ∃ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0] :=
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (by simp [det_fin_two, hNpos.ne', hm0]), rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : (ZMod m)ˣ → GL (Fin 2) ℝ, ∀ w,
      (A' w : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (u w : ℝ) / (m : ℝ); 0, 1] :=
    ⟨fun w ↦ GeneralLinearGroup.mkOfDetNeZero !![1, (u w : ℝ) / (m : ℝ); 0, 1]
      (by simp [det_fin_two]), fun w ↦ rfl⟩
  have hdetA : ∀ w, 0 < (A w : Matrix (Fin 2) (Fin 2) ℝ).det := fun w ↦ by
    rw [hA w, det_fin_two_of]; norm_num
  have hdetWM : 0 < (WM : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [hWM, det_fin_two_of]; nlinarith [mul_pos hNpos (pow_pos hmpos 2)]
  -- the unit N mod m and the involution phi
  have hcop : Nat.Coprime N m :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hm).mpr hmN)
  set nu : (ZMod m)ˣ := ZMod.unitOfCoprime N hcop with hnu_def
  have hnu : (nu : ZMod m) = (N : ZMod m) := ZMod.coe_unitOfCoprime N hcop
  set φ : (ZMod m)ˣ → (ZMod m)ˣ := fun w ↦ -(nu * w)⁻¹ with hφ
  have hφφ : ∀ w, φ (φ w) = w := fun w ↦ osum2_phi_invol nu w
  have hφb : Function.Bijective φ := Function.Involutive.bijective hφφ
  -- step 1: one term
  have hterm : ∀ w, εW • ((F ∣[(2 : ℤ)] γ w) ∣[(2 : ℤ)] A w) =
      (F ∣[(2 : ℤ)] A' w) ∣[(2 : ℤ)] WM := fun w ↦ by
    have hsl : ∀ f : ℍ → ℂ, f ∣[(2 : ℤ)] (mapGL ℝ (γ w)) = f ∣[(2 : ℤ)] γ w := fun f ↦ rfl
    rw [← SlashAction.slash_mul, ← osum2_matrix hm.pos (u w) (v w) (r w) (hdet w) (γ w) (hγ w)
      (A w) S WN (A' w) WM (hA w) hSm hWN (hA' w) hWM, SlashAction.slash_mul,
      SlashAction.slash_mul, SlashAction.slash_mul, slash_scalar F S m hm0 hSm, hW WN hWN,
      hsl, ModularForm.SL_smul_slash, osum2_smul_slash (hdetA w)]
  -- step 2: Gauss sum for chi, reindexed by phi
  have hχi : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.mp h)
  have hG1 := qSeries_twist ha0 hS hm χ hχ (fun w ↦ u (φ w))
    (fun w ↦ by rw [osum2_u_cong (u (φ w)) (v (φ w)) (r (φ w)) (φ w) nu hnu (hv _) (hdet _)];
                exact congrArg Units.val (hφφ w))
    (fun w ↦ A' (φ w)) (fun w ↦ hA' (φ w))
  have hre : ∑ w : (ZMod m)ˣ, χ⁻¹ (w : ZMod m) • (F ∣[(2 : ℤ)] A' (φ w)) =
      ∑ w : (ZMod m)ˣ, (χ (-(N : ZMod m)) * χ (w : ZMod m)) • (F ∣[(2 : ℤ)] A' w) := by
    symm
    refine Fintype.sum_bijective φ hφb _ _ fun w ↦ ?_
    rw [hφφ w, ← osum2_chi_phi χ w nu hnu]
  rw [hre] at hG1
  -- step 3: Gauss sum for chi inverse with representatives v
  have hG2 := qSeries_twist ha0 hS hm χ⁻¹ hχi v hv A hA
  rw [inv_inv, ← hF] at hG2
  -- step 4: slash hG1 by WM
  have h3 := congrArg (fun f : ℍ → ℂ ↦ f ∣[(2 : ℤ)] WM) hG1
  rw [osum2_smul_slash hdetWM, hWχ χ hχ WM hWM, osum2_sum_smul_slash hdetWM] at h3
  simp only [mul_smul] at h3
  rw [← Finset.smul_sum] at h3
  simp only [← hterm, smul_comm (χ _) εW] at h3
  rw [← Finset.smul_sum, hG2] at h3
  -- conclude
  have hu : IsUnit (-(N : ZMod m)) := by
    rw [← hnu]; exact (Units.isUnit nu).neg
  have hc0 : χ (-(N : ZMod m)) ≠ 0 := (hu.map χ).ne_zero
  have key : (χ (-(N : ZMod m)) * εW) •
      (∑ w : (ZMod m)ˣ, χ (w : ZMod m) • ((F ∣[(2 : ℤ)] γ w) ∣[(2 : ℤ)] A w) -
        ∑ w : (ZMod m)ˣ, χ (w : ZMod m) • (F ∣[(2 : ℤ)] A w)) = 0 := by
    rw [smul_sub, mul_smul, mul_smul, ← h3, smul_comm εW (χ (-(N : ZMod m))), sub_self]
  rcases smul_eq_zero.mp key with h | h
  · exact absurd h (mul_ne_zero hc0 hε)
  · rw [← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [osum2_sub_slash, smul_sub]

/- ## 8. Orthogonality (tag ORTH) -/

theorem const_of_char_orth {m : ℕ} [NeZero m] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : (ZMod m)ˣ → V)
    (hh : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∑ w : (ZMod m)ˣ, χ (w : ZMod m) • h w = 0)
    (w w' : (ZMod m)ˣ) : h w = h w' := by
  have key : ∀ w : (ZMod m)ˣ, ((m.totient : ℂ)) • h w = ∑ x : (ZMod m)ˣ, h x := by
    intro w
    have e1 : ((m.totient : ℂ)) • h w =
        ∑ x : (ZMod m)ˣ, (if (w : ZMod m) = (x : ZMod m) then (m.totient : ℂ) else 0) • h x := by
      simp only [Units.val_inj, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq Finset.univ w (fun x ↦ (m.totient : ℂ) • h x)]
      simp
    have e2 : ∀ x : (ZMod m)ˣ,
        (if (w : ZMod m) = (x : ZMod m) then (m.totient : ℂ) else 0) =
          ∑ χ : DirichletCharacter ℂ m, χ (w : ZMod m)⁻¹ * χ (x : ZMod m) :=
      fun x ↦ (DirichletCharacter.sum_char_inv_mul_char_eq ℂ w.isUnit (x : ZMod m)).symm
    rw [e1]
    simp_rw [e2, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ m)]
    · simp
    · intro χ _ hχ
      rw [hh χ hχ, smul_zero]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  have hne : ((m.totient : ℂ)) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have := (key w).trans (key w').symm
  exact smul_right_injective V hne this

/- ## 9. The relation between the two matrices with upper left entry m (tag RM) -/

theorem rm_exists_triple {N m : ℕ} [NeZero m] (hm : m.Prime) (hmN : ¬ m ∣ N)
    (w : (ZMod m)ˣ) :
    ∃ u' v' r' : ℤ, ((v' : ℤ) : ZMod m) = (w : ZMod m) ∧ (m : ℤ) * r' - u' * v' * N = 1 := by
  have : Fact m.Prime := ⟨hm⟩
  have hN0 : (N : ZMod m) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hx : (w : ZMod m) * (N : ZMod m) ≠ 0 := mul_ne_zero w.ne_zero hN0
  refine ⟨-((((w : ZMod m) * N)⁻¹).val : ℤ), ((w : ZMod m).val : ℤ), ?_⟩
  have hv' : (((((w : ZMod m).val : ℤ)) : ℤ) : ZMod m) = (w : ZMod m) := by simp
  have hcong : ((1 + -((((w : ZMod m) * N)⁻¹).val : ℤ) * ((w : ZMod m).val : ℤ) * N : ℤ) :
      ZMod m) = 0 := by
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    linear_combination (-1 : ZMod m) * inv_mul_cancel₀ hx
  obtain ⟨r', hr'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hcong
  exact ⟨r', hv', by linarith⟩

theorem slash_pair_relation {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {N m : ℕ} [NeZero m]
    (hN : 0 < N) (hm : m.Prime) (hm2 : m ≠ 2) (hmN : ¬ m ∣ N) {εW : ℂ} (hε : εW ≠ 0)
    (hW : ∀ W : GL (Fin 2) ℝ, (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0] →
      qSeries_ex.choose a ∣[(2 : ℤ)] W = εW • qSeries_ex.choose a)
    (hWχ : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0] →
      gaussSum χ⁻¹ ZMod.stdAddChar •
          (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * a n) ∣[(2 : ℤ)] W) =
        (εW * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar) •
          qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * a n))
    (u v r : ℤ) (hdet : (m : ℤ) * r - u * v * N = 1) (γ γ' : SL(2, ℤ))
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -v; -(u * N), r])
    (hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), v; u * N, r])
    (A : GL (Fin 2) ℝ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2 * (v : ℝ) / (m : ℝ); 0, 1]) :
    (qSeries_ex.choose a ∣[(2 : ℤ)] γ - qSeries_ex.choose a) ∣[(2 : ℤ)] A =
      qSeries_ex.choose a ∣[(2 : ℤ)] γ' - qSeries_ex.choose a := by
  have : Fact m.Prime := ⟨hm⟩
  -- the class of v is a unit
  have hvu : IsUnit ((v : ℤ) : ZMod m) := by
    have h1 : (((m : ℤ) * r - u * v * N : ℤ) : ZMod m) = 1 := by rw [hdet]; simp
    push_cast at h1
    rw [ZMod.natCast_self, zero_mul, zero_sub] at h1
    exact isUnit_iff_exists_inv.mpr ⟨-((u : ZMod m) * N), by linear_combination h1⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : (ZMod m)ˣ, (w0 : ZMod m) = ((v : ℤ) : ZMod m) :=
    ⟨hvu.unit, hvu.unit_spec⟩
  have hne : w0 ≠ -w0 := by
    intro h
    have h2 : (2 : ZMod m) * (w0 : ZMod m) = 0 := by
      have h' := congrArg (fun x : (ZMod m)ˣ ↦ (x : ZMod m)) h
      simp only [Units.val_neg] at h'
      linear_combination h'
    have h2' : ((2 : ℕ) : ZMod m) = 0 := by
      exact_mod_cast (mul_eq_zero.mp h2).resolve_right w0.ne_zero
    rw [ZMod.natCast_eq_zero_iff] at h2'
    exact hm2 ((Nat.prime_dvd_prime_iff_eq hm Nat.prime_two).mp h2')
  -- choice of a valid triple for every unit, with prescribed values at w0 and -w0
  have htrip : ∀ w : (ZMod m)ˣ, ∃ t : ℤ × ℤ × ℤ, ((t.2.1 : ℤ) : ZMod m) = (w : ZMod m) ∧
      (m : ℤ) * t.2.2 - t.1 * t.2.1 * N = 1 ∧ (w = w0 → t = (u, v, r)) ∧
      (w = -w0 → t = (-u, -v, r)) := by
    intro w
    by_cases h0 : w = w0
    · subst h0
      exact ⟨(u, v, r), hw0.symm, hdet, fun _ ↦ rfl, fun h ↦ absurd h hne⟩
    by_cases h1 : w = -w0
    · subst h1
      refine ⟨(-u, -v, r), ?_, ?_, fun h ↦ absurd h h0, fun _ ↦ rfl⟩
      · simp only [Int.cast_neg, Units.val_neg, hw0]
      · linear_combination hdet
    obtain ⟨u', v', r', hv', hd'⟩ := rm_exists_triple hm hmN w
    exact ⟨(u', v', r'), hv', hd', fun h ↦ absurd h h0, fun h ↦ absurd h h1⟩
  choose t ht0 ht1 ht2 ht3 using htrip
  obtain ⟨γf, hγf⟩ : ∃ γf : (ZMod m)ˣ → SL(2, ℤ), ∀ w,
      (γf w : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -((t w).2.1); -((t w).1 * N), (t w).2.2] :=
    ⟨fun w ↦ ⟨!![(m : ℤ), -((t w).2.1); -((t w).1 * N), (t w).2.2], by
      rw [det_fin_two_of]; linear_combination ht1 w⟩, fun _ ↦ rfl⟩
  obtain ⟨Af, hAf⟩ : ∃ Af : (ZMod m)ˣ → GL (Fin 2) ℝ, ∀ w,
      (Af w : Matrix (Fin 2) (Fin 2) ℝ) = !![1, ((t w).2.1 : ℝ) / (m : ℝ); 0, 1] :=
    ⟨fun w ↦ GeneralLinearGroup.mkOfDetNeZero _ (by simp [det_fin_two]), fun _ ↦ rfl⟩
  have hosum : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∑ w : (ZMod m)ˣ, χ (w : ZMod m) •
      ((qSeries_ex.choose a ∣[(2 : ℤ)] γf w - qSeries_ex.choose a) ∣[(2 : ℤ)] Af w) = 0 :=
    fun χ hχ ↦ twisted_sum_eq_zero ha0 hS hN hm hmN hε hW hWχ (fun w ↦ (t w).1)
      (fun w ↦ (t w).2.1) (fun w ↦ (t w).2.2) ht0 ht1 γf hγf Af hAf χ hχ
  have key := const_of_char_orth
    (fun w ↦ (qSeries_ex.choose a ∣[(2 : ℤ)] γf w - qSeries_ex.choose a) ∣[(2 : ℤ)] Af w)
    hosum w0 (-w0)
  have e0 := ht2 w0 rfl
  have e1 := ht3 (-w0) rfl
  have hg0 : γf w0 = γ := by
    ext i j
    rw [hγf, hγ, e0]
  have hg1 : γf (-w0) = γ' := by
    ext i j
    rw [hγf, hγ', e1]
    fin_cases i <;> fin_cases j <;> simp
  simp only [hg0, hg1] at key
  have key' := congrArg (fun f : ℍ → ℂ ↦ f ∣[(2 : ℤ)] Af w0) key
  simp only [← SlashAction.slash_mul] at key'
  have hA0 : Af w0 * Af w0 = A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, hAf, hA, e0]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hA1 : Af (-w0) * Af w0 = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, hAf, hAf, e0, e1]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hA0, hA1, SlashAction.slash_one] at key'
  exact key'

/- ## 10. The elliptic element (tags ELL, TRACE, NIVEN, WEIL) -/

theorem ell_slash_inv_cancel (F : ℍ → ℂ) (δ : SL(2, ℤ)) :
    (F ∣[(2 : ℤ)] δ - F) ∣[(2 : ℤ)] (mapGL ℝ δ)⁻¹ = -(F ∣[(2 : ℤ)] δ⁻¹ - F) := by
  have h1 : (F ∣[(2 : ℤ)] δ) ∣[(2 : ℤ)] (mapGL ℝ δ)⁻¹ = F := by
    change (F ∣[(2 : ℤ)] mapGL ℝ δ) ∣[(2 : ℤ)] (mapGL ℝ δ)⁻¹ = F
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  have h2 : F ∣[(2 : ℤ)] δ⁻¹ = F ∣[(2 : ℤ)] (mapGL ℝ δ)⁻¹ := by
    change F ∣[(2 : ℤ)] mapGL ℝ δ⁻¹ = F ∣[(2 : ℤ)] (mapGL ℝ δ)⁻¹
    rw [map_inv]
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, h1, h2]
  abel

theorem elliptic_of_relations (F : ℍ → ℂ) (γ γ' : SL(2, ℤ)) (A₁ A₂ : GL (Fin 2) ℝ)
    (h1 : (F ∣[(2 : ℤ)] γ - F) ∣[(2 : ℤ)] A₁ = F ∣[(2 : ℤ)] γ' - F)
    (h2 : (F ∣[(2 : ℤ)] γ'⁻¹ - F) ∣[(2 : ℤ)] A₂ = F ∣[(2 : ℤ)] γ⁻¹ - F) :
    (F ∣[(2 : ℤ)] γ - F) ∣[(2 : ℤ)] (A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ) =
      F ∣[(2 : ℤ)] γ - F := by
  have hγ : (F ∣[(2 : ℤ)] γ⁻¹ - F) ∣[(2 : ℤ)] mapGL ℝ γ = -(F ∣[(2 : ℤ)] γ - F) := by
    have := ell_slash_inv_cancel F γ⁻¹
    rwa [map_inv, inv_inv, inv_inv] at this
  rw [SlashAction.slash_mul, SlashAction.slash_mul, SlashAction.slash_mul, h1,
    ell_slash_inv_cancel, SlashAction.neg_slash, h2, SlashAction.neg_slash, hγ, neg_neg]

theorem beta_det_trace {N m r : ℕ} (hm : 0 < m) (hr : 0 < r) (u v : ℤ)
    (hdet : (m : ℤ) * r - u * v * N = 1) (γ γ' : SL(2, ℤ))
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -v; -(u * N), r])
    (hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), v; u * N, r])
    (A₁ A₂ : GL (Fin 2) ℝ)
    (hA₁ : (A₁ : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2 * (v : ℝ) / (m : ℝ); 0, 1])
    (hA₂ : (A₂ : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2 * (v : ℝ) / (r : ℝ); 0, 1]) :
    ((A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) 0 0 +
        (A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) 1 1 =
          -2 + 4 / ((m : ℝ) * (r : ℝ)) := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have hdetR : (m : ℝ) * r - u * v * N = 1 := by exact_mod_cast hdet
  have hi : ((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(r : ℤ), -v; -(u * N), m] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hγ', Matrix.adjugate_fin_two_of]
  have hG : ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(m : ℝ), -v; -(u * N), r] := by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, hγ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hG' : (((mapGL ℝ γ')⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(r : ℝ), -v; -(u * N), m] := by
    rw [← map_inv, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, hi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hP : ((A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 2 * (v : ℝ) / (m : ℝ); 0, 1] * !![(r : ℝ), -v; -(u * N), m] *
        !![1, 2 * (v : ℝ) / (r : ℝ); 0, 1] * !![(m : ℝ), -v; -(u * N), r] := by
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hA₁, hA₂, hG, hG']
  have h00 : (A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) 0 0 =
      ((A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 := rfl
  have h11 : (A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) 1 1 =
      ((A₁ * (mapGL ℝ γ')⁻¹ * A₂ * mapGL ℝ γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hP, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    simp only [Matrix.det_fin_two_of]
    linear_combination ((m : ℝ) * r - u * v * N + 1) * hdetR
  · rw [h00, h11, hP]
    simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    linear_combination (2 * (m : ℝ) * r - 4 * u * v * N + 4) * hdetR

theorem root_of_unity_trace_ne {q : ℚ}
    (h : q ≠ -2 ∧ q ≠ -1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2) (k : ℕ) (hk : 0 < k) (z : ℂ)
    (hz : z ^ k = 1) : z + z⁻¹ ≠ (q : ℂ) := by
  intro hq
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp k hk.ne').eq_pow_of_pow_eq_one hz
  set θ : ℝ := 2 * π * i / k with hθ
  have hzθ : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← hi, ← Complex.exp_nat_mul, hθ]
    congr 1
    push_cast
    ring
  have hzi : z⁻¹ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [hzθ, Complex.exp_neg]
  have hcosC : z + z⁻¹ = 2 * Complex.cos (θ : ℂ) := by
    rw [hzi, hzθ, Complex.cos]
    ring_nf
  have hcos : Real.cos θ = ((q / 2 : ℚ) : ℝ) := by
    have h2 : ((2 * Real.cos θ : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
      push_cast
      rw [← hcosC, hq]
      try simp
    have h3 : 2 * Real.cos θ = (q : ℝ) := Complex.ofReal_injective h2
    push_cast
    linarith
  have hθr : ∃ r : ℚ, θ = r * π := ⟨2 * i / k, by rw [hθ]; push_cast; ring⟩
  have hn := niven hθr ⟨q / 2, hcos⟩
  rw [hcos] at hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with hn | hn | hn | hn | hn
  · apply h1
    have : ((q / 2 : ℚ) : ℝ) = ((-1 : ℚ) : ℝ) := by rw [hn]; norm_num
    have := Rat.cast_injective this
    linarith
  · apply h2
    have : ((q / 2 : ℚ) : ℝ) = ((-1 / 2 : ℚ) : ℝ) := by rw [hn]; norm_num
    have := Rat.cast_injective this
    linarith
  · apply h3
    have : ((q / 2 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by rw [hn]; norm_num
    have := Rat.cast_injective this
    linarith
  · apply h4
    have : ((q / 2 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [hn]; norm_num
    have := Rat.cast_injective this
    linarith
  · apply h5
    have : ((q / 2 : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [hn]; norm_num
    have := Rat.cast_injective this
    linarith

/-- An elliptic element of `SL(2, ℝ)` has nonzero lower-left entry. -/
theorem weil2_c_ne_zero (β : GL (Fin 2) ℝ)
    (hdet : (β : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (htr : |β 0 0 + β 1 1| < 2) :
    β 1 0 ≠ 0 := by
  intro hc
  rw [Matrix.det_fin_two] at hdet
  have hc' : (β : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hc
  rw [hc', mul_zero, sub_zero] at hdet
  rw [abs_lt] at htr
  obtain ⟨h1, h2⟩ := htr
  nlinarith [sq_nonneg ((β : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (β : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]

/-- The fixed point of an elliptic element in the upper half-plane. -/
theorem weil2_fixed_point (β : GL (Fin 2) ℝ)
    (hdet : (β : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (htr : |β 0 0 + β 1 1| < 2) :
    ∃ τ0 : ℂ, 0 < τ0.im ∧
      ((β 1 0 : ℂ) * τ0 + β 1 1) ^ 2 - ((β 0 0 : ℂ) + β 1 1) * ((β 1 0 : ℂ) * τ0 + β 1 1)
        + 1 = 0 ∧
      (β 0 0 : ℂ) * τ0 + β 0 1 = τ0 * ((β 1 0 : ℂ) * τ0 + β 1 1) := by
  have hc := weil2_c_ne_zero β hdet htr
  set a : ℝ := β 0 0
  set b : ℝ := β 0 1
  set c : ℝ := β 1 0
  set d : ℝ := β 1 1
  have hdet' : a * d - b * c = 1 := by
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  rw [abs_lt] at htr
  obtain ⟨ht1, ht2⟩ := htr
  have h4 : 0 < 4 - (a + d) ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (4 - (a + d) ^ 2)
  have hs : s ^ 2 = 4 - (a + d) ^ 2 := Real.sq_sqrt h4.le
  have hspos : 0 < s := Real.sqrt_pos.mpr h4
  have hcabs : 0 < |c| := abs_pos.mpr hc
  set y0 : ℝ := s / (2 * |c|)
  set x0 : ℝ := (a - d) / (2 * c)
  have hy0 : 0 < y0 := by positivity
  have hreal : c ^ 2 * y0 ^ 2 = 1 - (a + d) ^ 2 / 4 := by
    have hca : |c| ^ 2 = c ^ 2 := sq_abs c
    simp only [y0]
    field_simp
    rw [hs, hca]
    ring
  have hxr : c * x0 = (a - d) / 2 := by
    simp only [x0]
    field_simp
  have hcx : (c : ℂ) ^ 2 * (y0 : ℂ) ^ 2 = 1 - ((a : ℂ) + d) ^ 2 / 4 := by
    exact_mod_cast hreal
  have hx : (c : ℂ) * (x0 : ℂ) = ((a : ℂ) - d) / 2 := by
    exact_mod_cast hxr
  have hdetC : (a : ℂ) * d - b * c = 1 := by
    exact_mod_cast hdet'
  have hq : ((c : ℂ) * ((x0 : ℂ) + y0 * I) + d) ^ 2 - ((a : ℂ) + d) *
      ((c : ℂ) * ((x0 : ℂ) + y0 * I) + d) + 1 = 0 := by
    linear_combination ((c : ℂ) * x0 - ((a : ℂ) - d) / 2 + 2 * c * y0 * I) * hx +
      ((c : ℂ) ^ 2 * y0 ^ 2) * I_sq - hcx
  refine ⟨(x0 : ℂ) + y0 * I, by simpa using hy0, hq, ?_⟩
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hm : (c : ℂ) * ((a : ℂ) * ((x0 : ℂ) + y0 * I) + b -
      ((x0 : ℂ) + y0 * I) * ((c : ℂ) * ((x0 : ℂ) + y0 * I) + d)) = 0 := by
    linear_combination (-1 : ℂ) * hq - hdetC
  have := (mul_eq_zero.mp hm).resolve_left hc0
  linear_combination this

/-- The functional equation of `g ∘ ofComplex` coming from the slash invariance. -/
theorem weil2_fe {g : ℍ → ℂ} (β : GL (Fin 2) ℝ)
    (hdet : (β : Matrix (Fin 2) (Fin 2) ℝ).det = 1)
    (hfix : g ∣[(2 : ℤ)] β = g) (z : ℂ) (hz : 0 < z.im) :
    (g ∘ ofComplex) (((β 0 0 : ℂ) * z + β 0 1) / ((β 1 0 : ℂ) * z + β 1 1)) =
      ((β 1 0 : ℂ) * z + β 1 1) ^ 2 * (g ∘ ofComplex) z := by
  have hdv : (β.det : ℝ) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]
  have hpos : 0 < (β.det : ℝ) := by
    rw [hdv]
    norm_num
  set τ : ℍ := ⟨z, hz⟩
  have hτz : (τ : ℂ) = z := rfl
  have hτ : ofComplex (((β 0 0 : ℂ) * z + β 0 1) / ((β 1 0 : ℂ) * z + β 1 1)) = β • τ := by
    rw [← ofComplex_apply (β • τ), coe_smul_of_det_pos hpos]
    rfl
  have h1 := congr_fun hfix τ
  rw [ModularForm.slash_apply] at h1
  have hσ : σ β = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [σ, if_pos hpos]
  rw [hσ, ContinuousAlgEquiv.refl_apply, hdv] at h1
  have hd := denom_ne_zero β τ
  have hdz : denom β τ = (β 1 0 : ℂ) * z + β 1 1 := rfl
  simp only [Function.comp_apply, hτ]
  rw [show ofComplex z = τ from by rw [← hτz, ofComplex_apply]]
  rw [← h1, ← hdz]
  simp only [abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one, _root_.zpow_neg]
  field_simp

/-- The Moebius transformation near its fixed point, in the local coordinate `z - τ0`. -/
theorem weil2_moeb_sub (a b c d τ0 z : ℂ)
    (hq : (c * τ0 + d) ^ 2 - (a + d) * (c * τ0 + d) + 1 = 0)
    (hf : a * τ0 + b = τ0 * (c * τ0 + d)) (hz : c * z + d ≠ 0) (hj : c * τ0 + d ≠ 0) :
    (a * z + b) / (c * z + d) - τ0 = (z - τ0) * ((c * z + d) * (c * τ0 + d))⁻¹ := by
  rw [div_sub' hz, ← div_eq_mul_inv, div_eq_div_iff hz (mul_ne_zero hz hj)]
  linear_combination ((c * z + d) * (c * τ0 + d)) * hf - ((c * z + d) * (z - τ0)) * hq

/-- The leading coefficient argument at the fixed point: the multiplier is a root of unity. -/
theorem weil2_order_root {G B D : ℂ → ℂ} {τ0 j0 : ℂ} (hj : j0 ≠ 0)
    (hGa : AnalyticAt ℂ G τ0) (hG0 : ¬ ∀ᶠ z in 𝓝 τ0, G z = 0) (hB : ContinuousAt B τ0)
    (hBτ : B τ0 = τ0) (hD : ContinuousAt D τ0) (hDτ : D τ0 = j0)
    (hsub : ∀ᶠ z in 𝓝 τ0, B z - τ0 = (z - τ0) * (D z * j0)⁻¹)
    (hfe : ∀ᶠ z in 𝓝 τ0, G (B z) = D z ^ 2 * G z) : ∃ n : ℕ, j0 ^ (2 * n + 2) = 1 := by
  obtain ⟨n, h, han, hne, hev⟩ := hGa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hG0
  have hBt : Tendsto B (𝓝 τ0) (𝓝 τ0) := by
    have := hB.tendsto
    rwa [hBτ] at this
  have hev' : ∀ᶠ z in 𝓝 τ0, G (B z) = (B z - τ0) ^ n • h (B z) := hBt.eventually hev
  set K : ℂ → ℂ := fun z ↦ ((D z * j0)⁻¹) ^ n * h (B z) - D z ^ 2 * h z with hKdef
  have hK : ∀ᶠ z in 𝓝[≠] τ0, K z = 0 := by
    have h1 : ∀ᶠ z in 𝓝 τ0, (z - τ0) ^ n * K z = 0 := by
      filter_upwards [hev, hev', hsub, hfe] with z e1 e2 e3 e4
      rw [e2, e3, e1] at e4
      simp only [smul_eq_mul, mul_pow] at e4
      simp only [hKdef]
      linear_combination e4
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hz'
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hz'))
  have hKc : ContinuousAt K τ0 := by
    have hhB : ContinuousAt (fun z ↦ h (B z)) τ0 := by
      apply ContinuousAt.comp (g := h) _ hB
      rw [hBτ]
      exact han.continuousAt
    have hinv : ContinuousAt (fun z ↦ (D z * j0)⁻¹) τ0 :=
      (hD.mul continuousAt_const).inv₀ (by show D τ0 * j0 ≠ 0; rw [hDτ]; exact mul_ne_zero hj hj)
    exact ((hinv.pow n).mul hhB).sub ((hD.pow 2).mul han.continuousAt)
  have hK0 : K τ0 = 0 := by
    have t1 : Tendsto K (𝓝[≠] τ0) (𝓝 (K τ0)) := hKc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto K (𝓝[≠] τ0) (𝓝 0) :=
      tendsto_const_nhds.congr' (hK.mono fun z hz ↦ hz.symm)
    exact tendsto_nhds_unique t1 t2
  simp only [hKdef, hBτ, hDτ] at hK0
  have e : ((j0 * j0)⁻¹) ^ n = j0 ^ 2 := mul_right_cancel₀ hne (sub_eq_zero.mp hK0)
  refine ⟨n, ?_⟩
  calc j0 ^ (2 * n + 2) = j0 ^ 2 * (j0 * j0) ^ n := by ring
    _ = ((j0 * j0)⁻¹) ^ n * (j0 * j0) ^ n := by rw [e]
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (mul_ne_zero hj hj), one_pow]

/-- A nonzero holomorphic function on the upper half-plane does not vanish near any point. -/
theorem weil2_not_locally_zero {g : ℍ → ℂ} (hg : MDiff g) (hne : g ≠ 0) (τ0 : ℂ)
    (hτ0 : 0 < τ0.im) : ¬ ∀ᶠ z in 𝓝 τ0, (g ∘ ofComplex) z = 0 := by
  intro hev
  apply hne
  rw [UpperHalfPlane.mdifferentiable_iff] at hg
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have hga := hg.analyticOnNhd hU
  have hpc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have heq := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hτ0 hev
  funext τ
  have := heq τ.im_pos
  simpa [ofComplex_apply] using this

theorem eq_zero_of_slash_elliptic {g : ℍ → ℂ} (hg : MDiff g) (β : GL (Fin 2) ℝ)
    (hdet : (β : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (htr : |β 0 0 + β 1 1| < 2)
    (hord : ∀ k : ℕ, 0 < k → ∀ z : ℂ, z ^ k = 1 → z + z⁻¹ ≠ ((β 0 0 + β 1 1 : ℝ) : ℂ))
    (hfix : g ∣[(2 : ℤ)] β = g) : g = 0 := by
  by_contra hne
  obtain ⟨τ0, hτ0, hq, hf⟩ := weil2_fixed_point β hdet htr
  set j0 : ℂ := (β 1 0 : ℂ) * τ0 + β 1 1 with hj0
  have hj : j0 ≠ 0 := by
    intro h
    rw [h] at hq
    norm_num at hq
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have hGa : AnalyticAt ℂ (g ∘ ofComplex) τ0 := by
    have hg' := hg
    rw [UpperHalfPlane.mdifferentiable_iff] at hg'
    exact hg'.analyticOnNhd hU τ0 hτ0
  have hD : ContinuousAt (fun z : ℂ ↦ (β 1 0 : ℂ) * z + β 1 1) τ0 := by fun_prop
  have hDne : ∀ᶠ z in 𝓝 τ0, (β 1 0 : ℂ) * z + β 1 1 ≠ 0 :=
    hD.eventually_ne (by simpa [hj0] using hj)
  have hB : ContinuousAt
      (fun z : ℂ ↦ ((β 0 0 : ℂ) * z + β 0 1) / ((β 1 0 : ℂ) * z + β 1 1)) τ0 :=
    ContinuousAt.div (by fun_prop) hD hj
  have hBτ : ((β 0 0 : ℂ) * τ0 + β 0 1) / ((β 1 0 : ℂ) * τ0 + β 1 1) = τ0 := by
    rw [hf, ← hj0, mul_div_assoc, div_self hj, mul_one]
  have him : ∀ᶠ z in 𝓝 τ0, 0 < z.im := hU.mem_nhds hτ0
  obtain ⟨n, hn⟩ := weil2_order_root (G := g ∘ ofComplex)
    (B := fun z : ℂ ↦ ((β 0 0 : ℂ) * z + β 0 1) / ((β 1 0 : ℂ) * z + β 1 1))
    (D := fun z : ℂ ↦ (β 1 0 : ℂ) * z + β 1 1) hj hGa
    (weil2_not_locally_zero hg hne τ0 hτ0) hB hBτ hD rfl
    (hDne.mono fun z hz ↦ weil2_moeb_sub _ _ _ _ τ0 z hq hf hz hj)
    (him.mono fun z hz ↦ weil2_fe β hdet hfix z hz)
  have hsum : j0 + j0⁻¹ = ((β 0 0 + β 1 1 : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination hq
  exact hord (2 * n + 2) (by omega) j0 hn hsum

/- ## 11. Reduction of an arbitrary element of Gamma0(N) to prime diagonal (tag DIRI) -/

theorem exists_prime_shape {N : ℕ} (hN : 0 < N) (γ₀ : SL(2, ℤ)) (hγ₀ : γ₀ ∈ Gamma0 N)
    (hc : γ₀ 1 0 ≠ 0) :
    ∃ (m r : ℕ) (u v s t : ℤ) (γ γ' : SL(2, ℤ)), m.Prime ∧ m ≠ 2 ∧ ¬ m ∣ N ∧ r.Prime ∧ r ≠ 2 ∧
      ¬ r ∣ N ∧ (m : ℤ) * r - u * v * N = 1 ∧
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -v; -(u * N), r] ∧
      (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), v; u * N, r] ∧
      γ = ModularGroup.T ^ t * γ₀ * ModularGroup.T ^ s := by
  have hdet : γ₀ 0 0 * γ₀ 1 1 - γ₀ 0 1 * γ₀ 1 0 = 1 := by
    have h := γ₀.det_coe
    rwa [Matrix.det_fin_two] at h
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ γ₀ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ₀)
  have hq : (γ₀ 1 0).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc
  have hcopa : IsCoprime (γ₀ 0 0) ((γ₀ 1 0).natAbs : ℤ) := by
    rcases Int.natAbs_eq (γ₀ 1 0) with h | h
    · exact ⟨γ₀ 1 1, -γ₀ 0 1, by linear_combination hdet + γ₀ 0 1 * h⟩
    · exact ⟨γ₀ 1 1, γ₀ 0 1, by linear_combination hdet + γ₀ 0 1 * h⟩
  have hcopd : IsCoprime (γ₀ 1 1) ((γ₀ 1 0).natAbs : ℤ) := by
    rcases Int.natAbs_eq (γ₀ 1 0) with h | h
    · exact ⟨γ₀ 0 0, -γ₀ 0 1, by linear_combination hdet + γ₀ 0 1 * h⟩
    · exact ⟨γ₀ 0 0, γ₀ 0 1, by linear_combination hdet + γ₀ 0 1 * h⟩
  obtain ⟨m, hmgt, hmp, hmmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max 2 N) hq hcopa
  obtain ⟨r, hrgt, hrp, hrmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max 2 N) hq hcopd
  obtain ⟨t, ht⟩ : γ₀ 1 0 ∣ (m : ℤ) - γ₀ 0 0 := Int.natAbs_dvd.1 hmmod.symm.dvd
  obtain ⟨s, hs⟩ : γ₀ 1 0 ∣ (r : ℤ) - γ₀ 1 1 := Int.natAbs_dvd.1 hrmod.symm.dvd
  have hm2 : m ≠ 2 := by
    have := le_of_max_le_left hmgt.le; omega
  have hr2 : r ≠ 2 := by
    have := le_of_max_le_left hrgt.le; omega
  have hmN : ¬ m ∣ N := fun h ↦ by
    have := Nat.le_of_dvd hN h; have := le_of_max_le_right hmgt.le; omega
  have hrN : ¬ r ∣ N := fun h ↦ by
    have := Nat.le_of_dvd hN h; have := le_of_max_le_right hrgt.le; omega
  set X : ℤ := (m : ℤ) * s + γ₀ 0 1 + t * γ₀ 1 1 with hX
  have hdet' : (m : ℤ) * r - (-k) * (-X) * N = 1 := by
    linear_combination hdet + X * hk + (m : ℤ) * hs + γ₀ 1 1 * ht
  refine ⟨m, r, -k, -X, s, t, ModularGroup.T ^ t * γ₀ * ModularGroup.T ^ s,
    ⟨!![(m : ℤ), -X; -k * N, r], by rw [Matrix.det_fin_two_of]; linear_combination hdet'⟩,
    hmp, hm2, hmN, hrp, hr2, hrN, hdet', ?_, rfl, rfl⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ModularGroup.coe_T_zpow, ModularGroup.coe_T_zpow,
    Matrix.eta_fin_two (γ₀ : Matrix (Fin 2) (Fin 2) ℤ)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -ht
  · linear_combination hX - s * ht
  · linear_combination hk
  · linear_combination -hs

/- ## 12. From slash invariance back to the functional equation (tag DIRECT) -/

/- The Mellin lemmas direct_decay_transfer, direct_mellin_differentiable, direct_mellin_fe and
direct_entire_eq are adapted from sibling R2 (decay_transfer, mellin_entire_bounded, mellin_fe,
entire_eq), credit @tugayabdulla. -/

open Asymptotics in
theorem direct_decay_transfer (F g : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → g (1 / (c * t)) = -((c * t ^ 2 : ℝ) : ℂ) * F t)
    (hg : g =O[atTop] fun u : ℝ => Real.exp (-Real.pi * u)) :
    ∀ N : ℕ, F =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ) := by
  intro N
  have hφ : Tendsto (fun t : ℝ => 1 / (c * t)) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 hc)
    refine this.congr (fun t => ?_)
    rw [one_div, mul_inv]
  have h1 := hg.comp_tendsto hφ
  have key : (fun u : ℝ => Real.exp (-Real.pi * u) * (c * u ^ 2)) =O[atTop]
      (fun u : ℝ => (1 / (c * u)) ^ N) := by
    have h0 := (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos (-((N : ℝ) + 2))).isBigO
    have h2 := h0.mul (isBigO_refl (fun u : ℝ => c * u ^ 2) atTop)
    refine h2.trans ?_
    apply IsBigO.of_bound (c ^ (N + 1))
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [Real.rpow_neg hu.le, show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
    apply le_of_eq
    rw [div_pow, mul_pow, one_pow, pow_add]
    field_simp
    ring
  have key2 := key.comp_tendsto hφ
  have h3 : (fun t : ℝ => (((c * (1 / (c * t)) ^ 2 : ℝ)) : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => c * (1 / (c * t)) ^ 2) :=
    isBigO_of_le _ (fun t => by rw [Complex.norm_real])
  have h4 := (h1.mul h3).trans key2
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine IsBigO.congr' (h4.neg_left) ?_ ?_
  · filter_upwards [hpos] with t ht
    simp only [Function.comp_apply]
    rw [h t ht]
    have hct : (c * t ^ 2 : ℝ) ≠ 0 := by positivity
    have : (c * (1 / (c * t)) ^ 2) * (c * t ^ 2) = 1 := by field_simp
    have hC : ((c * (1 / (c * t)) ^ 2 : ℝ) : ℂ) * ((c * t ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, this, Complex.ofReal_one]
    linear_combination (F t) * hC
  · filter_upwards [hpos] with t ht
    simp only [Function.comp_apply]
    rw [Real.rpow_natCast]
    congr 1
    field_simp

theorem direct_mellin_differentiable (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) :
    Differentiable ℂ (mellin f) := by
  have hli : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  intro s
  obtain ⟨N, hN⟩ := exists_nat_gt (-s.re)
  have hb : f =O[𝓝[>] 0] (· ^ (-(-(N : ℝ)))) := by
    simpa only [neg_neg] using hbot N
  exact mellin_differentiableAt_of_isBigO_rpow_exp Real.pi_pos hli htop hb (by linarith)

theorem direct_mellin_fe (F₁ F₂ : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → F₂ (1 / (c * t)) = -((c * t ^ 2 : ℝ) : ℂ) * F₁ t) (s : ℂ) :
    mellin F₁ s = -((c : ℝ) : ℂ) ^ (1 - s) * mellin F₂ (2 - s) := by
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h1 : mellin F₁ s = mellin (fun t => (-((c : ℝ) : ℂ)⁻¹) •
      ((t : ℂ) ^ (-2 : ℂ) • (fun u => F₂ u⁻¹) (c * t))) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have htC : ((t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    have hh := h t ht'
    simp only [smul_eq_mul]
    have e : F₂ (c * t)⁻¹ = -((c * t ^ 2 : ℝ) : ℂ) * F₁ t := by
      rw [← hh, one_div]
    rw [e]
    have hp : (t : ℂ) ^ (-2 : ℂ) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    rw [hp]
    push_cast
    field_simp
  rw [h1, mellin_const_smul, mellin_cpow_smul, mellin_comp_mul_left (fun u => F₂ u⁻¹) _ hc,
    mellin_comp_inv]
  simp only [smul_eq_mul]
  have e2 : -(s + -2) = 2 - s := by ring
  rw [e2]
  have e3 : ((c : ℝ) : ℂ) ^ (1 - s) = ((c : ℝ) : ℂ) ^ (-1 : ℂ) * ((c : ℝ) : ℂ) ^ (2 - s) := by
    rw [← cpow_add _ _ hcC]; ring_nf
  rw [e3, cpow_neg_one]
  ring

theorem direct_entire_eq (L M : ℂ → ℂ) (hL : Differentiable ℂ L) (hM : Differentiable ℂ M)
    (h : ∀ s : ℂ, 7 / 4 < s.re → L s = M s) : L = M := by
  have hLa : AnalyticOnNhd ℂ L univ := fun z _ => hL.analyticAt z
  have hMa : AnalyticOnNhd ℂ M univ := fun z _ => hM.analyticAt z
  have hopen : IsOpen {s : ℂ | 7 / 4 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 7 / 4 < s.re} := by
    show (7 : ℝ) / 4 < (2 : ℂ).re
    norm_num
  have hev : L =ᶠ[𝓝 (2 : ℂ)] M := by
    filter_upwards [hopen.mem_nhds h2] with s hs
    exact h s hs
  funext z
  exact hLa.eqOn_of_preconnected_of_eventuallyEq hMa isPreconnected_univ (mem_univ 2) hev
    (mem_univ z)

theorem direct_inv_entries (γ : SL(2, ℤ)) :
    γ⁻¹ 0 0 = γ 1 1 ∧ γ⁻¹ 1 0 = -γ 1 0 ∧ γ⁻¹ 1 1 = γ 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem direct_kernel_atTop {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) (r : ℝ) :
    additiveKernel_ex.choose a r =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t) := by
  refine (isBigO_additiveKernel_atTop ha0 (by norm_num) (by norm_num) hS r).trans
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

theorem fe_of_slash_invariant {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0)
    (hinv : qSeries_ex.choose a ∣[(2 : ℤ)] γ = qSeries_ex.choose a)
    (hinv' : qSeries_ex.choose a ∣[(2 : ℤ)] γ⁻¹ = qSeries_ex.choose a)
    (L₁ L₂ : ℂ → ℂ) (hL₁ : Differentiable ℂ L₁) (hL₂ : Differentiable ℂ L₂)
    (h1 : ∀ s : ℂ, 3 / 2 < s.re → L₁ s =
      completedAdditiveL_ex.choose a (-((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)) s)
    (h2 : ∀ s : ℂ, 3 / 2 < s.re → L₂ s =
      completedAdditiveL_ex.choose a (((γ 0 0 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)) s) :
    ∀ s : ℂ, L₁ s = -((((γ 1 0 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 - s) * L₂ (2 - s) := by
  have hb0 : (0 : ℝ) ≤ 7 / 4 := by norm_num
  have hb2 : (7 / 4 : ℝ) ≤ 2 := by norm_num
  have hc' : ((γ 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hq : 0 < ((γ 1 0 : ℤ) : ℝ) ^ 2 := by positivity
  obtain ⟨hi00, hi10, hi11⟩ := direct_inv_entries γ
  have hcinv : γ⁻¹ 1 0 ≠ 0 := by
    rw [hi10]
    exact neg_ne_zero.mpr hc
  have hk := (qSeries_slash_eq_iff_kernelIdentity ha0 hb0 hb2 hS γ hc).mp hinv
  have hk' := (qSeries_slash_eq_iff_kernelIdentity ha0 hb0 hb2 hS γ⁻¹ hcinv).mp hinv'
  have hT1 : ∀ t : ℝ, 0 < t →
      additiveKernel_ex.choose a (((γ 0 0 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ))
          (1 / (((γ 1 0 : ℤ) : ℝ) ^ 2 * t)) =
        -(((((γ 1 0 : ℤ) : ℝ) ^ 2) * t ^ 2 : ℝ) : ℂ) *
          additiveKernel_ex.choose a (-((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)) t := by
    intro t ht
    rw [hk t ht]
    push_cast
    ring
  have hT2 : ∀ t : ℝ, 0 < t →
      additiveKernel_ex.choose a (-((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ))
          (1 / (((γ 1 0 : ℤ) : ℝ) ^ 2 * t)) =
        -(((((γ 1 0 : ℤ) : ℝ) ^ 2) * t ^ 2 : ℝ) : ℂ) *
          additiveKernel_ex.choose a (((γ 0 0 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)) t := by
    intro t ht
    have e := hk' t ht
    rw [hi00, hi10, hi11] at e
    have r1 : ((γ 1 1 : ℤ) : ℝ) / ((-γ 1 0 : ℤ) : ℝ) = -((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ) := by
      push_cast
      ring
    have r2 : -((γ 0 0 : ℤ) : ℝ) / ((-γ 1 0 : ℤ) : ℝ) = ((γ 0 0 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ) := by
      push_cast
      ring
    have r3 : ((-γ 1 0 : ℤ) : ℝ) ^ 2 = ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      push_cast
      ring
    rw [r1, r2, r3] at e
    rw [e]
    push_cast
    ring
  have hd1 : Differentiable ℂ
      (mellin (additiveKernel_ex.choose a (-((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)))) :=
    direct_mellin_differentiable _ (continuousOn_additiveKernel ha0 hb0 hb2 hS _)
      (direct_kernel_atTop ha0 hS _)
      (direct_decay_transfer _ _ _ hq hT1 (direct_kernel_atTop ha0 hS _))
  have hd2 : Differentiable ℂ
      (mellin (additiveKernel_ex.choose a (((γ 0 0 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)))) :=
    direct_mellin_differentiable _ (continuousOn_additiveKernel ha0 hb0 hb2 hS _)
      (direct_kernel_atTop ha0 hS _)
      (direct_decay_transfer _ _ _ hq hT2 (direct_kernel_atTop ha0 hS _))
  have e1 := direct_entire_eq _ _ hL₁ hd1 fun s hs ↦
    (h1 s (by linarith)).trans (mellin_additiveKernel ha0 hb0 hb2 hS _ hs).symm
  have e2 := direct_entire_eq _ _ hL₂ hd2 fun s hs ↦
    (h2 s (by linarith)).trans (mellin_additiveKernel ha0 hb0 hb2 hS _ hs).symm
  intro s
  rw [e1, e2]
  exact direct_mellin_fe _ _ _ hq hT1 s

/- ## 13. Assembly (proved) -/

theorem trace_rat_ok {m r : ℕ} (hm : 3 ≤ m) (hr : 3 ≤ r) :
    (-2 + 4 / ((m : ℚ) * (r : ℚ)) : ℚ) ≠ -2 ∧ (-2 + 4 / ((m : ℚ) * (r : ℚ)) : ℚ) ≠ -1 ∧
      (-2 + 4 / ((m : ℚ) * (r : ℚ)) : ℚ) ≠ 0 ∧ (-2 + 4 / ((m : ℚ) * (r : ℚ)) : ℚ) ≠ 1 ∧
      (-2 + 4 / ((m : ℚ) * (r : ℚ)) : ℚ) ≠ 2 := by
  have hm3 : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hr3 : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have h9 : (9 : ℚ) ≤ (m : ℚ) * r := by nlinarith
  have hpos : (0 : ℚ) < 4 / ((m : ℚ) * (r : ℚ)) := by positivity
  have hle : 4 / ((m : ℚ) * (r : ℚ)) ≤ 4 / 9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem slash_invariant_prime {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {N m r : ℕ} [NeZero m] [NeZero r]
    (hN : 0 < N) (hm : m.Prime) (hm2 : m ≠ 2) (hmN : ¬ m ∣ N)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrN : ¬ r ∣ N) {εW : ℂ} (hε : εW ≠ 0)
    (hW : ∀ W : GL (Fin 2) ℝ, (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0] →
      qSeries_ex.choose a ∣[(2 : ℤ)] W = εW • qSeries_ex.choose a)
    (hWm : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0] →
      gaussSum χ⁻¹ ZMod.stdAddChar •
          (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * a n) ∣[(2 : ℤ)] W) =
        (εW * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar) •
          qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * a n))
    (hWr : ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (r : ℝ) ^ 2, 0] →
      gaussSum χ⁻¹ ZMod.stdAddChar •
          (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod r) * a n) ∣[(2 : ℤ)] W) =
        (εW * χ (-(N : ZMod r)) * gaussSum χ ZMod.stdAddChar) •
          qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod r) * a n))
    (u v : ℤ) (hdet : (m : ℤ) * r - u * v * N = 1) (γ γ' : SL(2, ℤ))
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), -v; -(u * N), r])
    (hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![(m : ℤ), v; u * N, r]) :
    qSeries_ex.choose a ∣[(2 : ℤ)] γ = qSeries_ex.choose a := by
  obtain ⟨A₁, hA₁⟩ : ∃ A : GL (Fin 2) ℝ,
      (A : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2 * (v : ℝ) / (m : ℝ); 0, 1] :=
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (by simp [det_fin_two]), rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : GL (Fin 2) ℝ,
      (A : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2 * (v : ℝ) / (r : ℝ); 0, 1] :=
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (by simp [det_fin_two]), rfl⟩
  have h1 := slash_pair_relation ha0 hS hN hm hm2 hmN hε hW hWm u v r hdet γ γ' hγ hγ' A₁ hA₁
  have hdet' : (r : ℤ) * m - u * v * N = 1 := by linarith
  have hi1 : ((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(r : ℤ), -v; -(u * N), m] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hγ', Matrix.adjugate_fin_two_of]
  have hi2 : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![(r : ℤ), v; u * N, m] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hγ, Matrix.adjugate_fin_two_of]
    simp
  have h2 := slash_pair_relation ha0 hS hN hr hr2 hrN hε hW hWr u v m hdet' γ'⁻¹ γ⁻¹ hi1 hi2
    A₂ hA₂
  have hfix := elliptic_of_relations _ γ γ' A₁ A₂ h1 h2
  obtain ⟨hd, ht⟩ := beta_det_trace hm.pos hr.pos u v hdet γ γ' hγ hγ' A₁ A₂ hA₁ hA₂
  have hF : MDiff (qSeries_ex.choose a) :=
    qSeries_mdifferentiable ha0 (by norm_num) (by norm_num) hS
  have hg : MDiff (qSeries_ex.choose a ∣[(2 : ℤ)] γ - qSeries_ex.choose a) :=
    (hF.slash 2 _).sub hF
  have hm3 : 3 ≤ m := by
    have := hm.two_le
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hq := trace_rat_ok hm3 hr3
  have hcast : ((-2 + 4 / ((m : ℝ) * (r : ℝ)) : ℝ) : ℂ) =
      (((-2 + 4 / ((m : ℚ) * (r : ℚ)) : ℚ)) : ℂ) := by
    push_cast
    ring
  have hzero := eq_zero_of_slash_elliptic hg _ hd
    (by
      rw [ht]
      have h9 : (9 : ℝ) ≤ (m : ℝ) * r := by
        have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        nlinarith
      have hpos : (0 : ℝ) < 4 / ((m : ℝ) * (r : ℝ)) := by positivity
      have hle : 4 / ((m : ℝ) * (r : ℝ)) ≤ 4 / 9 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
      rw [abs_lt]
      constructor <;> linarith)
    (fun k hk z hz ↦ by
      rw [ht, hcast]
      exact root_of_unity_trace_ne hq k hk z hz)
    hfix
  exact sub_eq_zero.mp hzero

theorem slash_invariant_Gamma0 {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (7 / 4 : ℝ)) {N : ℕ} (hN : 0 < N)
    {εW : ℂ} (hε : εW ≠ 0)
    (hW : ∀ W : GL (Fin 2) ℝ, (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0] →
      qSeries_ex.choose a ∣[(2 : ℤ)] W = εW • qSeries_ex.choose a)
    (hWall : ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0] →
      gaussSum χ⁻¹ ZMod.stdAddChar •
          (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * a n) ∣[(2 : ℤ)] W) =
        (εW * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar) •
          qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * a n))
    (γ₀ : SL(2, ℤ)) (hγ₀ : γ₀ ∈ Gamma0 N) :
    qSeries_ex.choose a ∣[(2 : ℤ)] γ₀ = qSeries_ex.choose a := by
  by_cases hc : γ₀ 1 0 = 0
  · exact qSeries_slash_of_lowerLeft_eq_zero _ γ₀ hc
  obtain ⟨m, r, u, v, s, t, γ, γ', hm, hm2, hmN, hr, hr2, hrN, hdet, hγ, hγ', hrel⟩ :=
    exists_prime_shape hN γ₀ hγ₀ hc
  have : NeZero m := ⟨hm.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have h := slash_invariant_prime ha0 hS hN hm hm2 hmN hr hr2 hrN hε hW
    (hWall m hm hmN) (hWall r hr hrN) u v hdet γ γ' hγ hγ'
  have hT : ∀ k : ℤ,
      qSeries_ex.choose a ∣[(2 : ℤ)] (ModularGroup.T ^ k) = qSeries_ex.choose a :=
    fun k ↦ qSeries_slash_of_lowerLeft_eq_zero _ _ (by simp [ModularGroup.coe_T_zpow])
  rw [hrel, SlashAction.slash_mul, SlashAction.slash_mul, hT t] at h
  have h' := congrArg (fun f : ℍ → ℂ ↦ f ∣[(2 : ℤ)] (ModularGroup.T ^ (-s))) h
  simp only [← SlashAction.slash_mul, hT] at h'
  simpa [← _root_.zpow_add] using h'

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 E _
  obtain ⟨N, ε, hN, hε, ⟨Λ, hΛ, hΛb, hΛs, hfe⟩, htw⟩ := h2 E
  refine ⟨N, hN, fun A B C D hdet hdiv hC L₁ L₂ hL₁ hL₂ hE₁ hE₂ ↦ ?_⟩
  have ha0 : (fun n : ℕ ↦ (E.LFunction n : ℂ)) 0 = 0 := by simp
  have hS : Summable fun n : ℕ ↦
      ‖(fun n : ℕ ↦ (E.LFunction n : ℂ)) n‖ / (n : ℝ) ^ (7 / 4 : ℝ) := by
    have h := h1 E ((7 / 4 : ℝ) : ℂ) (by rw [Complex.ofReal_re]; norm_num)
    refine h.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq, Complex.ofReal_re]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have hεW : (-ε) ≠ 0 := by
    rcases hε with rfl | rfl <;> norm_num
  have hW : ∀ W : GL (Fin 2) ℝ, (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ), 0] →
      qSeries_ex.choose (fun n : ℕ ↦ (E.LFunction n : ℂ)) ∣[(2 : ℤ)] W =
        (-ε) • qSeries_ex.choose (fun n : ℕ ↦ (E.LFunction n : ℂ)) :=
    fun W hW' ↦ fricke_untwisted ha0 hS hN hε hΛ hΛb hΛs hfe W hW'
  have hWall : ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 → ∀ W : GL (Fin 2) ℝ,
      (W : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (N : ℝ) * (m : ℝ) ^ 2, 0] →
      gaussSum χ⁻¹ ZMod.stdAddChar •
          (qSeries_ex.choose (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) ∣[(2 : ℤ)] W) =
        ((-ε) * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar) •
          qSeries_ex.choose (fun n : ℕ ↦ χ⁻¹ (n : ZMod m) * (E.LFunction n : ℂ)) := by
    intro m _ hm hmN χ hχ W hW'
    obtain ⟨Λm, hΛm⟩ := htw m hm hmN
    exact fricke_twisted ha0 hS hN hm hmN hε Λm hΛm χ hχ W hW'
  let γ : SL(2, ℤ) := ⟨!![A, B; C, D], by rw [det_fin_two_of]; exact hdet⟩
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd C N).mpr hdiv
  have hinv := slash_invariant_Gamma0 ha0 hS hN hεW hW hWall γ hγ
  have hinv' := slash_invariant_Gamma0 ha0 hS hN hεW hW hWall γ⁻¹ (inv_mem hγ)
  exact fe_of_slash_invariant ha0 hS γ hC hinv hinv' L₁ L₂ hL₁ hL₂
    (fun s hs ↦ by rw [completedAdditiveL_eq]; exact hE₁ s hs)
    (fun s hs ↦ by rw [completedAdditiveL_eq]; exact hE₂ s hs)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3
