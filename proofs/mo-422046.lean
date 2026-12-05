import OMAStatements.S_mo_422046
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

/-!
Disproof of `OMA.S_mo_422046.main` (MathOverflow 422046 — Helmholtz decomposition of compactly
supported fields).

Let `V = [-1, 1]³ ⊆ ℝ³` and let `ψ(x) = b(x₀) b(x₁) b(x₂)` where `b : ℝ → ℝ` is a smooth bump
function equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. Take the smooth vector field
  `F(x) = (ψ(x), 0, 0)`,
which vanishes outside `V`.
1. Because `ψ ≥ 0` everywhere and `ψ = 1` on `[-1/2, 1/2]³`, we have `∫ x, F x 0 ≥ 1 > 0`.
2. On the other hand, if `F = ∇Φ + ∇ × A` with smooth `Φ, A` vanishing outside `V`, then
     `F x 0 = ∂₀ Φ(x) + ∂₁ A₂(x) - ∂₂ A₁(x)`.
   By Fubini's theorem (`volume_preserving_piFinSuccAbove`) and the 1D fundamental theorem of
   calculus, `∫ x, ∂_i g(x) = 0` for every coordinate `i : Fin 3` and every smooth compactly
   supported `g : ℝ³ → ℝ`.
3. Integrating the `0`-th component over `ℝ³` yields `∫ x, ψ(x) = 0 + 0 - 0 = 0`, contradicting
   `∫ x, ψ(x) ≥ 1 > 0`.
-/

namespace OMA.P_mo_422046

open OMA.S_mo_422046 MeasureTheory
open scoped ContDiff Topology

private abbrev R3 := Fin 3 → ℝ

private def cubeV : Set R3 := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
private def innerCube : Set R3 := Set.pi Set.univ (fun _ => Set.Icc (-(1 / 2 : ℝ)) (1 / 2))

private lemma isCompact_cubeV : IsCompact cubeV :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma isCompact_innerCube : IsCompact innerCube :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma innerCube_subset_cubeV : innerCube ⊆ cubeV := by
  intro x hx i _
  have hi := hx i (Set.mem_univ i)
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private noncomputable def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def psi (x : R3) : ℝ :=
  bump1D (x 0) * bump1D (x 1) * bump1D (x 2)

private noncomputable def Fvf (x : R3) : R3 := fun i => if i = 0 then psi x else 0

private lemma contDiff_psi : ContDiff ℝ ∞ psi := by
  unfold psi
  have h0 : ContDiff ℝ ∞ (fun x : R3 => bump1D (x 0)) :=
    bump1D.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 3))
  have h1 : ContDiff ℝ ∞ (fun x : R3 => bump1D (x 1)) :=
    bump1D.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 3))
  have h2 : ContDiff ℝ ∞ (fun x : R3 => bump1D (x 2)) :=
    bump1D.contDiff.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
  exact (h0.mul h1).mul h2

private lemma contDiff_Fvf : ContDiff ℝ ∞ Fvf := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa [Fvf] using contDiff_psi
  · simpa [Fvf] using (contDiff_const : ContDiff ℝ ∞ (fun _ : R3 => (0 : ℝ)))
  · simpa [Fvf] using (contDiff_const : ContDiff ℝ ∞ (fun _ : R3 => (0 : ℝ)))

private lemma psi_eq_zero_of_notMem_cubeV {x : R3} (hx : x ∉ cubeV) : psi x = 0 := by
  simp only [cubeV, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and_or, not_le] at hx
  rcases hx with ⟨i, hi⟩
  have hdist : bump1D.rOut ≤ dist (x i) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs]
    change (1 : ℝ) ≤ |x i|
    rcases hi with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hb0 : bump1D (x i) = 0 := bump1D.zero_of_le_dist hdist
  fin_cases i <;> dsimp at hb0 <;> simp [psi, hb0]

private lemma Fvf_eq_zero_of_notMem_cubeV (x : R3) (hx : x ∉ cubeV) : Fvf x = 0 := by
  ext i
  fin_cases i <;> simp [Fvf, psi_eq_zero_of_notMem_cubeV hx]

private lemma psi_nonneg (x : R3) : 0 ≤ psi x := by
  unfold psi
  exact mul_nonneg (mul_nonneg (bump1D.nonneg' (x 0)) (bump1D.nonneg' (x 1))) (bump1D.nonneg' (x 2))

private lemma psi_eq_one_on_innerCube {x : R3} (hx : x ∈ innerCube) : psi x = 1 := by
  have hb : ∀ i : Fin 3, bump1D (x i) = 1 := by
    intro i
    apply bump1D.one_of_mem_closedBall
    have hi := hx i (Set.mem_univ i)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact hi
  simp [psi, hb 0, hb 1, hb 2]

private lemma integral_psi_pos : 0 < ∫ x : R3, psi x := by
  have hsupp : HasCompactSupport psi :=
    HasCompactSupport.of_support_subset_isCompact isCompact_cubeV (fun x hx => by
      by_contra hnot; exact hx (psi_eq_zero_of_notMem_cubeV hnot))
  have hint : Integrable psi volume := contDiff_psi.continuous.integrable_of_hasCompactSupport hsupp
  have hstep1 : ∫ x in innerCube, psi x ≤ ∫ x : R3, psi x :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall psi_nonneg)
  have hstep2 : ∫ x in innerCube, psi x = ∫ _ in innerCube, (1 : ℝ) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      (fun x hx => psi_eq_one_on_innerCube hx)
  have hvol : (volume : Measure R3) innerCube = 1 := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) innerCube = 1
    rw [innerCube, Measure.pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_three]
    norm_num
  have hconst : ∫ _ in innerCube, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol]
    simp
  linarith

-- Smooth partial derivative lemmas on `R3`.
private lemma continuous_partialDeriv {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    Continuous (partialDeriv i g) := by
  have heq : partialDeriv i g = fun x : R3 => fderiv ℝ g x (Pi.single i 1) := by
    funext x
    have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji; simpa [Function.update_self] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
          hasDerivAt_const (x i) (x j)
    have hfx : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact (hg.differentiable (by simp) x).hasFDerivAt
    exact (hfx.comp_hasDerivAt (x i) hupd).deriv
  rw [heq]
  exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma hasDerivAt_coord {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : R3) :
    HasDerivAt (fun t : ℝ => g (Function.update x i t)) (partialDeriv i g x) (x i) := by
  have hupd : ContDiff ℝ ∞ (fun t : ℝ => Function.update x i t) := by
    rw [contDiff_pi]
    intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact contDiff_id
    · simpa [Function.update_of_ne hji] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => x j))
  exact ((hg.comp hupd).differentiable (by simp) (x i)).hasDerivAt

private lemma hasCompactSupport_of_vanish_outside_cubeV {g : R3 → ℝ}
    (hg : ∀ x, x ∉ cubeV → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact isCompact_cubeV (fun x hx => by
    by_contra hnot; exact hx (hg x hnot))

private lemma hasCompactSupport_partialDeriv {g : R3 → ℝ} (hg : HasCompactSupport g) (i : Fin 3) :
    HasCompactSupport (partialDeriv i g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg.isCompact ?_
  intro x hx
  by_contra hnot
  have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hupd_cont : Continuous (fun t : ℝ => Function.update x i t) := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact continuous_id
    · simpa [Function.update_of_ne hji] using continuous_const
  have hmem_nhds : (fun t : ℝ => Function.update x i t) ⁻¹' (tsupport g)ᶜ ∈ nhds (x i) := by
    refine (hopen.preimage hupd_cont).mem_nhds ?_
    simpa [Function.update_eq_self] using hnot
  have hev : (fun t : ℝ => g (Function.update x i t)) =ᶠ[nhds (x i)] 0 := by
    filter_upwards [hmem_nhds] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have h0 : partialDeriv i g x = 0 := by
    unfold partialDeriv; rw [hev.deriv_eq]; simp
  exact hx h0

private lemma integral_deriv_1d_eq_zero {h h' : ℝ → ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t) (hh'_cont : Continuous h')
    (hzero : ∀ t : ℝ, 1 < |t| → h t = 0) :
    ∫ t : ℝ, h' t = 0 := by
  have hh'_zero : ∀ t : ℝ, 2 < |t| → h' t = 0 := by
    intro t ht
    have hev : h =ᶠ[nhds t] 0 := by
      refine Filter.eventually_iff_exists_mem.mpr ⟨{s : ℝ | 1 < |s|}, ?_, fun s hs => hzero s hs⟩
      exact (isOpen_lt continuous_const continuous_abs).mem_nhds (show (1 : ℝ) < |t| by linarith)
    have h0 : HasDerivAt h 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hh t).unique h0
  have hint : ∫ t : ℝ, h' t = ∫ t in (-3 : ℝ)..3, h' t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    by_contra hne
    have hle : |t| ≤ 2 := by
      by_contra hgt; push Not at hgt; exact hne (hh'_zero t hgt)
    rw [abs_le] at hle
    exact ht ⟨by linarith, by linarith⟩
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hh'_cont.intervalIntegrable (-3) 3)]
  rw [hzero 3 (by norm_num), hzero (-3) (by norm_num), sub_self]

private lemma integral_partialDeriv_eq_zero (i : Fin 3) {g : R3 → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_zero : ∀ x, x ∉ cubeV → g x = 0) :
    ∫ x : R3, partialDeriv i g x = 0 := by
  have hg_supp : HasCompactSupport g := hasCompactSupport_of_vanish_outside_cubeV hg_zero
  have hint : Integrable (partialDeriv i g) volume :=
    (continuous_partialDeriv hg_smooth i).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hg_supp i)
  let e : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have he_symm_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have heq : ∫ x : R3, partialDeriv i g x =
      ∫ p : ℝ × (Fin 2 → ℝ), partialDeriv i g (e.symm p) ∂(volume.prod volume) :=
    (he_symm_mp.integral_comp' (partialDeriv i g)).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => partialDeriv i g (e.symm p))
      (volume.prod volume) :=
    (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  rw [heq, integral_prod_symm _ hint_prod]
  have hinner : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, partialDeriv i g (e.symm (t, y)) = 0 := by
    intro y
    let x0 : R3 := e.symm (0, y)
    have hupd : ∀ t : ℝ, e.symm (t, y) = Function.update x0 i t := by
      intro t
      ext j
      simp only [x0, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      by_cases hji : j = i
      · subst hji; simp
      · rcases Fin.exists_succAbove_eq hji with ⟨k, rfl⟩
        simp [Fin.succAbove_ne]
    simp_rw [hupd]
    refine integral_deriv_1d_eq_zero
      (h := fun t => g (Function.update x0 i t))
      (h' := fun t => partialDeriv i g (Function.update x0 i t))
      (fun t => by
        simpa [Function.update_idem] using hasDerivAt_coord hg_smooth i (Function.update x0 i t))
      ((continuous_partialDeriv hg_smooth i).comp (continuous_pi fun j => by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; exact continuous_id
        · simpa [Function.update_of_ne hji] using continuous_const))
      (fun t ht => by
        apply hg_zero
        intro hmem
        have hi := hmem i (Set.mem_univ i)
        simp only [Function.update_self, Set.mem_Icc] at hi
        linarith [abs_le.mpr hi])
  simp_rw [hinner]
  simp

end OMA.P_mo_422046

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422046.main) := by
  open OMA.S_mo_422046 OMA.P_mo_422046 MeasureTheory in
  open scoped ContDiff in
  intro hmain
  rcases hmain cubeV isCompact_cubeV Fvf contDiff_Fvf Fvf_eq_zero_of_notMem_cubeV with
    ⟨Φ, A, hΦ_smooth, hA_smooth, hΦ_zero, hA_zero, hdecomp⟩
  let A1 : R3 → ℝ := fun y => A y 1
  let A2 : R3 → ℝ := fun y => A y 2
  have hA1_smooth : ContDiff ℝ ∞ A1 := (contDiff_apply ℝ ℝ (1 : Fin 3)).comp hA_smooth
  have hA2_smooth : ContDiff ℝ ∞ A2 := (contDiff_apply ℝ ℝ (2 : Fin 3)).comp hA_smooth
  have hA1_zero : ∀ x, x ∉ cubeV → A1 x = 0 := fun x hx => by simp [A1, hA_zero x hx]
  have hA2_zero : ∀ x, x ∉ cubeV → A2 x = 0 := fun x hx => by simp [A2, hA_zero x hx]
  have hpsi_eq : psi = fun x : R3 =>
      partialDeriv 0 Φ x + partialDeriv 1 A2 x - partialDeriv 2 A1 x := by
    funext x
    have h0 := congr_fun (hdecomp x) 0
    simp only [Fvf, ↓reduceIte, Pi.add_apply, grad, curl] at h0
    dsimp only [A1, A2]
    linarith
  have hI0 : Integrable (partialDeriv 0 Φ) volume :=
    (continuous_partialDeriv hΦ_smooth 0).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hasCompactSupport_of_vanish_outside_cubeV hΦ_zero) 0)
  have hI1 : Integrable (partialDeriv 1 A2) volume :=
    (continuous_partialDeriv hA2_smooth 1).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hasCompactSupport_of_vanish_outside_cubeV hA2_zero) 1)
  have hI2 : Integrable (partialDeriv 2 A1) volume :=
    (continuous_partialDeriv hA1_smooth 2).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hasCompactSupport_of_vanish_outside_cubeV hA1_zero) 2)
  have hI01 : Integrable (fun x : R3 => partialDeriv 0 Φ x + partialDeriv 1 A2 x) volume :=
    hI0.add hI1
  have hpsi_int : ∫ x : R3, psi x = 0 := by
    rw [hpsi_eq]
    dsimp only
    rw [integral_sub hI01 hI2, integral_add hI0 hI1,
      integral_partialDeriv_eq_zero 0 hΦ_smooth hΦ_zero,
      integral_partialDeriv_eq_zero 1 hA2_smooth hA2_zero,
      integral_partialDeriv_eq_zero 2 hA1_smooth hA1_zero]
    norm_num
  linarith [integral_psi_pos]
