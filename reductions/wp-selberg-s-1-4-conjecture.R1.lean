import OMAStatements.S_wp_selberg_s_1_4_conjecture
import Mathlib.Tactic

/-!
Reduction wp-selberg-s-1-4-conjecture.R1 of Selberg's `1 / 4` eigenvalue conjecture.

Proved unconditionally here:
1. Upper-threshold discharge (`1 / 4 ≤ eigenvalue` holds directly) and non-constancy of positive
   eigenfunctions (`∃ z₁ z₂ : ℍ, f (z₁ : ℂ) ≠ f (z₂ : ℂ)`): a function constant on the open upper
   half-plane `{z : ℂ | 0 < z.im}` agrees locally with a constant around any witness `f (z₀ : ℂ) ≠ 0`,
   forcing `Laplacian.laplacian f (z₀ : ℂ) = 0` and contradicting `0 < eigenvalue`.
2. Real-valued eigenfunction reduction (`∀ z : ℂ, 0 < z.im → (g z).im = 0`): composing `f` on the
   left with a norm-contractive continuous `ℝ`-linear map `L : ℂ →L[ℝ] ℂ` (`re` or `im` embedded
   into `ℂ`) preserves `C^∞` regularity on `{z : ℂ | 0 < z.im}`, `Γ`-invariance, square
   integrability on all `SL(2, ℤ)`-translates of `ModularGroup.fd`, and the hyperbolic Laplace
   eigenvalue equation via `ContDiffAt.laplacian_CLM_comp_left`, while preserving non-vanishing on
   at least one of the real or imaginary parts.

The remaining exceptional eigenvalue interval `(0, 1 / 4)` for non-constant real-valued Maass
eigenfunctions splits at the Kim-Sarnak threshold `975 / 4096`:
- `H1`: `eigenvalue < 975 / 4096 → False` (Kim-Sarnak theorem, 2003, proved theorem),
- `H2`: `975 / 4096 ≤ eigenvalue → False` (the open `[975 / 4096, 1 / 4)` Selberg band).
-/

namespace OMA.R_wp_selberg_s_1_4_conjecture_R1

open MeasureTheory
open scoped ContDiff MatrixGroups UpperHalfPlane

private lemma isOpen_upperHalfPlaneSet : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma exists_pair_ne_of_eigenfunction {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hpos : 0 < eigenvalue) (hne0 : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    ∃ z₁ z₂ : ℍ, f (z₁ : ℂ) ≠ f (z₂ : ℂ) := by
  by_contra hconst
  push Not at hconst
  obtain ⟨z₀, hz₀⟩ := hne0
  let c : ℂ := f (z₀ : ℂ)
  have hev : f =ᶠ[nhds (z₀ : ℂ)] fun _ : ℂ => c := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z₀.coe_im_pos] with w hw
    have hmk : ((UpperHalfPlane.mk w hw : ℍ) : ℂ) = w := UpperHalfPlane.coe_mk w hw
    rw [← hmk]
    exact hconst (UpperHalfPlane.mk w hw) z₀
  have hlap0 : Laplacian.laplacian f (z₀ : ℂ) = 0 := by
    have h1 := (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds
    simpa [InnerProductSpace.laplacian_const] using h1
  have heig := hlap z₀
  rw [hlap0, smul_zero] at heig
  rcases smul_eq_zero.mp heig.symm with he0 | hf0
  · exact hpos.ne' he0
  · exact hz₀ hf0

private lemma clm_preserves_eigenfunction {Γ : Subgroup SL(2, ℤ)} {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    (L : ℂ →L[ℝ] ℂ) (hL_norm : ∀ w : ℂ, ‖L w‖ ≤ ‖w‖) :
    ContDiffOn ℝ ∞ (L ∘ f) {z : ℂ | 0 < z.im} ∧
    (∀ (g : Γ) (z : ℍ), (L ∘ f) (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = (L ∘ f) (z : ℂ)) ∧
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖(L ∘ f) ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) ∧
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian (L ∘ f) (z : ℂ) =
      eigenvalue • (L ∘ f) (z : ℂ)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf_smooth, ?_, ?_, ?_⟩
  · intro g z
    simp only [Function.comp_apply, hinv g z]
  · intro g
    have hsmul_cont : Continuous (fun z : ℍ => g • z) := by
      simp only [MulAction.compHom_smul_def]
      exact continuous_const_smul _
    have horb_cont : Continuous (fun z : ℍ => f ((g • z : ℍ) : ℂ)) :=
      hf_smooth.continuousOn.comp_continuous
        (UpperHalfPlane.continuous_coe.comp hsmul_cont)
        (fun z => (g • z).coe_im_pos)
    have hsq_cont : Continuous (fun z : ℍ => ‖(L ∘ f) ((g • z : ℍ) : ℂ)‖ ^ 2) :=
      (continuous_pow 2).comp (continuous_norm.comp (L.continuous.comp horb_cont))
    refine (hint g).mono' hsq_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL_norm _) 2
  · intro z
    have hf_at : ContDiffAt ℝ ∞ f (z : ℂ) :=
      (hf_smooth (z : ℂ) z.coe_im_pos).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos)
    have hf_at2 : ContDiffAt ℝ 2 f (z : ℂ) := contDiffAt_infty.mp hf_at 2
    have hcomp_lap : Laplacian.laplacian (L ∘ f) (z : ℂ) = L (Laplacian.laplacian f (z : ℂ)) :=
      hf_at2.laplacian_CLM_comp_left
    rw [hcomp_lap, ← L.map_smul, hlap z, L.map_smul, Function.comp_apply]

private lemma exists_real_eigenfunction {Γ : Subgroup SL(2, ℤ)} {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hpos : 0 < eigenvalue)
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hne0 : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hinv : ∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    ∃ g : ℂ → ℂ,
      ContDiffOn ℝ ∞ g {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → (g z).im = 0) ∧
      (∃ z : ℍ, g (z : ℂ) ≠ 0) ∧
      (∃ z₁ z₂ : ℍ, g (z₁ : ℂ) ≠ g (z₂ : ℂ)) ∧
      (∀ (γ : Γ) (z : ℍ), g (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = g (z : ℂ)) ∧
      (∀ γ : SL(2, ℤ),
        IntegrableOn (fun z : ℍ => ‖g ((γ • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) ∧
      (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian g (z : ℂ) = eigenvalue • g (z : ℂ)) := by
  obtain ⟨z₀, hz₀⟩ := hne0
  let L_re : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  let L_im : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
  by_cases hre : L_re (f (z₀ : ℂ)) ≠ 0
  · obtain ⟨hs, hi, hL2, hl⟩ := clm_preserves_eigenfunction hf_smooth hinv hint hlap L_re
      (fun w => by simp [L_re, Complex.norm_real, Complex.abs_re_le_norm])
    have hnz : ∃ z : ℍ, (L_re ∘ f) (z : ℂ) ≠ 0 := ⟨z₀, hre⟩
    refine ⟨L_re ∘ f, hs, ?_, hnz, exists_pair_ne_of_eigenfunction hpos hnz hl, hi, hL2, hl⟩
    intro z _
    simp [L_re]
  · push Not at hre
    have him : L_im (f (z₀ : ℂ)) ≠ 0 := by
      intro him0
      apply hz₀
      have hre_val : (f (z₀ : ℂ)).re = 0 := by simpa [L_re] using hre
      have him_val : (f (z₀ : ℂ)).im = 0 := by simpa [L_im] using him0
      exact Complex.ext hre_val him_val
    obtain ⟨hs, hi, hL2, hl⟩ := clm_preserves_eigenfunction hf_smooth hinv hint hlap L_im
      (fun w => by simp [L_im, Complex.norm_real, Complex.abs_im_le_norm])
    have hnz : ∃ z : ℍ, (L_im ∘ f) (z : ℂ) ≠ 0 := ⟨z₀, him⟩
    refine ⟨L_im ∘ f, hs, ?_, hnz, exists_pair_ne_of_eigenfunction hpos hnz hl, hi, hL2, hl⟩
    intro z _
    simp [L_im]

/-- Kim-Sarnak theorem (2003): no non-constant real-valued square-integrable Maass eigenfunction
on a congruence quotient has Laplace eigenvalue in `(0, 975 / 4096)`. -/
def H1 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)), CongruenceSubgroup.IsCongruenceSubgroup Γ →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 0 < eigenvalue → eigenvalue < 975 / 4096 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → (f z).im = 0) →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∃ z₁ z₂ : ℍ, f (z₁ : ℂ) ≠ f (z₂ : ℂ)) →
    (∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    False

/-- Open Selberg exceptional band `[975 / 4096, 1 / 4)`: no non-constant real-valued
square-integrable Maass eigenfunction on a congruence quotient has Laplace eigenvalue in
`[975 / 4096, 1 / 4)`. -/
def H2 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)), CongruenceSubgroup.IsCongruenceSubgroup Γ →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 975 / 4096 ≤ eigenvalue → eigenvalue < 1 / 4 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → (f z).im = 0) →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∃ z₁ z₂ : ℍ, f (z₁ : ℂ) ≠ f (z₂ : ℂ)) →
    (∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    False

theorem main : H1 → H2 → type_of% @OMA.S_wp_selberg_s_1_4_conjecture.main := by
  intro h1 h2 Γ hΓ f eigenvalue hpos hf_smooth hne0 hinv hint hlap
  by_cases hge : (1 / 4 : ℝ) ≤ eigenvalue
  · exact hge
  · push Not at hge
    obtain ⟨g, hg_smooth, hg_real, hg_ne0, hg_nc, hg_inv, hg_int, hg_lap⟩ :=
      exists_real_eigenfunction hpos hf_smooth hne0 hinv hint hlap
    by_cases hks : eigenvalue < 975 / 4096
    · exact False.elim
        (h1 Γ hΓ g eigenvalue hpos hks hg_smooth hg_real hg_ne0 hg_nc hg_inv hg_int hg_lap)
    · push Not at hks
      exact False.elim
        (h2 Γ hΓ g eigenvalue hks hge hg_smooth hg_real hg_ne0 hg_nc hg_inv hg_int hg_lap)

end OMA.R_wp_selberg_s_1_4_conjecture_R1
