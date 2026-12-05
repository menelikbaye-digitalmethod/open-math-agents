import OMAReductions.R_mo_410413_R1
import Mathlib

namespace Mo410413H2

open OMA.S_mo_410413 Set
open scoped Topology

theorem recover_positiveSecond (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ)
    (clk : clock J w e) (g v : ℝ → ℝ)
    (hv : ∀ t ∈ J, HasDerivAt g (w t * v t) t ∧ ∃ a : ℝ, 0 < a ∧ HasDerivAt v a t)
    (s : ℝ) (hs : s ∈ ray) :
    positiveSecond (g ∘ e.symm) s := by
  have hsrc : e.source = J := clk.1
  have htgt : e.target = ray := clk.2.1
  have hderiv_e : ∀ t ∈ J, 0 < w t ∧ HasDerivAt e (w t) t := clk.2.2.2.1
  have hsymm_deriv : ∀ y ∈ ray, HasDerivAt e.symm (w (e.symm y))⁻¹ y := by
    intro y hy
    have hyt : y ∈ e.target := by rwa [htgt]
    have hts : e.symm y ∈ J := by rw [← hsrc]; exact e.map_target hyt
    obtain ⟨hwpos, hde⟩ := hderiv_e (e.symm y) hts
    have hcont : ContinuousAt e.symm y := e.symm.continuousAt (by simpa using hyt)
    have hinv : ∀ᶠ z in 𝓝 y, e (e.symm z) = z := by
      filter_upwards [e.open_target.mem_nhds hyt] with z hz
      exact e.right_inv hz
    have hde' : HasDerivAt e (w (e.symm y)) (e.symm y) := hde
    have hleft : HasDerivAt e.symm (w (e.symm y))⁻¹ y :=
      HasDerivAt.of_local_left_inverse hcont hde' (ne_of_gt hwpos) hinv
    exact hleft
  have hg_comp : ∀ y ∈ ray, HasDerivAt (g ∘ e.symm) (v (e.symm y)) y := by
    intro y hy
    have hyt : y ∈ e.target := by rwa [htgt]
    have hts : e.symm y ∈ J := by rw [← hsrc]; exact e.map_target hyt
    obtain ⟨hwpos, _⟩ := hderiv_e (e.symm y) hts
    obtain ⟨hg, _⟩ := hv (e.symm y) hts
    have h1 := hg.comp y (hsymm_deriv y hy)
    have hval : w (e.symm y) * v (e.symm y) * (w (e.symm y))⁻¹ = v (e.symm y) := by
      have hwne : w (e.symm y) ≠ 0 := ne_of_gt hwpos
      field_simp
    rwa [hval] at h1
  have hst : s ∈ e.target := by rwa [htgt]
  have hts : e.symm s ∈ J := by rw [← hsrc]; exact e.map_target hst
  obtain ⟨hwpos, _⟩ := hderiv_e (e.symm s) hts
  obtain ⟨_, a, hapos, hva⟩ := hv (e.symm s) hts
  have hfg : deriv (g ∘ e.symm) =ᶠ[𝓝 s] (v ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hst] with y hy
    have hyr : y ∈ ray := by rwa [← htgt]
    exact (hg_comp y hyr).deriv
  have hd2 : HasDerivAt (deriv (g ∘ e.symm)) (a * (w (e.symm s))⁻¹) s :=
    (hva.comp s (hsymm_deriv s hs)).congr_of_eventuallyEq hfg
  exact ⟨v (e.symm s), a * (w (e.symm s))⁻¹, hg_comp s hs, hd2,
    mul_pos hapos (inv_pos.mpr hwpos)⟩

end Mo410413H2

theorem OMA.solution : OMA.R_mo_410413_R1.H2 :=
  Mo410413H2.recover_positiveSecond
