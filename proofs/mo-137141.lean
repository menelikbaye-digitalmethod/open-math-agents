import OMAStatements.S_mo_137141
import Mathlib

namespace OMA.P_mo_137141

open OMA.S_mo_137141 Filter Topology

noncomputable def Lmap : Plane →L[ℂ] Plane :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ + ContinuousLinearMap.fst ℂ ℂ ℂ)

lemma Lmap_apply (p : Plane) : Lmap p = (p.1, p.2 + p.1) := rfl

lemma dy_shear (f : Plane → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ) (p : Plane) :
    dy (shear f) p = dy f (p.1, p.2 + p.1) := by
  have hs : shear f = f ∘ Lmap := by
    funext q
    simp [shear, Lmap_apply]
  have hd : DifferentiableAt ℂ f (Lmap p) := (hf (Lmap p) (Set.mem_univ _)).differentiableAt
  have h := (hd.hasFDerivAt.comp p Lmap.hasFDerivAt).fderiv
  unfold dy
  rw [hs, h]
  simp [Lmap_apply]

end OMA.P_mo_137141

open OMA.S_mo_137141 OMA.P_mo_137141 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_137141.main := by
  intro f hf h0 hx hy hxx hxy hyy B D hB hD k hlower
  have hD' : ∀ᶠ x in 𝓝 (0:ℂ), dy f (x, D x + x) = 0 := by
    filter_upwards [hD.2.2] with x hx'
    rw [dy_shear f hf] at hx'
    exact hx'
  have hcd : ContDiff ℂ 2 f := hf.contDiff
  have hcd1 : ContDiff ℂ 1 (dy f) := by
    show ContDiff ℂ 1 (fun p => fderiv ℂ f p (0, 1))
    exact (hcd.fderiv_right one_add_one_eq_two.le).clm_apply contDiff_const
  have hstrict := hcd1.hasStrictFDerivAt (x := (0:Plane)) one_ne_zero
  have hcpos : 0 < ‖dy (dy f) 0‖ := norm_pos_iff.mpr hyy
  have hev := hstrict.isLittleO.def (half_pos hcpos)
  have hval : ((((0:ℂ), B 0) : Plane), (((0:ℂ), D 0 + 0) : Plane))
      = ((0:Plane), (0:Plane)) := by
    rw [hB.2.1, hD.2.1]
    simp
  have hcont : ContinuousAt
      (fun x : ℂ => (((x, B x) : Plane), ((x, D x + x) : Plane))) 0 :=
    (continuousAt_id.prodMk hB.1.continuousAt).prodMk
      (continuousAt_id.prodMk (hD.1.continuousAt.add continuousAt_id))
  have ht : Tendsto (fun x : ℂ => (((x, B x) : Plane), ((x, D x + x) : Plane)))
      (𝓝 0) (𝓝 ((0:Plane), (0:Plane))) := by
    rw [← hval]
    exact hcont
  have hev2 := ht.eventually hev
  have heq : ∀ᶠ x in 𝓝 (0:ℂ), B x = D x + x := by
    filter_upwards [hev2, hB.2.2, hD'] with x h1 h2 h3
    simp only [h2, h3, Prod.mk_sub_mk, sub_self, zero_sub, norm_neg] at h1
    have e1 : (((0:ℂ), B x - (D x + x)) : Plane) = (B x - (D x + x)) • (((0:ℂ), (1:ℂ)) : Plane) := by
      simp
    have e2 : ‖(((0:ℂ), B x - (D x + x)) : Plane)‖ = ‖B x - (D x + x)‖ := by
      simp [Prod.norm_def]
    rw [e2, e1, map_smul, norm_smul] at h1
    have h4 : ‖B x - (D x + x)‖ * ‖dy (dy f) 0‖
        ≤ ‖dy (dy f) 0‖ / 2 * ‖B x - (D x + x)‖ := h1
    have h5 : ‖B x - (D x + x)‖ ≤ 0 := by
      by_contra hh
      push_neg at hh
      have := mul_pos hh hcpos
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h5)
  unfold coeff
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [heq] with x hx'
  show f (x, B x) = f (x, D x + x)
  rw [hx']
