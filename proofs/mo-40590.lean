import OMAStatements.S_mo_40590
import Mathlib

-- Credit: argument from the comments on https://mathoverflow.net/questions/40590
-- (Jeff Schenker's Jordan-block counterexample). Take X = ℂ × ℂ with the sup norm and
-- K(x,y) = (y,0). Then K² = 0, spec K = {0}, so d(-1, spec K) = 1,
-- but (I+K)⁻¹(x,y) = (x-y,y) has norm 2.

namespace MO40590

noncomputable def Kc : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma Kc_apply (v : ℂ × ℂ) : Kc v = (v.2, 0) := by
  simp [Kc]

lemma Kc_compact : IsCompactOperator Kc := by
  have hb : Bornology.IsBounded (Kc '' Metric.ball (0 : ℂ × ℂ) 1) :=
    Kc.lipschitz.isBounded_image Metric.isBounded_ball
  refine ⟨closure (Kc '' Metric.ball (0 : ℂ × ℂ) 1), hb.isCompact_closure, ?_⟩
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ one_pos)
    (fun x hx => subset_closure ⟨x, hx, rfl⟩)

lemma Kc_inj : Function.Injective (ContinuousLinearMap.id ℂ (ℂ × ℂ) + Kc) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [Kc_apply] at h1 h2
  exact Prod.ext (by linear_combination h1 - h2) h2

lemma spec_sub : spectrum ℂ Kc ⊆ {0} := by
  intro z hz
  by_contra hne
  have hz0 : z ≠ 0 := by simpa using hne
  apply (spectrum.mem_iff.mp hz)
  rw [isUnit_iff_exists]
  refine ⟨(z ^ 2)⁻¹ • (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z + Kc), ?_, ?_⟩ <;>
  · ext v <;> simp [Kc_apply, Algebra.algebraMap_eq_smul_one] <;>
      (try field_simp) <;> (try ring)

end MO40590

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40590.main) := by
  intro h
  obtain ⟨L, hL1, hL2, hn⟩ := h (ℂ × ℂ) MO40590.Kc MO40590.Kc_compact MO40590.Kc_inj
  have hLv : ∀ v : ℂ × ℂ, L v = (v.1 - v.2, v.2) := by
    intro v
    have e : (ContinuousLinearMap.id ℂ (ℂ × ℂ) + MO40590.Kc) (v.1 - v.2, v.2) = v := by
      refine Prod.ext ?_ ?_ <;> simp [MO40590.Kc_apply]
    have := DFunLike.congr_fun hL1 (v.1 - v.2, v.2)
    rw [ContinuousLinearMap.comp_apply, e] at this
    simpa using this
  have e2 : ‖L ((1 : ℂ), (-1 : ℂ))‖ = 2 := by
    rw [hLv]
    simp [Prod.norm_def]
    norm_num
  have e3 : ‖((1 : ℂ), (-1 : ℂ))‖ = 1 := by
    simp [Prod.norm_def]
  have h1 : ‖L ((1 : ℂ), (-1 : ℂ))‖ ≤ ‖L‖ * ‖((1 : ℂ), (-1 : ℂ))‖ := L.le_opNorm _
  rw [e2, e3] at h1
  have hne : (spectrum ℂ MO40590.Kc).Nonempty := spectrum.nonempty _
  have hspec : spectrum ℂ MO40590.Kc = {0} :=
    Set.Subset.antisymm MO40590.spec_sub (by
      obtain ⟨z, hz⟩ := hne
      have : z = 0 := MO40590.spec_sub hz
      subst this
      simpa using hz)
  rw [hspec, Metric.infDist_singleton] at hn
  norm_num at hn
  linarith
