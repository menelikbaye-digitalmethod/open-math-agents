import OMAStatements.S_mo_437044
import Mathlib
namespace OMA.S_mo_437044
private theorem cc {n} (v : V n) : C n (C n v) = v := by funext i; exact star_star _
private theorem cs {n} (z : ℂ) (v : V n) : C n (z • v) = star z • C n v := by funext i; exact map_mul (starRingEnd ℂ) _ _
private theorem promote {n} {g : V n → V n} {x} {L : V n →L[ℝ] V n} (h : HasFDerivAt g L x) (s : ∀ (z : ℂ) v, L (z • v) = z • L v) : DifferentiableAt ℂ g x := by
 let K : V n →L[ℂ] V n := { toFun := L, map_add' := L.map_add, map_smul' := s, cont := L.continuous }
 have hk : HasFDerivAt g K x := by
   rw [hasFDerivAt_iff_isLittleO] at h ⊢
   exact h
 exact hk.differentiableAt
private theorem post {n} (g : V n → V n) (x) : DifferentiableAt ℂ (C n ∘ g) x ↔ Anti g x := by
 constructor
 · intro h
   let D := fderiv ℂ (C n ∘ g) x
   have hd : HasFDerivAt _ D x := h.hasFDerivAt
   refine ⟨(C n).toContinuousLinearMap.comp (D.restrictScalars ℝ), ?_, ?_⟩
   · simpa only [Function.comp_def, cc] using ((C n).hasFDerivAt.comp x (hd.restrictScalars ℝ))
   · intro z v; change C n (D (z • v)) = star z • C n (D v); rw [map_smul, cs]
 · rintro ⟨L,h,s⟩
   apply promote ((C n).hasFDerivAt.comp x h)
   intro z v; change C n (L (z • v)) = z • C n (L v); rw [s, cs, star_star]
private theorem pre {n} (g : V n → V n) (x) : DifferentiableAt ℂ (g ∘ C n) (C n x) ↔ Anti g x := by
 constructor
 · intro h
   let D := fderiv ℂ (g ∘ C n) (C n x)
   have hd : HasFDerivAt _ D (C n x) := h.hasFDerivAt
   refine ⟨(D.restrictScalars ℝ).comp (C n).toContinuousLinearMap, ?_, ?_⟩
   · simpa only [Function.comp_def, cc] using ((hd.restrictScalars ℝ).comp x (C n).hasFDerivAt)
   · intro z v; change D (C n (z • v)) = star z • D (C n v); rw [cs,map_smul]
 · rintro ⟨L,h,s⟩
   have h' : HasFDerivAt g L (C n (C n x)) := by rwa [cc]
   apply promote (h'.comp (C n x) (C n).hasFDerivAt)
   intro z v; change L (C n (z • v)) = z • L (C n v); rw [cs,s,star_star]
end OMA.S_mo_437044
open OMA.S_mo_437044 in
theorem OMA.solution : type_of% @OMA.S_mo_437044.main := by
 intros; simp only [InCharts, post, pre]
