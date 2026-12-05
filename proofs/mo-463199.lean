import OMAStatements.S_mo_463199
import Mathlib
open MeasureTheory Set Filter OMA.S_mo_463199

theorem OMA.solution : type_of% @OMA.S_mo_463199.main := by
  intro M _ vol _ test D L σ law brown _ hf uniq
  constructor
  · intro h t ht f htest
    have hd := hf f htest t ht
    rw [h t ht, brown f htest, mul_zero, add_zero] at hd
    have hc : HasDerivWithinAt (fun s : ℝ => ∫ x, f x ∂law s) 0 (Ici 0) t := by
      apply (hasDerivWithinAt_const t (Ici 0) (∫ x, f x ∂vol)).congr
      · intro s hs
        rw [h s hs]
      · rw [h t ht]
    have he := hd.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)
    have hec := hc.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)
    rw [hec] at he
    linarith
  · intro h t ht
    symm
    apply uniq (fun _ => vol) (fun _ _ => inferInstance) rfl _ t ht
    intro f htest s hs
    rw [h s hs f htest, brown f htest]
    simpa using (hasDerivWithinAt_const s (Ici 0) (∫ x, f x ∂vol))
