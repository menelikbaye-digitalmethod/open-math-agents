import OMAStatements.S_mo_389573
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_389573.main := by
 intro H _ _ _ Z _ _ _ μ v
 refine ⟨?_, ?_, ?_, ?_⟩
 · constructor
   · intro h f
     exact h (InnerProductSpace.toDual ℂ H f)
   · intro h ℓ
     obtain ⟨f, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective ℓ
     exact h f
 · intro hv ℓ
   exact (ℓ.continuous.comp hv).measurable
 · intro h f
   exact (h f).norm.pow_const 2
 · intro f hi
   rw [← integral_inner hi f]
   apply integral_congr_ae
   filter_upwards [] with z
   rw [inner_smul_right, ← inner_conj_symm (v z) f]
   exact_mod_cast Complex.conj_mul' (inner ℂ f (v z))
