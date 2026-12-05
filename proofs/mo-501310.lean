import OMAStatements.S_mo_501310
import Mathlib
open OMA.S_mo_501310
theorem OMA.solution : type_of% @OMA.S_mo_501310.main := by
  intro ℓ h
  letI : Fact ℓ.Prime := ⟨h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    unfold d
    exact?
  · intro p q
    constructor
    · intro hz
      unfold d at hz
      have he : (p.val : ℚ) - q.val = 0 := by exact?
      apply Subtype.ext
      exact_mod_cast sub_eq_zero.mp he
    · rintro rfl
      simp [d, padicNorm.zero]
  · intro p q
    unfold d
    rw [← padicNorm.neg, neg_sub]
  · intro p q r
    unfold d
    convert padicNorm.nonarchimedean (p := ℓ) (q := (p.val : ℚ) - q.val) (r := (q.val : ℚ) - r.val) using 1 <;> ring_nf
