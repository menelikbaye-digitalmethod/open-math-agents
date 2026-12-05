import OMAStatements.S_mo_298447
import Mathlib
open OMA.S_mo_298447

theorem OMA.solution : type_of% @OMA.S_mo_298447.main := by
  intro k V _ _ _
  constructor
  · intro A
    refine ⟨⟨⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
    all_goals first | (intros; rfl) | skip
    intro B
    simp [Preserves]
  · intro f
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    let d := (f t).1
    have h := (f t).2.1 1 1
    change d (1 * 1) = d 1 * 1 + 1 * d 1 at h
    simp only [one_mul,mul_one] at h
    have h1 : d 1 = 0 := by linarith
    apply LinearMap.ext
    intro q
    change d q = 0
    simpa [smul_eq_mul,h1] using d.map_smul q (1 : ℚ)
