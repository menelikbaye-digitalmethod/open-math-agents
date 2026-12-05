import OMAStatements.S_mo_513057
import Mathlib
open Polynomial OMA.S_mo_513057
private noncomputable def lin'  {k : Type*} [Field k] (u : kˣ) : Pull k := ⟨C (u : k) * X, by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    have h' := congrArg (fun q : k[X] => q.comp (C ((↑u⁻¹ : k)) * X)) h
    simpa [comp_assoc, mul_comp, ← mul_assoc, ← C_mul] using h'
  · intro x y
    simp [mul_add]
  · simp⟩
theorem OMA.solution : type_of% @OMA.S_mo_513057.main := by
  classical
  intro k _ _ p _ _
  rintro ⟨R, h⟩
  letI := R
  let z : Pull k := 0
  have same (a b : Pull k) : a.val = b.val := by
    apply z.property.1
    change a.val.comp z.val = b.val.comp z.val
    rw [← h z a, ← h z b]
    exact congrArg Subtype.val ((zero_mul a).trans (zero_mul b).symm)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have h0 : c ≠ 0 := by intro e; simp [e] at hc
  have h1 : c ≠ 1 := by intro e; simp [e] at hc
  have he := congrArg (fun q : k[X] => q.eval 1) (same (lin' (Units.mk0 c h0)) (lin' (1 : kˣ)))
  exact h1 (by simpa [lin'] using he)
