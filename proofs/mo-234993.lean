import OMAStatements.S_mo_234993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  intro M _
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ _ f
    have : NoZeroDivisors N := IsLeftCancelMulZero.to_noZeroDivisors N
    refine ⟨by simp, by simp, fun x y => ?_⟩
    simp [map_mul, mul_eq_zero]
  · intro P
    constructor
    · rintro ⟨h0, h1, hm⟩
      classical
      refine ⟨{ toFun := fun x => if x ∈ P then 0 else 1
                map_zero' := by simp [h0]
                map_one' := by simp [h1]
                map_mul' := fun x y => ?_ }, fun x => ?_⟩
      · simp only [hm x y]
        by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [hx, hy]
      · by_cases hx : x ∈ P <;> simp [hx]
    · rintro ⟨χ, hχ⟩
      refine ⟨(hχ 0).1 (map_zero χ), fun h => ?_, fun x y => ?_⟩
      · have := (hχ 1).2 h
        simp at this
      · rw [← hχ, ← hχ, ← hχ, map_mul, mul_eq_zero]
  · refine ⟨{p | p.1 = 0}, ⟨rfl, by decide, fun x y => ?_⟩, ⟨(1, 0), (1, 0), (1, 1), ?_⟩⟩
    · simp [mul_eq_zero]
    · decide
