import OMAStatements.S_mo_400626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_400626.main := by
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hu : u ≠ 1 := by decide
  have huu : u * u = 1 := by decide
  have cases₂ (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = u := by
    fin_cases a
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  let s : Multiplicative (ZMod 2) → ℂˣ := fun g => if g = 1 then 1 else -1
  let σ : Multiplicative (ZMod 2) →* ℂˣ :=
    { toFun := s
      map_one' := by simp [s]
      map_mul' := by
        intro a b
        rcases cases₂ a with rfl | rfl
        · simp [s]
        · rcases cases₂ b with rfl | rfl <;> simp [s, hu, huu] }
  refine ⟨1, σ, ?_, ?_⟩
  · intro g
    change ‖(1 : ℂ)‖ = 1 ∧ ‖(s g : ℂ)‖ = 1
    by_cases h : g = 1 <;> simp [s, h]
  · rintro ⟨f, hf⟩
    have he := hf u 1
    change f ((1 : ℂ) * 1) = (s u : ℂ) * f 1 at he
    simp [s, hu] at he
    have hz : f 1 = 0 := by linear_combination he / 2
    exact one_ne_zero (f.injective (hz.trans (map_zero f).symm))
