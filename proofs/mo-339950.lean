import OMAStatements.S_mo_339950

open OMA.S_mo_339950

private theorem binary_iff (D : Type*) [DivisionRing D] :
    SumsAreSquares D ↔ ∀ a b : D, ∃ c : D, a ^ 2 + b ^ 2 = c ^ 2 := by
  constructor
  · intro h a b
    simpa using h [a, b]
  · intro h l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := ih
      simpa [hb] using h a b

theorem OMA.solution : type_of% @OMA.S_mo_339950.main := by
  constructor
  · intro K inst
    rw [binary_iff]
    constructor
    · intro h x
      simpa using h 1 x
    · intro h a b
      by_cases ha : a = 0
      · exact ⟨b, by simp [ha]⟩
      obtain ⟨y, hy⟩ := h (b / a)
      refine ⟨a*y, ?_⟩
      field_simp [ha] at hy
      simpa [mul_pow] using hy
  · intro D inst
    rw [binary_iff]
    constructor
    · intro h a ha x
      obtain ⟨z, hz⟩ := h a (x*a)
      refine ⟨z*a⁻¹, ?_⟩
      have he := congrArg (fun w : D => w*a⁻¹) hz
      simpa [pow_two, add_mul, mul_assoc, ha] using he
    · intro h a b
      by_cases ha : a = 0
      · exact ⟨b, by simp [ha]⟩
      obtain ⟨y, hy⟩ := h a ha (b*a⁻¹)
      refine ⟨y*a, ?_⟩
      have he := congrArg (fun w : D => w*a) hy
      simpa [pow_two, add_mul, mul_assoc, ha] using he
