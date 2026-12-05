import FormalConjectures.Wikipedia.SquarePacking

/-!
# Shorter proof of `SquarePacking.three_square_packing_in_circle_bound`
-/

open SquarePacking

theorem OMA.solution : type_of% @SquarePacking.three_square_packing_in_circle_bound := by
  let f := ![!₂[(-1 : ℝ), -13/16], !₂[0, -13/16], !₂[-1/2, 3/16]]
  refine ⟨⟨fun i => .addRight (f i), fun i j h => Set.disjoint_left.mpr ?_, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have h0 := congrArg (· 0) e
    have h1 := congrArg (· 1) e
    fin_cases i <;> fin_cases j <;> simp [f, UnitSquare, Square] at ha hb h0 h1 h <;> linarith
  · rintro i _ ⟨a, ha, rfl⟩
    fin_cases i <;> simp [f, UnitSquare, Square, SquarePacking.Circle, div_pow, mul_pow] at ha ⊢
      <;> nlinarith
