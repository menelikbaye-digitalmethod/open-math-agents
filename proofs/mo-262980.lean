import OMAStatements.S_mo_262980

/-! On the two points -1 and 1 any function is affine: with F₊ and F₋ the
values of the threshold function at 1 and -1, take u = (F₊ - F₋)/2 and
v = (F₊ + F₋)/2. -/

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  refine ⟨((if 0 ≤ a*1+b then (1:ℝ) else 0) - (if 0 ≤ a*(-1)+b then (1:ℝ) else 0)) / 2,
    ((if 0 ≤ a*1+b then (1:ℝ) else 0) + (if 0 ≤ a*(-1)+b then (1:ℝ) else 0)) / 2, ?_⟩
  rintro x (rfl | rfl)
  · ring
  · ring
