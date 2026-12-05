import OMAStatements.S_mo_145028

/- x(x-y) + y(y-x) = (x-y)^2 ≥ 0; the two max values by norm_num; and x - y = 2x, y - x = 2y give y = -x, so with x, y ≥ 0 both are 0. -/

theorem OMA.solution : type_of% @OMA.S_mo_145028.main := by
  refine ⟨fun x y => by nlinarith [sq_nonneg (x - y)], ⟨by norm_num, by norm_num⟩, ?_⟩
  intro x y hx hy h1 h2
  constructor <;> linarith
