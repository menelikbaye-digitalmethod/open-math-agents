import OMAStatements.S_mo_55789

/-- Both hitting distributions solve the same three-site Dirichlet problem. -/
private theorem weights (a b c l r : ℚ)
    (ha : a = (b+l)/2) (hb : b = (c+a)/2) (hc : c = (r+b)/2) :
    2/3*a + 1/3*b = 2/3*l + 1/3*r := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_55789.main := by
  intro h g hb ha gb ga μ ν m0 m1 m4 m3
  constructor
  · intro y hy
    rw [Finset.sum_pair (by decide : (0 : ZMod 5) ≠ 1), m0, m1,
      weights (h 0 y) (h 1 y) (h 2 y) (h 4 y) (h 3 y)
        (ha y 0 (by decide)) (ha y 1 (by decide)) (ha y 2 (by decide)),
      hb y 4 (by decide), hb y 3 (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num [m3,m4] <;> decide
  · intro y hy
    have flip {x y u : ℚ} (h : x = (y+u)/2) : x = (u+y)/2 := by rwa [add_comm]
    have eq := weights (g 4 y) (g 3 y) (g 2 y) (g 0 y) (g 1 y)
      (flip (ga y 4 (by decide))) (flip (ga y 3 (by decide))) (flip (ga y 2 (by decide)))
    rw [Finset.sum_pair (by decide : (3 : ZMod 5) ≠ 4),m3,m4,add_comm,eq,
      gb y 0 (by decide),gb y 1 (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num [m0,m1] <;> decide
