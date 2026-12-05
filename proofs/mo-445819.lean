import OMAStatements.S_mo_445819

open OMA.S_mo_445819

-- Counterexample n = N = 0 with a constant unit map: on the line E 1 a vector orthogonal
-- to a unit vector is zero, so no unit v is orthogonal to x. Everything is read off coordinate 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445819.main) := fun h => by
  have e {x y : E 1} (h : x 0 = y 0) : x = y := by ext i; convert h
  have s {x : E 1} (h : dist x 0 = 1) : x 0 ^ 2 = 1 := by simpa [EuclideanSpace.norm_eq] using h
  have L {x v : E 1} (a : dist x 0 = 1) (h : inner ℝ x v = 0) : v = 0 := e (by
    have := s a; simp [PiLp.inner_apply] at h; cases h <;> simp_all)
  obtain ⟨x, a, v, b, c, _⟩ := h 0 0 (fun _ => .single 0 1) ⟨contDiff_const, fun _ _ => ⟨by simp, rfl⟩,
    fun _ a _ b _ => (sq_eq_sq_iff_eq_or_eq_neg.1 ((s b).trans (s a).symm)).imp e e, fun _ a _ b _ => L a b⟩
  simp [L a c] at b
