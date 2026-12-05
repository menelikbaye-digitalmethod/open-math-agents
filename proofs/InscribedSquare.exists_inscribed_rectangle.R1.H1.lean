import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_R1

open Real

theorem K (x y : ℝ) : Circle.exp (π * x) = Circle.exp (π * y) ↔ ∃ m : ℤ, x = y + 2 * m :=
  Circle.exp_eq_exp.trans <| exists_congr fun m => ⟨fun h => mul_left_cancel₀ pi_ne_zero (by linear_combination h), fun h => by rw [h]; ring⟩

theorem B (m : ℤ) (h : (-2:ℝ) < m := by linarith) (h' : (m:ℝ) < 2 := by linarith) : (m:ℝ) = -1 ∨ (m:ℝ) = 0 ∨ (m:ℝ) = 1 := by
  norm_cast at *; omega

theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_rectangle_R1.H1 :=
  ⟨fun p => Circle.exp (π * (p.1 + p.2)), fun p => Circle.exp (π * (p.1 - p.2)), by fun_prop, by fun_prop, fun t => ⟨(K _ _).2 ⟨0, by simp⟩, (K _ _).2 ⟨-1, by simp; ring⟩⟩, by
    rintro ⟨_, _, _, _⟩
    simp [K, Subtype.ext_iff]
    refine ⟨fun ⟨m, _⟩ => ?_, by rintro (rfl | rfl); exacts [⟨0, by ring⟩, ⟨1, by ring⟩]⟩
    obtain _ | _ | _ := B m <;> [linarith; (left; linarith); (right; linarith)], by
    rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    simp [K, Subtype.ext_iff] at *
    obtain ⟨⟨m, _⟩, n, _⟩ | ⟨⟨m, _⟩, n, _⟩ := h <;>
    obtain _ | _ | _ := B m <;>
    obtain _ | _ | _ := B n <;>
    (iterate first | (left; split_ands <;> linarith) | right) <;> split_ands <;> linarith⟩
