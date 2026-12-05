import FormalConjectures.Paper.KaplanskyUInvariant

/-! Following the diagonal extension in jacklarmer’s proof, the norm identity first forces
the last two coordinates to vanish, then anisotropy handles the first pair. -/

open QuadraticMap QuadraticForm

theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.not_three := by
  rintro ⟨F, _, _, hmax, hub⟩
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmax
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  have diag := Q.equivalent_weightedSumSquares
  rw [Module.finrank_fin_fun] at diag
  obtain ⟨w, ⟨e⟩⟩ := diag
  set a := w 0; set b := w 1; set c := w 2
  have h3 (x y z : F) (hxyz : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
      x = 0 ∧ y = 0 ∧ z = 0 := by
    let v := ![x, y, z]
    have hv := hQ (e.symm v) (by
      rw [← e.map_app]
      simp [v, Fin.sum_univ_three]
      linear_combination hxyz)
    simpa [v, funext_iff, Fin.forall_fin_succ] using congrArg e hv
  have ha : a ≠ 0 := fun h => one_ne_zero (h3 1 0 0 (by simp [h])).1
  suffices 4 ∈ anisotropicDims F by have := hub this; omega
  exact mem_anisotropicDims_iff.mpr ⟨weightedSumSquares F ![a, b, c, a * b * c], fun v hv => by
    simp [Fin.sum_univ_four] at hv
    let d := v 2 ^ 2 + a * b * v 3 ^ 2
    have hd := (h3 (v 0 * v 2 + b * v 1 * v 3) (a * v 0 * v 3 - v 1 * v 2) d
      (by linear_combination (norm := (dsimp [d]; ring)) d * hv)).2.2
    obtain ⟨hz, hw, -⟩ := h3 (v 2) (a * v 3) 0 (by linear_combination (norm := (dsimp [d]; ring)) a * hd)
    have hw' := (mul_eq_zero.mp hw).resolve_left ha
    obtain ⟨hx, hy, -⟩ := h3 (v 0) (v 1) 0 (by simpa [hz, hw', pow_two, mul_assoc] using hv)
    ext i; fin_cases i <;> assumption⟩
