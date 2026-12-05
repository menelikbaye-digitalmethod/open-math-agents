import OMAStatements.S_mo_107992

-- Problem: perturbation of the maximizer of a finite linear program (MathOverflow 107992)
-- Upstream: formal-conjectures statements/mo-107992.lean (declaration OMA.S_mo_107992.main)
-- Credit: @yhay81
-- Counterexample with n = 1, m = 2, y = x: x = (M e, -M e), c = e / 3, d = -e / 3.

namespace OMA.P107992

theorem inner_ss (a b : ℝ) (v : EuclideanSpace ℝ (Fin 1)) (hv : ‖v‖ = 1) :
    inner ℝ (a • v) (b • v) = a * b := by
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hv]
  simp

theorem norm_s (a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) (hv : ‖v‖ = 1) :
    ‖a • v‖ = |a| := by
  rw [norm_smul, hv, Real.norm_eq_abs, mul_one]

end OMA.P107992

open OMA.P107992 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107992.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 1 2 1 1 one_pos one_pos
  set v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with hvdef
  have hv : ‖v‖ = 1 := by rw [hvdef, EuclideanSpace.norm_single, norm_one]
  set M : ℝ := |B| + 1 with hM
  have hMpos : 0 < M := by positivity
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![M • v, (-M) • v]
  have key := hB x x ((1 / 3 : ℝ) • v) ((-(1 / 3) : ℝ) • v) 0 1 ?_ ?_ ?_ ?_
  · have hx : x 0 - x 1 = (2 * M) • v := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← sub_smul]; ring_nf
    rw [hx, norm_s _ _ hv, abs_of_pos (by positivity)] at key
    have := le_abs_self B
    linarith
  · rw [← sub_smul, norm_s _ _ hv]
    norm_num
  · intro j; simp
  · intro j
    fin_cases j <;>
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, inner_ss _ _ _ hv] <;> nlinarith
  · intro j
    fin_cases j <;>
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, inner_ss _ _ _ hv] <;> nlinarith
