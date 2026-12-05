import OMAStatements.S_mo_509018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509018.main := by
  intro g hg hnonneg
  let X := {p : ℝ × ℝ × ℝ // p.1 * p.2.1 = g p.2.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1}
  let D : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + 4 * g q.2
  let r : ℝ × ℝ → ℝ := fun q => Real.sqrt (D q)
  have hD : Continuous D := by
    dsimp [D]
    fun_prop
  have hr : Continuous r := by
    dsimp [r]
    fun_prop
  have hge (q : ℝ × ℝ) : |q.1| ≤ r q := by
    dsimp [r, D]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [hnonneg q.2]
  let fi : ℝ × ℝ → X := fun q =>
    ⟨((r q + q.1) / 2, ((r q - q.1) / 2, q.2)), by
      have hsq : (r q) ^ 2 = q.1 ^ 2 + 4 * g q.2 := by
        dsimp [r, D]
        rw [Real.sq_sqrt]
        nlinarith [sq_nonneg q.1, hnonneg q.2]
      change (r q + q.1) / 2 * ((r q - q.1) / 2) = g q.2 ∧
        0 ≤ (r q + q.1) / 2 ∧ 0 ≤ (r q - q.1) / 2
      exact ⟨by nlinarith, by linarith [hge q, neg_le_abs q.1],
        by linarith [hge q, le_abs_self q.1]⟩⟩
  have hfi : Continuous fi := by
    dsimp only [fi]
    fun_prop
  let ff : X → ℝ × ℝ := fun p => (p.1.1 - p.1.2.1, p.1.2.2)
  have hff : Continuous ff := by
    dsimp [ff]
    fun_prop
  let e : X ≃ ℝ × ℝ :=
    { toFun := ff
      invFun := fi
      left_inv := by
        intro p
        have hp := p.property
        have hs : r (ff p) = p.1.1 + p.1.2.1 := by
          dsimp [r, D, ff]
          rw [show (p.1.1 - p.1.2.1) ^ 2 + 4 * g p.1.2.2 =
              (p.1.1 + p.1.2.1) ^ 2 by nlinarith [hp.1]]
          exact Real.sqrt_sq (by linarith [hp.2.1, hp.2.2])
        apply Subtype.ext
        apply Prod.ext
        · change (r (ff p) + (p.1.1 - p.1.2.1)) / 2 = p.1.1
          rw [hs]
          ring
        · apply Prod.ext
          · change (r (ff p) - (p.1.1 - p.1.2.1)) / 2 = p.1.2.1
            rw [hs]
            ring
          · rfl
      right_inv := by
        intro q
        apply Prod.ext
        · change (r q + q.1) / 2 - (r q - q.1) / 2 = q.1
          ring
        · rfl }
  let H : X ≃ₜ ℝ × ℝ :=
    { toEquiv := e
      continuous_toFun := hff
      continuous_invFun := hfi }
  refine ⟨H, ?_⟩
  intro p
  rfl
