import OMAStatements.S_mo_311755

open OMA.S_mo_311755

theorem OMA.solution : type_of% @OMA.S_mo_311755.main := by
  intro m n α β _ _ z₀
  let E := (Fin m → ℝ) × (Fin n → ℝ)
  let u (z : E) := dotProduct α z.1
  let v (z : E) := -dotProduct β z.2
  let c := u z₀ - 1
  let a := max c 0
  let b := a - c
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := sub_nonneg.mpr (le_max_left _ _)
  let w (z : E) := u z - u z₀ + v z
  let g (z : E) := Real.exp (w z) + a * Real.exp (v z) -
      b * Real.exp (v z₀) * (1 + v z - v z₀)
  refine ⟨g, ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ h k hh hk hhk
    let z := h • x + k • y
    have hu : u z = h*u x + k*u y := by
      simp [z, u, dotProduct_add, dotProduct_smul]
    have hv : v z = h*v x + k*v y := by
      simp [z, v, dotProduct_add, dotProduct_smul]
      <;> ring
    have hw : w z = h*w x + k*w y := by
      dsimp only [w]
      rw [hu, hv]
      linear_combination u z₀ * hhk
    have jensen (p q : ℝ) : Real.exp (h*p+k*q) ≤ h*Real.exp p+k*Real.exp q :=
      convexOn_exp.2 (Set.mem_univ p) (Set.mem_univ q) hh hk hhk
    change g z ≤ h*g x + k*g y
    dsimp only [g]
    rw [hw, hv]
    have hl : 1 + (h*v x+k*v y) - v z₀ =
        h*(1 + v x-v z₀)+k*(1+v y-v z₀) := by
      linear_combination (v z₀ - 1) * hhk
    rw [hl]
    linarith only [jensen (w x) (w y), mul_le_mul_of_nonneg_left (jensen (v x) (v y)) ha]
  · intro z
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u z - u z₀))
      (Real.exp_pos (v z)).le
    have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v z - v z₀))
      (Real.exp_pos (v z₀)).le
    rw [← Real.exp_add, sub_add_cancel] at h₂
    change u z * Real.exp (v z) ≤ g z
    dsimp only [g, w]
    rw [Real.exp_add]
    have hc : a - b = u z₀ - 1 := by dsimp [b, c]; ring
    linear_combination h₁ + b * h₂ - Real.exp (v z) * hc
  · change g z₀ = u z₀ * Real.exp (v z₀)
    simp only [g, w, sub_self, zero_add]
    dsimp only [b, c]
    ring
