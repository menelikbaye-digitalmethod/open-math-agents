import OMAStatements.S_mo_286677
import Mathlib
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_286677.main := by
  intro L _ _ br b h hb
  have sk : ∀ x y z, ⟪b x y, z⟫_ℝ = -⟪b x z, y⟫_ℝ := by
    intro x y z
    have := h x y z
    have := real_inner_comm y (b x z)
    linarith
  have key : ∀ x y z, ⟪br x y, z⟫_ℝ + ⟪y, br x z⟫_ℝ = -⟪b y x, z⟫_ℝ - ⟪b z x, y⟫_ℝ := by
    intro x y z
    rw [← hb, ← hb, inner_sub_left, inner_sub_right]
    have := sk x y z
    have := real_inner_comm y (b x z)
    have := real_inner_comm y (b z x)
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h0 x y z
    rw [key]
    have hp : ∀ x y z, ⟪b x y, z⟫_ℝ + ⟪b y x, z⟫_ℝ = 0 := by
      intro x y z
      have := h0 (x + y)
      simp [h0] at this
      rw [← inner_add_left, this, inner_zero_left]
    linarith [hp y x z, hp z x y, sk x y z, sk x z y]
  · intro hc x
    have := hc x x (b x x)
    rw [key] at this
    have h5 := h (b x x) x x
    have h6 := real_inner_comm x (b (b x x) x)
    have h7 := sk x x (b x x)
    have e : ⟪b x x, b x x⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.mp e
  · intro h0 x y
    rw [← hb, h0, h0, sub_zero]
  · intro hc x y
    have sym : ∀ x y z, ⟪b x y, z⟫_ℝ = ⟪b y x, z⟫_ℝ := fun x y z => by
      have := hb x y; rw [hc] at this; rw [sub_eq_zero.mp this]
    have e : ⟪b x y, b x y⟫_ℝ = 0 := by
      have := sym x y (b x y)
      linarith [sym x y (b x y), sk y x (b x y), sym y (b x y) x, sk (b x y) y x, sym (b x y) x y, sk x (b x y) y, sk x y (b x y)]
    exact inner_self_eq_zero.mp e
