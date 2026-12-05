import OMAStatements.S_mo_402419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro h a
    have h1 := h (SemidirectProduct.inl a) (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    have h2 := congrArg SemidirectProduct.left h1
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inl, SemidirectProduct.right_inr, map_one, mul_one,
      one_mul] at h2
    rw [hφ] at h2
    have h3 : a = a⁻¹ := by simpa using h2
    calc a * a = a * a⁻¹ := by rw [← h3]
      _ = 1 := mul_inv_cancel a
  · intro h
    have hinv : ∀ a : A, a⁻¹ = a := fun a => (eq_inv_of_mul_eq_one_left (h a)).symm
    have hact : ∀ (g : Multiplicative (ZMod 2)) (a : A), φ g a = a := by
      intro g a
      have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
        have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases this (Multiplicative.toAdd g) with h0 | h0
        · left; exact h0
        · right; exact h0
      rcases hg with rfl | rfl
      · simp
      · rw [hφ]; exact hinv a
    intro x y
    ext
    · simp only [SemidirectProduct.mul_left, hact]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right]
      rw [mul_comm]
