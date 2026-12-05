import OMAStatements.S_mo_320049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hinv h2
  have h2' : ∀ a b : R, a + a = b + b → a = b := fun a b h => h2 h
  constructor
  · rintro ⟨hfix, hanti⟩ x y
    have hX : τ (x + τ x) = x + τ x := by rw [map_add, hinv, add_comm]
    have hY : τ (y + τ y) = y + τ y := by rw [map_add, hinv, add_comm]
    have hp : τ (x - τ x) = -(x - τ x) := by rw [map_sub, hinv]; abel
    have hq : τ (y - τ y) = -(y - τ y) := by rw [map_sub, hinv]; abel
    have gen : ∀ X p Y q : R, X * Y = Y * X → X * q = q * X → Y * p = p * Y →
        p * q = -(q * p) → (X + p) * (Y + q) - (Y + q) * (X + p) = p * q + p * q := by
      intro X p Y q g1 g2 g3 g4
      simp only [add_mul, mul_add]
      rw [g1, g2, g3, g4]
      abel
    have key := gen _ _ _ _ (hfix _ (y + τ y) hX) (hfix _ (y - τ y) hX)
      (hfix _ (x - τ x) hY) (hanti _ _ hp hq)
    have hx2 : (x + τ x) + (x - τ x) = x + x := by abel
    have hy2 : (y + τ y) + (y - τ y) = y + y := by abel
    rw [hx2, hy2] at key
    apply h2'
    rw [← key]
    simp only [add_mul, mul_add]
    abel
  · intro h
    constructor
    · intro x y hx
      have := h x y
      rw [hx, sub_self, zero_mul] at this
      have : (x * y - y * x) = 0 := h2' _ _ (by rw [this, add_zero])
      exact sub_eq_zero.mp this
    · intro x y hx hy
      have hh := h x y
      rw [hx, hy, sub_neg_eq_add, sub_neg_eq_add] at hh
      simp only [add_mul, mul_add] at hh
      have e : (x * y + y * x) + (x * y + y * x) = 0 + 0 := by
        have : (x * y + y * x) + (x * y + y * x) =
            (x * y + x * y + (x * y + x * y)) - (x * y - y * x + (x * y - y * x)) := by abel
        rw [this, hh, sub_self, add_zero]
      exact eq_neg_of_add_eq_zero_left (h2' _ _ e)

