import OMAStatements.S_mo_510553
import Mathlib
open OMA.S_mo_510553

theorem OMA.solution : type_of% @OMA.S_mo_510553.main := by
  intro n m C
  constructor
  · rintro ⟨b, hb⟩
    let x : Fin n → ℝ := fun i => if b i then 1 else 0
    have hv (l : Lit n) (h : holds b l) : val x l = 1 := by
      change b l.1 = l.2 at h
      cases hs : l.2 <;> simp [val, x, hs, h.trans hs]
    refine ⟨x, fun j => (1 - val x (C j).1) * (1 - val x (C j).2.1), ?_, ?_⟩
    · intro i
      cases h : b i <;> simp [x, h]
    · intro j
      refine ⟨rfl, ?_⟩
      rcases hb j with h | h | h <;> simp [hv _ h]
  · rintro ⟨x, y, hx, hy⟩
    let b : Fin n → Bool := fun i => decide (x i = 1)
    have hv (l : Lit n) (h : val x l = 1) : holds b l := by
      change b l.1 = l.2
      cases hs : l.2
      · have hi : x l.1 = 0 := by simp [val, hs] at h; linarith
        simp [b, hi]
      · have hi : x l.1 = 1 := by simpa [val, hs] using h
        simp [b, hi]
    refine ⟨b, fun j => ?_⟩
    obtain ⟨h₁, h₂⟩ := hy j
    rw [h₁] at h₂
    rcases mul_eq_zero.mp h₂ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (hv _ (by linarith))
      · exact Or.inr (Or.inl (hv _ (by linarith)))
    · exact Or.inr (Or.inr (hv _ (by linarith)))
