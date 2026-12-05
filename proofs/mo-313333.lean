import OMAStatements.S_mo_313333
import Mathlib

open OMA.S_mo_313333

theorem OMA.solution : type_of% @OMA.S_mo_313333.main := by
  intro f₁ f₂ D hD hrep P
  change (∃ (x : V) (y : ℚ) (hx : x ≠ 0), P = point x y hx ∧
    y ^ 2 = f₁ x * f₂ x) ↔ _
  constructor
  · rintro ⟨x, y, hx, rfl, he⟩
    by_cases hy : y = 0
    · subst y
      exact Or.inl ⟨x, hx, rfl, mul_eq_zero.mp (by simpa using he.symm)⟩
    · have hp : f₁ x * f₂ x ≠ 0 := he ▸ pow_ne_zero 2 hy
      have h₁ : f₁ x ≠ 0 := fun h => hp (by rw [h, zero_mul])
      obtain ⟨d, ⟨hd, u, hu, hfu⟩, _⟩ := hrep (f₁ x) h₁
      have hd0 : d ≠ 0 := fun h => hD (h ▸ hd)
      have hdu : d * u ≠ 0 := mul_ne_zero hd0 hu
      let v := y / (d * u)
      have hv : v ≠ 0 := div_ne_zero hy hdu
      have hvy : v * (d * u) = y := div_mul_cancel₀ y hdu
      have hl : d * u * v = y := (mul_comm _ _).trans hvy
      have hs : (d * u ^ 2) * (d * v ^ 2) = (d * u ^ 2) * f₂ x := by
        calc
          _ = (d * u * v) ^ 2 := by ring
          _ = _ := by rw [hl, he, hfu]
      have hfv : f₂ x = d * v ^ 2 :=
        (mul_left_cancel₀ (mul_ne_zero hd0 (pow_ne_zero 2 hu)) hs).symm
      exact Or.inr ⟨d, x, u, v, hx, hd, hu, hv, hfu, hfv, by rw [hl]⟩
  · rintro (⟨x, hx, rfl, h₁ | h₂⟩ | ⟨d, x, u, v, hx, _, _, _, h₁, h₂, rfl⟩)
    · exact ⟨x, 0, hx, rfl, by simp [h₁]⟩
    · exact ⟨x, 0, hx, rfl, by simp [h₂]⟩
    · exact ⟨x, d * u * v, hx, rfl, by rw [h₁, h₂]; ring⟩
