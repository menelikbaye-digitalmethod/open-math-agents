import OMAStatements.S_mo_331428
import Mathlib

open OMA.S_mo_331428

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331428.main) := by
  intro h
  obtain ⟨α, β, γ, M₁, N₁, M₂, N₂, hdet, hid⟩ := h 1 0 0 (-1) 0 one_ne_zero
  have hc (t : ℝ) (ht : γ * t + 1 ≠ 0) : (α * t + β) ^ 3 * ((α - γ) * t + (β - 1)) = (M₁ + N₁ * t ^ 2) * (M₂ + N₂ * t ^ 2) := by
    let x := (α * t + β) / (γ * t + 1)
    have hmul : x * (γ * t + 1) = α * t + β := div_mul_cancel₀ _ ht
    have hx : x ^ 2 * (x ^ 2 - x) = (M₁ + N₁ * t ^ 2) * (M₂ + N₂ * t ^ 2) / (γ * t + 1) ^ 4 := by simpa [x, sub_eq_add_neg] using hid t ht
    rw [show (α * t + β) ^ 3 * ((α - γ) * t + (β - 1)) = (α * t + β) ^ 3 * ((α * t + β) - (γ * t + 1)) by ring,
      show (α * t + β) ^ 3 * ((α * t + β) - (γ * t + 1)) = x ^ 2 * (x ^ 2 - x) * (γ * t + 1) ^ 4 by rw [← hmul]; ring,
      hx, div_mul_cancel₀ _ (pow_ne_zero _ ht)]
  let c₁ := β ^ 2 * (3 * α * (β - 1) + β * (α - γ))
  let c₃ := α ^ 2 * (α * (β - 1) + 3 * β * (α - γ))
  let u : ℝ := 1 / (γ ^ 2 + 2)
  have hu0 : 0 < u := by positivity
  have hun : u * (γ ^ 2 + 2) = 1 := div_mul_cancel₀ 1 (by positivity)
  have odd (t : ℝ) (ht : γ * t + 1 ≠ 0) (hnt : γ * (-t) + 1 ≠ 0) : t * (c₁ + t ^ 2 * c₃) = 0 := by
    dsimp [c₁, c₃]; linear_combination (hc t ht - hc (-t) hnt) / 2
  have f1 : c₁ + u ^ 2 * c₃ = 0 := (mul_eq_zero.1 (odd u (by nlinarith [sq_nonneg (γ + 1 / 2)]) (by nlinarith [sq_nonneg (γ - 1 / 2)]))).resolve_left hu0.ne'
  have f2 : c₁ + (2 * u) ^ 2 * c₃ = 0 := (mul_eq_zero.1 (odd (2 * u) (by nlinarith [sq_nonneg (γ + 1)]) (by nlinarith [sq_nonneg (γ - 1)]))).resolve_left (by positivity)
  have hc₃ : c₃ = 0 := (mul_eq_zero.1 (show 3 * u ^ 2 * c₃ = 0 by linear_combination f2 - f1)).resolve_left (by positivity)
  have hc₁ : c₁ = 0 := by simpa [hc₃] using f1
  rcases eq_or_ne α 0 with rfl | hα
  · rcases mul_eq_zero.1 hc₁ with h0 | h0
    · exact hdet (by simp [eq_zero_of_pow_eq_zero h0])
    · exact hdet (by linarith)
  rcases eq_or_ne β 0 with rfl | hβ
  · rcases mul_eq_zero.1 hc₃ with h0 | h0
    · exact hdet (by simp [eq_zero_of_pow_eq_zero h0])
    · exact hdet (by linarith)
  have e₁ := (mul_eq_zero.1 hc₁).resolve_left (pow_ne_zero _ hβ)
  have e₃ := (mul_eq_zero.1 hc₃).resolve_left (pow_ne_zero _ hα)
  have hβ1 : β = 1 := sub_eq_zero.1 ((mul_eq_zero.1 (show α * (β - 1) = 0 by linear_combination (3 * e₁ - e₃) / 8)).resolve_left hα)
  have hαγ : α = γ := sub_eq_zero.1 ((mul_eq_zero.1 (show β * (α - γ) = 0 by linear_combination (3 * e₃ - e₁) / 8)).resolve_left hβ)
  exact hdet (by simp [hβ1, hαγ])
