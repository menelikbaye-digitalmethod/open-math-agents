import OMAStatements.S_mo_372134
import Mathlib

open OMA.S_mo_372134

theorem OMA.solution : type_of% @OMA.S_mo_372134.main := by
  intro n hn hs
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  have hD : (E n).Δ = 64 * (n : ℚ) ^ 2 * ((n : ℚ) + 2) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E, hs]
    push_cast
    field_simp
    ring
  have hc : (E n).c₄ = 16 * ((n : ℚ) ^ 2 + 2 * n + 4) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E, hs]
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD]; positivity
  · rw [hD, hc]
    field_simp
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, hs]
    push_cast
    field_simp
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, hs]
    push_cast
    field_simp
    ring
