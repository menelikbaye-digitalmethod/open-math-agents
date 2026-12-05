import Mathlib

/-! Source: https://mathoverflow.net/questions/281987 -/

namespace OMA.S_mo_281987

/-- Each horizontal train travels east and each vertical train travels north
at its own constant positive speed. Station coordinates along the tracks
are measured from a common origin. Every horizontal train can meet every
vertical train at their crossing iff the reciprocal-speed and track-position
differences satisfy the displayed rectangle identities. -/
theorem main : (∀ {H V : Type} [Nonempty H] [Nonempty V]
    (y : H → ℝ) (x : V → ℝ) (u : H → ℝ) (v : V → ℝ)
    (_hu : ∀ i, 0 < u i) (_hv : ∀ j, 0 < v j),
    (∃ a : H → ℝ, ∃ b : V → ℝ,
      ∀ i j, a i + x j / u i = b j + y i / v j) ↔
    ∀ i i' j j', (x j - x j') * ((u i)⁻¹ - (u i')⁻¹) =
      (y i - y i') * ((v j)⁻¹ - (v j')⁻¹)) ∧
    (∃ y x u v : Fin 2 → ℝ, ∃ a b : Fin 2 → ℝ,
      Function.Injective y ∧ Function.Injective x ∧
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∀ i j, a i + x j / u i = b j + y i / v j) ∧ Irrational (u 1 / u 0)) := by sorry

end OMA.S_mo_281987
