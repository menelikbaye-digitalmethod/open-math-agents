import Mathlib
/-! # Möbius cross energy in the round three-sphere
https://mathoverflow.net/questions/393725
-/
namespace OMA.S_mo_393725
abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable def scale (x : V) : ℝ := 2 / (1 + ‖x‖^2)
/-- Inverse stereographic projection in split Euclidean four-coordinates. -/
noncomputable def lift (x : V) : V × ℝ := (scale x • x, 1 - scale x)
/-- Speed for the round metric induced by the Euclidean four-metric. -/
noncomputable def speed (c : ℝ → V × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (‖deriv (fun s => (c s).1) t‖^2 + (deriv (fun s => (c s).2) t)^2)
/-- Great-circle distance on unit four-vectors. -/
noncomputable def arc (p q : V × ℝ) : ℝ := Real.arccos (inner ℝ p.1 q.1 + p.2*q.2)
theorem main : ∀ (a b : ℝ → V), Function.Periodic a 1 → Function.Periodic b 1 →
  ContDiff ℝ 1 a → ContDiff ℝ 1 b → (∀ u v, a u ≠ b v) →
  (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, ‖deriv a u‖ * ‖deriv b v‖ / ‖a u - b v‖^2) =
  ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, speed (lift ∘ a) u * speed (lift ∘ b) v /
    (2 * (1 - Real.cos (arc (lift (a u)) (lift (b v))))) := by sorry
end OMA.S_mo_393725
