import Mathlib
/-! # Use of invariant distances to classify domains in complex space
https://mathoverflow.net/questions/382408 -/
namespace OMA.S_mo_382408
open Set
abbrev disk := Metric.ball (0 : ℂ) 1
/-- Vanishing of the Carathéodory pseudodistance: all holomorphic disk tests identify the points. -/
def nullPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (x y : E) :=
  ∀ h : E → ℂ, DifferentiableOn ℂ h U → MapsTo h U disk → h x = h y

theorem main : (∀ (n : ℕ) (_ : 0 < n) (U V : Set (Fin n → ℂ)), IsOpen U → IsConnected U → IsOpen V → IsConnected V →
  ∀ f g : (Fin n → ℂ) → (Fin n → ℂ), DifferentiableOn ℂ f U → DifferentiableOn ℂ g V → MapsTo f U V → MapsTo g V U → LeftInvOn g f U →
  ∀ x ∈ U, ∀ y ∈ U, nullPair U x y ↔ nullPair V (f x) (f y)) ∧
  (∀ x y : ℂ, nullPair univ x y) ∧ (∀ x ∈ disk, ∀ y ∈ disk, nullPair disk x y ↔ x = y) := by sorry
end OMA.S_mo_382408
