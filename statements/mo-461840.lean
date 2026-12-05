import Mathlib
/-! # Question about the ergodic mean
https://mathoverflow.net/questions/461840 -/
namespace OMA.S_mo_461840
open Filter Topology
abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
def WLim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a : ℕ → Op H) (b : Op H) : Prop := ∀ u v : H, Tendsto (fun n => inner ℂ u (a n v)) atTop (𝓝 (inner ℂ u (b v)))
noncomputable def box (n : ℕ) := Finset.Icc (-(n : ℤ)) (n : ℤ)
noncomputable def total {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (a : ℤ → Op H) (n : ℕ) := ∑ i ∈ box n, a i
noncomputable def mean {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (a : ℤ → Op H) (n : ℕ) := ((2 * (n : ℂ) + 1)⁻¹) • total a n
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (x y : ℤ → Op H) (c : ℂ), (∀ i j, i ≠ j → Commute (x i) (y j)) → WLim (mean x) (c • 1) → ¬ WLim (mean (fun i => x i * y i - y i * x i)) 0 → ¬ ∃ b, WLim (total y) b := by sorry
end OMA.S_mo_461840
