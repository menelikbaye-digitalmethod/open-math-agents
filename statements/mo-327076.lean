import Mathlib
/-! # Is Colding-Minicozzi entropy continuous w.r.t. smooth convergence?
https://mathoverflow.net/questions/327076 -/
namespace OMA.S_mo_327076
open MeasureTheory Filter Topology
def surface (s : Finset ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ s}
noncomputable def gaussian (s : Finset ℝ) (a b t : ℝ) : ℝ :=
  ∑ h ∈ s, (∫ x : ℝ, Real.exp (-(((x-a)^2+(h-b)^2)/(4*t)))) / Real.sqrt (4*Real.pi*t)
noncomputable def entropy (s : Finset ℝ) : ℝ :=
  sSup {v | ∃ a b t : ℝ, 0 < t ∧ v = gaussian s a b t}
theorem main : ∃ (S : ℕ → Finset ℝ) (L : Finset ℝ), L.Nonempty ∧ (∀ j, (S j).Nonempty) ∧
  (∀ R : ℝ, ∀ᶠ j in atTop, ∀ p : ℝ × ℝ, |p.2| ≤ R → (p ∈ surface (S j) ↔ p ∈ surface L)) ∧
  ¬ Tendsto (fun j => entropy (S j)) atTop (𝓝 (entropy L)) := by sorry
end OMA.S_mo_327076
