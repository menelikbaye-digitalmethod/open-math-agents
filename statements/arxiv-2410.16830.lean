import Mathlib

namespace OMA.S_arxiv_2410_16830

open Filter MeasureTheory
open scoped BigOperators Topology

private abbrev TreeGraph (n : ℕ) := SimpleGraph (Fin n)
private abbrev Disorder (n : ℕ) := Sym2 (Fin n) → ℝ

private noncomputable def treeWeight {n : ℕ} (β : ℝ) (ω : Disorder n)
    (T : TreeGraph n) : ℝ := by
  classical
  exact Real.exp (-β * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)

/-- The conditional Gibbs probability integrated over the unit cube
of independent edge disorders. Coordinates for diagonal pairs are
unused and integrate out with factor one. -/
private noncomputable def averagedProbability (n : ℕ) (β : ℝ)
    (event : TreeGraph n → Prop) : ℝ := by
  classical
  let trees := (Finset.univ : Finset (TreeGraph n)).filter SimpleGraph.IsTree
  exact ∫ ω in {ω : Disorder n | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
    (∑ T ∈ trees.filter event, treeWeight β ω T) /
      (∑ T ∈ trees, treeWeight β ω T)

/-- The diameter has exponent `a` with high probability if every
positive exponent window around `a` captures probability tending to one. -/
private def diameterExponent (β : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => averagedProbability n (β n) (fun T =>
      (n : ℝ) ^ (a - ε) ≤ (T.diam : ℝ) ∧ (T.diam : ℝ) ≤ (n : ℝ) ^ (a + ε)))
      atTop (𝓝 1)

private def belowPower (β : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, β n ≤ (n : ℝ) ^ (a + ε)

private def abovePower (β : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ β n

/-- Makowiec, Salvi and Sun, arXiv:2410.16830, Conjecture 1.3
(https://arxiv.org/html/2410.16830).
The diameter exponent changes linearly between the two endpoint regimes
under the averaged random spanning tree law. -/
theorem main :
    ∀ β : ℕ → ℝ, (∀ n, 0 ≤ β n) →
      (belowPower β 1 → diameterExponent β (1 / 2)) ∧
      (∀ γ : ℝ, 0 < γ → γ < 1 / 3 →
        abovePower β (1 + γ) → belowPower β (1 + γ) →
        diameterExponent β (1 / 2 - γ / 2)) ∧
      (abovePower β (4 / 3) → diameterExponent β (1 / 3)) := by
  sorry

end OMA.S_arxiv_2410_16830
