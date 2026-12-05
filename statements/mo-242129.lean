import Mathlib

/-!
# Asymptotics of subgraph densities in graphons

Source: https://mathoverflow.net/questions/242129/asymptotics-of-subgraph-densities-in-graphons
Credit: @romechenko

The complete bipartite and crown densities have the same edge-scale limit.
For graphons bounded away from zero the clique limit is a variational problem.
The rank-one example gives exact densities on arbitrary finite graphs.
-/

namespace OMA.S_mo_242129

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

abbrev Kernel := ℝ × ℝ → ℝ

noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

noncomputable def sampleLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => unitLaw

def IsGraphon (W : Kernel) : Prop :=
  Measurable W ∧ ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    W (x, y) = W (y, x) ∧ W (x, y) ∈ Set.Icc 0 1

noncomputable def density {n : ℕ} (G : SimpleGraph (Fin n)) (W : Kernel) : ℝ := by
  classical
  exact ∫ x, ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2), W (x ij.1, x ij.2) ∂(sampleLaw n)

/-- If omitMatching is true, remove the edges joining equal labels on opposite sides. -/
noncomputable def bipartiteDensity (omitMatching : Bool) (W : Kernel) (n : ℕ) : ℝ :=
  ∫ xy, ∏ i : Fin n, ∏ j : Fin n,
    if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j)
    ∂((sampleLaw n).prod (sampleLaw n))

/-- The supremum uses probability measures with bounded densities on the unit interval. -/
noncomputable def cliqueEnergy (W : Kernel) : ℝ :=
  sSup {e : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) ∧
    e = ∫ z, Real.log (W z) ∂(ν.prod ν)}

theorem main :
    (∀ W : Kernel, IsGraphon W →
      (∀ omitMatching : Bool,
        Tendsto (fun n : ℕ => (bipartiteDensity omitMatching W n) ^
          (1 / (n : ℝ) ^ 2)) atTop (𝓝 (essSup W (unitLaw.prod unitLaw)))) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) →
        Tendsto (fun n : ℕ =>
          Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ))
          atTop (𝓝 (cliqueEnergy W)))) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ),
      Measurable f → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc 0 1) →
      density G (fun z => f z.1 * f z.2) =
        ∏ v : Fin n, ∫ x, (f x) ^ Nat.card (G.neighborSet v) ∂unitLaw) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      density G (fun z => z.1 * z.2) =
        ∏ v : Fin n, 1 / ((Nat.card (G.neighborSet v) : ℝ) + 1)) := by
  sorry

end OMA.S_mo_242129
