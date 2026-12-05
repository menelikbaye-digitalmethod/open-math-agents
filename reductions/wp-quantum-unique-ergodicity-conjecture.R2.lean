import OMAStatements.S_wp_quantum_unique_ergodicity_conjecture

-- Reduction wp-quantum-unique-ergodicity-conjecture.R2 of Quantum unique ergodicity conjecture
-- Credit: @anga
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: quantum limits. Any probability measure that is a weak limit of the measures (f n)^2 dnu is the
--     normalized volume nu (the form used in the literature: every quantum limit is Liouville in position space).
-- H2: compactness (Prokhorov). On a compact metrizable space, probability densities have a weakly
--     convergent subsequence (Mathlib: CompactSpace (ProbabilityMeasure E)).
-- main: by contradiction, extract a subsequence staying away from the limit, apply H2 then H1.

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2

open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

def H1 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

def H2 : Prop :=
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsProbabilityMeasure ν]
      (g : ℕ → M → ℝ), (∀ k, Continuous (g k)) → (∀ k x, 0 ≤ g k x) → (∀ k, ∫ x, g k x ∂ν = 1) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ m : Measure M, IsProbabilityMeasure m ∧
        ∀ a : M → ℝ, Continuous a →
          Tendsto (fun k => ∫ x, a x * g (ψ k) x ∂ν) atTop (nhds (∫ x, a x ∂m))

theorem main : H1 → H2 → type_of% @OMA.S_wp_quantum_unique_ergodicity_conjecture.main := by
  intro h1 h2 d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm a ha
  have hν : ((μ Set.univ)⁻¹ • μ) Set.univ = 1 := by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := ⟨hν⟩
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push_neg at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  have hfr : ∃ᶠ n in atTop, ε ≤ dist (∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ))
      (∫ x, a x ∂((μ Set.univ)⁻¹ • μ)) :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨φ, hφ, hφε⟩ := Filter.extraction_of_frequently_atTop hfr
  obtain ⟨ψ, hψ, m, hm, hlim⟩ := h2 M ((μ Set.univ)⁻¹ • μ) (fun k x => (f (φ k) x) ^ 2)
    (fun k => ((heig (φ k)).1.continuous).pow 2) (fun k x => sq_nonneg _) (fun k => hnorm (φ k))
  have hmono : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hmeq : m = (μ Set.univ)⁻¹ • μ :=
    h1 d e hd M embed hemb hneg μ hvol hpos hfin (fun k => f (φ (ψ k))) (fun k => energy (φ (ψ k)))
      (fun k => heig _) (hen.comp hmono.tendsto_atTop) (fun k => hnorm _) m hm
      (fun b hb => hlim b hb)
  have ht := hlim a ha
  rw [hmeq] at ht
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact (not_le.mpr (hK K le_rfl)) (hφε (ψ K))

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2
