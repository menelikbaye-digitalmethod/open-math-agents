import OMAStatements.S_wp_falconer_s_conjecture

-- Reduction wp-falconer-s-conjecture.R2 of Falconer's conjecture
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- R2 splits the problem into Frostman's lemma (H1) and the measure form of Falconer (H2).

namespace OMA.R_wp_falconer_s_conjecture_R2
open MeasureTheory
open scoped ENNReal

/-- Frostman's lemma for compact subsets of Euclidean space. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E → ∀ s : ℝ, 0 < s →
    ENNReal.ofReal s < dimH E →
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
        μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)

/-- Falconer distance theorem for compactly supported Frostman measures of exponent above d/2. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
    IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C →
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
        μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) →
    0 < volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}

theorem main : H1 → H2 → type_of% @OMA.S_wp_falconer_s_conjecture.main := by
  intro h1 h2 d hd E hE hdim
  obtain ⟨q, hq1, hq2⟩ := exists_between hdim
  have hqtop : q ≠ ⊤ := ne_top_of_lt hq2
  have hd2 : ((d : ℝ≥0∞) / 2).toReal = (d : ℝ) / 2 := by
    rw [ENNReal.toReal_div]; simp
  have hdlt : (d : ℝ) / 2 < q.toReal := by
    rw [← hd2]
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hq1) hqtop).2 hq1
  have hdpos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hspos : 0 < q.toReal := lt_trans hdpos hdlt
  have hofq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqtop
  obtain ⟨μ, hμ, hsupp, C, hC, hball⟩ :=
    h1 d E hE q.toReal hspos (by rw [hofq]; exact hq2)
  have hsc : IsCompact μ.support := hE.of_isClosed_subset μ.isClosed_support hsupp
  have hpos := h2 d hd μ hμ hsc q.toReal C hdlt hC hball
  refine (lt_of_lt_of_le hpos (measure_mono ?_)).ne'
  rintro r ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hsupp hx, y, hsupp hy, rfl⟩

end OMA.R_wp_falconer_s_conjecture_R2
