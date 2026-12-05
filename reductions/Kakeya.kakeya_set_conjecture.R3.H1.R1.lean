import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3

-- Reduction Kakeya.kakeya_set_conjecture.R3.H1.R1 of step Kakeya.kakeya_set_conjecture.R3.H1
-- Credit: @journeyseeker29-dotcom
--
-- Split of H1 at n = 10000: H1 is the bounded range n ≤ 10000 (a finite check),
-- H2 is the tail n > 10000.

namespace OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1

open MeasureTheory
open scoped ENNReal
open OMA.R_Kakeya_kakeya_set_conjecture_R3

/-- H1 on the bounded range `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f n →
    MemLp (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ∧
    eLpNorm (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume

/-- H1 on the tail `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f n →
    MemLp (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ∧
    eLpNorm (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R3.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1
