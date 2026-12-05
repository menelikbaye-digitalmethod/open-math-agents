import Mathlib

/-! # Finding good high-dimensional sphere coverings in Euclidean space
https://mathoverflow.net/questions/242227

Use antithetic sampling: pair each random codeword with its antipode rather
than with an independent sample. At equal budget this strictly reduces the
miss probability at every point (hence also its spherical average).
-/
namespace OMA.S_mo_242227
open MeasureTheory Set
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) := Metric.sphere (0 : E d) 1
def miss {d : ℕ} (x : S d) (a : ℝ) : Set (S d) :=
  {y | inner ℝ (x : E d) (y : E d) < a}
def opp {d : ℕ} (y : S d) : S d := ⟨-y.val, by simpa using y.property⟩
theorem main : ∀ (d k : ℕ), 1 ≤ d → 0 < k → ∀ a : ℝ, 0 < a → a < 1 →
    ∀ (μ : Measure (S d)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure],
    MeasurePreserving opp μ μ → ∀ x : S d,
    (Measure.pi (fun _ : Fin k => μ)) {ys | ∀ i, ys i ∈ miss x a ∧ opp (ys i) ∈ miss x a} <
    (Measure.pi (fun _ : Fin (2*k) => μ)) {ys | ∀ i, ys i ∈ miss x a} := by sorry
end OMA.S_mo_242227
