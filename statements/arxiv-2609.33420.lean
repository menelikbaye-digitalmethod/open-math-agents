import Mathlib

/-! Prescribed-accuracy recovery from truncated moments, as in Problem 1 of
Karapetyan, Ma, Wodecki and Marecek, https://arxiv.org/abs/2609.33420. -/

namespace OMA.S_arxiv_2609_33420

open Set MeasureTheory
open scoped ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unknown support is cut out on an algebraic carrier by the ambient box
and finitely many polynomial inequalities. Its intrinsic density has a positive lower bound. -/
def Admissible {n : ℕ} (μ : Measure (Space n)) : Prop :=
  IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
  ∃ (eqs ineqs : Finset (MvPolynomial (Fin n) ℝ)) (s : ℕ),
    let Z := {x : Space n | ∀ p ∈ eqs, MvPolynomial.eval (fun i => x i) p = 0}
    let intrinsic := (Measure.hausdorffMeasure (s : ℝ) : Measure (Space n)).restrict μ.support
    s < n ∧ dimH Z = s ∧
    μ.support = {x ∈ Z | (∀ i, |x i| ≤ 1) ∧
      ∀ p ∈ ineqs, 0 ≤ MvPolynomial.eval (fun i => x i) p} ∧
    μ ≪ intrinsic ∧ ∃ c : ℝ≥0, 0 < c ∧ c • intrinsic ≤ μ

abbrev Index (n k : ℕ) := {α : Fin n → ℕ // ∑ i, α i ≤ k}

noncomputable def moments {n : ℕ} (k : ℕ) (μ : Measure (Space n)) (α : Index n k) : ℝ :=
  ∫ x, ∏ i, (x i) ^ (α.val i) ∂μ

/-- Given the moments through degree `2*d`, can a rule return a finite point cloud
within the prescribed Hausdorff tolerance for every measure satisfying Problem 1?
The extended distance also enforces nonemptiness of the returned cloud. -/
theorem main : ∀ (n d : ℕ) (δ : ℝ≥0), 0 < δ →
    ∃ recover : (Index n (2*d) → ℝ) → Finset (Space n),
      ∀ μ : Measure (Space n), Admissible μ →
        Metric.hausdorffEDist μ.support (recover (moments (2*d) μ) : Set (Space n)) < δ := by
  sorry

end OMA.S_arxiv_2609_33420
