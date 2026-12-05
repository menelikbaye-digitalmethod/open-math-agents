import Mathlib

/-!
# Even eigenfunctions of the Dirichlet half-Laplacian on an interval

Source: https://mathoverflow.net/questions/433746
Credit: @romechenko

The convention for the Hilbert transform gives H(h') = (-Δ)^(1/2) h.
Functions are extended by zero off the interval. The energy form
specifies the Dirichlet realization. The nonzero even eigenfunctions
are the scalar multiples of its even modes, with the stated
eigenvalue ordering and two-term asymptotic.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_433746

def interval : Set ℝ := Set.Ioo (-1) 1

def IsFormDomain (h : ℝ → ℝ) : Prop :=
  MemLp h 2 volume ∧
  (∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → h x = 0) ∧
  Integrable (fun z : ℝ × ℝ =>
    (h z.1 - h z.2) ^ 2 / (z.1 - z.2) ^ 2)

noncomputable def energy (h g : ℝ → ℝ) : ℝ :=
  (∫ z : ℝ × ℝ, (h z.1 - h z.2) * (g z.1 - g z.2) / (z.1 - z.2) ^ 2) /
    (2 * Real.pi)

def IsWeakEigenfunction (h : ℝ → ℝ) (l : ℝ) : Prop :=
  IsFormDomain h ∧ ∀ g : ℝ → ℝ, IsFormDomain g →
    energy h g = l * ∫ x in interval, h x * g x

noncomputable def truncatedOperator (h : ℝ → ℝ) (x ε : ℝ) : ℝ :=
  (∫ y in {y : ℝ | ε < |x - y|}, (h x - h y) / (x - y) ^ 2) / Real.pi

theorem main :
    (∀ (h : ℝ → ℝ) (l : ℝ), Continuous h → ContDiffOn ℝ 2 h interval →
      IsFormDomain h →
      (IsWeakEigenfunction h l ↔
        ∀ x ∈ interval, Tendsto (truncatedOperator h x)
          (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 (l * h x)))) ∧
    ∃ (eigenvalue : ℕ → ℝ) (eigenfunction : ℕ → ℝ → ℝ) (C : ℝ),
      0 < C ∧ StrictMono eigenvalue ∧ (∀ j, 0 < eigenvalue j) ∧
      (∀ j, |eigenvalue j - (((j : ℝ) + 1) * Real.pi / 2 - Real.pi / 8)| ≤
        C / ((j : ℝ) + 1)) ∧
      (∀ j, Continuous (eigenfunction j) ∧ ContDiffOn ℝ 2 (eigenfunction j) interval ∧
        (∀ x ∉ interval, eigenfunction j x = 0) ∧
        (∀ x, eigenfunction j (-x) =
          if j % 2 = 0 then eigenfunction j x else -eigenfunction j x) ∧
        IsWeakEigenfunction (eigenfunction j) (eigenvalue j) ∧
        ∀ x ∈ interval,
          Tendsto (truncatedOperator (eigenfunction j) x)
            (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 (eigenvalue j * eigenfunction j x))) ∧
      (∀ j k, (∫ x in interval, eigenfunction j x * eigenfunction k x) =
        if j = k then 1 else 0) ∧
      (∀ (h : ℝ → ℝ) (l : ℝ), Continuous h → (∀ x, h (-x) = h x) →
        h ≠ 0 → IsWeakEigenfunction h l →
        ∃ (j : ℕ) (c : ℝ), j % 2 = 0 ∧ l = eigenvalue j ∧
          c ≠ 0 ∧ ∀ x, h x = c * eigenfunction j x) := by
  sorry

end OMA.S_mo_433746
