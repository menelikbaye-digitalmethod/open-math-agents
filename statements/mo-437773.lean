import Mathlib

namespace OMA.S_mo_437773

/-- Denominator of the constant-weight Gilbert bound at Euclidean scale ε. -/
noncomputable def volume (d s : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact ∑ i ∈ (Finset.range (s + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * s),
    s.choose i * (d - s).choose i

theorem main : ∀ (d k : ℕ) (ε : ℝ), 0 < ε → ∀ s : ℕ, s ≤ k → s ≤ d →
    ∃ P : Finset (Fin d → ℝ),
      (∀ x ∈ P, (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ k ∧
        ∑ i, x i ^ 2 ≤ 1) ∧
      ((P : Set (Fin d → ℝ)).Pairwise (fun x y => ε ^ 2 < ∑ i, (x i - y i) ^ 2)) ∧
      d.choose s ≤ P.card * volume d s ε := by
  sorry

end OMA.S_mo_437773
