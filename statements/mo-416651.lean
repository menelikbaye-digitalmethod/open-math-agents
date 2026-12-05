import Mathlib

/-! # Mathematical reason for scatter states being special?
https://mathoverflow.net/questions/416651 -/

namespace OMA.S_mo_416651

/-- The continuous spectrum gives approximate eigenvectors, not extra vectors
in the norm closure of the Hilbert space. At a continuous spectral value there
are unit approximate eigenvectors but no nonzero eigenvector and no norm limit
of those approximate eigenvectors. Moreover, a sequence whose truncations have
an ℓ² norm limit must itself belong to ℓ²: truncation does not make an external
state a point of the Hilbert-space norm closure. -/
theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H), IsSelfAdjoint A → ∀ z : ℂ,
      let T := A - z • ContinuousLinearMap.id ℂ H
      Function.Injective T → DenseRange T → ¬ Function.Surjective T →
      (∀ x, T x = 0 → x = 0) ∧
      ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        Filter.Tendsto (fun n => T (u n)) Filter.atTop (nhds 0) ∧
        ¬ ∃ x, Filter.Tendsto u Filter.atTop (nhds x)) ∧
    (∀ a : ℤ → ℂ,
      (∃ u : ℕ → lp (fun _ : ℤ => ℂ) 2, ∃ x : lp (fun _ : ℤ => ℂ) 2,
        (∀ n j, u n j = if j.natAbs ≤ n then a j else 0) ∧
        Filter.Tendsto u Filter.atTop (nhds x)) →
      Memℓp a 2) := by sorry

end OMA.S_mo_416651
