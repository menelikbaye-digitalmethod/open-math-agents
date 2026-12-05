import Mathlib

/-! Source: https://mathoverflow.net/questions/396911 -/

namespace OMA.S_mo_396911

/-- Uniform expectation over a fair block selector and independent fair signs. -/
noncomputable def mean {m : ℕ} (f : Bool → (Fin m → Bool) → ℝ) : ℝ :=
  ((∑ s, f false s) + (∑ s, f true s)) / (2 * 2 ^ m)

/-- Uniform sub-Gaussianity and even a deterministic Euclidean norm do
not imply a dimension-independent sub-exponential bound for the
nonnegatively weighted centered squares. -/
theorem main :
    ∀ K : ℝ, 0 < K →
      ∃ m : ℕ, 0 < m ∧
      ∃ (y : Bool → (Fin m → Bool) → Bool × Fin m → ℝ)
        (w : Bool × Fin m → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = 1 ∧
        (∀ i, mean (fun b s => y b s i) = 0) ∧
        (∀ b s, (∑ i, (y b s i)^2) = (m : ℝ)) ∧
        (∀ v : Bool × Fin m → ℝ, ∀ t : ℝ,
          mean (fun b s => Real.exp (t * ∑ i, v i * y b s i)) ≤
            Real.exp (t^2 * (∑ i, (v i)^2) / 2)) ∧
        2 < mean (fun b s =>
          Real.exp (|∑ i, w i * ((y b s i)^2 - mean (fun b' s' => (y b' s' i)^2))| / K)) := by sorry

end OMA.S_mo_396911
