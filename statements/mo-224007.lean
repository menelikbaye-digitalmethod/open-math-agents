import Mathlib

namespace OMA.S_mo_224007

/-- The set of integer zeros of a quadratic form `Q` with Euclidean norm strictly less than `T`. -/
def quadZeros (n : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (T : ℝ) : Set (Fin n → ℤ) :=
  {x | Real.sqrt (∑ i, ((x i : ℝ) ^ 2)) < T ∧ Q x = 0}

/-- The subset of `quadZeros n Q T` consisting of vectors congruent to `x₀` modulo `m`. -/
def quadZerosCong (n : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (T : ℝ) (m : ℕ) (x₀ : Fin n → ℤ) :
    Set (Fin n → ℤ) :=
  {x ∈ quadZeros n Q T | ∀ i, (m : ℤ) ∣ (x i - x₀ i)}

/-- If `Q` is a non-degenerate indefinite integer quadratic form with a non-trivial integer zero,
and there are no local congruence obstructions to `Q x = 0` with `x ≡ x₀ (mod m)`, then
`liminf_{T → ∞} |N(Q, T; x₀)| / |N(Q, T)| > 0`. -/
theorem main :
    ∀ (n : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)),
      (Matrix.of fun i j : Fin n =>
        QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)).det ≠ 0 →
      (∃ x : Fin n → ℤ, 0 < Q x) →
      (∃ y : Fin n → ℤ, Q y < 0) →
      (∃ x : Fin n → ℤ, x ≠ 0 ∧ Q x = 0) →
      ∀ (m : ℕ), 1 ≤ m → ∀ (x₀ : Fin n → ℤ),
        (∀ M : ℕ, 0 < M →
          ∃ x : Fin n → ℤ, (∀ i, (m : ℤ) ∣ (x i - x₀ i)) ∧ (M : ℤ) ∣ Q x) →
        0 < Filter.liminf
          (fun T : ℝ =>
            ((quadZerosCong n Q T m x₀).ncard : ℝ) / ((quadZeros n Q T).ncard : ℝ))
          Filter.atTop := by
  sorry

end OMA.S_mo_224007
