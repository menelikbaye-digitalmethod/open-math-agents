import Mathlib

namespace OMA.S_mo_282872

/-- A real orthogonal projection, with bounds on its diagonal and off-diagonal entries. -/
def ProjectionBounds {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧
  (∀ i, 0 ≤ P i i ∧ P i i ≤ 1) ∧
  (∀ i j, i ≠ j →
    (P i j)^2 ≤ min (P i i * P j j) ((1 - P i i) * (1 - P j j)) ∧
    |P i j| ≤ 1 / 2)

/-- Partial sum over characters of the symmetric group.
Source: https://mathoverflow.net/questions/282872

Here `χ μ c` is the real irreducible-character table, with irreducibles indexed by `μ`
and conjugacy classes by `c`, and `z c` is the positive centralizer order. We take the
source's two orthogonality identities as hypotheses. The weighted sum over classes and
the sum over irreducibles (after scaling by the indicated centralizer orders) are
orthogonal projections, with bounds valid for every restriction. -/
theorem main : ∀ (n : ℕ) (χ : Matrix (Nat.Partition n) (Nat.Partition n) ℝ)
    (z : Nat.Partition n → ℝ),
    (∀ c, 0 < z c) →
    (∀ c d, ∑ μ, χ μ c * χ μ d = if c = d then z c else 0) →
    (∀ μ ν, ∑ c, χ μ c * χ ν c / z c = if μ = ν then 1 else 0) →
    ∀ (Q : Finset (Nat.Partition n)),
      ProjectionBounds (fun μ ν => ∑ c ∈ Q, χ μ c * χ ν c / z c) ∧
      ProjectionBounds (fun c d => (∑ μ ∈ Q, χ μ c * χ μ d) /
        (Real.sqrt (z c) * Real.sqrt (z d))) := by
  sorry

end OMA.S_mo_282872
