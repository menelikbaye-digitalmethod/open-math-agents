import Mathlib

/-! # The Ricci curvature is bounded below by scalar curvature
Source: https://mathoverflow.net/questions/416846

At the point of the null-eigenvector test, work in an orthonormal Ricci
eigenbasis with the first direction null for Ric - ε R g. The tensor bound
is a quadratic-form inequality on all tangent vectors, not an entrywise
inequality in arbitrary coordinates. -/
namespace OMA.S_mo_416846

theorem main : ∀ (ε l m n : ℝ), 0 < ε → 0 < l → 0 < m → 0 < n →
    (∀ x y z : ℝ, ε * (l + m + n) * (x^2 + y^2 + z^2) ≤
      l * x^2 + m * y^2 + n * z^2) →
    l - ε * (l + m + n) = 0 →
    l = ε * (l + m + n) ∧ ε * (l + m + n) ≤ m ∧
      ε * (l + m + n) ≤ n ∧ 0 ≤ m + n - 2*l := by sorry

end OMA.S_mo_416846
