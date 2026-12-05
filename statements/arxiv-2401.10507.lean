import Mathlib

/-!
# The inverse stereographic projection P_n of Yang–Mills–Higgs scaling limits

Source: https://arxiv.org/abs/2401.10507 (Sourav Chatterjee, A scaling limit of SU(2) lattice
Yang–Mills–Higgs theory; subsection "A scaling limit of U(1) Yang–Mills–Higgs theory" (definition
of σ_n) and subsection "Probability density of stereographic projection" (the formula for P_n
and the computation of P_n^{−1}(C_t) in the proof of the lemma on the pushforward measure))

> For each x ∈ S^{n−1} ∖ {−e_1}, take the line passing through x and −e_1, and let
> y = (y_1, …, y_n) be the unique point at the intersection of this line and the plane x_1 = 1.
> [...] Let σ_{n−1}(x) := (y_2, …, y_n) ∈ ℝ^{n−1}. Note that σ_{n−1} defines a bijection between
> S^{n−1} ∖ {−e_1} and ℝ^{n−1}.
> [...] For x ∈ ℝ^n, let P_n(x) denote the unique point on the line joining (1, x) ∈ ℝ^{n+1} to
> the point −e_1 = (−1, 0, …, 0) ∈ S^n. It is easy to check by explicit calculation that
> P_n(x) = ((4 − ‖x‖²)/(4 + ‖x‖²), 4x_1/(4 + ‖x‖²), …, 4x_n/(4 + ‖x‖²)),
> because ‖P_n(x)‖ = 1 and P_n(x) is a convex combination of (1, x) and −e_1. Note that P_n is
> simply the inverse of the stereographic projection map σ_n.
> [...] P_n^{−1}(C_t) = {x ∈ ℝ^n : (4 − ‖x‖²)/(4 + ‖x‖²) ≤ t}
>   = {x ∈ ℝ^n : ‖x‖² ≥ 4(1 − t)/(1 + t)},  where C_t := {x ∈ S^n : x_1 ≤ t}.

What is stated: for every n and x ∈ ℝ^n, the explicit point P_n(x) lies on the unit sphere S^n,
is a convex combination of (1, x) and −e_1, is different from −e_1, and is the only point of S^n
other than −e_1 on the line through (1, x) and −e_1 (so it is the point the paper defines);
σ_n(P_n(x)) = x, and P_n(σ_n(y)) = y for every y ∈ S^n ∖ {−e_1}, where (1, σ_n(y)) is on the line
through −e_1 and y (so P_n and σ_n are inverse bijections); and the cap computation
(P_n(x))_1 ≤ t ⟺ ‖x‖² ≥ 4(1 − t)/(1 + t) for −1 < t ≤ 1 (the endpoint t = −1 of the paper's range,
where the right side is 4·2/0, is excluded).

Conventions: a point of ℝ^{n+1} is written as a pair (t, v) : ℝ × ℝ^n of its first coordinate t
and its last n coordinates v (ℝ^n is `EuclideanSpace ℝ (Fin n)`, ‖·‖ its Euclidean norm), so
−e_1 = (−1, 0), (1, x) = (1, x), and S^n = {(t, v) : t² + ‖v‖² = 1}. The line through two points
a, b is {s • a + (1 − s) • b : s ∈ ℝ}, a convex combination has s ∈ [0, 1]. σ_n is written via
the explicit intersection point: σ_n(t, v) = (2/(1 + t)) • v; that this is the paper's σ_n is
part of the statement ((1, σ_n(y)) lies on the line through −e_1 and y).
-/

namespace OMA.S_arxiv_2401_10507

/-- The explicit inverse stereographic projection
`P_n(x) = ((4 − ‖x‖²)/(4 + ‖x‖²), 4x/(4 + ‖x‖²))`, as a point (first coordinate, rest). -/
noncomputable def P (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  ((4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2), (4 / (4 + ‖x‖ ^ 2)) • x)

/-- The stereographic projection `σ_n(t, v) = (2/(1 + t)) • v` from `−e_1` onto the plane
`x_1 = 1`, keeping the last `n` coordinates of the intersection point. -/
noncomputable def sigma (n : ℕ) (y : ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 / (1 + y.1)) • y.2

theorem main :
    ∀ n : ℕ,
      (∀ x : EuclideanSpace ℝ (Fin n),
        (P n x).1 ^ 2 + ‖(P n x).2‖ ^ 2 = 1 ∧
        (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ P n x = (s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0)) ∧
        P n x ≠ (-1, 0) ∧
        (∀ s : ℝ, (s * 1 + (1 - s) * (-1)) ^ 2 + ‖s • x + (1 - s) • (0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 →
          ((s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0) : ℝ × EuclideanSpace ℝ (Fin n)) ≠ (-1, 0) →
          ((s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0) : ℝ × EuclideanSpace ℝ (Fin n)) = P n x) ∧
        sigma n (P n x) = x) ∧
      (∀ y : ℝ × EuclideanSpace ℝ (Fin n), y.1 ^ 2 + ‖y.2‖ ^ 2 = 1 → y ≠ (-1, 0) →
        (∃ s : ℝ, ((1 : ℝ), sigma n y) = (s * y.1 + (1 - s) * (-1), s • y.2 + (1 - s) • 0)) ∧
        P n (sigma n y) = y) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), -1 < t → t ≤ 1 →
        ((P n x).1 ≤ t ↔ 4 * (1 - t) / (1 + t) ≤ ‖x‖ ^ 2)) := by
  sorry

end OMA.S_arxiv_2401_10507
