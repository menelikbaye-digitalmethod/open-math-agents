import Mathlib

/-!
# The linear system of Lemma 2.5 in the two-station, five-class reentrant line

Source: https://arxiv.org/abs/2302.05791 (Anton Braverman, J. G. Dai, Masakiyo Miyazawa, The BAR
approach for multiclass queueing networks with SBP service policies, Lemma 2.5)

Setting of Section 2.2: m_k > 0 is the mean service time of class k and μ_k = 1/m_k its service
rate, k = 1, …, 5, with
> m₁ + m₃ + m₅ = m₂ + m₄ = 1,   (2s-m)
> m₂ + m₅ < 1.   (2s-mv)

> Lemma 2.5. Recall the definition of ξ̄_k(θ) from (2s-barxi) and consider the system of linear
> equations
>   μ₃ξ̄₃(θ) − μ₁ξ̄₁(θ) = μ₃(θ₄ − θ₃) − μ₁(θ₂ − θ₁) = 0,   (s2-f1)
>   μ₅ξ̄₅(θ) − μ₃ξ̄₃(θ) = −μ₅θ₅ − μ₃(θ₄ − θ₃) = 0,   (s2-f2)
>   μ₂ξ̄₂(θ) − μ₄ξ̄₄(θ) = μ₂(θ₃ − θ₂) − μ₄(θ₅ − θ₄) = 0.   (s2-f3)
> For each fixed θ_L = (θ₁, θ₄) ∈ ℝ², there exists a unique h(θ_L) = (θ₂, θ₃, θ₅) such that
> θ = (θ₁, θ₂, θ₃, θ₄, θ₅) satisfies (s2-f1)−(s2-f3). Furthermore, the set Θ_L, defined as
>   Θ_L = {(θ₁, θ₄) ∈ ℝ²₋ : m₄ − (μ₅m₄ − 1)/(m₁μ₅) < θ₄/θ₁ < m₄},
> is a non-empty and open set, and h(θ_L) = (θ₂, θ₃, θ₅) < 0 for all θ_L = (θ₁, θ₄) ∈ Θ_L.

What is stated: exactly Lemma 2.5 under the standing assumptions m_k > 0, (2s-m) and (2s-mv):
unique solvability of (s2-f1)−(s2-f3) in (θ₂, θ₃, θ₅) for every (θ₁, θ₄) ∈ ℝ², Θ_L non-empty and
open in ℝ², and every solution with (θ₁, θ₄) ∈ Θ_L has θ₂, θ₃, θ₅ all negative.

Conventions: μ_k is written (1 / m_k). ℝ²₋ is read as the open quadrant θ₁ < 0, θ₄ < 0 (the
quotient θ₄/θ₁ needs θ₁ ≠ 0, the proof in the source uses θ₄ < 0, and Θ_L is claimed open).
`LinSys m₁ … m₅ θ₁ … θ₅` is the conjunction of (s2-f1), (s2-f2), (s2-f3) (the rightmost forms,
which by (2s-barxi) equal the expressions in ξ̄_k); h is encoded as a triple (θ₂, θ₃, θ₅).
Θ_L ⊆ ℝ × ℝ carries the product topology.
-/

namespace OMA.S_arxiv_2302_05791

/-- The linear equations (s2-f1), (s2-f2), (s2-f3) with μ_k = 1 / m_k. -/
def LinSys (m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 : ℝ) : Prop :=
  (1 / m3) * (θ4 - θ3) - (1 / m1) * (θ2 - θ1) = 0 ∧
  -(1 / m5) * θ5 - (1 / m3) * (θ4 - θ3) = 0 ∧
  (1 / m2) * (θ3 - θ2) - (1 / m4) * (θ5 - θ4) = 0

/-- The set Θ_L of (2s-thetaL-region), with μ₅ = 1 / m₅. -/
def ThetaL (m1 m4 m5 : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ p.2 < 0 ∧
    m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) < p.2 / p.1 ∧ p.2 / p.1 < m4}

theorem main :
    ∀ m1 m2 m3 m4 m5 : ℝ, 0 < m1 → 0 < m2 → 0 < m3 → 0 < m4 → 0 < m5 →
      m1 + m3 + m5 = 1 → m2 + m4 = 1 → m2 + m5 < 1 →
      (∀ θ1 θ4 : ℝ, ∃! h : ℝ × ℝ × ℝ, LinSys m1 m2 m3 m4 m5 θ1 h.1 h.2.1 θ4 h.2.2) ∧
      (ThetaL m1 m4 m5).Nonempty ∧ IsOpen (ThetaL m1 m4 m5) ∧
      (∀ θ1 θ4 θ2 θ3 θ5 : ℝ, (θ1, θ4) ∈ ThetaL m1 m4 m5 →
        LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 → θ2 < 0 ∧ θ3 < 0 ∧ θ5 < 0) := by
  sorry

end OMA.S_arxiv_2302_05791
