import Mathlib

/-!
# Are smooth solutions to a PDE dense in the space of L^2 solutions to the PDE?

Source: https://mathoverflow.net/questions/212581
Credit: @pankajarm

What is stated:
We refute the general claim that for every linear differential operator P with smooth
coefficients on a smooth compact manifold with smooth boundary X, the smooth kernel
ker P ∩ C^∞(X) is L^2-dense in the distributional kernel ker P ⊆ L^2(X). Specifically,
we state the negation already for compact intervals [a, b] ⊂ ℝ (1-dimensional smooth
compact manifolds with boundary) and m-th order smooth-coefficient linear differential
operators P u = ∑_{k=0}^m c_k u^(k) acting distributionally from L^2([a, b]) to
L^2_{-m}([a, b]).

Reading choices:
- A compact manifold with smooth boundary is specialized to a compact interval [a, b]
  with a < b and trivial real line bundles E = F = [a, b] × ℝ, which is sufficient to
  disprove the universal claim over all compact manifolds with smooth boundary.
- Membership in ker(P : L^2([a, b]) → L^2_{-m}([a, b])) is formalized via the standard
  distributional condition: u ∈ L^2([a, b]) and ∫_a^b u (P^* φ) = 0 for every test
  function φ ∈ C_c^∞((a, b)), where P^* φ = ∑_k (-1)^k (c_k φ)^(k) is the formal
  transpose of P (since C_c^∞((a, b)) is dense in H^m_0((a, b))).
- Smoothness up to the boundary is ContDiffOn ℝ ⊤ v (Set.Icc a b), and L^2-density is
  expressed using the squared L^2 distance ∫_a^b (u - v)^2 < ε.

Asks left out:
- Identifying additional structural hypotheses (such as ellipticity) under which smooth
  solutions are dense, and textbook references.

How it is settled:
Disproved by the concrete 1st-order smooth-coefficient operator P u = x u' on [-1, 1]
and the Heaviside step function u = 1_{[0, 1]} ∈ L^2([-1, 1]). Integration by parts
shows u ∈ ker P, while every smooth v ∈ ker P satisfies x v'(x) = 0 on (-1, 1) and is
therefore constant on [-1, 1]; any constant c has ∫_{-1}^1 (u - c)^2 = c^2 + (1 - c)^2
≥ 1/2.
-/

namespace OMA.S_mo_212581

open MeasureTheory

/-- Distributional kernel condition for an m-th order linear differential operator
    P u = ∑ k, c k * u^(k) on a compact interval [a, b], tested against compactly
    supported smooth functions on (a, b) via the formal transpose
    P^* φ = ∑ k, (-1)^k * (c k * φ)^(k). -/
def InDistKer (a b : ℝ) {m : ℕ} (c : Fin (m + 1) → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Icc a b)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x *
        ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x = 0

theorem main :
    ¬ ∀ (a b : ℝ), a < b →
      ∀ (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ), (∀ k, ContDiff ℝ (⊤ : ℕ∞) (c k)) →
        ∀ u : ℝ → ℝ, InDistKer a b c u →
          ∀ ε : ℝ, 0 < ε →
            ∃ v : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc a b) ∧ InDistKer a b c v ∧
              (∫ x in a..b, (u x - v x) ^ 2) < ε := by
  sorry

end OMA.S_mo_212581
