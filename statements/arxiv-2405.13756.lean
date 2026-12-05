import Mathlib

/-!
# Facet asymptotics at a transverse multiple point

Source: https://arxiv.org/abs/2405.13756
Credit: @marcusbuffett

Conjecture 1 asserts a factor of one half for the contribution of a minimal transverse
critical point in a facet direction, compared with the corresponding interior contribution.
We specialize to three variables, the point (1, 1, 1), and two factors
(1-x) and (1-A(x)y-B(x)z). The second factor is required to have this point
as its only zero in the closed unit polydisc. For positive directions the first
factor alone cannot be critical. In this setting the point's contribution can be
compared using the full coefficient sequences. Moving into the normal cone by
adding a positive multiple of the x direction preserves the tangential direction
along the intersection with the coordinate pole. A failure in this setting
refutes the conjecture for general rational generating functions.
-/

namespace OMA.S_arxiv_2405_13756

open Polynomial Filter
open scoped BigOperators Topology

/-- A numerator represented as a finite sum of terms (p(x)y^jz^k). -/
abbrev Numerator := List (ℕ × ℕ × Polynomial ℝ)

noncomputable def evalNumerator (G : Numerator) (x y z : ℝ) : ℝ :=
  (G.map fun (j, k, p) => p.eval x * y ^ j * z ^ k).sum

/-- The coefficient of (x^iy^jz^k) in
(G(x,y,z)/((1-x)(1-A(x)y-B(x)z))). Expand the second reciprocal by
the geometric and binomial formulas in (y,z), then the first as
a geometric series in (x). -/
noncomputable def seriesCoeff (A B : Polynomial ℝ) (G : Numerator) (i j k : ℕ) : ℝ :=
  (G.map fun (u, v, p) =>
    if u ≤ j ∧ v ≤ k then
      (Nat.choose (j - u + (k - v)) (j - u) : ℝ) *
        ∑ a ∈ Finset.range (i + 1), (p * (A ^ (j - u) * B ^ (k - v))).coeff a
    else 0).sum

/-- At ((1,1,1)) the inward logarithmic gradient of the second factor is
((A'(1)+B'(1),A(1),B(1))). The other normal is ((1,0,0)). -/
def facetDirection (A B : Polynomial ℝ) (i j k : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ (i : ℝ) = t * (A.derivative.eval 1 + B.derivative.eval 1) ∧
    (j : ℝ) = t * A.eval 1 ∧ (k : ℝ) = t * B.eval 1

def uniquePolydiscZero (A B : Polynomial ℝ) : Prop :=
  ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
    (A.map Complex.ofRealHom).eval x * y + (B.map Complex.ofRealHom).eval x * z = 1 →
    x = 1 ∧ y = 1 ∧ z = 1

theorem main :
    ∀ (A B : Polynomial ℝ) (G : Numerator) (i j k s : ℕ),
      0 < i → 0 < j → 0 < k → 0 < s →
      A.eval 1 + B.eval 1 = 1 → uniquePolydiscZero A B →
      (∃ y z : ℝ, A.eval 1 * y + B.eval 1 * z = 1 ∧ evalNumerator G 1 y z ≠ 0) →
      facetDirection A B i j k →
      Asymptotics.IsEquivalent atTop
        (fun n => seriesCoeff A B G (i * n) (j * n) (k * n))
        (fun n => (1 / 2 : ℝ) * seriesCoeff A B G ((i + s) * n) (j * n) (k * n)) := by sorry

end OMA.S_arxiv_2405_13756
