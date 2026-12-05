import Mathlib

namespace OMA.S_arxiv_2110_12482

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Point (d : ℕ) := Fin d → ℝ

/-- Fourier extension from the cap parametrized by `U` on the paraboloid. -/
noncomputable def extendCap {d : ℕ} (U : Set (Point d)) (g : Point d → ℂ)
    (x : Point d × ℝ) : ℂ :=
  ∫ ξ in U, g ξ * Complex.exp
    ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j)^2)) : ℝ) *
      Complex.I)

/-- Transversality of compact caps: every selection of one normal per cap
is linearly independent. Compactness then gives a uniform positive lower bound
on the volume spanned by the unit normals. -/
def Transversal {d k : ℕ} (U : Fin k → Set (Point d)) : Prop :=
  ∀ ξ : Fin k → Point d, (∀ i, ξ i ∈ U i) →
    LinearIndependent ℝ
      (fun i : Fin k => (fun j => -2 * ξ i j, 1) : Fin k → Point d × ℝ)

/-- The exponent region of Conjecture 1.11. Here `1 - 1/p` is the reciprocal
of the Hölder conjugate of `p`, including the cases `p = 1` and `p = ∞`. -/
def InConjecturedRange (d k : ℕ) (p q : ℝ≥0∞) : Prop :=
  let dR : ℝ := d
  let kR : ℝ := k
  let invPConj := 1 - (p⁻¹).toReal
  let invQ := (q⁻¹).toReal
  invQ < dR / (2 * (dR + 1)) ∧
    invQ ≤ (dR + kR - 1) / (dR + kR + 1) * invPConj ∧
    invQ ≤ (dR - kR + 1) / (dR + kR + 1) * invPConj +
      (kR - 1) / (dR + kR + 1)

/-- Muscalu and Oliveira's multilinear Fourier extension conjecture for the
paraboloid, Conjecture 1.11 in https://arxiv.org/abs/2110.12482. The constant
may depend on the fixed caps and exponents but is uniform in the inputs. -/
theorem main : ∀ (d k : ℕ), 2 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin k → Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j)) := by
  sorry

end OMA.S_arxiv_2110_12482
