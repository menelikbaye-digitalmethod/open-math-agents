import Mathlib

/-!
# Fractal local smoothing for the half-wave propagator

Beltran, Roos, Rutar and Seeger, Conjecture 1.6 of
https://arxiv.org/html/2501.12805. The Legendre–Assouad function uses (1.4).
We express the operator estimate on Schwartz functions. For finite p, the
estimate on this dense domain gives the bounded extension to Lᵖ.
-/

namespace OMA.S_arxiv_2501_12805

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The least number of intervals of length delta covering S. -/
noncomputable def coveringNumber (S : Set ℝ) (δ : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ a : Fin m → ℝ, S ⊆ ⋃ i, Set.Icc (a i) (a i + δ)}

noncomputable def legendreAssouad (E : Set ℝ) (α : ℝ) : ℝ :=
  Filter.limsup (fun δ : ℝ =>
    let weightedCover := sSup {v : ℝ | ∃ a l : ℝ, δ ≤ l ∧ l ≤ 1 ∧
      v = l ^ (-α) * (coveringNumber (E ∩ Set.Icc a (a + l)) δ : ℝ)}
    Real.log weightedCover / Real.log (1 / δ)) (𝓝[>] (0 : ℝ))

noncomputable def criticalExponent (d : ℕ) (E : Set ℝ) (p q : ℝ) : ℝ :=
  ((d : ℝ) + 1) / 2 * (1 / p - 1 / q) +
    legendreAssouad E (q * ((d : ℝ) - 1) / 2 * (1 - 1 / p - 1 / q)) / q

def IsDiscretization (E : Set ℝ) (δ : ℝ) (F : Finset ℝ) : Prop :=
  (F : Set ℝ) ⊆ E ∧
    (F : Set ℝ).Pairwise (fun x y => δ ≤ |x - y|) ∧
    ∀ x ∈ E, x ∉ F → ∃ y ∈ F, |x - y| < δ

noncomputable def angularFourier {d : ℕ} (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  ∫ y : Space d, Complex.exp (-(inner ℝ y ξ : ℂ) * Complex.I) * f y

/-- The multiplier of the half-wave operator times the annular frequency cutoff. -/
noncomputable def localizedHalfWave {d : ℕ} (φ : ℝ → ℝ) (j : ℕ) (t : ℝ)
    (f : Space d → ℂ) (x : Space d) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
    ∫ ξ : Space d,
      Complex.exp ((↑(inner ℝ x ξ + t * ‖ξ‖) : ℂ) * Complex.I) *
        (φ (‖ξ‖ / (2 : ℝ) ^ j) : ℂ) * angularFourier f ξ

theorem main : ∀ (d : ℕ), 1 ≤ d → ∀ (φ : ℝ → ℝ),
    ContDiff ℝ ⊤ φ → tsupport φ ⊆ Set.Ioo (1 / 4 : ℝ) 4 →
    ∀ (E : Set ℝ), E ⊆ Set.Icc 1 2 →
    ∀ (p q s : ℝ), 1 < p → p ≤ q → p / (p - 1) < q →
      criticalExponent d E p q < s →
      ∃ C : ℝ, 0 < C ∧
        ∀ (j : ℕ), 1 ≤ j → ∀ F : Finset ℝ, IsDiscretization E ((2 : ℝ) ^ j)⁻¹ F →
          ∀ f : SchwartzMap (Space d) ℂ,
            ENNReal.rpow
              (∑ t ∈ F, ENNReal.rpow
                (eLpNorm (localizedHalfWave φ j t f) (ENNReal.ofReal q) volume) q)
              (1 / q) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_arxiv_2501_12805
