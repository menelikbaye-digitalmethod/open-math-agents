import Mathlib

namespace OMA.S_mo_410461

open MeasureTheory
open scoped Manifold ContDiff

/-- Differentiate along left multiplication by a curve through the identity. -/
noncomputable def displacementDeriv {G : Type*} [Mul G] (c : ℝ → G) (f : G → ℂ)
    (g : G) : ℂ :=
  deriv (fun t => f (c t * g)) 0

/-- An ordered differential operator, with the outermost derivative at the head. -/
noncomputable def wordDeriv {G X : Type*} [Mul G] (c : X → ℝ → G) :
    List X → (G → ℂ) → G → ℂ
  | [], f => f
  | x :: w, f => displacementDeriv (c x) (wordDeriv c w f)

/-- The infinitesimal representation matrix for the given displacement. -/
noncomputable def generator {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (c : ℝ → G) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => deriv (fun t => ρ (c t) i j) 0

/-- Starting with the distributional Peter–Weyl expansion for normalized Haar measure,
differentiate the character of each representation and the delta distribution for any
word of smooth displacements. The empty word gives the original expansion. Repeating
one direction gives the powers of its infinitesimal representation matrix. -/
theorem main :
    ∀ {E H G X L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [Group G] [TopologicalSpace G] [ChartedSpace H G]
      [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
      (c : X → ℝ → G) (_ : ∀ x, c x 0 = 1)
      (_ : ∀ x, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c x))
      (dim : L → ℕ) (ρ : (l : L) → G →* Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
      (_ : ∀ l i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => ρ l g i j)),
      (∀ f : G → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
        HasSum (fun l => (dim l : ℂ) * ∫ g, (ρ l g).trace * f g ∂μ) (f 1)) →
      ∀ w : List X,
        (∀ l g, wordDeriv c w (fun h => (ρ l h).trace) g =
          ((w.reverse.map (fun x => generator (ρ l) (c x))).prod * ρ l g).trace) ∧
        (∀ f : G → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
          HasSum (fun l => (dim l : ℂ) *
            ∫ g, ((w.reverse.map (fun x => generator (ρ l) (c x))).prod * ρ l g).trace *
              f g ∂μ)
            ((-1 : ℂ) ^ w.length * wordDeriv c w.reverse f 1)) := by sorry

end OMA.S_mo_410461
