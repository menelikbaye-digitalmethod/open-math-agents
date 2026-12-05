import Mathlib

/-!
# MathOverflow 216128: Sobolev trace spaces on the two sides of a boundary

Source: https://mathoverflow.net/questions/216128

For a bounded open set and the exterior of its closure, assume the two boundaries coincide.
Are the two Sobolev trace quotient spaces bi-Lipschitz equivalent? The quotient distance
is expressed directly on function-gradient representatives by taking the infimum over
compactly supported smooth approximants. A two-sided distance bound identifies zero-distance
representatives, and surjectivity up to zero distance gives surjectivity on the quotient.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_216128

open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smooth real test functions with compact support inside the open set. -/
def IsTest {n : ℕ} (Ω : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- A representative of `W^{1,p}`, together with its weak gradient. -/
def SobolevRep {n : ℕ} (Ω : Set (E n)) (p : ℝ≥0∞) :=
  {u : (E n → ℝ) × (E n → E n) //
    MemLp u.1 p (volume.restrict Ω) ∧ MemLp u.2 p (volume.restrict Ω) ∧
    ∀ (φ : E n → ℝ), IsTest Ω φ → ∀ i : Fin n,
      (∫ x in Ω, u.1 x * fderiv ℝ φ x (PiLp.single 2 i 1)) =
        -(∫ x in Ω, (u.2 x) i * φ x)}

/-- The classical gradient vector, in Euclidean coordinates. -/
noncomputable def gradientVec {n : ℕ} (φ : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i => fderiv ℝ φ x (PiLp.single 2 i 1))

/-- Distance of the representative difference to the closure of the test functions. -/
noncomputable def traceDist {n : ℕ} {Ω : Set (E n)} {p : ℝ≥0∞}
    (u v : SobolevRep Ω p) : ℝ :=
  sInf {r : ℝ | ∃ φ : E n → ℝ, IsTest Ω φ ∧
    r = (eLpNorm (fun x => u.val.1 x - v.val.1 x - φ x) p (volume.restrict Ω)).toReal +
      (eLpNorm (fun x => u.val.2 x - v.val.2 x - gradientVec φ x) p (volume.restrict Ω)).toReal}

theorem main : ∀ (n : ℕ) (p : ℝ≥0∞) (Ω : Set (E n)),
    0 < n → 1 ≤ p → p < ⊤ → IsOpen Ω → Bornology.IsBounded Ω →
    frontier Ω = frontier ((closure Ω)ᶜ) →
    ∃ (F : SobolevRep Ω p → SobolevRep ((closure Ω)ᶜ) p) (L : ℝ),
      1 ≤ L ∧
      (∀ u v, traceDist u v / L ≤ traceDist (F u) (F v) ∧
        traceDist (F u) (F v) ≤ L * traceDist u v) ∧
      (∀ w, ∃ u, traceDist (F u) w = 0) := by
  sorry

end OMA.S_mo_216128
