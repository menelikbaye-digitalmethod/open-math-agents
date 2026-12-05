import Mathlib

/-!
# Positive part of Cauchy sequence of Sobolev functions is again Cauchy

Source: https://mathoverflow.net/questions/347595

Let `p ≥ 1` and let `B ⊂ ℝⁿ` be the standard open unit ball. If `(f_k)` is a sequence of
smooth functions on `B` (`C^∞(B)`) that is Cauchy in `W^{1,p}(B)`, then the sequence of positive
parts `f_k⁺(x) = max (f_k x) 0` is also Cauchy in `W^{1,p}(B)`.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_347595

abbrev Space (n : ℕ) := Fin n → ℝ

/-- The open Euclidean unit ball in `ℝⁿ`. -/
def unitBall (n : ℕ) : Set (Space n) :=
  {x | (∑ i : Fin n, (x i) ^ 2) < 1}

/-- Smooth compactly supported test functions on `B`. -/
def IsSmoothTest {n : ℕ} (B : Set (Space n)) (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B

/-- Classical partial derivative in coordinate direction `i`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (u : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ u x (Pi.single i (1 : ℝ))

/-- Weak `W^{1,p}(B)` gradient relation on `B`. -/
def HasWeakGradient {n : ℕ} (B : Set (Space n)) (p : ℝ) (u : Space n → ℝ)
    (g : Fin n → Space n → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict B) ∧
    (∀ i : Fin n, MemLp (g i) (ENNReal.ofReal p) (volume.restrict B)) ∧
    ∀ (i : Fin n) (φ : Space n → ℝ), IsSmoothTest B φ →
      (∫ x in B, u x * partialDeriv i φ x) = -(∫ x in B, g i x * φ x)

/-- Cauchy condition in the Sobolev space `W^{1,p}(B)`. -/
def IsCauchyW1p {n : ℕ} (B : Set (Space n)) (p : ℝ) (u : ℕ → Space n → ℝ) : Prop :=
  ∃ g : ℕ → Fin n → Space n → ℝ,
    (∀ k : ℕ, HasWeakGradient B p (u k) (g k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      eLpNorm (fun x => u j x - u k x) (ENNReal.ofReal p) (volume.restrict B) < ENNReal.ofReal ε ∧
      ∀ i : Fin n,
        eLpNorm (fun x => g j i x - g k i x) (ENNReal.ofReal p) (volume.restrict B) <
          ENNReal.ofReal ε)

/-- If a sequence of smooth functions on the unit ball `B ⊂ ℝⁿ` is Cauchy in `W^{1,p}(B)` for
`p ≥ 1`, then the sequence of positive parts `x ↦ max (f_k x) 0` is also Cauchy in `W^{1,p}(B)`. -/
theorem main :
    ∀ (n : ℕ) (p : ℝ), 1 ≤ p →
      ∀ f : ℕ → Space n → ℝ,
        (∀ k : ℕ, ContDiffOn ℝ ∞ (f k) (unitBall n)) →
        IsCauchyW1p (unitBall n) p f →
        IsCauchyW1p (unitBall n) p (fun k x => max (f k x) 0) := by
  sorry

end OMA.S_mo_347595
