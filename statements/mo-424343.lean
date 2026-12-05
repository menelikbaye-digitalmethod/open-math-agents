import Mathlib

/-!
# Ahlfors measure dichotomy in higher-dimensional real hyperbolic space

Source: https://mathoverflow.net/questions/424343

The question asks whether a finitely generated discrete group of
orientation-preserving isometries of real hyperbolic space in dimension
at least four can have a proper limit set of positive spherical measure.
The statement gives the measure dichotomy using the projective ball
model. The orbit of the origin comes from the time column of the
Lorentz matrices, divided by its time coordinate.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_424343

open Set MeasureTheory

/-- Coordinate indices with a distinguished time coordinate. -/
abbrev LorentzIndex (n : ℕ) := Fin n ⊕ Unit

/-- The quadratic form of signature `(n, 1)`. -/
noncomputable def lorentzSq {n : ℕ} (x : LorentzIndex n → ℝ) : ℝ :=
  (∑ i : Fin n, x (Sum.inl i) ^ 2) - x (Sum.inr ()) ^ 2

/-- The matrices preserving the Lorentz form, orientation and future time cone. -/
def IsHyperbolicIsometry {n : ℕ} (A : Matrix (LorentzIndex n) (LorentzIndex n) ℝ) : Prop :=
  A.det = 1 ∧ 0 < A (Sum.inr ()) (Sum.inr ()) ∧
    ∀ x : LorentzIndex n → ℝ, lorentzSq (A.mulVec x) = lorentzSq x

/-- The image of the origin in the projective ball model. -/
noncomputable def orbitPoint {n : ℕ} (A : Matrix (LorentzIndex n) (LorentzIndex n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => A (Sum.inl i) (Sum.inr ()) / A (Sum.inr ()) (Sum.inr ()))

/-- The accumulation of the orbit at the ideal boundary. -/
noncomputable def limitSet {n : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (LorentzIndex n) ℝ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1 ∩ closure (range fun g : Γ => orbitPoint g.val.val)

/-- The limit set is the entire ideal boundary or has zero spherical measure. -/
theorem main :
    ∀ (n : ℕ), 4 ≤ n →
      ∀ Γ : Subgroup (Matrix.GeneralLinearGroup (LorentzIndex n) ℝ),
        Γ.FG → (∀ g : Γ, IsHyperbolicIsometry g.val.val) →
        IsDiscrete (range fun g : Γ => g.val.val) →
        limitSet Γ = Metric.sphere 0 1 ∨
          Measure.hausdorffMeasure ((n : ℝ) - 1) (limitSet Γ) = 0 := by
  sorry

end OMA.S_mo_424343
