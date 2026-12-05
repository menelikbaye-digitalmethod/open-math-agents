import Mathlib

/-!
# Harmonic spaces for Minkowski sums of finite point loci

Victor Reiner and Brendon Rhoades, *Harmonics and graded Ehrhart theory*,
Theorem 1.4 in characteristic zero. https://arxiv.org/abs/2407.06511

In Macaulay's inverse system, the functional of evaluation at a point z
is represented by the formal exponential of the linear form with
coefficients z. The homogeneous harmonic component of degree d is the
degree-d part of the span of these evaluation series filtered to have
order at least d. The product of two such harmonics is harmonic for the
Minkowski sum of their point loci.
-/

namespace OMA.S_arxiv_2407_06511

open scoped Pointwise

noncomputable def evaluationSeries {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (z : Fin n → K) : MvPowerSeries (Fin n) K :=
  ∏ i, MvPowerSeries.rename (fun _ : Unit => i) (PowerSeries.rescale (z i) (PowerSeries.exp K))

noncomputable def inverseSystem {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (Z : Set (Fin n → K)) : Submodule K (MvPowerSeries (Fin n) K) :=
  Submodule.span K (evaluationSeries '' Z)

def harmonic {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (Z : Set (Fin n → K)) (d : ℕ) (f : MvPowerSeries (Fin n) K) : Prop :=
  ∃ F ∈ inverseSystem Z, (↑d ≤ F.order) ∧ F.homogeneousComponent d = f

theorem main : ∀ (K : Type) [Field K] [Algebra ℚ K] (n : ℕ)
    (Z W : Set (Fin n → K)), Z.Finite → W.Finite →
    ∀ (d e : ℕ) (f g : MvPowerSeries (Fin n) K),
      harmonic Z d f → harmonic W e g → harmonic (Z + W) (d + e) (f * g) := by
  sorry

end OMA.S_arxiv_2407_06511
