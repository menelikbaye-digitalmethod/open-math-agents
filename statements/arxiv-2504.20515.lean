import Mathlib

/-!
# A conserved quantity for homogeneous magnetic motion on a sphere

Vladimir Dragović, Borislav Gajić and Božidar Jovanović,
*Integrability of homogeneous exact magnetic flows on spheres*, Lemma 2.
https://arxiv.org/abs/2504.20515

Set A to the skew matrix of the magnetic field multiplied by charge parameter
over mass. In the block coordinates of the paper, the squared norm of A p
is the weighted sum of squared momenta in Lemma 2, with a zero block for the
last coordinate in odd dimension. The lemma states that this squared norm
minus the square of the constraint multiplier is constant along solutions.
-/

open Matrix

namespace OMA.S_arxiv_2504_20515

noncomputable def multiplier {n : ℕ} (m : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (q p : Fin n → ℝ) : ℝ :=
  p ⬝ᵥ (A *ᵥ q) - m⁻¹ * (p ⬝ᵥ p)

noncomputable def firstIntegral {n : ℕ} (m : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (q p : Fin n → ℝ) : ℝ :=
  (A *ᵥ p) ⬝ᵥ (A *ᵥ p) - (multiplier m A q p)^2

theorem main :
    ∀ (n : ℕ) (m : ℝ) (_hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℝ)
      (_hA : Aᵀ = -A) (q p : ℝ → Fin n → ℝ)
      (I : Set ℝ) (_hI : Convex ℝ I)
      (_hq : ∀ t ∈ I, q t ⬝ᵥ q t = 1) (_hp : ∀ t ∈ I, p t ⬝ᵥ q t = 0)
      (_qdot : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun s => q s i) (m⁻¹ * p t i) I t)
      (_pdot : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun s => p s i)
        ((A *ᵥ p t) i + multiplier m A (q t) (p t) * q t i) I t)
      (t u : ℝ) (_ht : t ∈ I) (_hu : u ∈ I),
      firstIntegral m A (q t) (p t) = firstIntegral m A (q u) (p u) := by
  sorry

end OMA.S_arxiv_2504_20515
