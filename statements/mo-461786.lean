import Mathlib

open scoped Matrix Matrix.Norms.Frobenius
open MeasureTheory

namespace OMA.S_mo_461786

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def driftMatrix (m l k : ℝ) : Mat :=
  !![0, 1; -k/m, -l/m]

noncomputable def noiseCov (m : ℝ) : Mat :=
  !![0, 0; 0, 1/m^2]

noncomputable def equilibriumCov (m l k : ℝ) : Mat :=
  !![1/(2*l*k), 0; 0, 1/(2*l*m)]

noncomputable def propagation (A : Mat) (t : ℝ) : Mat :=
  NormedSpace.exp (t • A)

noncomputable def crossNoise (A B : Mat) (s t : ℝ) : Mat :=
  ∫ u in (0 : ℝ)..s, propagation A (s-u) * B * propagation Aᵀ (t-u)

noncomputable def impulse (r₁ r₂ t : ℂ) : ℂ :=
  if r₁ = r₂ then t * Complex.exp (r₁*t)
  else (Complex.exp (r₁*t)-Complex.exp (r₂*t))/(r₁-r₂)

noncomputable def impulseVel (r₁ r₂ t : ℂ) : ℂ :=
  if r₁ = r₂ then (1+r₁*t) * Complex.exp (r₁*t)
  else (r₁*Complex.exp (r₁*t)-r₂*Complex.exp (r₂*t))/(r₁-r₂)

theorem main :
    (∀ (A B : Mat) (s t : ℝ),
      crossNoise A B s t =
        (∫ u in (0 : ℝ)..s, propagation A u * B * propagation Aᵀ u) * propagation Aᵀ (t-s)) ∧
    (∀ m l k : ℝ, m ≠ 0 → l ≠ 0 → k ≠ 0 →
      let A := driftMatrix m l k;
      let B := noiseCov m;
      let P := equilibriumCov m l k;
      A*P + P*Aᵀ = -B ∧
        ∀ s t : ℝ, crossNoise A B s t =
          (P-propagation A s * P * propagation Aᵀ s) * propagation Aᵀ (t-s)) ∧
    (∀ r₁ r₂ : ℂ,
      impulse r₁ r₂ 0 = 0 ∧ impulseVel r₁ r₂ 0 = 1 ∧
      ∀ t : ℂ, HasDerivAt (impulse r₁ r₂) (impulseVel r₁ r₂ t) t ∧
        HasDerivAt (impulseVel r₁ r₂)
          ((r₁+r₂)*impulseVel r₁ r₂ t-(r₁*r₂)*impulse r₁ r₂ t) t) := by
  sorry

end OMA.S_mo_461786
