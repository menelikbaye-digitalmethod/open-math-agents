import Mathlib
/-! # Examples when Chirikov's Resonance Overlap Criterion fails to predict the onset of Chaos
https://mathoverflow.net/questions/73157

Twin resonances of one travelling wave in a nontwist rotor. On the angle cover the Hamiltonian is p³/3 + A cos(q-t), hence q' = p² and p' = A sin(q-t). Resonance with the wave of speed one occurs at two distinct actions. The local pendulum half-width is twice the square root of the amplitude divided by the absolute frequency shear (division inside the square root). The exact moving-frame energy forbids even a dense stroboscopic orbit on the overlap strip. We express this by two nonempty open energy windows which no stroboscopic orbit can visit both; both windows meet the midpoint of the overlap.
-/
namespace OMA.S_mo_73157
noncomputable def energy (A t q p : ℝ) := p^3/3 - p + A * Real.cos (q-t)
noncomputable def width (A p : ℝ) := 2 * Real.sqrt (A / |2*p|)
def Orbit (A : ℝ) (q p : ℝ → ℝ) : Prop := ∀ t, HasDerivAt q (p t ^ 2) t ∧ HasDerivAt p (A * Real.sin (q t-t)) t

theorem main : ∀ A : ℝ, 1 < A →
    ({p : ℝ | p^2 = 1} = {(-1 : ℝ), 1}) ∧
    (1 < width A (-1) ∧ 1 < width A 1) ∧
    (energy A 0 0 0 > 0 ∧ energy A 0 Real.pi 0 < 0) ∧
    ∀ q p : ℝ → ℝ, Orbit A q p →
      (∀ t, energy A t (q t) (p t) = energy A 0 (q 0) (p 0)) ∧
      ¬ ∃ n m : ℕ, let T := 2 * Real.pi; energy A 0 (q (n*T)) (p (n*T)) > 0 ∧ energy A 0 (q (m*T)) (p (m*T)) < 0 := by sorry
end OMA.S_mo_73157
