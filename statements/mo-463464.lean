import Mathlib

/-!
# Admissibility condition of wavelet functions

Source: https://mathoverflow.net/questions/463464
Credit: @zarnab222-dev

The asker takes the Mexican hat wavelet psi(t) = (1 - t^2) exp(-t^2/2) and states that the
normalization constant giving it unit energy is k = 2/(sqrt(3) pi^(1/4)), the value of
Addison's handbook (Eq. 2.10). This states that claim: the L^2 energy over the real line of
k * psi, namely the Lebesgue integral of (k * psi(t))^2 over t in the reals, equals 1.
Here pi^(1/4) is the real power Real.pi ^ (1/4 : Real).
-/

namespace OMA.S_mo_463464

/-- The unnormalized Mexican hat wavelet, the negative second derivative of exp(-t^2/2). -/
noncomputable def mexicanHat (t : ℝ) : ℝ := (1 - t ^ 2) * Real.exp (-t ^ 2 / 2)

/-- The claimed normalization constant 2/(sqrt(3) pi^(1/4)). -/
noncomputable def normConst : ℝ := 2 / (Real.sqrt 3 * Real.pi ^ ((1 : ℝ) / 4))

theorem main : ∫ t : ℝ, (normConst * mexicanHat t) ^ 2 = 1 := by
  sorry

end OMA.S_mo_463464
