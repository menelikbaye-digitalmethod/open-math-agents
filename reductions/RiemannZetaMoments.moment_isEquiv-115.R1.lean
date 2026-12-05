import FormalConjectures.Paper.RiemannZetaMoments

/-!
Reduction of the fourth moment asymptotic of zeta. The Keating-Snaith conjecture
for every k (H1) is the hard open core; H2 is the proved finite-product identity
that turns its general constant into the explicit fourth-moment constant.
-/

-- Reduction RiemannZetaMoments.moment_isEquiv-115.R1 of moment_isEquiv₄
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1

open Complex Filter Real Asymptotics RiemannZetaMoments
open scoped Nat

/-- Keating-Snaith: the k-th moment of zeta has the predicted arithmetic constant. -/
def H1 : Prop := ∀ k : ℕ, moment k ~[atTop]
    fun T : ℝ => (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

/-- Proved finite-product identity: the fourth-moment product equals 24024 over 16 factorial. -/
def H2 : Prop := (∏ j ∈ Finset.range 4, (j ! : ℝ) / (j + 4) !) = (24024 : ℝ) / 16 !

theorem main : H1 → H2 → type_of% @RiemannZetaMoments.moment_isEquiv₄ := by
  intro h1 h2
  have hc : (24024 : ℝ) * arithmeticFactor 4 / 16 ! =
      arithmeticFactor 4 * ∏ j ∈ Finset.range 4, (j ! : ℝ) / (j + 4) ! := by
    calc
      (24024 : ℝ) * arithmeticFactor 4 / 16 ! = arithmeticFactor 4 * ((24024 : ℝ) / 16 !) := by ring
      _ = arithmeticFactor 4 * (∏ j ∈ Finset.range 4, (j ! : ℝ) / (j + 4) !) := by rw [← h2]
  simpa [hc, show 4 ^ 2 = 16 by norm_num] using (h1 4)

end OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1
