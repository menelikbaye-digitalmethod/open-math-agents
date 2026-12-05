import Mathlib

/-!
# Strong maximum principle for a PDE with coefficient in L^1

Source: https://mathoverflow.net/questions/373545
Credit: @pankajarm

What is stated:
Refutation of the strong maximum principle question: for every dimension n >= 3, setting
N = 2n / (n - 2) and taking the smooth bounded open unit ball U = B(0, 1) in R^n, there exist
a potential R in L^1(U) with R >= -1 on U and a smooth function phi_0 on R^n satisfying
0 <= phi_0 <= 1 on closedBall 0 1, phi_0 = 1 on the boundary sphere 0 1, solving the weak
elliptic PDE -Delta phi_0 + R phi_0 + phi_0^(N-1) = 0 against all C^1 compactly supported test
functions in U, and minimizing the energy functional I(phi) over all perturbations phi_0 + psi
with psi in C_c^1(U), yet phi_0 is not bounded below by any positive constant (not even a.e.
on U).

Reading choices:
We work on EuclideanSpace R (Fin n) with Lebesgue measure volume, taking U = Metric.ball 0 1
(a bounded open subset of R^n with smooth boundary). The weak solution and energy-minimization
properties are tested against all C^1 functions psi with compact support contained in U. Since
phi_0 is smooth on R^n, it automatically lies in W^{1,2}(U) inter L^infty(U). For the negative
conclusion, we prove that no c > 0 satisfies c <= phi_0 almost everywhere on U (which in
particular rules out any pointwise positive lower bound on U).

Asks left out:
None; the question is a single yes/no question answered negatively across all dimensions n >= 3.

How it is settled:
Disproved using the radial counterexample from the posted answer with alpha = 2:
phi_0(x) = ||x||^2 and R(x) = 2n / ||x||^2 - ||x||^(2(N-2)) (with R(0) = 0). Since n >= 3,
R is in L^1(B(0, 1)) and R >= 0 >= -1 on B(0, 1). Integration by parts against any C_c^1(U) test
function yields the weak PDE, convexity of the gradient squared, R >= 0, and Young's inequality
for |t|^N yield energy minimization, and phi_0(x) = ||x||^2 vanishes at 0 so no positive a.e.
lower bound exists on B(0, 1).
-/

namespace OMA.S_mo_373545

noncomputable def energy (n : ℕ) (R φ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ((1 / 2 : ℝ) * (‖gradient φ x‖ ^ 2 + R x * (φ x) ^ 2) +
      ((n : ℝ) - 2) / (2 * (n : ℝ)) * |φ x| ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2)))

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
      let N : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
      ∃ (R φ₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MeasureTheory.IntegrableOn R U MeasureTheory.volume ∧
        (∀ x ∈ U, -1 ≤ R x) ∧
        ContDiff ℝ ⊤ φ₀ ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, φ₀ x = 1) ∧
        (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
            ∫ x in U,
              (inner ℝ (gradient φ₀ x) (gradient ψ x) +
                R x * φ₀ x * ψ x + (φ₀ x) ^ (N - 1) * ψ x) = 0) ∧
        (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
            energy n R φ₀ ≤ energy n R (φ₀ + ψ)) ∧
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(MeasureTheory.volume.restrict U), c ≤ φ₀ x := by
  sorry

end OMA.S_mo_373545
