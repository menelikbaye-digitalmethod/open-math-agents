import Mathlib

/-!
# Integrate Radon-Nikodym derivatives against Lebesgue measure

Source: https://mathoverflow.net/questions/365225
Credit: @pankajarm

What is stated:
It is false in general that for a compact set K in R^2 and sequences of finite measures
Xi_n = xi_n dLeb|_K and Lambda_n = lambda_n dLeb|_K with strictly positive measurable densities
satisfying 0 < xi_n <= lambda_n < infty, weak convergence Xi_n -> Xi, Lambda_n -> Lambda, and
kappa_n := (xi_n / lambda_n) dLeb|_K -> kappa (with Lambda not absolutely continuous with
respect to Leb|_K, Leb|_K << Lambda, and Xi << Lambda) implies
kappa = (dXi / dLambda) dLeb|_K.

Reading choices:
- We state the negation of the universal implication, equivalently the existence of a compact
  set K in R^2 and explicit sequences Xi_n, Lambda_n, kappa_n with weak limits Xi, Lambda, kappa
  satisfying all hypotheses of the question while kappa != (dXi / dLambda) dLeb|_K.
- Weak convergence of finite measures on R^2 is formalized in the standard sense: for every
  bounded continuous function phi : R^2 -> R, the integrals of phi against mu_n converge to the
  integral of phi against mu (which implies convergence against continuous, Lipschitz, and
  smooth test functions).
- We include the optional parenthetical assumption Leb|_K << Lambda from the question so that
  the Radon-Nikodym derivative dXi / dLambda is uniquely determined Leb|_K-a.e., making the
  counterexample strictly stronger.
- All limit measures Xi, Lambda, kappa are finite measures supported on K (assigning zero
  measure to K^c).

Asks left out:
- The open-ended background request for references on absolutely continuous parts of random
  fields and random measures in white-noise limits.

How it is settled:
Refuted via an explicit counterexample on K = [0, 1]^2: take xi_n = 1 and
lambda_n = 1 on alternating vertical strips of width 2^(-n-1), 3 on the complementary strips,
plus (n + 2)^2 on [0, 1/(n+2)]^2. Then Xi_n = mu -> mu, Lambda_n -> 2*mu + delta_0 (which
satisfies mu << Lambda and not Lambda << mu), and dXi/dLambda = 1/2 mu-a.e., whereas
kappa_n -> (2/3)*mu != (1/2)*mu.
-/

namespace OMA.S_mo_365225

open MeasureTheory Filter Topology

/-- Weak convergence of measures on `ℝ × ℝ`: integrals of every bounded continuous real-valued
function converge. -/
def WeaklyConverges (μs : ℕ → Measure (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ φ : BoundedContinuousFunction (ℝ × ℝ) ℝ,
    Tendsto (fun n => ∫ x, φ x ∂(μs n)) atTop (𝓝 (∫ x, φ x ∂μ))

theorem main :
    ¬ ∀ (K : Set (ℝ × ℝ))
        (ξ lam : ℕ → ℝ × ℝ → ENNReal)
        (Ξ Λ κ : Measure (ℝ × ℝ)),
      IsCompact K →
      let μ : Measure (ℝ × ℝ) := volume.restrict K
      (∀ n, Measurable (ξ n)) →
      (∀ n, Measurable (lam n)) →
      (∀ n x, x ∈ K → 0 < ξ n x ∧ ξ n x ≤ lam n x ∧ lam n x < ⊤) →
      IsFiniteMeasure Ξ →
      IsFiniteMeasure Λ →
      IsFiniteMeasure κ →
      Ξ Kᶜ = 0 →
      Λ Kᶜ = 0 →
      κ Kᶜ = 0 →
      WeaklyConverges (fun n => μ.withDensity (ξ n)) Ξ →
      WeaklyConverges (fun n => μ.withDensity (lam n)) Λ →
      WeaklyConverges (fun n => μ.withDensity (fun x => ξ n x / lam n x)) κ →
      ¬ (Λ ≪ μ) →
      μ ≪ Λ →
      Ξ ≪ Λ →
      κ = μ.withDensity (Ξ.rnDeriv Λ) := by
  sorry

end OMA.S_mo_365225
