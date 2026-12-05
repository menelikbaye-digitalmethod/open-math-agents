import Mathlib

/-!
# Signed distance function and level set

Source: https://mathoverflow.net/questions/380071
Credit: @pankajarm

What is stated:
Refutation of part (1) of the asker's question. The asker considers a C^1 function phi on R^N
whose positivity set omega_phi = {x | phi(x) > 0} is bounded with non-empty boundary
partial omega_phi = phi^(-1)(0) on which grad phi != 0, a point x_0 with a unique closest point
y(0) in partial omega_phi, and a bounded C^1 perturbation psi on R^N. For small theta >= 0,
Y(theta) is the set of points y with phi(y) + theta * psi(y) = 0 achieving
d_{phi + theta * psi}(x_0) = |x_0 - y|. The theorem disproves the claim that there always exists
theta_0 > 0 and a selection y : [0, theta_0) -> R^N of Y that is continuous and differentiable
on [0, theta_0).

Reading choices:
We work in EuclideanSpace R (Fin N) for positive N and formalize C^1 as ContDiff R 1, non-zero
gradient as fderiv R phi x != 0, and boundedness of psi as the existence of M with |psi x| < M
for all x. In part (1), the asker wrote Y : [0, theta_0) -> phi^(-1)(0) as a slip for the
codomain R^N defined two lines earlier (y in Y(theta) subseteq R^N with phi(y) + theta * psi(y)
= 0); we use the intended definition of Y(theta). We also include x_0 not in closure (omega phi)
inside the negated universal statement so that d_{phi + theta * psi}(x_0) = +dist >= 0 matches
the asker's equation d_{phi + theta * psi}(x_0) = |x_0 - y| literally, which makes the refutation
strictly stronger. Differentiability on [0, theta_0) is formalized as DifferentiableOn R y
(Set.Ico 0 theta_0), which includes right-differentiability at theta = 0.

Asks left out:
Parts (2) and (3) asking for the limit and derivative of d_{phi + theta * psi}(x_0) as
theta -> 0, and the reference request on functional approaches to the signed distance function.

How it is settled:
Disproved in dimension N = 2 using a global smooth polynomial-rational realization of the posted
answer's local counterexample: phi(x_1, x_2) = -2*x_1 - x_1^2 + x_2^2 - x_2^4,
psi(x_1, x_2) = x_2^2 / (1 + x_2^2), and x_0 = (1, 0). On phi = 0 we have
|x - x_0|^2 = 1 + 2*x_1^2 + x_2^4, giving the unique minimizer y(0) = (0, 0), while for every
small theta > 0 any minimizer y(theta) = (u, v) in Y(theta) satisfies v^2 >= theta / 10, so
|v / theta| >= 1 / sqrt(10 * theta) blows up as theta -> 0+ and y cannot be differentiable at 0.
-/

namespace OMA.S_mo_380071

def omega {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 0 < f x}

open Classical in
noncomputable def signedDist {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if x ∈ omega f then -Metric.infDist x (frontier (omega f))
  else if x ∈ frontier (omega f) then 0
  else Metric.infDist x (frontier (omega f))

def minSet {N : ℕ} (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | φ y + θ * ψ y = 0 ∧ signedDist (fun z => φ z + θ * ψ z) x₀ = ‖x₀ - y‖}

theorem main :
    ¬ ∀ (N : ℕ), 0 < N →
      ∀ (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)),
        ContDiff ℝ 1 φ →
        Bornology.IsBounded (omega φ) →
        (frontier (omega φ)).Nonempty →
        φ ⁻¹' {0} = frontier (omega φ) →
        (∀ x ∈ frontier (omega φ), fderiv ℝ φ x ≠ 0) →
        x₀ ∉ closure (omega φ) →
        (∃! y₀, y₀ ∈ frontier (omega φ) ∧
          ‖x₀ - y₀‖ = Metric.infDist x₀ (frontier (omega φ))) →
        ContDiff ℝ 1 ψ →
        (∃ M : ℝ, ∀ x, |ψ x| < M) →
        ∃ θ₀ : ℝ, 0 < θ₀ ∧
          ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
            (∀ θ ∈ Set.Ico 0 θ₀, y θ ∈ minSet φ ψ x₀ θ) ∧
            ContinuousOn y (Set.Ico 0 θ₀) ∧
            DifferentiableOn ℝ y (Set.Ico 0 θ₀) := by
  sorry

end OMA.S_mo_380071
