import Mathlib

/-!
# Smoothness of vector fields with smooth flow

Source: https://mathoverflow.net/questions/80373
Credit: @pankajarm

What is stated:
We settle the regularity relation between a vector field X on R^n and its flow phi in
two complementary parts. First, on R^n for every n and k, if phi : R -> R^n -> R^n is a
flow of X on (-eps, eps) x R^n (satisfying phi 0 x = x and d/dt phi t x = X (phi t x))
that is jointly C^(k+1) on (-eps, eps) x R^n, then X is C^k on R^n (so at most one
derivative is lost). Second, this loss of one derivative is sharp even for global flows on
R: for every k : N, there exist a vector field X : R -> R and a global flow phi : R -> R -> R
satisfying phi 0 x = x, phi s (phi t x) = phi (s + t) x, and d/dt phi t x = X (phi t x)
such that phi is jointly C^(k+1) on R x R, X is C^k, and X is not C^(k+1).

Reading choices:
- We formalize the Euclidean case M = R^n explicitly asked in the question, using joint
  C^(k+1) regularity of the flow (t, x) |-> phi t x on (-eps, eps) x R^n (represented via
  ContDiffOn R (k + 1) (Function.uncurry phi)).
- Note that the sharpness construction gives a global flow that is jointly C^(k+1) on all
  of R x R (hence also C^(k+1) in x for every fixed t), while X fails to be C^(k+1).

Asks left out:
- The question also mentions general smooth (complete) manifolds M and per-time regularity
  (x |-> phi^t x being C^k for each fixed t separately without joint regularity in t); here
  we capture the Euclidean case M = R^n with joint regularity in (t, x).

How it is settled:
Part 1 follows directly by differentiating phi(t, x) at t = 0: X(x) = D(uncurry phi)(0, x)(1, 0),
which is C^k whenever uncurry phi is C^(k+1). Part 2 follows the posted answer on M = R:
take X(s) = 2 + s^k * |s| / (1 + s^(2*k+2)), which is C^k, not C^(k+1), and bounded in
[3/2, 5/2]; then h(x) = integral_0^x (1 / X(s)) ds is a C^(k+1) diffeomorphism R -> R,
and phi(t, x) = h^(-1)(h(x) + t) is a global C^(k+1) flow for X.
-/

namespace OMA.S_mo_80373

theorem main :
    (∀ (n k : ℕ) (ε : ℝ), 0 < ε →
      ∀ (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ x, φ 0 x = x) →
        (∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) →
        ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
          (Set.Ioo (-ε) ε ×ˢ Set.univ) →
        ContDiff ℝ (k : WithTop ℕ∞) X) ∧
    (∀ (k : ℕ), ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X) := by
  sorry

end OMA.S_mo_80373
