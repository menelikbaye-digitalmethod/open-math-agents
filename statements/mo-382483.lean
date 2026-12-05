import Mathlib

/-!
# Monotonicity of Dirichlet form of Markov chain

Source: https://mathoverflow.net/questions/382483

The question: consider a continuous-time, irreducible Markov chain on a finite state space E with
jump rates R(x, y), reversible with respect to the measure π, started from an initial distribution
μ. Let μP_t be the distribution of the chain at time t, let f_t = μP_t / π, and let
D(√f_t) = ∑_{x,y} R(x,y) [√f_t(y) - √f_t(x)]² π(x). Is it true that D(√f_t) is decreasing along
the time?

The answer given here is no. `main` is the claim exactly as asked, and the proof file refutes it.

Reading. `stat` is π: positive, of total mass one (the question says that f_t tends to the constant
1), and in detailed balance with the rates. Irreducible means that every state is reached from
every other through jumps of positive rate. `p t x` is the probability μP_t(x); the distribution of
the chain is the solution of the Kolmogorov forward (master) equation
`d/dt p t x = ∑ y, (p t y * R y x - p t x * R x y)` for times `t ≥ 0`, started at the probability
distribution `p 0`, which is μ. Decreasing is read as nonincreasing on `[0, ∞)`; the refutation in
the proof file gives a strict increase, so it refutes strictly decreasing as well.

Asks left out: the same question for the entropy production E(f_t).

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_382483

theorem main :
    ∀ (S : Type) [Fintype S] (R : S → S → ℝ) (stat : S → ℝ) (p : ℝ → S → ℝ),
      (∀ x y, 0 ≤ R x y) →
      (∀ x y, Relation.ReflTransGen (fun i j => 0 < R i j) x y) →
      (∀ x, 0 < stat x) → ∑ x, stat x = 1 →
      (∀ x y, stat x * R x y = stat y * R y x) →
      (∀ x, 0 ≤ p 0 x) → ∑ x, p 0 x = 1 →
      (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => p s x)
        (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t) →
      AntitoneOn
        (fun t => ∑ x, ∑ y, R x y * (√(p t y / stat y) - √(p t x / stat x)) ^ 2 * stat x)
        (Set.Ici 0) := by
  sorry

end OMA.S_mo_382483
