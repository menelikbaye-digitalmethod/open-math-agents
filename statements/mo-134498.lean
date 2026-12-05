import Mathlib

/-!
# Khintchine theorem - necessity of monotonicity in divergence condition

Source: https://mathoverflow.net/questions/134498
Credit: @isaiahadams7

The post asks:
'If $\sum_{q=1}^\infty\psi(q) = \infty
> $ and $\psi$ monotonically decreasing
  then $\lambda(\phi-approx)^c)=0$ (when
  $\psi(q) = q\phi(q)$, and
  $\phi-approx$ is the set of all
  $\theta$ such that there is an
  infinite number of solutions to
  $\|\theta - \frac{p}{q}\| < \phi(q)$).

I'm having trouble finding an example for the necessity of the monotonicity condition (=given a
function that is not, $\lambda(\phi-approx)=0$).'

`main` asserts that such an example exists: there is a nonnegative function `φ` on the positive
integers, with `ψ(q) = q φ(q)` not monotonically decreasing and `∑_{q ≥ 1} ψ(q) = ∞`, such that
the set of real `θ` having infinitely many solutions `(p, q)` of `|θ - p/q| < φ(q)` has Lebesgue
measure zero. The literature requests in the post are not formalized.

Reading choices:
* `φ : ℕ → ℝ` with `φ q ≥ 0`; only the values at `q ≥ 1` matter (the sum starts at `q = 1` and
  solutions require `q > 0`).
* Divergence `∑_{q=1}^∞ ψ(q) = ∞` is stated as the partial sums `∑_{q=1}^n q φ(q)` tending to
  `+∞`.
* `‖θ - p/q‖ < φ(q)` is read as `|θ - p/q| < φ(q)` with `p ∈ ℤ`, `q ∈ ℕ`, `q > 0`; a solution is
  a pair `(p, q)`. Since `p` ranges over all integers, this is the same as using the distance to
  the nearest integer.
* `θ` ranges over all of `ℝ` with Lebesgue measure `volume`; this implies the statement for
  `θ ∈ [0,1]`.
* The non-monotonicity of `ψ` is stated on the positive integers, as `¬ AntitoneOn ψ (Set.Ici 1)`
  (the value `ψ(0) = 0` plays no role). Khintchine's theorem itself already forces this.
* The answer is read as yes: `main` is the existence of such a counterexample.

Disclosure: the only answer (Mumtaz Hussain) points to Cassels, Harman and the ubiquity framework
for the proof of Khintchine's theorem, without giving a counterexample; the comments give
references (Bugeaud) and the crosspost. The post mentions Duffin and Schaeffer as the source of
the example.
-/

open MeasureTheory Filter

namespace OMA.S_mo_134498

/-- There is a nonnegative `φ` with `ψ(q) = q φ(q)` not decreasing and `∑ ψ(q) = ∞` such that
almost no real `θ` has infinitely many solutions `(p, q)`, `q > 0`, of `|θ - p/q| < φ(q)`. -/
theorem main : ∃ φ : ℕ → ℝ, (∀ q, 0 ≤ φ q) ∧
    ¬ AntitoneOn (fun q : ℕ => (q : ℝ) * φ q) (Set.Ici 1) ∧
    Tendsto (fun n : ℕ => ∑ q ∈ Finset.Icc 1 n, (q : ℝ) * φ q) atTop atTop ∧
    volume {θ : ℝ | {pq : ℤ × ℕ | 0 < pq.2 ∧
      |θ - (pq.1 : ℝ) / (pq.2 : ℝ)| < φ pq.2}.Infinite} = 0 := by
  sorry

end OMA.S_mo_134498
