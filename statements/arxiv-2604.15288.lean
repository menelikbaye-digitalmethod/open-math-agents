import Mathlib

/-!
# The front-door functional on the canonical front-door graph

Source: https://arxiv.org/abs/2604.15288 (Carol Wu, Elina Robeva, Generalization of Pearl's Front-Door
Criterion, Theorem 1.1 (Main Theorem), special case of the graph of Example 2.2 (b))

> Let $\X, \Y, \Z \subset \V$ be disjoint. Suppose $\Z$ satisfies the following criterion relative to
> $(\X, \Y)$: (i) There are no open back-door paths from $\X$ to $\Z$. (ii) There are no open, proper
> front-door paths from $\X$ to $\Y$ given $\Z$. Then, the causal effect is determined by the front-door
> functional $P(\y \mid \operatorname{do}(\x := \x^*)) = \sum_\z P(\z | \x^*) \sum_\x P(\y | \z,\x)P(\x)$.

and Example 2.2 (b): for the graph `X → Z → Y` with a latent confounder `U` of `X` and `Y`,
> $P_X(y) = \sum_z P(z \mid x^*) \sum_x P(y \mid z, x) P(x)$.

What is stated: the special case of the Main Theorem for the canonical front-door graph
`U → X → Z → Y`, `U → Y` with one latent variable `U` (this `Z` satisfies (i) and (ii)), with all
variables finite-valued. The general graphical theorem is not stated here. Under the paper's standing
assumption that the observed distribution `P(x, z, y)` is strictly positive, the causal effect defined by
the truncated factorization equals the front-door functional, for every `x*` and `y`.

Conventions: the variables take values in arbitrary finite types `U`, `X`, `Z`, `Y`. A distribution that
factorizes according to the graph is given by its kernels `pU u = P(u)`, `pX u x = P(x | u)`,
`pZ x z = P(z | x)`, `pY z u y = P(y | z, u)` (nonnegative reals, each summing to `1`), so
`P(u, x, z, y) = pU u * pX u x * pZ x z * pY z u y`. The observed distribution `obs` is the marginal over
`u`; `obsXZ` and `obsX` are its marginals and conditional probabilities are quotients of marginals.
Following the paper's truncated factorization, `P(y | do(X = x*)) = ∑ u, ∑ z, P(u) P(z | x*) P(y | z, u)`.
-/

namespace OMA.S_arxiv_2604_15288

variable {U X Z Y : Type} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]

/-- The observed joint distribution `P(x, z, y) = ∑_u P(u) P(x | u) P(z | x) P(y | z, u)`. -/
def obs (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : Z → U → Y → ℝ)
    (x : X) (z : Z) (y : Y) : ℝ :=
  ∑ u, pU u * pX u x * pZ x z * pY z u y

/-- The observed marginal `P(x, z)`. -/
def obsXZ (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : Z → U → Y → ℝ)
    (x : X) (z : Z) : ℝ :=
  ∑ y, obs pU pX pZ pY x z y

/-- The observed marginal `P(x)`. -/
def obsX (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : Z → U → Y → ℝ) (x : X) : ℝ :=
  ∑ z, obsXZ pU pX pZ pY x z

/-- The causal effect `P(y | do(X = x*))`, by the truncated factorization (drop the factor of `X`). -/
def doEffect (pU : U → ℝ) (pZ : X → Z → ℝ) (pY : Z → U → Y → ℝ) (xs : X) (y : Y) : ℝ :=
  ∑ u, ∑ z, pU u * pZ xs z * pY z u y

/-- The front-door functional `∑_z P(z | x*) ∑_x P(y | z, x) P(x)` of the observed distribution. -/
noncomputable def frontDoor (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : Z → U → Y → ℝ)
    (xs : X) (y : Y) : ℝ :=
  ∑ z, (obsXZ pU pX pZ pY xs z / obsX pU pX pZ pY xs) *
    ∑ x, (obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z) * obsX pU pX pZ pY x

theorem main : ∀ (U X Z Y : Type) [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : Z → U → Y → ℝ),
    (∀ u, 0 ≤ pU u) → ∑ u, pU u = 1 →
    (∀ u x, 0 ≤ pX u x) → (∀ u, ∑ x, pX u x = 1) →
    (∀ x z, 0 ≤ pZ x z) → (∀ x, ∑ z, pZ x z = 1) →
    (∀ z u y, 0 ≤ pY z u y) → (∀ z u, ∑ y, pY z u y = 1) →
    (∀ x z y, 0 < obs pU pX pZ pY x z y) →
    ∀ (xs : X) (y : Y), doEffect pU pZ pY xs y = frontDoor pU pX pZ pY xs y := by
  sorry

end OMA.S_arxiv_2604_15288
