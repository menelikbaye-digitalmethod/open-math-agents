import Mathlib

/-!
# A differential operator analogy of certain fact in real analysis of smooth functions

Source: https://mathoverflow.net/questions/328734
Credit: @xor2k

The question (MathOverflow 328734) reads:
  Let $E\to M$ be a smooth vector bundle over a smooth manifold $M$.
  Let $D$ be a differential operator defined on the space $\Gamma(E)$ of smooth sections of $E$.
  We fix a section $s\in \Gamma(E)$.
  Assume that for every $x\in M$ there exist a natural number $n$ such that $D^n(s)(x)=0$.
  Does this imply that $D^k(s)=0$, for some $k\in \mathbb{N}$?
  If the answer is 'No', what about if we assume that $D$ is an elliptic operator and $M$ is a
  compact manifold?
  The motivation for this question is the following fact which I learned from the book of
  'R.P.Boas:A primer of real functions'. [a link]
  Fact: Assume that $f:\mathbb{R} \to \mathbb{R}$ is a smooth function with the property that for
  every $x\in \mathbb{R}$ there exist a natural number $n$ with $f^{(n)}(x)=0$. Then $f$ is a
  polynomial.

What is stated: the FIRST question only (the sentences from 'Assume that for every' to 'for some
$k\in \mathbb{N}$?'), as the claim that the implication holds. The post asks it for every smooth
vector bundle E over every smooth manifold M and every differential operator D on the sections
of E. Mathlib has no differential operators on sections of vector bundles, so `main` states the
claim for a part of that generality which Mathlib can express and which the post plainly
includes:
* M is a finite-dimensional real normed space `E` (that is, M = R^d up to a linear isomorphism;
  the letter `E` below is the manifold, not the bundle);
* the bundle is the trivial real line bundle, so that a smooth section is a smooth function
  `s : E → ℝ` (`ContDiff ℝ ∞`, written with the explicit exponent `((⊤ : ℕ∞) : WithTop ℕ∞)`,
  which is C-infinity and not real-analytic);
* D is the first-order differential operator of a smooth vector field `V : E → E`, namely
  `lieD V s = fun x => ds_x (V x)`, the derivative of `s` along `V` (`fderiv` is the Frechet
  derivative); `D^n` is the `n`-fold iterate `(lieD V)^[n]`, with `D^0 (s) = s`. Since `V` and
  `s` are smooth, every iterate is smooth, so `fderiv` is always a true derivative here.
`main` is universal over `E`, `V` and `s`. Since every such triple is an instance of the setting
of the post, a counterexample to `main` is a counterexample to the claim of the post, and the
answer to the first question is No. (For E = R and V = 1 the claim is true: that is the fact of
Boas quoted in the post, with k the degree of the polynomial plus one. So the stated class
contains the motivating case.)

Conventions:
* 'for every x there exist a natural number n such that D^n(s)(x) = 0' is vanishing at the point
  x (not in a neighbourhood), with n any natural number, zero allowed (`∃ n : ℕ`).
* 'D^k(s) = 0 for some k' is vanishing of the function `D^k (s)` at every point.

The claim is false. Counterexample: E = R^2 with coordinates (x, y), V = the constant field
(1, 0), so D = d/dx, and s(x, y) = psi(y) * x^(max (floor y) 0) where psi is smooth, vanishes
near every integer and is 1 at every half-integer. On the strip m < y < m + 1 (m >= 0) the
function is psi(y) * x^m, hence D^(m+1) s vanishes there, and s vanishes near the lines
y = integer; but D^k s = k! * psi(y) on the strip k < y < k + 1, which is not zero at
y = k + 1/2. In this example the hypothesis even holds with n >= 1 and with vanishing in a
neighbourhood of the point, and M is connected, so the two conventions above do not change the
answer.

Not stated: the second question (D elliptic and M compact). It is a different problem, which the
example above does not touch (R^2 is not compact and d/dx is not elliptic). The fact of Boas is
a premise of the post, not a question, and is not stated.

The page had no answers in the public data dump of April 2024; later answers and edits were not
seen.
-/

namespace OMA.S_mo_328734

/-- The first-order differential operator given by a vector field `V` on `E`: it sends a function
`s` to its derivative along `V`, that is to `x ↦ ds_x (V x)`. -/
noncomputable def lieD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (s : E → ℝ) : E → ℝ :=
  fun x => fderiv ℝ s x (V x)

/-- The claim of the first question for vector fields on finite-dimensional real normed spaces:
if `V` and `s` are smooth and for every point `x` some iterate `D^n s` of `D = lieD V` vanishes
at `x`, then some iterate `D^k s` vanishes identically. (False.) -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (V : E → E) (s : E → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s →
      (∀ x : E, ∃ n : ℕ, ((lieD V)^[n] s) x = 0) →
      ∃ k : ℕ, ∀ x : E, ((lieD V)^[k] s) x = 0 := by
  sorry

end OMA.S_mo_328734
