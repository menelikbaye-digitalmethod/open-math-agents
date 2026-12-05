import Mathlib

/-!
# Entire function which modulus grows only along the real axis (the sharp version)

Source: https://mathoverflow.net/questions/368693
Credit: @isaiahadams7

The post asks:
'Let me put the sharp version of the question. Can the modulus of entire function decay for all directions in the
complex plane except the positive real axis?'

`main` states that there is an entire function `f : ℂ → ℂ` such that `f (r * w)` tends to `0` as the real number `r`
tends to `+∞` for every direction `w` (a complex number of norm `1`) other than `w = 1`, while `‖f r‖` tends to `+∞`
as the real number `r` tends to `+∞`. The weaker variant in the last paragraph of the post (decay outside a parabolic
region) and the request for references are not covered.

Reading choices:
* An entire function is a function `ℂ → ℂ` that is complex differentiable everywhere: `Differentiable ℂ f`.
* A direction is a unit complex number `w`; the ray in direction `w` is `{r * w : r ≥ 0}`, and the positive real axis is
  the ray with `w = 1`. Decay of the modulus along the direction `w` is read as `f (r * w) → 0` as `r → +∞`
  (equivalent to `‖f (r * w)‖ → 0`). Decay is required along each ray separately; no uniformity in the direction is
  asked, since the post speaks of directions.
* 'except the positive real axis' must exclude trivial examples such as `f = 0`. Following the title ('modulus grows
  only along the real axis') it is read as: the modulus grows without bound along the positive real axis,
  `‖f r‖ → +∞` as `r → +∞`. This implies the weaker reading that `f` merely fails to decay there.
* The answer is read as yes: `main` is the existence of such an entire function.

Disclosure: the thread has no answers. In a comment, Alexandre Eremenko says the question was already answered at
mathoverflow.net/questions/190837 (we did not read that thread; by his comment it contains such an example). Anna
replies that Anver Kiro gave an explicit Taylor series example at mathoverflow.net/q/191663 that seems divergent
for `|z| > 1`; Eremenko agrees that the Taylor series answer makes no sense and says the correct one is the first
answer. No comment gives a construction or proof in this thread. Examples of this kind are classical
(Mittag-Leffler); the function used in the accompanying proof is the Laplace transform of `t ^ (-t)`.
-/

open Filter Topology

namespace OMA.S_mo_368693

/-- There is an entire function whose values tend to `0` along every ray from the origin other than the positive
real axis, and whose modulus tends to `+∞` along the positive real axis. -/
theorem main : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → Tendsto (fun r : ℝ => f ((r : ℂ) * w)) atTop (𝓝 0)) ∧
    Tendsto (fun r : ℝ => ‖f (r : ℂ)‖) atTop atTop := by
  sorry

end OMA.S_mo_368693
