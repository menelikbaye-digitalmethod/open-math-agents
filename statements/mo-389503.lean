import Mathlib

/-!
# Zero derivative on a connected set

Source: https://mathoverflow.net/questions/389503
Credit: @xor2k

The post asks:

'Complex differentiability of a function f : A -> C for A a subset of C without isolated
points is defined as usual as the convegence of difference quotients
f'(a) = lim_{A ∋ z -> a} (f(z) - f(a)) / (z - a).
Assume that f is differentiable at every point of a connected set A with f'(a) = 0 for
every a in A. Does this imply that f is constant?'

`main` is the positive claim: for every connected set `A` of complex numbers without isolated
points and every `f : A → ℂ` whose derivative relative to `A` exists and is `0` at every point
of `A`, the function `f` is constant.

Reading choices.
* 'Connected' is `IsConnected A` for the topology of `ℂ` (nonempty and not the union of two
  disjoint nonempty relatively open pieces). No further regularity of `A` is assumed, as in
  the post (which sets aside open sets and 'not too irregular' curves as easy cases).
* 'Without isolated points': every `a ∈ A` lies in the closure of `A \ {a}`.
* `f` is a function on `A` only (the subtype `↥A`). The limit 'A ∋ z -> a' is the limit along
  the punctured neighbourhood filter `𝓝[≠] a` of the subspace `A`, that is, over points
  `z ∈ A`, `z ≠ a`, tending to `a`. The hypothesis says that this limit of the difference
  quotient exists and equals `0` at every `a ∈ A`.
* 'Constant' is: there is `c` with `f z = c` for all `z ∈ A`.

The dump of the page used here (it ends in April 2024) contains no answers, so none was
accepted; later answers were not available.
-/

namespace OMA.S_mo_389503

open Filter Topology

/-- A function on a connected set `A ⊆ ℂ` without isolated points whose derivative relative
to `A` vanishes at every point of `A` is constant. -/
theorem main :
    ∀ (A : Set ℂ) (f : A → ℂ),
      IsConnected A →
      (∀ a ∈ A, a ∈ closure (A \ {a})) →
      (∀ a : A, Tendsto (fun z : A => (f z - f a) / ((z : ℂ) - (a : ℂ))) (𝓝[≠] a) (𝓝 0)) →
        ∃ c : ℂ, ∀ z : A, f z = c := by
  sorry

end OMA.S_mo_389503
