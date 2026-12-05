import Mathlib

/-!
# Function series of normal lower semi-continuous functions

Source: https://mathoverflow.net/questions/371093
Credit: @xor2k

The post defines, for a real-valued `f` on a topological space `X`,
'f^*(x) = inf { sup { f(y) : y in U } : U in N(x) }, where N(x) is the neighborhood system
at x. The lower limit of f at x is defined dually and denoted by f_*. The f^* and f_* are
extended real-valued functions on X'. 'A real-valued function is called normal lower
semi-continuous if (f^*)_* = f at each point of X.'

Posing sentences (quoted from the post):
'Suppose that there exists a decreasing sequence {U_n} of open sets. Define f_n(x) = 1 for
x in X \ cl(U_n), 0 for x in cl(U_n). [...] Set f(x) = sum_{n >= 1} 2^{-n} f_n(x). Then f is
also normal semi-contionus function. Being semi-continuous function of f is clear. But I
can't prove to be normal of f. [...] How can I prove this?'

Reading choices:
* `X` is an arbitrary topological space (the post assumes nothing more), `U` a sequence of
  open sets that is decreasing for inclusion (`Antitone U`).
* Indexing: the post's `U_n` for `n >= 1` is `U (n - 1)` here, so the weight of the term of
  `U k` is `2^{-(k+1)}`, i.e. `f x = sum_{k >= 0} (1/2)^(k+1) * f_k x`.
* `f^*` and `g_*` are computed in `EReal` (extended reals), with infimum / supremum over all
  neighborhoods `s` in the filter `nhds x`, exactly as in the post's formula; `(f^*)_*` is the
  lower limit of the extended real function `f^*`.
* The claim asked is that `f` is normal lower semi-continuous: stated as `f` lower
  semicontinuous (the part the post calls clear) together with `(f^*)_* = f` at every point.
  The post's remark that each `f_n` is normal is a premise, not stated separately.

Disclosure: the dump of the page (April 2024) has one answer (id 371251, not accepted) that
settles the question by computing the level sets `{f < lambda}` as closures of the `U_k`
(with slightly off indices). Later answers were not available.
-/

namespace OMA.S_mo_371093

open Filter Topology

/-- The upper limit `g^*(x) = inf over neighborhoods s of x of sup over s of g`. -/
noncomputable def upperLim {X : Type} [TopologicalSpace X] (g : X → EReal) (x : X) : EReal :=
  ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, g y

/-- The lower limit `g_*(x) = sup over neighborhoods s of x of inf over s of g`. -/
noncomputable def lowerLim {X : Type} [TopologicalSpace X] (g : X → EReal) (x : X) : EReal :=
  ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, g y

/-- Normal lower semi-continuity as in the post: `(f^*)_* = f` at each point. -/
def IsNormal {X : Type} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  ∀ x, lowerLim (upperLim (fun y => (f y : EReal))) x = (f x : EReal)

/-- `fn U k` is the characteristic function of `X \ closure (U k)`. -/
noncomputable def fn {X : Type} [TopologicalSpace X] (U : ℕ → Set X) (k : ℕ) : X → ℝ :=
  (closure (U k))ᶜ.indicator 1

/-- The series `f x = sum over k of 2^{-(k+1)} * fn U k x`. -/
noncomputable def fSum {X : Type} [TopologicalSpace X] (U : ℕ → Set X) (x : X) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * fn U k x

theorem main : ∀ (X : Type) [TopologicalSpace X] (U : ℕ → Set X),
    (∀ k, IsOpen (U k)) → Antitone U →
      LowerSemicontinuous (fSum U) ∧ IsNormal (fSum U) := by
  sorry

end OMA.S_mo_371093
