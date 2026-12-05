import Mathlib

/-!
# Units of hyperelliptic curves over 𝔽₂: Types 1 and 2 have trivial unit group

Source: https://arxiv.org/abs/2306.04838, Theorem 4.6 (Justin Chen and Vishal Muthuvel)
Credit: @marcusbuffett

The paper studies the rings `𝔽₂[x, y] / (y ^ 2 + g y + h)` with `g, h ∈ 𝔽₂[x]`. Up to
automorphisms of `𝔽₂[x, y]`, every such ring has a minimal representative `(g, h)`, and
Theorem 3.2 / Definition 3.3 sort the minimal representatives into three types:

* Type 1: `2 deg g < deg h` and `deg h` is odd;
* Type 2: `2 deg g = deg h`;
* Type 3: `deg g > deg h`.

Theorem 4.6: if `(g, h)` is of Type 1, or of Type 2 with `deg g > 0`, then the unit group of
`𝔽₂[x, y] / (y ^ 2 + g y + h)` is trivial. (The paper conjectures that Type 3 rings always
have nontrivial units; that conjecture is not stated here.)

The ring `𝔽₂[x, y] / (y ^ 2 + g y + h)` is written as `AdjoinRoot (y ^ 2 + g y + h)` over
`𝔽₂[x]`, with `y` the adjoined root. The degree conditions use `natDegree`; in both types
`h ≠ 0`, and for `g = 0` the Type 1 condition `2 deg g < deg h` with `deg 0 = -∞` agrees with
`0 < natDegree h`, which holds because `deg h` is odd.
-/

namespace OMA.S_arxiv_2306_04838

open Polynomial

/-- The polynomial `y ^ 2 + g y + h` over `𝔽₂[x]`, in the variable `y`. -/
noncomputable def curve (g h : (ZMod 2)[X]) : (ZMod 2)[X][X] := X ^ 2 + C g * X + C h

/-- Type 1 and Type 2 of Definition 3.3 (the latter with `deg g > 0`), the hypotheses of
Theorem 4.6. -/
def TypeOneOrTwo (g h : (ZMod 2)[X]) : Prop :=
  (2 * g.natDegree < h.natDegree ∧ Odd h.natDegree) ∨
    (2 * g.natDegree = h.natDegree ∧ 0 < g.natDegree)

/-- Theorem 4.6: for `(g, h)` of Type 1, or of Type 2 with `deg g > 0`, every unit of
`𝔽₂[x, y] / (y ^ 2 + g y + h)` is `1`. -/
theorem main : ∀ g h : (ZMod 2)[X], TypeOneOrTwo g h →
    ∀ u : (AdjoinRoot (curve g h))ˣ, u = 1 := by
  sorry

end OMA.S_arxiv_2306_04838
