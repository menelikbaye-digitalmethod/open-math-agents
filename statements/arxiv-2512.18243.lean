import Mathlib

/-!
# Minimality at height at most two in a terminal toric cone

Keng-Hung Steven Lin, *On the Nash Problem over 3-Fold Terminal Singularities of Type cAx/2*,
Proposition 3.4, in its cone-local lattice formulation using Proposition 3.1(2).
https://arxiv.org/abs/2512.18243

The lattice points of the cone form the additive monoid C, R consists of
primitive ray generators, and S consists of the lattice points in relative
interiors of singular faces. Neither the origin nor a primitive ray generator
lies in S, since the zero face and rays are regular. The terminal height
identity characterizes the points of height at most one. The conclusion uses
the cone order of Definition 3.2 and applies throughout S.
-/

namespace OMA.S_arxiv_2512_18243

abbrev Lattice (d : ℕ) := Fin d → ℤ

theorem main : ∀ (d : ℕ) (_hd : 3 ≤ d) (C : AddSubmonoid (Lattice d))
    (R S : Set (Lattice d)) (height : Lattice d →+ ℚ)
    (hray : ∀ v ∈ R, height v = 1)
    (hterminal : {v | v ∈ C ∧ height v ≤ 1} = {0} ∪ R)
    (hsingular : S ⊆ (C : Set (Lattice d)) \ ({0} ∪ R))
    (w : Lattice d), w ∈ S → height w ≤ 2 →
    ∀ u ∈ S, (∃ a ∈ C, w = u + a) → w = u := by
  sorry

end OMA.S_arxiv_2512_18243
