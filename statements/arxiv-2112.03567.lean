import Mathlib

/-!
# Rationality of the planar cone heat-kernel exponents

Luc Hillairet, Helen Jenne and Kilian Raschel, *Lattice walks confined to an octant in
dimension 3: (non-)rationality of the second critical exponent*, Proposition 3.
https://arxiv.org/abs/2112.03567

For a planar wedge of opening angle β, the exponent formula used in Proposition 3
is j times π / β plus k, with j and k positive integers. Every exponent in this
family has the same rationality as π / β.
-/

namespace OMA.S_arxiv_2112_03567

theorem main : ∀ (β : ℝ), 0 < β → ∀ (j k : ℕ), 0 < j → 0 < k →
    (Irrational ((j : ℝ) * (Real.pi / β) + (k : ℝ)) ↔ Irrational (Real.pi / β)) := by
  sorry

end OMA.S_arxiv_2112_03567
