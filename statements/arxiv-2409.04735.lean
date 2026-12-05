import Mathlib

/-!
# Orbit size from the semisimple centralizer

Masoud Kamgarpour, GyeongHyeon Nam, Bailey Whitbread, and Stefano Giannini,
*Counting points on generic character varieties*, Lemma 39.
https://arxiv.org/abs/2409.04735

The finite group acts on the additive space containing the Jordan components.
The subgroup stabilizing the semisimple component is the Levi centralizer.
The decomposition hypothesis records uniqueness of the equivariant Jordan components.
The orbit of their sum has size the ambient group order times the nilpotent orbit size,
divided by the order of that centralizer.
-/

namespace OMA.S_arxiv_2409_04735

open MulAction

theorem main : ∀ {G X : Type*} [Group G] [Finite G] [AddMonoid X] [DistribMulAction G X]
    (s n : X), (∀ g : G, g • (s + n) = s + n → g • s = s ∧ g • n = n) →
    Nat.card (orbit G (s + n)) =
      Nat.card G * Nat.card (orbit (stabilizer G s) n) / Nat.card (stabilizer G s) := by
  sorry

end OMA.S_arxiv_2409_04735
