import Mathlib

/-!
# MathOverflow 337763: Concerning the definition of a 2-crossed module

Source: https://mathoverflow.net/questions/337763
Credit: @YevhenDiachenko0

The post considers the chain of groups `G → Aut(G) → Aut(Aut(G)) → ⋯`, each map being the map
to inner automorphisms (so each consecutive pair is a crossed module like `(inn : G → Aut(G), ev)`),
and asserts (unless I'm making a silly error, in the asker's words) that this chain no longer has the
property that boundary squared is zero. We state this claim: there is a group `G` for which the
composite `G → Aut(G) → Aut(Aut(G))` of the two inner-automorphism maps is not the trivial
homomorphism. Here `MulAut.conj` is the map `g ↦ (x ↦ g x g⁻¹)`.
-/

namespace OMA.S_mo_337763

theorem main : ∃ (G : Type) (_ : Group G),
    (MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) ≠ 1 := by
  sorry

end OMA.S_mo_337763
