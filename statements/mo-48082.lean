import Mathlib
/-!
# Does the fundamental equality control finiteness?
Source: https://mathoverflow.net/questions/48082
Credit: @Aryan-Poonacha
‘Under the above assumption ($B$ is integral over $A$, not necessary finite over $A$), if we have $n = e_i f_i$, or equivalently,
$[ L:K ]$ $= l_A (B / \mathfrak{p}B)$, we can conclude that $B$ is in fact finite over $A$?’
No other asks. There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission's own and were not taken from the source.
A is a DVR with maximal ideal p, K its fraction field, L a finite extension of K, and B a subring of L containing A,
with fraction field L and integral over A. The fundamental equality is read as n = l_A(B/pB), as the source states.
-/
namespace OMA.S_mo_48082
theorem main : ∀ (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L]
    (B : Subalgebra A L) [IsFractionRing B L] [Algebra.IsIntegral A B],
    Module.length A (B ⧸ (IsLocalRing.maximalIdeal A • (⊤ : Submodule A B))) =
      (Module.finrank K L : ℕ∞) →
    Module.Finite A B := by
  sorry
end OMA.S_mo_48082
