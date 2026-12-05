import Mathlib

/-!
# Connected sets with large boundary in a multigraph

Source: https://mathoverflow.net/questions/408944
Credit: @marcusbuffett
-/

namespace OMA.S_mo_408944

open scoped BigOperators

open Finset

/-- The degree sum counts incident arrows with multiplicity. Each arrow is
counted at both ends when both ends have underlying degree at least three. -/
theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (src dst : E → V),
      G.Connected →
      (∀ e, G.Adj (src e) (dst e)) →
      (∀ v w, Relation.ReflTransGen (fun a b => ∃ e, src e = a ∧ dst e = b) v w) →
      (∀ v, #{e : E | src e = v} = #{e : E | dst e = v}) →
      let H : Finset V := univ.filter (fun v => 3 ≤ G.degree v)
      let N := ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v})
      ∃ S : Set V, (G.induce S).Connected ∧
        N ≤ 2 * #H * Nat.card {e : E // src e ∈ S ∧ dst e ∉ S} := by sorry

end OMA.S_mo_408944
