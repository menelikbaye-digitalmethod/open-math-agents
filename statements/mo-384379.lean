import Mathlib

/-!
# A lemma concerning conjugations and normal subgroups (related to a theorem of Frobenius)

Source: https://mathoverflow.net/questions/384379
Credit: @faddat

The question is about the following lemma, quoted from the post:

  (Brauer's Lemma): Let `G` be any group, and `N ◁ G` a finite normal subgroup. Then for any
  `g ∈ G` and `n ∈ N` we have `(gn)^{|N|} ∼ g^{|N|}` (where `|·|` denotes the cardinality, and
  `∼` denotes the conjugation relation).

The post asks for references to, consequences of, and other proofs of this lemma. We formalize
the lemma itself, exactly as quoted: `G` is an arbitrary (possibly infinite) group, `N` is a
normal subgroup whose underlying set is finite, `|N|` is `Nat.card N`, and the conjugation
relation is Mathlib's `IsConj` (conjugacy in `G`).
-/

namespace OMA.S_mo_384379

/-- Brauer's lemma: if `N` is a finite normal subgroup of `G`, `g ∈ G` and `n ∈ N`, then
`(g n)^|N|` is conjugate to `g^|N|`. -/
theorem main : ∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Finite N] (g : G),
    ∀ n ∈ N, IsConj ((g * n) ^ Nat.card N) (g ^ Nat.card N) := by
  sorry

end OMA.S_mo_384379
