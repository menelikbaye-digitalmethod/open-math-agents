import Mathlib

/-!
# Proof of Frobenius' $p$-nilpotency criterion

Source: https://mathoverflow.net/questions/416995
Credit: @lucataco

The question (asked by PiSquaredOverSix): can anyone suggest a proof of Frobenius' `p`-nilpotency
criterion (i.e. `N_G(H)/C_G(H)` is a `p`-group for every non-trivial `p`-subgroup `H` of `G`) that
does not run through Alperin's results on fusion? The asker allows basic results on the transfer
map of `G` into a Sylow `p`-subgroup, Burnside's `p`-complement theorem and Grün's theorems.

So the question asks for a proof of one named theorem, and it writes the criterion out. The
theorem is classical (Frobenius): a finite group `G` is `p`-nilpotent, that is, it has a normal
`p`-complement, if and only if `N_G(H)/C_G(H)` is a `p`-group for every non-trivial `p`-subgroup
`H` of `G`. The criterion is the direction from the condition on the quotients `N_G(H)/C_G(H)`
to `p`-nilpotency; the other direction is the easy one.

Status on the page: the question has no answer post. It was settled in the comments by references
to textbook proofs: Richard Lyons pointed to Theorems 4.2.5 and 14.4.7 of Marshall Hall's
*The Theory of Groups* (the asker replied that this works for him), Derek Holt to Theorem 5.26 of
Isaacs' *Finite Group Theory*, and Sean Eberhard to Robinson's *A Course in the Theory of Groups*.
The theorem is therefore not new; what is supplied here is a formal statement and, in the proof
file, a machine-checked proof that does not use Alperin's fusion theorem (it uses the transfer
of `G` into the quotient of a Sylow `p`-subgroup `P` by its focal subgroup, which is in Mathlib,
and a direct induction on the intersection of two Sylow `p`-subgroups).

What `main` states: for every finite group `G` and every prime `p`, the group `G` is
`p`-nilpotent if and only if `N_G(H)/C_G(H)` is a `p`-group for every non-trivial `p`-subgroup
`H` of `G`. Both directions are stated, so `main` contains the criterion of the question and its
converse.

Conventions and encoding.
* `G` is a finite group (`[Finite G]`): the criterion is a theorem about finite groups (the
  question is tagged finite-groups and speaks of a Sylow `p`-subgroup of `G`). `p` is a prime
  (`[Fact p.Prime]`).
* `IsPNilpotent p G` (`G` is `p`-nilpotent, i.e. has a normal `p`-complement): there is a normal
  subgroup `K` of `G` whose order is prime to `p` and whose index is a power of `p`.
* `FrobeniusCondition p G` is the condition of the question. A `p`-subgroup is a subgroup `H`
  with `IsPGroup p H` (every element has order a power of `p`); non-trivial is `H ≠ ⊥`. `N_G(H)`
  is `Subgroup.normalizer (H : Set G)` and `C_G(H)` is `Subgroup.centralizer (H : Set G)`. The
  quotient `N_G(H)/C_G(H)` is the quotient of the group `N_G(H)` by `C_G(H)` seen as a subgroup of
  `N_G(H)` (`subgroupOf`); it is a group because Mathlib knows that the centralizer is normal in
  the normalizer. It is required to be a `p`-group (`IsPGroup p`; for this finite quotient that
  means its order is a power of `p`, the trivial group included).

Not stated here: the requirement that the proof avoid Alperin's results on fusion is a
requirement on the method of proof, not a mathematical statement, so it is not part of `main`.
The other classical equivalent condition (`N_G(H)` is `p`-nilpotent for every non-trivial
`p`-subgroup `H`) is not mentioned in the question and is not stated either.
-/

universe u

namespace OMA.S_mo_416995

/-- `G` is `p`-nilpotent: it has a normal `p`-complement, that is, a normal subgroup `K` whose
order is prime to `p` and whose index is a power of `p`. -/
def IsPNilpotent (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ K : Subgroup G, K.Normal ∧ (Nat.card K).Coprime p ∧ ∃ n : ℕ, K.index = p ^ n

/-- The condition of Frobenius' criterion: for every non-trivial `p`-subgroup `H` of `G`, the
quotient `N_G(H) / C_G(H)` is a `p`-group. -/
def FrobeniusCondition (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
    IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))

theorem main :
    ∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      IsPNilpotent p G ↔ FrobeniusCondition p G := by
  sorry

end OMA.S_mo_416995
