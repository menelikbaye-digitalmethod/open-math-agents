import Mathlib

/-!
# Groups whose finite index subgroups are isomorphic

Source: https://mathoverflow.net/questions/158934
Credit: @xor2k

The question (MathOverflow 158934) reads:
  I am looking for examples of the following situation:
  G is an infinite group. Every two finite index proper subgroups of G are isomorphic.
  The only examples that I have now are (1) Z^n for n any cardinal number, (2) groups that have
  at most one proper infinite subgroup of finite index (thanks to Sasha Anan'in's and Derek
  Holt's comments), (3) direct product of groups in (1) and (2).
  - Are these the only examples for the above situation?

What is stated: the answer YES to the first bullet, that is, every infinite group with the
property lies in the listed classes. The other two bullets (a classification, examples with
further properties such as non-amenability) are open-ended and not stated.

Reading choices (each one makes the listed class larger, so the statement weaker):
* (1) Z^n for a cardinal n is the free abelian group of rank n, written multiplicatively as
  `Multiplicative (ι →₀ ℤ)` for an index type `ι` of that cardinality.
* (2) is read literally, with the word infinite: any two proper subgroups of finite index that
  are infinite coincide.
* (3) is read as a direct product of an arbitrary family (finite or infinite, any number of
  factors) of groups each of which lies in (1) or in (2). A one-factor family gives the groups
  of (1) and of (2) themselves.
* The group property: any two proper subgroups of finite index are isomorphic as groups.
-/

namespace OMA.S_mo_158934

/-- Class (1): free abelian groups of arbitrary rank. -/
def IsFreeAbelian (G : Type) [Group G] : Prop :=
  ∃ ι : Type, Nonempty (G ≃* Multiplicative (ι →₀ ℤ))

/-- Class (2): at most one proper infinite subgroup of finite index. -/
def AtMostOneProperInfiniteFiniteIndex (G : Type) [Group G] : Prop :=
  ∀ H K : Subgroup G, H ≠ ⊤ → K ≠ ⊤ → H.FiniteIndex → K.FiniteIndex →
    Infinite H → Infinite K → H = K

/-- Class (3): direct products of families of groups from (1) and (2). -/
def InListedClasses (G : Type) [Group G] : Prop :=
  ∃ (I : Type) (H : I → Type) (_ : ∀ i, Group (H i)),
    (∀ i, IsFreeAbelian (H i) ∨ AtMostOneProperInfiniteFiniteIndex (H i)) ∧
    Nonempty (G ≃* ((i : I) → H i))

/-- The property of the question: any two proper subgroups of finite index are isomorphic. -/
def FiniteIndexSubgroupsIsomorphic (G : Type) [Group G] : Prop :=
  ∀ H K : Subgroup G, H ≠ ⊤ → K ≠ ⊤ → H.FiniteIndex → K.FiniteIndex → Nonempty (H ≃* K)

theorem main : ∀ (G : Type) [Group G], Infinite G → FiniteIndexSubgroupsIsomorphic G →
    InListedClasses G := by
  sorry

end OMA.S_mo_158934
