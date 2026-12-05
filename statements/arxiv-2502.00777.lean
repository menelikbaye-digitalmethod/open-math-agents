import Mathlib

/-!
# Involution prefixes in Coxeter groups: the ancestor property

Source: https://arxiv.org/abs/2502.00777
Credit: Sudharsan Rajendiran

For a Coxeter system (W, R) and w ∈ W, an element u is a prefix of w if w = u v for some v ∈ W
with ℓ(w) = ℓ(u) + ℓ(v). The element w has the ancestor property if the set of prefixes of w
contains a unique involution of maximal length. The paper (arXiv:2502.00777) proves that all
Coxeter elements of finitely generated Coxeter groups have the ancestor property, and the
authors conjecture that the property holds for all non-identity elements of finite Coxeter
groups. This file states that conjecture.

Conventions: a Coxeter group is a group `W` with a Mathlib `CoxeterSystem M W` for a Coxeter
matrix `M` over an index type `B`; ℓ is `CoxeterSystem.length`. An involution is an element u
with u * u = 1; we allow u = 1 in the set, which makes no difference since for w ≠ 1 some simple
reflection is a prefix of w, so the maximal length of an involution prefix is at least 1.
-/

namespace OMA.S_arxiv_2502_00777

/-- `u` is a prefix of `w`: w = u v with ℓ(w) = ℓ(u) + ℓ(v), i.e. ℓ(w) = ℓ(u) + ℓ(u⁻¹ w). -/
def IsPrefix {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u w : W) : Prop :=
  cs.length w = cs.length u + cs.length (u⁻¹ * w)

/-- `u` is an involution prefix of `w` of maximal length among all involution prefixes of `w`. -/
def IsMaxInvPrefix {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u w : W) : Prop :=
  IsPrefix cs u w ∧ u * u = 1 ∧
    ∀ u' : W, IsPrefix cs u' w → u' * u' = 1 → cs.length u' ≤ cs.length u

/-- Every non-identity element of a finite Coxeter group has the ancestor property. -/
theorem main :
    ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), Finite W →
      ∀ w : W, w ≠ 1 → ∃! u : W, IsMaxInvPrefix cs u w := by
  sorry

end OMA.S_arxiv_2502_00777
