import Mathlib
/-! # Do we have the following devissage commutative diagram in K-theory?
Source: https://mathoverflow.net/questions/204450

Counterexample for Spec(k[e]/e²), using the affine module presentation of G₀.
A finite module over the dual numbers is a finite dimensional k-vector space with
square-zero operator e. The regular representation is the Cartan image of O;
the residue representation is the pushforward of its pullback O_red. G₀ is
presented by all short exact sequence relations, not just split relations.
-/
namespace OMA.S_mo_204450
structure Rep (k : Type) [Field k] where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module k V]
  [fd : FiniteDimensional k V]
  e : V →ₗ[k] V
  sq : e.comp e = 0
instance {k} [Field k] (A : Rep k) : AddCommGroup A.V := A.grp
instance {k} [Field k] (A : Rep k) : Module k A.V := A.mod
instance {k} [Field k] (A : Rep k) : FiniteDimensional k A.V := A.fd
/-- The regular dual-number module in the basis 1,e. -/
def regular (k : Type) [Field k] : Rep k where
  V := k × k
  e := (0 : k × k →ₗ[k] k).prod (LinearMap.fst k k k)
  sq := by ext <;> simp
/-- The residue module, on which e acts by zero. -/
def residue (k : Type) [Field k] : Rep k where
  V := k
  e := 0
  sq := by simp

def SES {k : Type} [Field k] (A B C : Rep k) : Prop :=
  ∃ (i : A.V →ₗ[k] B.V) (p : B.V →ₗ[k] C.V),
    i.comp A.e = B.e.comp i ∧ p.comp B.e = C.e.comp p ∧ Function.Injective i ∧
    Function.Exact i p ∧ Function.Surjective p

def relations (k : Type) [Field k] : AddSubgroup (FreeAbelianGroup (Rep k)) :=
  AddSubgroup.closure {x | ∃ A B C : Rep k, SES A B C ∧
    x = FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of C}
/-- The Grothendieck group of finite dual-number modules. -/
def G0 (k : Type) [Field k] := FreeAbelianGroup (Rep k) ⧸ relations k

def cl {k : Type} [Field k] (A : Rep k) : G0 k :=
  QuotientAddGroup.mk' (relations k) (FreeAbelianGroup.of A)

/-- Noncommutativity on O for every field: Cartan(O) differs from
pushforward(Cartan(pullback(O))). -/
theorem main : ∀ (k : Type) [Field k], cl (regular k) ≠ cl (residue k) := by sorry
end OMA.S_mo_204450
