import Mathlib
/-! # Uniqueness in infinity categories
https://mathoverflow.net/questions/126741

The issue is the distinction between a homotopy class of maps and the mapping
space (or, in this 1-truncated model, its homotopy groupoid).  For the
zero-differential two-term complex A -> A, the identity is a quasi-isomorphism:
it has bijective maps on both homology objects.  Every endomorphism homotopic
to it is equal to it, but the space of homotopies from it to itself is not
contractible.  Thus uniqueness of a choice of composition cannot be read as
contractibility of the mapping-space component of an arbitrary map.
-/
namespace OMA.S_mo_126741
variable {K A : Type} [Field K] [AddCommGroup A] [Module K A]
abbrev Op (K A : Type) [Field K] [AddCommGroup A] [Module K A] := A →ₗ[K] A
structure EndMap (d : Op K A) where
  lo : Op K A
  hi : Op K A
  comm : d.comp hi = lo.comp d

def identity (d : Op K A) : EndMap d := ⟨LinearMap.id, LinearMap.id, by simp⟩
/-- Chain homotopies between endomorphisms of the two-term zero complex. -/
def Paths {d : Op K A} (f g : EndMap d) := {h : Op K A // g.lo - f.lo = d.comp h ∧ g.hi - f.hi = h.comp d}
/-- For the zero differential, quasi-isomorphism reduces to bijectivity on the two homology objects. -/
def IsQuasiIsoZero (f : EndMap (0 : Op K A)) : Prop := Function.Bijective f.lo ∧ Function.Bijective f.hi
def Contractible₀ (X : Type) : Prop := Nonempty X ∧ Subsingleton X
/-- A quasi-isomorphism can have a unique homotopy class but a noncontractible mapping-space component. -/
theorem main : ∀ (K A : Type) [Field K] [CharZero K] [AddCommGroup A] [Module K A] [Nontrivial A],
  IsQuasiIsoZero (identity (0 : Op K A)) ∧
  (∀ f : EndMap (0 : Op K A), Nonempty (Paths (identity 0) f) ↔ f = identity 0) ∧
  ¬ Contractible₀ (Paths (identity (0 : Op K A)) (identity 0)) := by sorry
end OMA.S_mo_126741
