import Mathlib

open scoped BigOperators

namespace OMA.S_mo_476154

def relations {R : Type} [Ring R] (U V : R) : Prop :=
  U^3 = U ∧ V^3 = V ∧ Commute (U^2) (V^2)

def selectBlock {R : Type} [Ring R] (P : R) (a : Bool) : R :=
  if a then P else 1-P

def blocks {R : Type} [Ring R] (P Q : R) (i : Bool × Bool) : R :=
  selectBlock P i.1 * selectBlock Q i.2

abbrev BlockIndex := Bool × Bool

variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]

def blockSpace (P Q : Module.End k E) (i : BlockIndex) : Submodule k E :=
  LinearMap.range (blocks P Q i)

def extendInvolution (P : Module.End k E)
    (T : Module.End k (LinearMap.range P)) : Module.End k E :=
  (LinearMap.range P).subtype.comp (T.comp P.rangeRestrict)

def presentationRel (k : Type) [Field k] (x y : FreeAlgebra k Bool) : Prop :=
  let u := FreeAlgebra.ι k false
  let v := FreeAlgebra.ι k true
  (x=u^3 ∧ y=u) ∨ (x=v^3 ∧ y=v) ∨ (x=u^2*v^2 ∧ y=v^2*u^2)

abbrev Presented (k : Type) [Field k] := RingQuot (presentationRel k)

def generator (k : Type) [Field k] (b : Bool) : Presented k :=
  RingQuot.mkAlgHom k (presentationRel k) (FreeAlgebra.ι k b)

theorem main :
    (∀ {R : Type} [Ring R] (U V : R),
      relations U V ↔ ∃ P Q : R,
        P*P=P ∧ Q*Q=Q ∧ Commute P Q ∧
        U^2=P ∧ V^2=Q ∧ P*U=U ∧ U*P=U ∧ Q*V=V ∧ V*Q=V) ∧
    (∀ {R : Type} [Ring R] (P Q : R), P*P=P → Q*Q=Q → Commute P Q →
      (∀ i : BlockIndex, blocks P Q i * blocks P Q i = blocks P Q i) ∧
      (∀ i j : BlockIndex, i ≠ j → blocks P Q i * blocks P Q j = 0) ∧
      (∑ i : BlockIndex, blocks P Q i) = 1 ∧
      blocks P Q (true,false)+blocks P Q (true,true)=P ∧
      blocks P Q (false,true)+blocks P Q (true,true)=Q) ∧
    (∀ {R : Type} [Ring R] (U V : R), relations U V →
      let e := blocks (U^2) (V^2) (false,false)
      e*U=0 ∧ U*e=0 ∧ e*V=0 ∧ V*e=0) ∧
    (∀ {k E : Type} [Field k] [AddCommGroup E] [Module k E]
        (P Q : Module.End k E), P*P=P → Q*Q=Q → Commute P Q →
      ∃ e : E ≃ₗ[k] ((i : BlockIndex) → blockSpace P Q i),
        (∀ x i, (e x i : E) = blocks P Q i x) ∧
        (∀ y, e.symm y = ∑ i, (y i : E))) ∧
    (∀ {k E : Type} [Field k] [AddCommGroup E] [Module k E] (P : Module.End k E), P*P=P →
      (∀ T : Module.End k (LinearMap.range P), T*T=1 →
        (extendInvolution P T)^2 = P ∧
        P*extendInvolution P T = extendInvolution P T ∧
        (extendInvolution P T)*P = extendInvolution P T) ∧
      ∀ U : Module.End k E, U^2=P → P*U=U → U*P=U →
        ∃! T : Module.End k (LinearMap.range P), T*T=1 ∧ extendInvolution P T=U) ∧
    (∀ {k E F : Type} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
        (U V : Module.End k E) (U' V' : Module.End k F) (s : E →ₗ[k] F),
      relations U V → relations U' V' →
      (((∀ x, s (U x) = U' (s x)) ∧ (∀ x, s (V x) = V' (s x))) ↔
      ((∀ x, s ((U^2) x) = (U'^2) (s x)) ∧ (∀ x, s ((V^2) x) = (V'^2) (s x)) ∧
        (∀ x ∈ LinearMap.range (U^2), s (U x) = U' (s x)) ∧
        (∀ x ∈ LinearMap.range (V^2), s (V x) = V' (s x))))) ∧
    (∀ (k R : Type) [Field k] [Ring R] [Algebra k R],
      relations (generator k false) (generator k true) ∧
      ∀ U V : R, relations U V ↔
        ∃! f : Presented k →ₐ[k] R, f (generator k false) = U ∧ f (generator k true) = V) := by
  sorry

end OMA.S_mo_476154
