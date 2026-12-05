import Mathlib

/-!
# Linearity of a canonical morphism related to scalar extension and coextension

Source: https://mathoverflow.net/questions/309287
Credit: @xor2k

The question (MathOverflow 309287) reads:
  Let h : R -> S be a morphism of commutative ring. Let M and N be R-modules. We consider the
  canonical morphism of R-modules
    p : Hom_R(S (x)_R M, N) -> Hom_R(Hom_R(S, M), N),  u |-> (v |-> u(1_S (x) v(1_S))).
  Since source and target of this morphism can be canonically furnished with structures of
  S-modules, we may wonder: Under which conditions is p a morphism of S-modules? I know for
  example that this is the case if M is free of finite rank, or if h is surjective and M=S,
  and I have the feeling (but no proof!) that it is not so in general.

What is stated: the unconditional claim that p is a morphism of S-modules for every morphism
of commutative rings h : R -> S and all R-modules M and N. The asker has the feeling (but no
proof) that this is not so in general; the failure of the stated claim confirms that feeling.
The characterization of the conditions under which p is S-linear is not stated, because the
post gives no candidate; the two cases the asker says are known are not stated either.

Conventions:
* The morphism h is the structure map of an `Algebra R S`; M and N are R-modules.
* `p u` is the map v |-> u (1 (x) v 1) on R-linear maps v : S -> M, with values in N (it is
  R-linear in v; only its values enter the question of S-linearity).
* Reading choice, the canonical S-module structures: s acts on S (x)_R M through the left
  factor, hence on u in Hom_R(S (x)_R M, N) by (s u)(x) = u(s x) (`smulDom`); s acts on v in
  Hom_R(S, M) by (s v)(t) = v(s t) (`smulHom`), hence on w in Hom_R(Hom_R(S, M), N) by
  (s w)(v) = w(s v) (`smulTarget`). Both Hom spaces into N get their S-structure through their
  sources: N is only an R-module, so no other structure is available.
* In the counterexample of the proof file M is free of rank one, so with these structures the
  example also contradicts the remark of the asker that the case of M free of finite rank is
  known; a reader should double-check that the structures are the ones the asker means.
* p is a morphism of S-modules: p (s u) = s (p u) for all s and u (additivity holds anyway).
-/

namespace OMA.S_mo_309287

open TensorProduct

/-- The canonical morphism `p u = (v |-> u (1 (x) v 1))`. -/
def p {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u : S ⊗[R] M →ₗ[R] N) : (S →ₗ[R] M) → N :=
  fun v => u (1 ⊗ₜ v 1)

/-- The S-action on `Hom_R(S (x)_R M, N)`: `(s u)(x) = u (s x)`. -/
def smulDom {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (s : S) (u : S ⊗[R] M →ₗ[R] N) :
    S ⊗[R] M →ₗ[R] N :=
  u ∘ₗ (LinearMap.mulLeft R s).rTensor M

/-- The S-action on `Hom_R(S, M)`: `(s v)(t) = v (s t)`. -/
def smulHom {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
    [Module R M] (s : S) (v : S →ₗ[R] M) : S →ₗ[R] M :=
  v ∘ₗ LinearMap.mulLeft R s

/-- The S-action on `Hom_R(Hom_R(S, M), N)`: `(s w)(v) = w (s v)`. -/
def smulTarget {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
    [Module R M] (s : S) (w : (S →ₗ[R] M) → N) : (S →ₗ[R] M) → N :=
  fun v => w (smulHom s v)

/-- The unconditional claim: p is always a morphism of S-modules. -/
theorem main :
    ∀ (R S M N : Type) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N],
      ∀ (s : S) (u : S ⊗[R] M →ₗ[R] N), p (smulDom s u) = smulTarget s (p u) := by
  sorry

end OMA.S_mo_309287
