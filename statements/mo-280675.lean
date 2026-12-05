import Mathlib
/-! # Injective sheaf of O_X modules
https://mathoverflow.net/questions/280675

We test the proposed equivalence on the Noetherian schemes X = Spec R for
DVRs R. The only nonempty opens are X and its generic point, with rings R
and K = Frac R. Every open cover of a nonempty open contains that open, so
module sheaves are exactly the diagrams `Sh` below. The two components are
also the stalks (smallest neighborhoods); monomorphisms are componentwise
injections. Thus a disproof already in this presentation answers both questions.
-/
namespace OMA.S_mo_280675
structure Sh (R K : Type) [CommRing R] [Field K] [Algebra R K] where
  A : Type
  B : Type
  [ag : AddCommGroup A]
  [bg : AddCommGroup B]
  [am : Module R A]
  [bm : Module K B]
  res : A →+ B
  compat : ∀ r a, res (r • a) = (algebraMap R K r) • res a
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
instance (F : Sh R K) : AddCommGroup F.A := F.ag
instance (F : Sh R K) : AddCommGroup F.B := F.bg
instance (F : Sh R K) : Module R F.A := F.am
instance (F : Sh R K) : Module K F.B := F.bm
structure Hom (F G : Sh R K) where
  a : F.A →ₗ[R] G.A
  b : F.B →ₗ[K] G.B
  comm : ∀ x, G.res (a x) = b (F.res x)
def Inj (F : Sh R K) := ∀ (G H : Sh R K) (i : Hom G H), Function.Injective i.a → Function.Injective i.b → ∀ f : Hom G F, ∃ g : Hom H F, (∀ x, g.a (i.a x) = f.a x) ∧ (∀ y, g.b (i.b y) = f.b y)
theorem main : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (F : Sh R K), Inj F ↔ Module.Injective R F.A ∧ Module.Injective K F.B := by sorry
end OMA.S_mo_280675
