import Mathlib
/-! # Torsion free quasi-coherent sheaves
https://mathoverflow.net/questions/68787

We use the affine-lattice presentation: inside its generic fiber a torsion-free
sheaf is given by its modules of sections on the nonempty affines. Base change
for an affine inclusion is extension of the lattice by scalars (affine open
immersions are flat). Maps are generic linear maps preserving all lattices.
-/
namespace OMA.S_mo_68787
open AlgebraicGeometry
universe u
abbrev Chart (X : Scheme.{u}) := {U : X.Opens // IsAffineOpen U ∧ (U : Set X).Nonempty}
abbrev A {X : Scheme.{u}} (U : Chart X) := X.presheaf.obj (.op U.val)
structure GenericField (X : Scheme.{u}) (K : Type u) [Field K] where
  emb : (U : Chart X) → A U →+* K
  inj : ∀ U, Function.Injective (emb U)
  frac : ∀ U (k : K), ∃ a b : A U, emb U b ≠ 0 ∧ k * emb U b = emb U a
  compat : ∀ U W (h : W.val ≤ U.val) (a : A U), emb W (X.presheaf.map (CategoryTheory.homOfLE h).op a) = emb U a
structure Lattice {X : Scheme.{u}} {K : Type u} [Field K] (g : GenericField X K) (V : Type u) [AddCommGroup V] [Module K V] where
  sec : Chart X → AddSubgroup V
  full : ∀ U, Submodule.span K (sec U : Set V) = ⊤
  change : ∀ U W, W.val ≤ U.val → sec W = AddSubgroup.closure {v | ∃ (a : A W) (w : V), w ∈ sec U ∧ v = g.emb W a • w}
def Preserves {X : Scheme.{u}} {K : Type u} [Field K] {g : GenericField X K} {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (F : Lattice g V) (G : Lattice g W) (f : V →ₗ[K] W) := ∀ U v, v ∈ F.sec U → f v ∈ G.sec U
/-- Injectivity tested on monomorphisms of torsion-free quasi-coherent sheaves
(a weaker hypothesis than injectivity among all quasi-coherent sheaves). -/
def Inj {X : Scheme.{u}} {K : Type u} [Field K] {g : GenericField X K} {V : Type u} [AddCommGroup V] [Module K V] (F : Lattice g V) := ∀ {P Q : Type u} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] (B : Lattice g P) (C : Lattice g Q) (i : P →ₗ[K] Q) (f : P →ₗ[K] V), Function.Injective i → Preserves B C i → Preserves B F f → ∃ h : Q →ₗ[K] V, Preserves C F h ∧ h.comp i = f
 theorem main : ∀ (X : Scheme.{u}) [IsIntegral X] (K : Type u) [Field K] (g : GenericField X K) (V : Type u) [AddCommGroup V] [Module K V] (F : Lattice g V), Inj F → ∃ (I : Type u) (e : V ≃ₗ[K] (I →₀ K)), ∀ U, e '' (F.sec U : Set V) = Set.univ := by sorry
end OMA.S_mo_68787
