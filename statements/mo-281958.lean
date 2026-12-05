import Mathlib

namespace OMA.S_mo_281958

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

/-- Pullback of constants, followed by restriction to each open set of the curve. -/
noncomputable def constants {K : Type u} [Field K] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of K)) :
    (Functor.const C.Opensᵒᵖ).obj (CommRingCat.of K) ⟶ C.presheaf where
  app U :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) ≫
      C.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  naturality U V g := by
    let restrict (W : C.Opensᵒᵖ) : op (⊤ : C.Opens) ⟶ W :=
      (homOfLE (show W.unop ≤ ⊤ from le_top)).op
    let c : CommRingCat.of K ⟶ C.presheaf.obj (op (⊤ : C.Opens)) :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
    change 𝟙 (CommRingCat.of K) ≫ (c ≫ C.presheaf.map (restrict V)) =
      (c ≫ C.presheaf.map (restrict U)) ≫ C.presheaf.map g
    rw [Category.id_comp, Category.assoc c (C.presheaf.map (restrict U)) (C.presheaf.map g)]
    rw [← C.presheaf.map_comp (restrict U) g,
      show restrict U ≫ g = restrict V from Subsingleton.elim _ _]

/-- Exterior powers respect semilinear restriction along a map of section rings. -/
def exteriorMap {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {f : R →+* S} (g : M →ₛₗ[f] N) (p : ℕ) (x : ⋀[R]^p M) : ⋀[S]^p N := by
  letI : Module R (⋀[S]^p N) := Module.compHom _ f
  let wedge : N [⋀^Fin p]→ₗ[S] (⋀[S]^p N) := exteriorPower.ιMulti S p
  let A : M [⋀^Fin p]→ₗ[R] (⋀[S]^p N) :=
    { toFun := fun v => wedge (g ∘ v)
      map_update_add' := by
        intro _ v i a b
        simp only [Function.comp_update, map_add]
        exact wedge.map_update_add (g ∘ v) i (g a) (g b)
      map_update_smul' := by
        intro _ v i c a
        simp only [Function.comp_update, map_smulₛₗ]
        change wedge (Function.update (g ∘ v) i (f c • g a)) =
          f c • wedge (Function.update (g ∘ v) i (g a))
        exact wedge.map_update_smul (g ∘ v) i (f c) (g a)
      map_eq_zero_of_eq' := fun v _ _ hv hne =>
        wedge.map_eq_zero_of_eq (g ∘ v) (congrArg g hv) hne }
  exact exteriorPower.alternatingMapLinearEquiv A x

abbrev ComplexSpec : Scheme := Spec (CommRingCat.of ℂ)

abbrev differentials {Y : Scheme} (g : Y ⟶ ComplexSpec) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' (constants g)

abbrev Forms {Y : Scheme} (g : Y ⟶ ComplexSpec) (p : ℕ) (U : Y.Opens) :=
  ⋀[Y.presheaf.obj (op U)]^p ((differentials g).obj (op U))

def restrictForm {Y : Scheme} (g : Y ⟶ ComplexSpec) (p : ℕ) {U V : Y.Opens}
    (h : V ≤ U) (a : Forms g p U) : Forms g p V :=
  exteriorMap ((differentials g).restrictₛₗ (homOfLE h).op) p a

def intersectOpens {Y : Scheme} {N k : ℕ} (U : Fin N → Y.Opens) (I : Fin k → Fin N) :
    Y.Opens :=
  ⨅ i, U (I i)

structure AffineCover (Y : Scheme) where
  size : ℕ
  U : Fin size → Y.Opens
  covers : (⨆ i, U i) = ⊤
  affineIntersections :
    ∀ (k : ℕ) (I : Fin (k + 1) → Fin size), IsAffineOpen (intersectOpens U I)

/-- The Čech cochains on all ordered tuples of members of the affine cover. -/
abbrev Cochain {Y : Scheme} (g : Y ⟶ ComplexSpec) (U : AffineCover Y) (p q : ℕ) :=
  (I : Fin (q + 1) → Fin U.size) → Forms g p (intersectOpens U.U I)

def cechDifferential {Y : Scheme} (g : Y ⟶ ComplexSpec) (U : AffineCover Y)
    (p q : ℕ) (a : Cochain g U p q) : Cochain g U p (q + 1) :=
  fun I =>
    ∑ i : Fin (q + 2),
      ((-1 : ℤ)^i.val) •
        restrictForm g p (le_iInf (fun j => iInf_le (fun k => U.U (I k)) (i.succAbove j)))
          (a (I ∘ i.succAbove))

def IsCoboundary {Y : Scheme} (g : Y ⟶ ComplexSpec) (U : AffineCover Y) (p : ℕ) :
    (q : ℕ) → Cochain g U p q → Prop
  | 0, a => a = 0
  | q + 1, a => ∃ b : Cochain g U p q, cechDifferential g U p q b = a

def NonzeroHodgeGroup {Y : Scheme} (g : Y ⟶ ComplexSpec) (p q : ℕ) : Prop :=
  ∃ (U : AffineCover Y) (a : Cochain g U p q),
    cechDifferential g U p q a = 0 ∧ ¬ IsCoboundary g U p q a

/-- The Hodge-theoretic question about smooth proper schemes over the integers. -/
theorem main :
    ∃ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)),
      Smooth f ∧ IsProper f ∧
        ∃ p q : ℕ, p ≠ q ∧
          NonzeroHodgeGroup
            (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))) p q := by
  sorry

end

end OMA.S_mo_281958
