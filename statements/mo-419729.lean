import Mathlib

namespace OMA.S_mo_419729

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

def res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- A vector bundle in affine frames. Frame changes send old column coordinates to new ones. -/
structure Frames (k : Type u) [CommRing k] where
  X : Scheme.{u}
  I : Type u
  U : I → X.Opens
  affine : ∀ i, IsAffineOpen (U i)
  basis : TopologicalSpace.IsTopologicalBasis (Set.range fun i => (U i : Set X))
  alg : ∀ i, Algebra k Γ(X,U i)
  overBase : ∀ i j (h : U j ≤ U i) a,
    res h (@algebraMap k Γ(X,U i) _ _ (alg i) a) =
      @algebraMap k Γ(X,U j) _ _ (alg j) a
  rank : I → ℕ
  G : ∀ i j, U j ≤ U i → Matrix (Fin (rank j)) (Fin (rank i)) Γ(X,U j)
  identity : ∀ i, G i i le_rfl = 1
  invertible : ∀ i j h, ∃ H : Matrix (Fin (rank i)) (Fin (rank j)) Γ(X,U j),
    G i j h * H = 1 ∧ H * G i j h = 1
  compose : ∀ i j l (h : U j ≤ U i) (h' : U l ≤ U j),
    G i l (h'.trans h) = G j l h' * (G i j h).map (res h')

variable {k : Type u} [CommRing k] (F : Frames k)

instance frameAlgebra (i : F.I) : Algebra k Γ(F.X,F.U i) := F.alg i

abbrev R (i : F.I) := Γ(F.X,F.U i)
abbrev Forms (i : F.I) := KaehlerDifferential k (R F i)
abbrev Ix (i : F.I) := Fin (F.rank i)

def baseMap {i j : F.I} (h : F.U j ≤ F.U i) : R F i →ₐ[k] R F j :=
  { res h with commutes' := F.overBase i j h }

/-- The coefficient of a horizontal velocity, tested on every square-zero direction.
An R-linear map from Kähler differentials represents a derivation into its target. -/
structure Velocity (A : Type u) [CommRing A] [Algebra k A] where
  eval : ∀ (M : Type u) [AddCommGroup M] [Module A M], (KaehlerDifferential k A →ₗ[A] M) → M
  naturality : ∀ (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (D : KaehlerDifferential k A →ₗ[A] M) (q : M →ₗ[A] N), eval N (q.comp D) = q (eval M D)

abbrev JetCoeffs := ∀ i, Matrix (Ix F i) (Ix F i) (Forms F i)
abbrev LiftCoeffs := ∀ i, Matrix (Ix F i) (Ix F i) (Velocity (k := k) (R F i))

def pull {i j : F.I} (h : F.U j ≤ F.U i) (w : Forms F i) : Forms F j := by
  letI : Algebra (R F i) (R F j) := (baseMap F h).toRingHom.toAlgebra
  letI : IsScalarTower k (R F i) (R F j) :=
    IsScalarTower.of_algebraMap_eq fun a => ((baseMap F h).commutes a).symm
  exact KaehlerDifferential.map k k (R F i) (R F j) w

def pullVelocity {i j : F.I} (h : F.U j ≤ F.U i) (w : Velocity (k := k) (R F i)) :
    Forms F j := by
  letI : Algebra (R F i) (R F j) := (baseMap F h).toRingHom.toAlgebra
  letI : IsScalarTower k (R F i) (R F j) :=
    IsScalarTower.of_algebraMap_eq fun a => ((baseMap F h).commutes a).symm
  exact w.eval _ (KaehlerDifferential.map k k (R F i) (R F j))

/-- The section of the jet projection is e ↦ (e,J e). Differentiating the change
of coordinates e' = G e gives the inhomogeneous term dG. -/
def JetSplitting := {J : JetCoeffs F // ∀ i j (h : F.U j ≤ F.U i) a b,
  ∑ c, F.G i j h c b • J j a c = KaehlerDifferential.D k (R F j) (F.G i j h a b) +
    ∑ c, F.G i j h a c • pull F h (J i c b)}

/-- A horizontal lift above e with base velocity D has tangent coordinates (D,H(D)e).
The overlap equation compares lifts in the refined chart at its universal velocity. -/
def Ehresmann := {H : LiftCoeffs F // ∀ i j (h : F.U j ≤ F.U i) a b,
  ∑ c, F.G i j h c b • (H j a c).eval _ LinearMap.id =
    KaehlerDifferential.D k (R F j) (F.G i j h a b) +
    ∑ c, F.G i j h a c • pullVelocity F h (H i c b)}

def covariant (J : JetSplitting F) (i : F.I) (s : Ix F i → R F i) (a : Ix F i) : Forms F i :=
  KaehlerDifferential.D k (R F i) (s a) - ∑ b, s b • J.val i a b

theorem main : ∀ (k : Type u) [CommRing k] (F : Frames k),
    ∃ equiv : JetSplitting F ≃ Ehresmann F,
      (∀ J i a b (M : Type u) [AddCommGroup M] [Module (R F i) M]
         (D : Forms F i →ₗ[R F i] M), ((equiv J).val i a b).eval M D = D (J.val i a b)) ∧
      (∀ J i (f : R F i) (s : Ix F i → R F i) a,
        covariant F J i (f • s) a = f • covariant F J i s a +
          s a • KaehlerDifferential.D k (R F i) f) := by
  sorry

end
end OMA.S_mo_419729
