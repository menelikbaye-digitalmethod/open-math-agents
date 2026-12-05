import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Can the Galois representation on the p-adic Tate module of an elliptic curve be recovered
from the p-divisible group of its good reduction?

Source: https://mathoverflow.net/questions/77874

A Weierstrass model over the p-adic integers with unit discriminant presents
an elliptic curve with good reduction. The two recovery assertions compare
all pairs of such models, for every prime. The first asks whether isomorphic
special-fiber Dieudonné modules give isomorphic Galois representations on
the integral Tate modules. The second asks whether isomorphic special-fiber
Dieudonné modules at level p give the same splitting behavior for ordinary
curves. A splitting is a decomposition into two Galois-stable lines.

Over the perfect residue field, Dieudonné theory identifies isomorphism
of the respective modules with isomorphism of the p-divisible groups or
finite group schemes (Fontaine, Groupes p-divisibles sur les corps locaux,
Chapters II and III). We describe the group schemes by their functors of
points on local algebras, including algebras with nilpotents. A finite
scheme is affine, and its coordinate algebra is a finite product of local
algebras, so these tests determine the scheme and its morphisms.
The p-primary union of the torsion functors determines its levels as
the subfunctors killed by the respective powers of p.

The closed graph of addition on the special fiber is geometrically
reduced. Its defining multihomogeneous equations are precisely the
multihomogeneous polynomials vanishing on the graph over an algebraic
closure. One can test all vanishing polynomials on coordinate
representatives since that ideal is multigraded by independent scaling
of the three projective points. This recovers the graph on local
algebras, where projective points have unimodular representatives.

On the generic fiber the Tate module is described by its compatible
finite quotients, the geometric p-power torsion groups with transition
maps given by multiplication by p. An isomorphism of these systems is
equivalent to a Galois-equivariant isomorphism of the integral Tate modules.
-/

namespace OMA.S_mo_77874

open WeierstrassCurve
open scoped Classical WeierstrassCurve WeierstrassCurve.Projective

noncomputable section

section SpecialFiber

variable {k : Type} [Field k]

abbrev ProjectiveClass (A : Type) [CommRing A] := Projective.PointClass A

def origin (A : Type) [CommRing A] : ProjectiveClass A :=
  ⟦![0, 1, 0]⟧

def unimodular {A : Type} [CommRing A] (P : Fin 3 → A) : Prop :=
  ∃ i, IsUnit (P i)

def represents {A : Type} [CommRing A] (P : Fin 3 → A) (X : ProjectiveClass A) : Prop :=
  unimodular P ∧ ⟦P⟧ = X

def vanishesOnAddition (W : WeierstrassCurve k)
    (f : MvPolynomial (Fin 3 × Fin 3) k) : Prop :=
  let L := AlgebraicClosure k
  let V := (W⁄L).toProjective
  ∀ (P Q R : Fin 3 → L) (X Y : V.Point),
    represents P X.point → represents Q Y.point → represents R (X + Y).point →
    MvPolynomial.eval₂ (algebraMap k L) (fun ij => ![P, Q, R] ij.1 ij.2) f = 0

def specialAdd (W : WeierstrassCurve k) {A : Type} [CommRing A] [Algebra k A]
    (X Y Z : ProjectiveClass A) : Prop :=
  ∃ (P Q R : Fin 3 → A), represents P X ∧ represents Q Y ∧ represents R Z ∧
    ∀ f : MvPolynomial (Fin 3 × Fin 3) k, vanishesOnAddition W f →
      MvPolynomial.eval₂ (algebraMap k A) (fun ij => ![P, Q, R] ij.1 ij.2) f = 0

def specialMultiply (W : WeierstrassCurve k) {A : Type} [CommRing A] [Algebra k A]
    (X : ProjectiveClass A) : ℕ → ProjectiveClass A → Prop
  | 0, Y => Y = origin A
  | n + 1, Y => ∃ Z, specialMultiply W X n Z ∧ specialAdd W Z X Y

def specialTorsion (W : WeierstrassCurve k) (orders : Set ℕ)
    (A : Type) [CommRing A] [Algebra k A] :=
  {X : ProjectiveClass A //
    (∃ P : Fin 3 → A, represents P X ∧ (W⁄A).toProjective.Equation P) ∧
    ∃ n ∈ orders, specialMultiply W X n (origin A)}

def classMapGraph {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (X : ProjectiveClass A) (Y : ProjectiveClass B) : Prop :=
  ∃ P : Fin 3 → A, represents P X ∧ represents (fun i => f (P i)) Y

/-- Isomorphism of the indicated special-fiber torsion functors as group functors. -/
def specialTorsionIso (W V : WeierstrassCurve k) (orders : Set ℕ) : Prop :=
  ∃ e : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra k A],
      specialTorsion W orders A ≃ specialTorsion V orders A,
    (∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra k A]
        (X Y Z : specialTorsion W orders A),
      specialAdd W X.val Y.val Z.val ↔
        specialAdd V (e A X).val (e A Y).val (e A Z).val) ∧
    (∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
        [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
        (X : specialTorsion W orders A) (Y : specialTorsion W orders B),
      classMapGraph f X.val Y.val ↔ classMapGraph f (e A X).val (e B Y).val)

def ordinary (p : ℕ) (W : WeierstrassCurve (ZMod p)) [Fact p.Prime] : Prop :=
  ∃ P : (W⁄(AlgebraicClosure (ZMod p))).toAffine.Point, P ≠ 0 ∧ p • P = 0

end SpecialFiber

section GenericFiber

variable {p : ℕ} [Fact p.Prime]

abbrev GeometricPoint (W : WeierstrassCurve (Padic p)) :=
  (W⁄(AlgebraicClosure (Padic p))).toAffine.Point

abbrev AbsoluteGalois (p : ℕ) [Fact p.Prime] :=
  AlgebraicClosure (Padic p) ≃ₐ[Padic p] AlgebraicClosure (Padic p)

noncomputable def galoisAction (W : WeierstrassCurve (Padic p)) (g : AbsoluteGalois p) :
    GeometricPoint W →+ GeometricPoint W :=
  Affine.Point.map (W' := W.toAffine) g.toAlgHom

def geometricTorsion (m : ℕ) (W : WeierstrassCurve (Padic p)) :
    AddSubgroup (GeometricPoint W) :=
  (nsmulAddMonoidHom (α := GeometricPoint W) m).ker

def tateRepIso (W V : WeierstrassCurve (Padic p)) : Prop :=
  ∃ e : ∀ n : ℕ, geometricTorsion (p ^ n) W ≃+ geometricTorsion (p ^ n) V,
    (∀ (n : ℕ) (g : AbsoluteGalois p)
        (X Y : geometricTorsion (p ^ n) W),
      galoisAction W g X.val = Y.val ↔
        galoisAction V g (e n X).val = (e n Y).val) ∧
    (∀ (n : ℕ) (X : geometricTorsion (p ^ (n + 1)) W)
        (Y : geometricTorsion (p ^ n) W),
      p • X.val = Y.val ↔ p • (e (n + 1) X).val = (e n Y).val)

def splits (W : WeierstrassCurve (Padic p)) : Prop :=
  ∃ P Q : geometricTorsion p W,
    Function.Bijective (fun ab : Fin p × Fin p => ab.1.val • P + ab.2.val • Q) ∧
    (∀ g : AbsoluteGalois p, ∃ a : Fin p, galoisAction W g P.val = a.val • P.val) ∧
    (∀ g : AbsoluteGalois p, ∃ b : Fin p, galoisAction W g Q.val = b.val • Q.val)

abbrev genericFiber (W : WeierstrassCurve (PadicInt p)) : WeierstrassCurve (Padic p) :=
  W⁄(Padic p)

abbrev specialFiber (W : WeierstrassCurve (PadicInt p)) : WeierstrassCurve (ZMod p) :=
  W.map PadicInt.toZMod

def recoverTate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W V : WeierstrassCurve (PadicInt p)),
    IsUnit W.Δ → IsUnit V.Δ →
    specialTorsionIso (specialFiber W) (specialFiber V) (Set.range (fun n : ℕ => p ^ n)) →
    tateRepIso (genericFiber W) (genericFiber V)

def recoverSplitting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W V : WeierstrassCurve (PadicInt p)),
    IsUnit W.Δ → IsUnit V.Δ → ordinary p (specialFiber W) → ordinary p (specialFiber V) →
    specialTorsionIso (specialFiber W) (specialFiber V) ({p} : Set ℕ) →
    (splits (genericFiber W) ↔ splits (genericFiber V))

end GenericFiber

/-- The disproof of the disjunction gives a negative answer to each recovery question. -/
theorem main : recoverTate ∨ recoverSplitting := by sorry

end

end OMA.S_mo_77874
