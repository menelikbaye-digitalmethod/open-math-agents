import Mathlib

/-!
# Linear intervals of a type D tilting poset

Positive roots of Dₙ are eᵢ ± eⱼ with i < j. The four-term bilinear pairing below
is twice the Euler form of the oriented Dₙ diagram in the orthonormal basis.
In a simply laced Dynkin quiver, pairwise nonnegative Euler pairings in both
directions characterize rigid sets of indecomposables. A basic tilting module
has n summands. Its generated torsion class consists of the positive roots y
with nonnegative Euler pairing from each summand. This is the usual finite
root realization of the ordinary tilting poset. The proof also verifies the
Euler matrix against its simple roots and derives its parabolic decompositions.

The theorem counts every pair of comparable tilting modules whose entire
closed interval is a chain. In particular, singletons count. Each choice of
the arrow signs gives a quiver orientation. The parameter f is n−2, so f>0
starts at D₃, which is A₃. The coefficient formula is Chapoton’s OEIS A344728
and the sum over lengths in Chenevière’s 2023 thesis, Conjecture 7.3.7.
-/

namespace TypeDTilting.Sparse
def sign (b : Bool) : ℤ := if b then 1 else -1
end TypeDTilting.Sparse

namespace TypeDTilting.Axis
open TypeDTilting.Sparse
def alpha (o : ℕ → Bool) (i : ℕ) : ℤ := -sign (o i)
def isolated (f l : ℕ) (o : ℕ → Bool) := if o f = o l then l else f
def edgeSign (f l : ℕ) (o : ℕ → Bool) (i : ℕ) : ℤ := if i < f then alpha o i else alpha o l
def entry (f l : ℕ) (o : ℕ → Bool) (i j : ℕ) : ℤ :=
  if i=j then 1 else if i=isolated f l o ∨ j=isolated f l o then 0 else
    if i < j then -(edgeSign f l o j) else edgeSign f l o i
end TypeDTilting.Axis

namespace TypeDTilting.Cross
open TypeDTilting.Axis
structure V (n : ℕ) where
  a : Fin n
  b : Fin n
  lt : a < b
  negA : Bool
  negB : Bool
  deriving DecidableEq

def positive {n : ℕ} (v : V n) : Prop := v.negA=false
abbrev RootD (f : ℕ) := {x : V (f+2) // positive x}
def D (f : ℕ) (o : ℕ → Bool) (i j : Fin (f+2)) := entry f (f+1) o i.val j.val
def factor (b : Bool) : ℤ := if b then -1 else 1
def against {n : ℕ} (v : V n) (F : Fin n → ℤ) := factor v.negA*F v.a+factor v.negB*F v.b
def form {f : ℕ} (o : ℕ → Bool) (v w : V (f+2)) :=
  against v (fun i => against w (fun j => D f o i j))
def eul {f : ℕ} (o : ℕ → Bool) (x y : RootD f) := form o x.val y.val

def isTilt {f} (o : ℕ → Bool) (M : Finset (RootD f)) :=
  M.card = f+2 ∧ ∀ x ∈ M, ∀ y ∈ M, 0 ≤ eul o x y
def generated {f} (o : ℕ → Bool) (M : Finset (RootD f)) : Set (RootD f) :=
  {y | ∀ x ∈ M, 0 ≤ eul o x y}
abbrev ActualTilt {f} (o : ℕ → Bool) := {M : Finset (RootD f) // isTilt o M}
def tiltBelow {f} (o : ℕ → Bool) (M N : ActualTilt (f:=f) o) : Prop :=
  generated o M.val ⊆ generated o N.val
def tiltSegment {f} (o : ℕ → Bool) (M N : ActualTilt (f:=f) o) : Set (ActualTilt (f:=f) o) :=
  {S | tiltBelow o M S ∧ tiltBelow o S N}
def linearTilt {f} (o : ℕ → Bool) (M N : ActualTilt (f:=f) o) : Prop :=
  tiltBelow o M N ∧ ∀ X ∈ tiltSegment o M N, ∀ Y ∈ tiltSegment o M N,
    tiltBelow o X Y ∨ tiltBelow o Y X
abbrev LinearIntervals {f} (o : ℕ → Bool) :=
  {v : ActualTilt (f:=f) o × ActualTilt (f:=f) o // linearTilt o v.1 v.2}
end TypeDTilting.Cross

/-! Signed faces used by the reduction. Negative vertices are marked projective roots.
The polynomial attached to a face records the number of its marked vertices. -/

namespace TypeDTilting.Sparse


structure Root (ι : Type*) where
  a : ι
  b : ι
  plus : Bool
  deriving DecidableEq

end TypeDTilting.Sparse

namespace TypeDTilting.Sparse
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

def before (x : Root ι) (j : ι) : ℤ :=
  (if x.a < j then 1 else 0) + (if x.b < j then sign x.plus else 0)

def oneSided (fork last : ι) (orientation : ι → Bool) (x y : Root ι) : ℤ :=
  let arrow := fun i => -(sign (orientation i))
  let prongRight : ℤ := if x.plus then 1 else 0
  let prongLeft := prongRight - (if x.b = last then sign x.plus else 0)
  (if x.a < fork then arrow x.a * before y x.a else 0) +
  (if x.b < fork then sign x.plus * arrow x.b * before y x.b else 0) +
  (arrow fork * prongLeft + arrow last * prongRight) * before y fork

def twiceEuler (fork last : ι) (o : ι → Bool) (x y : Root ι) : ℤ :=
  (if x.a = y.a then 1 else 0) + (if x.a = y.b then sign y.plus else 0) +
  (if x.b = y.a then sign x.plus else 0) +
  (if x.b = y.b then sign x.plus * sign y.plus else 0) +
  oneSided fork last o x y - oneSided fork last o y x

end TypeDTilting.Sparse

namespace TypeDTilting.Certificate
open TypeDTilting.Sparse

def valid (l : ℕ) (x : Root ℕ) : Prop := x.a<x.b ∧ x.b≤l

end TypeDTilting.Certificate

namespace TypeDTilting.Certificate
open TypeDTilting.Sparse

def larger (x y : Root ℕ) : Bool :=
  if x.a < y.a then true else if y.a < x.a then false else
  if x.b < y.b then x.plus else if y.b < x.b then !y.plus else x.plus && !y.plus

def smallEnd (x y : Root ℕ) := if larger x y then y else x

end TypeDTilting.Certificate

namespace TypeDTilting.Torsion
variable {α : Type*} (hom : α → α → Prop)

def right (s : Set α) : Set α := {b | ∀ a ∈ s, ¬hom a b}

def left (s : Set α) : Set α := {a | ∀ b ∈ s, ¬hom a b}

def close (s : Set α) : Set α := left hom (right hom s)

def Closed (s : Set α) : Prop := close hom s = s

end TypeDTilting.Torsion

namespace TypeDTilting.Labels
variable {α : Type*}

def H (E : α → α → ℤ) (x y : α) : Prop := 0<E x y

def wall (E : α → α → ℤ) (u : α) : Set α := {x | 0≤E u x}

def zeroWall (E : α → α → ℤ) (u : α) : Set α := {x | E u x=0}

def Projective (E : α → α → ℤ) (u : α) : Prop := ∀ x, 0≤E u x

def Positive (E : α → α → ℤ) (u : α) (x : Set α) : Prop := u∈x ∧ x⊆wall E u

def Negative (E : α → α → ℤ) (u : α) (x : Set α) : Prop := x⊆zeroWall E u

end TypeDTilting.Labels

namespace TypeDTilting.Labels
variable {α κ : Type*} (E : α → α → ℤ) (P : κ → α)

def signedRel : α ⊕ κ → α ⊕ κ → Prop
  | .inl x,.inl y => 0≤ E x y ∧ 0≤ E y x
  | .inl x,.inr k | .inr k,.inl x => E (P k) x=0
  | .inr _,.inr _ => True

def signedInc : α ⊕ κ → Set α → Prop
  | .inl x => Positive E x
  | .inr k => Negative E (P k)

end TypeDTilting.Labels

namespace TypeDTilting.Endpoint
open TypeDTilting.Labels

abbrev Classes {α:Type*} (E:α→α→ℤ):={X:Set α // Torsion.Closed (H E) X}

abbrev Projs {α:Type*} (E:α→α→ℤ):={p:α // Projective E p}

abbrev NInc {α κ:Type*} (E:α→α→ℤ) (P:κ→α) (l:α ⊕ κ) (X:Classes E) := signedInc E P l X.val

end TypeDTilting.Endpoint

namespace TypeDTilting.Endpoint


abbrev isMark {γ δ:Type*} (b:γ⊕δ):Prop:=∃j,b=.inr j

end TypeDTilting.Endpoint

namespace TypeDTilting.Geometry
universe u

structure System where
  Vertex : Type u
  Chamber : Type u
  rel : Vertex→Vertex→Prop
  inc : Vertex→Chamber→Prop
  below : Chamber→Chamber→Prop
  mark : Vertex→Prop

def System.link (G:System) (C:Set G.Vertex):System where
  Vertex:={a:G.Vertex//a∉C ∧ ∀ b∈C,G.rel b a}
  Chamber:={X:G.Chamber//∀ a∈C,G.inc a X}
  rel a b:=G.rel a.val b.val
  inc a X:=G.inc a.val X.val
  below X Y:=G.below X.val Y.val
  mark a:=G.mark a.val

def System.cut (G:System) (a:G.Vertex):System where
  Vertex:={b:G.Vertex//b≠a ∧ G.rel a b}
  Chamber:={X:G.Chamber//G.inc a X}
  rel b c:=G.rel b.val c.val
  inc b X:=G.inc b.val X.val
  below X Y:=G.below X.val Y.val
  mark b:=G.mark b.val

def System.clique (G:System) (C:Set G.Vertex):Prop:=∀ a∈C,∀ b∈C,G.rel a b

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry
open TypeDTilting.Labels TypeDTilting.Endpoint
universe u

def roots {α κ:Type u} (E:α→α→ℤ) (P:κ→α):System where
  Vertex:=α ⊕ κ
  Chamber:=Classes E
  rel:=signedRel E P
  inc:=NInc E P
  below X Y:=X.val⊆Y.val
  mark:=isMark

abbrev native {α:Type u} (E:α→α→ℤ):=roots E (fun p:Projs E=>p.val)

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


def System.meets (G:System) (J:Set G.Vertex) (X:G.Chamber):Prop:=∀a∈J,¬G.inc a X

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


def System.connected (G:System):Prop:=∀a b:G.Vertex,Relation.ReflTransGen (fun x y=>¬G.rel x y) a b

def System.pathType (G:System) (k:ℕ):Prop:=G.connected ∧ 2*Nat.card G.Vertex=k*(k+3)

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


def System.segment (G:System) (X Y:G.Chamber):Set G.Chamber:=fun Z=>G.below X Z ∧ G.below Z Y

def System.chain (G:System) (X Y:G.Chamber):Prop:=∀ U∈G.segment X Y,∀V∈G.segment X Y,G.below U V ∨ G.below V U

def System.atLength (G:System) (X Y:G.Chamber) (k:ℕ):Prop:=G.below X Y ∧ G.chain X Y ∧ (G.segment X Y).ncard=k+1

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


def System.goodPairs (G:System)(k:ℕ)(J:Set G.Vertex):= {p:G.Chamber×G.Chamber//G.atLength p.1 p.2 k ∧ G.meets J p.1}

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


def System.flat (G:System) (r k:ℕ) (F:Finset G.Vertex):Prop:=
  F.card+k=r ∧ G.clique F ∧ (G.link F).pathType k

def System.cluster (G:System) (r:ℕ) (F:Finset G.Vertex):Prop:=F.card=r ∧ G.clique F

noncomputable def flatCount (G:System) (r k:ℕ):=Nat.card {F:Finset G.Vertex//G.flat r k F}

noncomputable def clusterCount (G:System) (r:ℕ):=Nat.card {F:Finset G.Vertex//G.cluster r F}

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


def System.ear (G:System) (k:ℕ) (x:G.Vertex):Prop:=(G.cut x).pathType (k-1)

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry


noncomputable def markedEars (G:System) (k:ℕ) (J:Set G.Vertex):=Nat.card {a:G.Vertex//a∈J ∧ G.ear k a}

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry
open Polynomial

noncomputable def markSet (G:System)(F:Finset G.Vertex):Finset G.Vertex:=by classical exact F.filter G.mark

noncomputable def enumerator (G:System)[Finite G.Vertex](P:Finset G.Vertex→Prop)(w:Finset G.Vertex→ℚ):ℚ[X]:=by
  classical
  letI:=Fintype.ofFinite {F:Finset G.Vertex//P F}
  exact ∑F:{F:Finset G.Vertex//P F},C (w F.val)*X^(markSet G F.val).card

noncomputable def edgeWeight (G:System)(k:ℕ)(F:Finset G.Vertex):ℚ:=
  2-markedEars (G.link F) k (G.link F).mark

end TypeDTilting.Geometry

namespace TypeDTilting.Geometry
open Polynomial

noncomputable def chamberPoly (G:System)[Finite G.Vertex](r:ℕ):ℚ[X]:=enumerator G (G.cluster r) (fun _=>1)

noncomputable def activePoly (G:System)[Finite G.Vertex](r k:ℕ):ℚ[X]:=enumerator G (G.flat r k) (edgeWeight G k)

end TypeDTilting.Geometry

namespace TypeDTilting.Chapoton


abbrev Series:=PowerSeries ℚ

end TypeDTilting.Chapoton

namespace TypeDTilting.Chapoton
open PowerSeries

noncomputable def catS:Series:=PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

noncomputable def basic:Series:=PowerSeries.mk (fun n=>(Nat.centralBinom n:ℚ))

noncomputable def Z (p:Series):Series:=X*derivative ℚ p

noncomputable def rad:Series:=1-2*X*catS

end TypeDTilting.Chapoton

namespace TypeDTilting.Chapoton
open PowerSeries

noncomputable def clusterA:Series:=catS^2

noncomputable def clusterD:Series:=3*X*basic-2*X*catS-X

end TypeDTilting.Chapoton

namespace TypeDTilting.Chapoton
open PowerSeries

abbrev Poly:=Polynomial ℚ

abbrev Biseries:=PowerSeries Poly

noncomputable def delta (p:Biseries):Biseries:=PowerSeries.mk (fun n=>Polynomial.derivative (coeff n p))

noncomputable def atMark (y:ℚ): Biseries →+* Series:=PowerSeries.map (Polynomial.evalRingHom y)

end TypeDTilting.Chapoton

namespace TypeDTilting.Chapoton


def deletionConv (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, a i * b (n - 1 - i)

structure RawRotation (ca cd : ℕ → ℚ) (fa fd : ℕ → ℕ → ℚ) : Prop where
  typeA : ∀ n k : ℕ, 2 ≤ k → k < n →
    2 * ((n : ℚ) - k) * fa n k =
      ((n : ℚ) + 3) * 2 * deletionConv ca (fun i => fa i k) n
  typeD : ∀ n k : ℕ, 2 ≤ k → k < n →
    ((n : ℚ) - k) * fd n k = (n : ℚ) *
      (2 * fa (n - 1) k + deletionConv (fun i => fa i k) cd n +
        deletionConv ca (fun i => fd i k) n)

def markedRawA (fa : ℕ → ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 2 n, (2 * ((n : ℚ) - k) / (n + 3)) * fa n k

def markedRawD (fd : ℕ → ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 2 n, ((2 * (n : ℚ) - k - 3) / n) * fd n k

end TypeDTilting.Chapoton

namespace TypeDTilting.Cross
open TypeDTilting.Geometry

abbrev Whole {f} (o:ℕ→Bool):=native (eul (f:=f) o)

end TypeDTilting.Cross

namespace TypeDTilting.Cross
open TypeDTilting.Endpoint

abbrev SignIndex {f} (o:ℕ→Bool):=RootD f⊕Projs (eul (f:=f) o)

end TypeDTilting.Cross

namespace TypeDTilting.Cross


def tiltLength {f}(o:ℕ→Bool)(M N:ActualTilt (f:=f) o)(k:ℕ):Prop:=
  tiltBelow o M N ∧ (∀X∈tiltSegment o M N,∀Y∈tiltSegment o M N,tiltBelow o X Y∨tiltBelow o Y X) ∧ (tiltSegment o M N).ncard=k+1

abbrev TruePairs {f}(o:ℕ→Bool)(k:ℕ):={p:ActualTilt (f:=f) o×ActualTilt (f:=f) o//tiltLength o p.1 p.2 k}

end TypeDTilting.Cross

namespace TypeDTilting.Cross
open TypeDTilting.Geometry TypeDTilting.Endpoint

abbrev Faces {f} (o:ℕ→Bool) (k:ℕ):={C:Finset (SignIndex (f:=f) o)//
  C.card+k=f+2 ∧ (Whole (f:=f) o).clique (C:Set (SignIndex o)) ∧ ∀a∈C,¬isMark a}

abbrev fixedSystem {f} (o:ℕ→Bool) (C:Finset (SignIndex (f:=f) o)):System:=
  (Whole (f:=f) o).link (C:Set (SignIndex o))

end TypeDTilting.Cross

namespace TypeDTilting.Cross
open TypeDTilting.Geometry

abbrev Pieces {f} (o:ℕ→Bool)(k:ℕ)(C:Faces (f:=f) o k):=
  (fixedSystem o C.val).goodPairs k (fixedSystem o C.val).mark

end TypeDTilting.Cross

namespace TypeDTilting.Cross
open TypeDTilting.Geometry TypeDTilting.Endpoint

/-- Finiteness of the root labels from their two indices and two signs. -/
instance finiteVertices (n:ℕ):Finite (V n):=Finite.of_injective
  (fun z:V n=>(z.a,z.b,z.negA,z.negB)) (by
    rintro ⟨a,b,h,x,y⟩ ⟨c,d,j,u,v⟩ e
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩;rfl)

instance signedVertexFinite {f : ℕ} (o : ℕ → Bool) : Finite (Whole (f:=f) o).Vertex :=
  inferInstanceAs (Finite (SignIndex (f:=f) o))

noncomputable def faceFibers {f : ℕ} (o : ℕ → Bool) (k : ℕ) : ℕ :=
  Nat.card (Σ C : Faces (f:=f) o k, Pieces o k C)

noncomputable def faceObservation {f : ℕ} (o : ℕ → Bool) : ℚ := by
  letI := finiteVertices (f+2)
  let T := native (eul (f:=f) o)
  letI : Finite T.Vertex :=
    inferInstanceAs (Finite (RootD f ⊕ Projs (eul (f:=f) o)))
  let p := chamberPoly T (f+2)
  exact 2*p.eval 0+(f+2)*p.eval 0-(Polynomial.derivative p).eval 0+
    2*∑k∈Finset.Icc 2 (f+2),(activePoly T (f+2) k).eval 0

end TypeDTilting.Cross
namespace TypeDTilting.Certificate
open TypeDTilting.Sparse

/-- Local factorizations of an oriented positive-root pair and the two
orthogonal replacements witnessing failure of rigidity in an interval. -/
def pairLaws : Prop := ∀ {f l : ℕ}, l=f+1 →
  ∀ (o : ℕ → Bool) (x y : Root ℕ), valid l x → valid l y →
  0<twiceEuler f l o x y →
  let H := fun a b => 0<twiceEuler f l o a b
  (∃ w, valid l w ∧ (x.plus=false → y.plus=false → w.plus=false) ∧
    ∀ z, valid l z → (H w z → H x z) ∧ (H z w → H z y)) ∧
  (twiceEuler f l o y x<0 → ∃ p q, valid l p ∧ valid l q ∧
    (x.plus=false → y.plus=false → p.plus=false ∧ q.plus=false) ∧
    ¬H p q ∧ ¬H q p ∧ ∀ z, valid l z →
    ((H p z ∨ H q z) → H x z ∨ H y z) ∧ ((H z p ∨ H z q) → H z x ∨ H z y))

/-- For a compatible directed pair the endpoint specified by the signed
coordinate order gives a canonical factorization. -/
def endLaws : Prop := ∀ {f l : ℕ}, l=f+1 →
  ∀ (o : ℕ → Bool) (x y : Root ℕ), valid l x → valid l y →
  0<twiceEuler f l o x y → 0≤twiceEuler f l o y x →
  ∀ z, valid l z →
  (0 < twiceEuler f l o (smallEnd x y) z → 0 < twiceEuler f l o x z) ∧
  (0 < twiceEuler f l o z (smallEnd x y) → 0 < twiceEuler f l o z y)

end TypeDTilting.Certificate

namespace TypeDTilting.Chapoton
open PowerSeries

/-- Bivariate chamber and marked-face series. The first variable records
rank. The polynomial variable counts marked negative simple roots.
The two raw arrays count the unmarked faces of each rank and codimension. -/
structure RotationProfile where
  signedA : Biseries
  signedD : Biseries
  markedA : Biseries
  markedD : Biseries
  rawA : ℕ → ℕ → ℕ
  rawD : ℕ → ℕ → ℕ

/-- The rotation and vertex-deletion equations for a marked face profile. -/
structure RotationProfile.Rules (p : RotationProfile) : Prop where
  signedA_delta : delta p.signedA = X * p.signedA^2
  signedD_delta : delta p.signedD = 2*X*(p.signedA-1)+X*p.signedA*p.signedD
  markedA_delta : delta p.markedA = 2*X*p.signedA*p.markedA
  markedD_delta : delta p.markedD = 2*X*p.markedA+X*(p.markedA*p.signedD+p.signedA*p.markedD)
  signedA_one : atMark 1 p.signedA = clusterA
  signedD_one : atMark 1 p.signedD = clusterD
  markedA_one : ∀ n, coeff n (atMark 1 p.markedA)=markedRawA (fun j k=>(p.rawA j k:ℚ)) n
  markedD_one : ∀ n, coeff n (atMark 1 p.markedD)=markedRawD (fun j k=>(p.rawD j k:ℚ)) n
  rotation : RawRotation (fun i=>coeff i clusterA) (fun i=>coeff i clusterD)
    (fun n k=>(p.rawA n k:ℚ)) (fun n k=>(p.rawD n k:ℚ))
  initial : ∀ n k, 2≤k → n≤k →
    p.rawA n k=(if n=k then 1 else 0) ∧ p.rawD n k=(if n=k ∧ k=3 then 1 else 0)

/-- Twice the ordinary interval enumerator assembled from signed faces. -/
noncomputable def RotationProfile.total (p : RotationProfile) : Series :=
  2*atMark 0 p.signedD+Z (atMark 0 p.signedD)-atMark 0 (delta p.signedD)+2*atMark 0 p.markedD

end TypeDTilting.Chapoton


namespace OMA.S_oeis_a344728
open TypeDTilting.Cross

/-- Chapotons formula in every rank and every orientation of type D. -/
theorem main : ∀ (f : ℕ), 0 < f → ∀ o : ℕ → Bool,
    let n := f+2
    (Nat.card (LinearIntervals (f:=f) o) : ℚ) =
      (Nat.centralBinom (n-1) : ℚ) *
        (9*(n:ℚ)/4-51/8-5/(16*(n:ℚ)-24)+1/(n:ℚ)+6/((n:ℚ)+1)) := by
  sorry

end OMA.S_oeis_a344728
