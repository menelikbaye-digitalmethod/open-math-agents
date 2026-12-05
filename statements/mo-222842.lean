import Mathlib

/-!
# The cubic data in a marked sextic (MathOverflow 222842)

The oriented bilinear form has the three requested coefficients in its affine chart.
The product over all ordered triples is independent of labelling.
The ordered triples of roots yield cyclic projectivities and the
coefficients of a binary cubic Hessian. Cyclic reorderings preserve the
projectivity matrix, while reversal interchanges the two cubic
coefficients. The unmarked sextic's raw fourth transvectant is identified with the sum
of the ten complementary Hessian products. The final assertion concerns the specific regular S₃
labelling in the question and descends four quadratic equations to
the base field. All identities concern labelled roots, and therefore
also apply when the six entries are the roots of an integer sextic.
-/

namespace OMA.S_mo_222842
open Matrix
variable {R:Type*} [CommRing R]

def qa (a b c:R) := a^2+b^2+c^2-a*b-b*c-c*a
def ca (a b c:R) := 3*a*b*c-a^2*b-a*c^2-b^2*c
def cb (a b c:R) := 3*a*b*c-a*b^2-a^2*c-b*c^2
def cr (a b c:R) := (a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c
def delta (a b c:R) := (a-b)*(b-c)*(c-a)
def cubic (a b c x y:R) := (x-a*y)*(x-b*y)*(x-c*y)
def hess (a b c x y:R) := qa a b c*x^2+(ca a b c+cb a b c)*x*y+cr a b c*y^2
def cycleMatrix (a b c:R) : Matrix (Fin 2) (Fin 2) R :=
  !![-ca a b c,-cr a b c;qa a b c,cb a b c]

noncomputable def cubicForm (a b c:R) : MvPolynomial (Fin 2) R :=
  cubic (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.X 0) (MvPolynomial.X 1)

def odd (r:Fin 6→R) : Fin 3→R := ![r 0,r 2,r 4]
def even (r:Fin 6→R) : Fin 3→R := ![r 1,r 3,r 5]
def rho (r:Fin 6→R) : Fin 6→R := ![r 2,r 3,r 4,r 5,r 0,r 1]
def tau (r:Fin 6→R) : Fin 6→R := ![r 1,r 0,r 5,r 4,r 3,r 2]
def leftData (r:Fin 6→R) : Fin 4→R :=
  let t:=odd r
  ![ca (t 0) (t 1) (t 2),cb (t 0) (t 1) (t 2),qa (t 0) (t 1) (t 2),cr (t 0) (t 1) (t 2)]
def rightData (r:Fin 6→R) : Fin 4→R :=
  let t:=even r
  ![cb (t 0) (t 1) (t 2),ca (t 0) (t 1) (t 2),qa (t 0) (t 1) (t 2),cr (t 0) (t 1) (t 2)]

/-- Sum over the ten unordered partitions into complementary root triples. -/
def splitHess (a b c d e f x y : R) :=
  hess a b c x y*hess d e f x y+
  hess a b d x y*hess c e f x y+
  hess a b e x y*hess c d f x y+
  hess a b f x y*hess c d e x y+
  hess a c d x y*hess b e f x y+
  hess a c e x y*hess b d f x y+
  hess a c f x y*hess b d e x y+
  hess a d e x y*hess b c f x y+
  hess a d f x y*hess b c e x y+
  hess a e f x y*hess b c d x y
/-- Raw fourth transvectant of a binary sextic with itself. -/
noncomputable def rawFourth (g : MvPolynomial (Fin 2) R) :=
  let dx := MvPolynomial.pderiv (R:=R) (0:Fin 2)
  let dy := MvPolynomial.pderiv (R:=R) (1:Fin 2)
  2*dx (dx (dx (dx g)))*dy (dy (dy (dy g))) -
  8*dx (dx (dx (dy g)))*dx (dy (dy (dy g))) +
  6*dx (dx (dy (dy g)))^2


namespace Biform
/-- Homogeneous bracket of two points on a projective line. -/
def br (v w : R × R) := v.1 * w.2 - v.2 * w.1

def act (p q s t : R) (v : R × R) := (p*v.1+q*v.2, s*v.1+t*v.2)

/-- The marked bilinear form of an oriented root triple. -/
def orient (a b c z w : R × R) :=
  let e := fun v => br c b * br v a
  let g := fun v => br a c * br v b
  e z*e w + g z*g w + g z*e w

def paired (r : Fin 6 → R × R) (z w : R × R) :=
  orient (r 0) (r 2) (r 4) z w * orient (r 1) (r 3) (r 5) w z

def rotate (r : Fin 6 → R × R) : Fin 6 → R × R := ![r 2, r 3, r 4, r 5, r 0, r 1]
def flip (r : Fin 6 → R × R) : Fin 6 → R × R := ![r 1, r 0, r 5, r 4, r 3, r 2]

/-- Symmetrization over all oriented, ordered triples of distinct root labels. -/
noncomputable def unmarked (r : Fin 6 → R × R) (z w : R × R) : R :=
  ∏ e : Fin 3 ↪ Fin 6, orient (r (e 0)) (r (e 1)) (r (e 2)) z w

def relabel (σ : Equiv.Perm (Fin 6)) : (Fin 3 ↪ Fin 6) ≃ (Fin 3 ↪ Fin 6) where
  toFun e := e.trans σ.toEmbedding
  invFun e := e.trans σ.symm.toEmbedding
  left_inv e := by ext i; simp
  right_inv e := by ext i; simp

noncomputable def pairedPolynomial (r : Fin 6 → R) : MvPolynomial (Fin 4) R :=
  paired (fun i => (MvPolynomial.C (r i),1))
    (MvPolynomial.X 0,MvPolynomial.X 1) (MvPolynomial.X 2,MvPolynomial.X 3)

end Biform

open Biform

theorem main :
    (∀ (R : Type*) [CommRing R] (p q s t : R) (a b c z w : R × R),
    orient (act p q s t a) (act p q s t b) (act p q s t c)
      (act p q s t z) (act p q s t w) = (p*t-q*s)^4 * orient a b c z w) ∧
    (∀ (R : Type*) [CommRing R] (a b c x y u v : R),
    orient (a,1) (b,1) (c,1) (x,y) (u,v) =
      (a^2+b^2+c^2-a*b-b*c-c*a)*x*u +
      (3*a*b*c-a*b^2-a^2*c-b*c^2)*x*v +
      (3*a*b*c-a^2*b-a*c^2-b^2*c)*y*u +
      ((a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c)*y*v) ∧
    (∀ (R : Type*) [CommRing R] (a b c z w : R × R),
    orient b c a z w = orient a b c z w) ∧
    (∀ (R : Type*) [CommRing R] (a b c z w : R × R),
    orient a c b z w = orient a b c w z) ∧
    (∀ (R : Type*) [CommRing R] (r : Fin 6 → R × R) (z w : R × R),
    paired (rotate r) z w = paired r z w ∧ paired (flip r) z w = paired r z w) ∧
    (∀ (R : Type*) [CommRing R] (i j k : R) (a b c z w : R × R),
    orient (i • a) (j • b) (k • c) z w = (i*j*k)^2 * orient a b c z w) ∧
    (∀ (R : Type*) [CommRing R] (r : Fin 6 → R × R) (σ : Equiv.Perm (Fin 6)) (z w : R × R),
    unmarked (r ∘ σ) z w = unmarked r z w) ∧
    (∀ (R : Type*) [CommRing R] (r : Fin 6 → R × R) (p q s t : R) (z w : R × R),
    unmarked (act p q s t ∘ r) (act p q s t z) (act p q s t w) =
      (p*t-q*s)^(4 * Fintype.card (Fin 3 ↪ Fin 6)) * unmarked r z w) ∧
    (∀ (R : Type*) [CommRing R] (a b c x y u v : R),
    orient (a,1) (b,1) (c,1) (x,y) (u,v) =
      br (x,y) ((cycleMatrix a b c).mulVec ![u,v] 0,
        (cycleMatrix a b c).mulVec ![u,v] 1)) ∧
    (∀ (R : Type*) [CommRing R] (a b c x y : R),
    orient (a,1) (b,1) (c,1) (x,y) (x,y) = hess a b c x y) ∧
    (∀ (R : Type*) [CommRing R] (a b c : R),
    qa a b c * cr a b c - cb a b c * ca a b c = (delta a b c)^2) ∧
    (∀ (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ τ : E ≃ₐ[K] E) (r : Fin 6 → E) (gen : Subgroup.closure ({σ,τ} : Set (E ≃ₐ[K] E)) = ⊤)
    (hr : ∀ i, σ (r i) = rho r i) (ht : ∀ i, τ (r i) = tau r i) (n : Fin 4 →₀ ℕ),
    ∃ c : K, algebraMap K E c = (pairedPolynomial r).coeff n) ∧
    (∀ (R : Type*) [CommRing R] (k a b c d e f : R),
      rawFourth (MvPolynomial.C k*cubicForm a b c*cubicForm d e f) =
      576*(MvPolynomial.C k)^2*splitHess (MvPolynomial.C a) (MvPolynomial.C b)
        (MvPolynomial.C c) (MvPolynomial.C d) (MvPolynomial.C e) (MvPolynomial.C f)
        (MvPolynomial.X 0) (MvPolynomial.X 1)) ∧
    (∀ (R:Type*) [CommRing R] (a b c:R),
      (let M:=cycleMatrix a b c
       let D:=delta a b c
       ca a b c-cb a b c=D ∧ M.trace= -D ∧ M.det=D^2 ∧ M^3=D^3 • (1:Matrix (Fin 2) (Fin 2) R) ∧
       M.mulVec ![a,1]=((a-b)*(a-c)^2) • ![b,1] ∧
       M.mulVec ![b,1]=((b-c)*(b-a)^2) • ![c,1] ∧
       M.mulVec ![c,1]=((c-a)*(c-b)^2) • ![a,1] ∧
       cycleMatrix b c a=M ∧ cycleMatrix a c b= -M.adjugate) ∧
      (let g:=cubicForm a b c
       let d₀:=MvPolynomial.pderiv (R:=R) (0:Fin 2)
       let d₁:=MvPolynomial.pderiv (R:=R) (1:Fin 2)
       d₀ (d₀ g)*d₁ (d₁ g)-(d₀ (d₁ g))^2 =
         -4*hess (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.X 0) (MvPolynomial.X 1))) ∧
    (∀ (R:Type*) [CommRing R] (r:Fin 6→R),leftData (rho r)=leftData r ∧ rightData (rho r)=rightData r ∧
      leftData (tau r)=rightData r ∧ rightData (tau r)=leftData r) ∧
    (∀ (K E:Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
      (σ τ:E≃ₐ[K]E) (r:Fin 6→E),Subgroup.closure ({σ,τ}:Set (E≃ₐ[K]E))=⊤ →
      (∀i,σ (r i)=rho r i) → (∀i,τ (r i)=tau r i) → ∀j:Fin 4,∃s t:K,
        algebraMap K E s=leftData r j+rightData r j ∧
        algebraMap K E t=leftData r j*rightData r j ∧
        ∀x:E,x=leftData r j ∨ x=rightData r j →
          x^2-algebraMap K E s*x+algebraMap K E t=0) := by
  sorry

end OMA.S_mo_222842
