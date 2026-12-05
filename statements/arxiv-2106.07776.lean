import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free

/-!
Submission abstract: Im–Oguz, arXiv:2106.07776v2, §4 p.17 and §5 p.19 first
question, asks for explicit mixed induction–restriction Hom spaces in the
binary wreath tower. This statement gives the Complex unequal-level case,
with recursive representatives and explicit maps; the companion English and
Lean development covers all levels over every characteristic-zero field.
It uses Xiao's balanced-biset realization, generalized Mackey double-coset
and residual-intersection reduction, and finite-orbit method for bimodule maps.
This is one source subquestion; catalogue splitting/scope review is required
before merging it under the broader full-category entry.
-/

/-!
Im–Oguz, arXiv:2106.07776v2: tensor model §4.2 p.15;
missing mixed-Hom description §4 p.17; open question §5 p.19, first bullet.
This statement uses the canonical balanced-permutation model of
k[A_m] tensor_{k[A_p]} k[A_n]. Its equivalence to the literal algebra-balanced
tensor and its exterior actions belongs to the companion proof.
All representatives below are data defined directly by finite tree recursion.
No orbit-classification theorem is used in a definition.

Author's disclaimer (Ian Xiao): Codex was used for ideation and Lean
formalization. The companion proofs use machinery that I developed in
Bimodule String Diagrams and the Generalized Mackey Decomposition:
https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean
I take full responsibility for the correctness of the proofs and their
formalization.
-/

noncomputable section
open scoped Classical

namespace MackeyDiagrams
universe u v

structure Biset (K H : Type u) [Group K] [Group H] where
  carrier : Type u
  act : K × H → carrier → carrier
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g*h) x = act g (act h x)

namespace Biset
variable {K H J : Type u} [Group K] [Group H] [Group J]

def balance (X : Biset K H) (Y : Biset H J) : Setoid (X.carrier × Y.carrier) where
  r x y := ∃ h : H, X.act (1,h) x.1 = y.1 ∧ Y.act (h,1) x.2 = y.2
  iseqv := by
    constructor
    · intro x
      exact ⟨1,X.one_act x.1,Y.one_act x.2⟩
    · rintro x y ⟨h,hx,hy⟩
      refine ⟨h⁻¹,?_,?_⟩
      · rw [← hx,← X.mul_act]
        rw [Prod.mk_mul_mk,one_mul,inv_mul_cancel]
        exact X.one_act x.1
      · rw [← hy,← Y.mul_act]
        rw [Prod.mk_mul_mk,one_mul,inv_mul_cancel]
        exact Y.one_act x.2
    · rintro x y z ⟨h,hx,hy⟩ ⟨h',hx',hy'⟩
      refine ⟨h'*h,?_,?_⟩
      · rw [← hx,← X.mul_act] at hx'
        simpa using hx'
      · rw [← hy,← Y.mul_act] at hy'
        simpa using hy'

private def actPair (X : Biset K H) (Y : Biset H J) (g : K × J)
    (x : X.carrier × Y.carrier) : X.carrier × Y.carrier :=
  (X.act (g.1,1) x.1,Y.act (1,g.2) x.2)

def tensor (X : Biset K H) (Y : Biset H J) : Biset K J where
  carrier := Quotient (balance X Y)
  act g := Quotient.map' (actPair X Y g) (by
    intro x y hxy
    obtain ⟨h,hx,hy⟩ := hxy
    refine ⟨h,?_,?_⟩
    · change X.act (1,h) (X.act (g.1,1) x.1) = X.act (g.1,1) y.1
      rw [← hx,← X.mul_act,← X.mul_act]
      simp
    · change Y.act (h,1) (Y.act (1,g.2) x.2) = Y.act (1,g.2) y.2
      rw [← hy,← Y.mul_act,← Y.mul_act]
      simp)
  one_act := by
    intro z
    induction z using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (balance X Y) (actPair X Y 1 x) = Quotient.mk (balance X Y) x
      congr 1
      exact Prod.ext (X.one_act x.1) (Y.one_act x.2)
  mul_act := by
    intro g h z
    induction z using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (balance X Y) (actPair X Y (g*h) x) =
        Quotient.mk (balance X Y) (actPair X Y g (actPair X Y h x))
      congr 1
      apply Prod.ext
      · change X.act (g.1*h.1,1) x.1 = X.act (g.1,1) (X.act (h.1,1) x.1)
        rw [← X.mul_act]
        simp
      · change Y.act (1,g.2*h.2) x.2 = Y.act (1,g.2) (Y.act (1,h.2) x.2)
        rw [← Y.mul_act]
        simp

def pair (X : Biset K H) (Y : Biset H J) (x : X.carrier) (y : Y.carrier) :
    (tensor X Y).carrier := Quotient.mk (balance X Y) (x,y)

def actLinear (R : Type v) [CommSemiring R] (X : Biset K H) (g : K × H) :
    (X.carrier →₀ R) →ₗ[R] X.carrier →₀ R :=
  Finsupp.lmapDomain R R (X.act g)
end Biset
end MackeyDiagrams

namespace WreathCubic
abbrev C2 := Multiplicative (ZMod 2)
def z : C2 := Multiplicative.ofAdd 1
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C2
end WreathCubic

namespace WreathTreeMixed
open MackeyDiagrams
universe u
abbrev C2 := Multiplicative (ZMod 2)
abbrev A (n : Nat) := IteratedWreathProduct C2 n

def leftHom (n : Nat) : A n →* A (n+1) :=
  show A n →* RegularWreathProduct (A n) C2 from
  { toFun h := ⟨fun q => if q=1 then h else 1,1⟩
    map_one' := by ext q <;> simp
    map_mul' := by
      intro a b
      ext q <;> simp [RegularWreathProduct.mul_left]
      split <;> simp_all }

def includeByGap (p : Nat) : (d : Nat) → A p →* A (p+d)
  | 0 => MonoidHom.id _
  | d+1 => (leftHom (p+d)).comp (includeByGap p d)

def towerInclusion {p n : Nat} (h : p≤n) : A p →* A n := by
  have f := includeByGap p (n-p)
  rw [Nat.add_sub_of_le h] at f
  exact f

def indBiset {P G : Type u} [Group P] [Group G] (f : P →* G) : Biset G P where
  carrier := G
  act g x := g.1*x*(f g.2)⁻¹
  one_act x := by simp
  mul_act g h x := by simp [mul_assoc]

def resBiset {P H : Type u} [Group P] [Group H] (f : P →* H) : Biset P H where
  carrier := H
  act g x := f g.1*x*g.2⁻¹
  one_act x := by simp
  mul_act g h x := by simp [mul_assoc]

def spanBiset (m n p : Nat) (hpm : p≤m) (hpn : p≤n) : Biset (A m) (A n) :=
  (indBiset (towerInclusion hpm)).tensor (resBiset (towerInclusion hpn))

def CosetLabels (p : Nat) : Nat → Type
  | 0 => PUnit
  | d+1 => CosetLabels p d × A (p+d) × C2

def ConjLabels : Nat → Type
  | 0 => PUnit
  | n+1 => Sym2 (ConjLabels n) ⊕ ConjLabels n

def PartialConjLabels (s : Nat) : Nat → Type
  | 0 => ConjLabels s
  | d+1 => (PartialConjLabels s d × A (s+d)) ⊕ (CosetLabels s d × A (s+d))

def OverlapLabels (t : Nat) : Nat → Type
  | 0 => PUnit
  | d+1 => OverlapLabels t d × A (t+d)

def DisjointLabels (p q : Nat) : Nat → Type
  | 0 => Empty
  | d+1 => (DisjointLabels p q d × A (max p q+d)) ⊕
      (CosetLabels q (max p q+d-q) × CosetLabels p (max p q+d-p))

def MixedLabels (m n p q : Nat) : Type :=
  (OverlapLabels (max p q) (n-max p q) × PartialConjLabels (min p q) (m-min p q)) ⊕
  (DisjointLabels p q (n-max p q) × A m)

def N (n : Nat) : Nat := Nat.card (A n)
def c (n : Nat) : Nat := Nat.card (ConjLabels n)
def Pgap (a : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => Pgap a d * N (a+d)
def P (a b : Nat) : Nat := Pgap a (b-a)
end WreathTreeMixed

namespace WreathDoubleCoset
open WreathCubic
variable {H : Type*} [Group H]
def coords (a b : H) (e : C2) : W H := ⟨fun q => if q=1 then a else b,e⟩
end WreathDoubleCoset

namespace WreathPartialOrbits
open WreathCubic
variable {H : Type*} [Group H]
def coord (a b : H) (e : C2) : W H := ⟨fun q => if q=1 then a else b,e⟩
end WreathPartialOrbits

namespace WreathTowerDoubleCosets
open WreathTreeMixed WreathDoubleCoset

def recursiveCosetRep (p : Nat) : (d : Nat) → CosetLabels p d → A (p+d)
  | 0, _ => 1
  | d+1, (x,b,e) => coords (recursiveCosetRep p d x) b e

def cosetRepAtGap (p d n : Nat) (hn : p+d=n) (x : CosetLabels p d) : A n :=
  cast (congrArg A hn) (recursiveCosetRep p d x)
def leftRep (p n : Nat) (h : p≤n) (x : CosetLabels p (n-p)) : A n :=
  cosetRepAtGap p (n-p) n (Nat.add_sub_of_le h) x
def rightRep (p n : Nat) (h : p≤n) (x : CosetLabels p (n-p)) : A n :=
  (leftRep p n h x)⁻¹

def doubleRep (p q : Nat) : (d : Nat) →
    (OverlapLabels (max p q) d ⊕ DisjointLabels p q d) → A (max p q+d)
  | 0, Sum.inl _ => 1
  | 0, Sum.inr e => nomatch e
  | d+1, Sum.inl (x,b) => coords (doubleRep p q d (Sum.inl x)) b 1
  | d+1, Sum.inr (Sum.inl (x,b)) => coords (doubleRep p q d (Sum.inr x)) b 1
  | d+1, Sum.inr (Sum.inr (x,y)) =>
      coords (leftRep q (max p q+d) (by omega) x)
        (rightRep p (max p q+d) (by omega) y) WreathCubic.z
end WreathTowerDoubleCosets

namespace WreathPartialLabels
open WreathTreeMixed WreathPartialOrbits WreathTowerDoubleCosets

/-- Direct recursive data: Sym2.out selects an ordering of an unordered pair.
No actual conjugacy quotient or classification equivalence is referenced. -/
def baseConjRep : (s : Nat) → ConjLabels s → A s
  | 0, _ => 1
  | s+1, Sum.inl l =>
      coord (baseConjRep s l.out.1) (baseConjRep s l.out.2) 1
  | s+1, Sum.inr l => coord (baseConjRep s l) 1 WreathCubic.z

def partialRep (s : Nat) : (d : Nat) → PartialConjLabels s d → A (s+d)
  | 0, l => baseConjRep s l
  | d+1, Sum.inl (l,b) => coord (partialRep s d l) b 1
  | d+1, Sum.inr (l,b) => coord (recursiveCosetRep s d l) b WreathCubic.z
end WreathPartialLabels

namespace WreathTowerMixedQuotient
open WreathTreeMixed WreathTowerDoubleCosets

def doubleRepAtGap (p q d n : Nat) (hn : max p q+d=n)
    (i : OverlapLabels (max p q) d ⊕ DisjointLabels p q d) : A n :=
  cast (congrArg A hn) (doubleRep p q d i)
def partialRepAtGap (s d m : Nat) (hm : s+d=m) (l : PartialConjLabels s d) : A m :=
  cast (congrArg A hm) (WreathPartialLabels.partialRep s d l)
def partialRepAt (s m : Nat) (hsm : s≤m) (l : PartialConjLabels s (m-s)) : A m :=
  partialRepAtGap s (m-s) m (Nat.add_sub_of_le hsm) l

def mixedRepresentative (m n p q : Nat) (hpm : p≤m) (hpn : p≤n)
    (hqm : q≤m) (hqn : q≤n) : MixedLabels m n p q → A m × A n
  | Sum.inl (i,l) =>
      (partialRepAt (min p q) m (by omega) l,
        doubleRepAtGap p q (n-max p q) n (by omega) (Sum.inl i))
  | Sum.inr (i,g) =>
      (g,doubleRepAtGap p q (n-max p q) n (by omega) (Sum.inr i))
end WreathTowerMixedQuotient

namespace WreathHomBridge
open MackeyDiagrams
universe u
variable {G H : Type u} [Group G] [Group H]

def equivariant (R : Type*) [CommRing R] (X Y : Biset G H) :
    Submodule R ((X.carrier →₀ R) →ₗ[R] Y.carrier →₀ R) where
  carrier := {f | ∀ g x, f (X.actLinear R g x) = Y.actLinear R g (f x)}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh g x
    change (f+h) (X.actLinear R g x) = Y.actLinear R g ((f+h) x)
    simp only [LinearMap.add_apply, map_add, hf g x, hh g x]
  smul_mem' := by
    intro r f hf g x
    change (r • f) (X.actLinear R g x) = Y.actLinear R g ((r • f) x)
    simp only [LinearMap.smul_apply, map_smul, hf g x]
end WreathHomBridge

/- The first open mixed-Hom question of Im–Oguz §5, for all permitted levels.
The basis is prescribed by direct recursive representatives on every pure
balanced pair, and the exact closed dimension is part of the same result. -/
namespace OMA.S_arxiv_2106_07776

theorem main :
    ∀ (m n p q : Nat)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) (hne : p≠q),
    letI : Fintype (WreathTreeMixed.A p) := Fintype.ofFinite _
    (∃ b : Module.Basis (WreathTreeMixed.MixedLabels m n p q) ℂ
      (WreathHomBridge.equivariant ℂ
        (WreathTreeMixed.spanBiset m n p hpm hpn) (WreathTreeMixed.spanBiset m n q hqm hqn)),
      ∀ l (g : WreathTreeMixed.A m) (h : WreathTreeMixed.A n),
        (b l).val (Finsupp.single
          ((WreathTreeMixed.indBiset (WreathTreeMixed.towerInclusion hpm)).pair
            (WreathTreeMixed.resBiset (WreathTreeMixed.towerInclusion hpn)) g h) 1) =
        ∑ a : WreathTreeMixed.A p, Finsupp.single
          ((WreathTreeMixed.indBiset (WreathTreeMixed.towerInclusion hqm)).pair
            (WreathTreeMixed.resBiset (WreathTreeMixed.towerInclusion hqn))
            (g*WreathTreeMixed.towerInclusion hpm a*
              (WreathTowerMixedQuotient.mixedRepresentative m n p q hpm hpn hqm hqn l).1)
            ((WreathTowerMixedQuotient.mixedRepresentative m n p q hpm hpn hqm hqn l).2*
              (WreathTreeMixed.towerInclusion hpn a)⁻¹*h)) 1) ∧
    Module.finrank ℂ (WreathHomBridge.equivariant ℂ
      (WreathTreeMixed.spanBiset m n p hpm hpn) (WreathTreeMixed.spanBiset m n q hqm hqn)) =
      WreathTreeMixed.N m*WreathTreeMixed.N n/(WreathTreeMixed.N p*WreathTreeMixed.N q)+
        (WreathTreeMixed.c (min p q)-1)*WreathTreeMixed.P p m*WreathTreeMixed.P q n := by
  sorry

end OMA.S_arxiv_2106_07776

end
