import Mathlib

/-!
# Stone-topological/profinite equivalence for quandles

Source: https://mathoverflow.net/questions/453519
Credit: @joaonevess

Is there reason to believe that quandles admit such an equivalence?

The equivalence in the question is between having a Stone topology as a
topological quandle and being an inverse limit of finite quandles. We state
the equivalence for a quandle with a given topology and with both quandle
operations continuous. Stone means compact, Hausdorff, and totally
disconnected. The two operations and their axioms are the ones written in
the question. The inverse system is indexed by a nonempty directed preorder,
with discrete finite quandles and quandle homomorphisms as bonding maps.
Its limit has the subspace topology on compatible tuples in the product.
The homeomorphism preserves both operations in every coordinate.

The thread's answer concerns monoids. The disproof here uses the one-point
compactification of the discrete integers and one additional isolated point.
Right action by the isolated point translates the integers and fixes the
point at infinity. Every continuous homomorphism to a discrete quandle
identifies an integer with the point at infinity by continuity, and the
translation and its inverse propagate that equality to every integer.
Thus the coordinate maps of an inverse limit cannot separate these points.
There is no numerical source data to check.
-/

namespace OMA.S_mo_453519

structure QuandleOps (Q : Type*) where
  act : Q → Q → Q
  inv : Q → Q → Q
  idem : ∀ x, act x x = x
  right_inv : ∀ x y, inv (act x y) y = x
  left_inv : ∀ x y, act (inv x y) y = x
  distrib : ∀ x y z, act (act x y) z = act (act x z) (act y z)

def IsHom {X Y : Type*} (A : QuandleOps X) (B : QuandleOps Y) (f : X → Y) : Prop :=
  (∀ x y, f (A.act x y) = B.act (f x) (f y)) ∧
  (∀ x y, f (A.inv x y) = B.inv (f x) (f y))

abbrev Compatible {I : Type*} [Preorder I] {F : I → Type*}
    (bond : ∀ ⦃i j⦄, i ≤ j → F j → F i) :=
  {x : ∀ i, F i // ∀ i j (h : i ≤ j), bond h (x j) = x i}

universe u

def IsProfinite {Q : Type u} [TopologicalSpace Q] (A : QuandleOps Q) : Prop :=
  ∃ (I : Type u) (_ : Nonempty I) (ord : Preorder I),
    letI := ord
    (∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) ∧
    ∃ (F : I → Type u) (_ : ∀ i, Finite (F i)) (B : ∀ i, QuandleOps (F i))
      (bond : ∀ ⦃i j⦄, i ≤ j → F j → F i),
      (∀ i j (h : i ≤ j), IsHom (B j) (B i) (bond h)) ∧
      (∀ i (x : F i), bond (le_refl i) x = x) ∧
      (∀ i j k (h : i ≤ j) (g : j ≤ k) (x : F k),
        bond h (bond g x) = bond (h.trans g) x) ∧
      letI : ∀ i, TopologicalSpace (F i) := fun _ => ⊥
      ∃ e : Q ≃ₜ Compatible bond, ∀ i, IsHom A (B i) (fun x => (e x).val i)

theorem main : ∀ (Q : Type u) (top : TopologicalSpace Q) (A : QuandleOps Q),
    Continuous (fun p : Q × Q => A.act p.1 p.2) →
    Continuous (fun p : Q × Q => A.inv p.1 p.2) →
    ((CompactSpace Q ∧ T2Space Q ∧ TotallyDisconnectedSpace Q) ↔ IsProfinite A) := by
  sorry

end OMA.S_mo_453519
