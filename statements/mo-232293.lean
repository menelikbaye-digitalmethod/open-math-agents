import Mathlib

/-! # A functor on the category of rings, algebras or compact Hausdorff topological space
https://mathoverflow.net/questions/232293

We use the underlying unital rings. A stable class is represented by a nilpotent
matrix of positive size; the quotient identifies matrices exchange-equivalent
after zero padding to a common size.
-/
namespace OMA.S_mo_232293
universe u

def Exchange {R : Type*} [Ring R] (a b : R) : Prop := ∃ x y : R, a = x*y ∧ b = y*x
abbrev Chain {R : Type*} [Ring R] := Relation.EqvGen (@Exchange R _)

abbrev Mat (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

def pad {R : Type*} [Zero R] {n : ℕ} (k : ℕ) (A : Mat R n) : Mat R k := fun i j =>
  if hi : i.val < n then if hj : j.val < n then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

structure Rep (R : Type u) [Ring R] where
  size : ℕ
  pos : 0 < size
  mat : Mat R size
  nil : IsNilpotent mat

def Stable {R : Type*} [Ring R] (a b : Rep R) : Prop :=
  ∃ k, a.size ≤ k ∧ b.size ≤ k ∧ Chain (pad k a.mat) (pad k b.mat)

abbrev Classes (R : Type*) [Ring R] := Quot (@Stable R _)

def image {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a : Rep R) : Rep S :=
  ⟨a.size, a.pos, f.mapMatrix a.mat, a.nil.map f.mapMatrix⟩

theorem main :
    (∀ (R : Type u) [Ring R] (a b : R), Chain a b → (IsNilpotent a ↔ IsNilpotent b)) ∧
    ∃ F : ∀ {R S : Type u} [Ring R] [Ring S], (R →+* S) → Classes R → Classes S,
      (∀ (R S : Type u) [Ring R] [Ring S] (f : R →+* S) (a : Rep R),
        F f (Quot.mk Stable a) = Quot.mk Stable (image f a)) ∧
      (∀ (R : Type u) [Ring R] (a : Classes R), F (RingHom.id R) a = a) ∧
      (∀ (R S T : Type u) [Ring R] [Ring S] [Ring T] (f : R →+* S) (g : S →+* T) (a : Classes R),
        F (g.comp f) a = F g (F f a)) := by sorry
end OMA.S_mo_232293
