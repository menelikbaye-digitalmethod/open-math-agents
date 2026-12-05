import Mathlib

/-!
# Winding and the action of cyclic band permutations on real signals

Source: https://mathoverflow.net/questions/366137
Credit: @strickvl

The integers modulo n index the circle. Its total variation is the sum of
absolute differences across successive edges. The winding controls the exact
operator bound for comparing a band permutation with an extreme rotation.
-/

namespace OMA.S_mo_366137

namespace CyclicTransport
open Finset
variable {n : ℕ} [NeZero n]

def totalVariation (f : ZMod n → ℝ) : ℝ := ∑ e, |f (e+1)-f e|

end CyclicTransport

namespace CyclicDisplacements
open Finset
variable {n : ℕ} [NeZero n]

def banded (p : Equiv.Perm (ZMod n)) (k : ℕ) : Prop :=
  ∀ x, min (p x-x).val (x-p x).val ≤ k

def signed (p : Equiv.Perm (ZMod n)) (k : ℕ) (x : ZMod n) : ℤ :=
  if (p x-x).val ≤ k then ((p x-x).val : ℤ) else -((x-p x).val : ℤ)

def gap (p : Equiv.Perm (ZMod n)) (k : ℕ) (y : ZMod n) : ℕ :=
  ((k:ℤ)-signed p k (p.symm y)).toNat

def comparePerm (p : Equiv.Perm (ZMod n)) (k : ℕ) : Equiv.Perm (ZMod n) :=
  p.symm.trans (Equiv.addRight (k:ZMod n))

end CyclicDisplacements

namespace CyclicDynamics
open Finset
variable {n : ℕ} [NeZero n]

def sumDisplacement (h : ZMod n → ℤ) := ∑ x, h x

def accumulated (p : Equiv.Perm (ZMod n)) (h : ZMod n → ℤ) : ℕ → ZMod n → ℤ
  | 0, _ => 0
  | m+1, x => accumulated p h m x + h ((p^m) x)

end CyclicDynamics

namespace CyclicAnswer
open CyclicDisplacements Finset
variable {n : ℕ} [NeZero n]

def winding (p : Equiv.Perm (ZMod n)) (k : ℕ) : ℤ :=
  (∑ x, signed p k x)/n

end CyclicAnswer

open CyclicTransport CyclicDisplacements CyclicDynamics CyclicAnswer

theorem main : ∀ (n k : ℕ) [NeZero n] (p : Equiv.Perm (ZMod n)), 2*k<n → banded p k →
    let h := signed p k
    let w := winding p k
    (∀ x, |h x| ≤ k ∧ p x = x+(h x:ZMod n)) ∧
    (∀ h' : ZMod n → ℤ, (∀ x, |h' x|≤k ∧ p x=x+(h' x:ZMod n)) → h'=h) ∧
    sumDisplacement h = (n:ℤ)*w ∧ |w|≤k ∧
    (∀ f : ZMod n → ℝ, (∑ x, |f (x+(k:ZMod n))-f (p x)|) ≤ ((k:ℝ)-w)*totalVariation f) ∧
    (2≤n → 4*k≤n → ∃ f : ZMod n → ℝ, (∀ x, f x=0 ∨ f x=1) ∧ totalVariation f=2 ∧
      (∑ x, |f (x+(k:ZMod n))-f (p x)|)=2*((k:ℝ)-w)) ∧
    (w=k → ∀ x, p x=x+(k:ZMod n)) ∧
    (∀ m : ℕ, (∀ x, (p^m) x = x+(accumulated p h m x : ZMod n)) ∧
      (∀ x, |accumulated p h m x| ≤ (m:ℤ)*k) ∧ sumDisplacement (accumulated p h m)=(n:ℤ)*(m*w)) ∧
    (w=(k:ℤ)-1 → (comparePerm p k).IsCycle ∧ (∀ x (j : ℕ), 0<j → j<gap p k x →
      comparePerm p k (x+(j:ZMod n))=x+(j:ZMod n))) := by
  sorry

end OMA.S_mo_366137
