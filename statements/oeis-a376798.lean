import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

/-!
# Eventual periodicity for minimum cell-orbit counts of polycubes
Source: https://oeis.org/A376798
Credit: @NOELOO6

Cells of the cubic lattice are represented by their integer centres.
A polycube is a nonempty finite set connected by unit face steps.
Its symmetries are the signed coordinate permutations followed by
translations which preserve the whole set, including reflections.
A representative set meets every orbit. Minimizing its size first
over representative sets and then over n-cell polycubes gives A(n).
Pontus von Brömssen conjectured eventual period 48 for A(n)−n/48.
-/
namespace OMA.S_oeis_a376798
open Finset
noncomputable section
abbrev V := Fin 3 → ℤ
def rigidImage (g : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (v x : V) : V :=
  fun i => (if s i then -x (g i) else x (g i))+v i

def sameClass (S : Finset V) (x y : V) := ∃ g s v,
  S.image (rigidImage g s v)=S ∧ rigidImage g s v x=y

def adjacent (x y : V) := ∃ (i : Fin 3) (b : Bool),
  y=x+(fun j => if j=i then (if b then -1 else 1) else 0)
def connectedCells (S : Finset V) := ∃ x∈S,∀ y∈S,
  Relation.ReflTransGen (fun a b : V => b∈S ∧ adjacent a b) x y
def A (n : ℕ) := sInf {k : ℕ | ∃ S R : Finset V,connectedCells S ∧
  S.card=n ∧ R⊆S ∧ (∀ y∈S,∃ x∈R,sameClass S x y) ∧ R.card=k}
def offset (n : ℕ) : ℚ := (A n:ℚ)-(n:ℚ)/48

theorem main : (∃ N : ℕ,∀ n,N≤n → A (n+48)=A n+1 ∧ offset (n+48)=offset n) ∧
    ∀ p : ℕ,(∃ N : ℕ,∀ n,N≤n → offset (n+p)=offset n) → 48∣p := by
  sorry

end
end OMA.S_oeis_a376798
