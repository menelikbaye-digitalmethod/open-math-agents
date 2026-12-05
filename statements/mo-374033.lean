import Mathlib
/-! # Is every tricolourable knot chiral?
Source: https://mathoverflow.net/questions/374033
Closed braid diagrams: letters are signed adjacent crossings. The closure
joins bottom to top in order. The single-orbit condition says it is a knot.
Colors are Fox colors, fixed on closure and nonconstant. Artin relations
and cyclic shifts give Reidemeister equivalences of closures.
-/
namespace OMA.S_mo_374033
abbrev Letter (n : ℕ) := Fin (n-1) × Bool
abbrev Word (n : ℕ) := List (Letter n)
def left {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val, by omega⟩
def right {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val+1, by omega⟩
def strands {n : ℕ} (w : Word n) (j : Fin n) : Fin n :=
  w.foldl (fun k a => Equiv.swap (left a.1) (right a.1) k) j
def colors {n : ℕ} (w : Word n) (c : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  w.foldl (fun f (i,s) => fun j =>
    if j = left i then (if s then f (right i) else 2 * f (left i) - f (right i))
    else if j = right i then (if s then 2 * f (right i) - f (left i) else f (left i))
    else f j) c
def mirror {n : ℕ} (w : Word n) : Word n := w.map fun (i,s) => (i,!s)
inductive Artin (n : ℕ) : Word n → Word n → Prop
  | cancel (i : Fin (n-1)) (s : Bool) : Artin n [(i,s),(i,!s)] []
  | braid (i j : Fin (n-1)) (h : i.val + 1 = j.val) :
      Artin n [(i,true),(j,true),(i,true)] [(j,true),(i,true),(j,true)]
def ClosedEq {n : ℕ} : Word n → Word n → Prop :=
  Relation.EqvGen (fun u v =>
    (∃ p q a b : Word n, Artin n a b ∧ u = p ++ a ++ q ∧ v = p ++ b ++ q) ∨
    (∃ a b : Word n, u = a ++ b ∧ v = b ++ a))
theorem main : ∃ (n : ℕ) (w : Word n),
    0 < n ∧
    (∀ i j : Fin n, ∃ k : ℕ, (strands w)^[k] i = j) ∧
    (∃ c : Fin n → ZMod 3, colors w c = c ∧ ∃ i j, c i ≠ c j) ∧
    ClosedEq w (mirror w) := by sorry
end OMA.S_mo_374033
