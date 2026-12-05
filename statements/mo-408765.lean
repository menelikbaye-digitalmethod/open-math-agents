import Mathlib

/-!
# Unique occurrence of second-kind biased rook tours

Source: https://mathoverflow.net/questions/408765.

Cells are numbered from right to left. A tour visits each cell exactly
once. A first-kind tour may depart left from any cell, but right only
from a black cell. A second-kind tour must depart right from every
black cell; in particular it cannot end on black.

Among all first-kind tours obtained by whitening any subset of black
cells, retaining exactly the tours with multiplicity one gives the
second-kind tours. Moreover, their number is the alternating sum of
first-kind counts over those subcolourings. Choosing `B` to be the set
of 1-bits of `2n` gives the Boolean (submask) form of the transform.
-/
namespace OMA.S_mo_408765
open Finset

abbrev Tour (w : ℕ) := Equiv.Perm (Fin (w+1))

def First {w : ℕ} (B : Finset (Fin (w+1))) (p : Tour w) : Prop :=
  ∀ i : Fin w, p i.succ < p i.castSucc → p i.castSucc ∈ B

def Second {w : ℕ} (B : Finset (Fin (w+1))) (p : Tour w) : Prop :=
  p (Fin.last w) ∉ B ∧ ∀ i : Fin w, p i.succ < p i.castSucc ↔ p i.castSucc ∈ B

noncomputable def firstCount {w : ℕ} (B : Finset (Fin (w+1))) : ℤ :=
  (Nat.card {p : Tour w // First B p} : ℤ)

theorem main : ∀ (w : ℕ) (B : Finset (Fin (w+1))),
    (∀ p : Tour w, Second B p ↔ ∃! S : Finset (Fin (w+1)), S ⊆ B ∧ First S p) ∧
    (Nat.card {p : Tour w // Second B p} : ℤ) =
      ∑ S ∈ B.powerset, (-1 : ℤ)^(B.card - S.card) * firstCount S := by
  sorry

end OMA.S_mo_408765
