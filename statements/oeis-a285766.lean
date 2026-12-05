import Mathlib

/-!
# A285766, maximum spill elevation of a minimum-area once-bent lake
Source: https://oeis.org/A285766 (Craig Knecht, with conjectures by Colin Barker).
Knecht's diagrams: https://oeis.org/A285766/a285766_1.png .
An index n means a square with side n+1. Its heights form a permutation.
A lake spans both coordinates of the interior along at most two straight runs.
The proof shows that its area is minimum among connected spanning sets.
The generating function is written after multiplication by its unit denominator.
-/

namespace OMA.S_oeis_a285766

open Finset

open scoped Pointwise

abbrev Cell := ℤ × ℤ

noncomputable def square (a b : ℤ) : Finset Cell := Icc a b ×ˢ Icc a b

noncomputable abbrev board (n : ℕ) := square 0 n

noncomputable abbrev inside (n : ℕ) := square 1 ((n:ℤ)-1)

def Rook (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))

def Linked (R : Cell → Cell → Prop) (S : Finset Cell) : Prop :=
  ∀ f : Cell → Bool, (∀ p ∈ S, ∀ q ∈ S, R p q → f p = f q) →
    ∀ p ∈ S, ∀ q ∈ S, f p = f q

structure Terrain (n : ℕ) (h : Cell → ℕ) : Prop where
  range : ∀ p ∈ board n, 1 ≤ h p ∧ h p ≤ (n+1)^2
  inj : Set.InjOn h (board n : Set Cell)

open PowerSeries

abbrev Series := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : Series := PowerSeries.mk fun n => (a n:ℤ)

def OneBend (n : ℕ) (W : Finset Cell) : Prop :=
  ∃ x x' y y' : ℤ, min x x' = 1 ∧ max x x' = (n:ℤ)-1 ∧
    min y y' = 1 ∧ max y y' = (n:ℤ)-1 ∧
    W = Icc (min x x') (max x x') ×ˢ {y} ∪ {x} ×ˢ Icc (min y y') (max y y')

noncomputable def banks (n : ℕ) (W : Finset Cell) : Finset Cell := by
  classical
  exact ((board n) \ W).filter (fun p => ∃ w ∈ W,Rook w p)

def LakeAt (n H : ℕ) (h : Cell → ℕ) (W : Finset Cell) : Prop :=
  W.Nonempty ∧ W ⊆ inside n ∧ Linked Rook W ∧
  (∀ w ∈ W,h w < H) ∧ (∀ p ∈ banks n W, H ≤ h p) ∧
  ∃ s ∈ banks n W, h s = H ∧ ∃ q ∈ board n \ inside n,
    Relation.ReflTransGen (fun a b => Rook a b ∧ b ∈ board n ∧ h b ≤ H) s q

def spillLevels (n : ℕ) : Set ℕ := {v | v = 0 ∨
  ∃ h W, Terrain n h ∧ OneBend n W ∧ LakeAt n v h W}

noncomputable def highestSpill (n : ℕ) := sSup (spillLevels n)

theorem main :
    (∀ (n : ℕ), 2 < n → (highestSpill n : ℤ) = (n:ℤ)^2-2*n+7) ∧
    (∀ (n : ℕ), 5 < n → (highestSpill n : ℤ) =
      3*(highestSpill (n-1):ℤ)-3*(highestSpill (n-2):ℤ)+highestSpill (n-3)) ∧
    series highestSpill*(1-X)^3 = X^2*(6-8*X+3*X^2+X^3) := by
  sorry

end OMA.S_oeis_a285766
