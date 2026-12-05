import Mathlib

/-!
# Least volume of water surrounding the largest possible island (OEIS A286430)
Source: https://oeis.org/A286430
Sequence by Craig Knecht, with three conjectures by Colin Barker.

Index n corresponds to a board with n+1 rows and columns, consistent with the
examples in the entry. A number square assigns all heights from one through
the board area exactly once: the finite domain and the height range have
equal cardinality, so the injectivity and bounds below specify a permutation.
Water flows between cells sharing an edge. Dry land touching even at a corner
is joined. The water must surround every island cell, be edge-connected,
have no lower escape path, and meet a spillway draining to the board edge.
The area and volume extrema use natural suprema and infima, including the
OEIS initial zeros when there are no islands. The generating function
is stated by multiplication through by the unit denominator (1-X)^3.
-/

namespace OMA.S_oeis_a286430

open Finset

open scoped Pointwise

abbrev Cell := ℤ × ℤ

noncomputable def square (a b : ℤ) : Finset Cell := Icc a b ×ˢ Icc a b

noncomputable abbrev board (n : ℕ) := square 0 n

noncomputable abbrev inside (n : ℕ) := square 1 ((n:ℤ)-1)

def Near (p q : Cell) : Prop :=
  q.1-1 ≤ p.1 ∧ p.1 ≤ q.1+1 ∧ q.2-1 ≤ p.2 ∧ p.2 ≤ q.2+1

def Rook (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))

def Linked (R : Cell → Cell → Prop) (S : Finset Cell) : Prop :=
  ∀ f : Cell → Bool, (∀ p ∈ S, ∀ q ∈ S, R p q → f p = f q) →
    ∀ p ∈ S, ∀ q ∈ S, f p = f q

noncomputable def halo (S : Finset Cell) := S + square (-1) 1

structure Terrain (n : ℕ) (h : Cell → ℕ) : Prop where
  range : ∀ p ∈ board n, 1 ≤ h p ∧ h p ≤ (n+1)^2
  inj : Set.InjOn h (board n : Set Cell)

structure Island (n H : ℕ) (h : Cell → ℕ) (I W : Finset Cell) : Prop where
  land : I.Nonempty
  landInterior : I ⊆ inside n
  waterInterior : W ⊆ inside n
  landConnected : Linked Near I
  waterConnected : Linked Rook W
  dry : ∀ p ∈ I, H < h p
  wet : ∀ p ∈ W, h p < H
  surround : halo I \ I ⊆ W
  bank : ∀ p ∈ W, ∀ q ∈ board n, Rook p q → q ∉ W → H ≤ h q
  spill : ∃ w ∈ W, ∃ s ∈ board n, Rook w s ∧ h s = H ∧
    ∃ q ∈ board n \ inside n, Relation.ReflTransGen
      (fun a b => Rook a b ∧ b ∈ board n ∧ h b ≤ H) s q

def volume (h : Cell → ℕ) (H : ℕ) (W : Finset Cell) := ∑ p ∈ W, (H-h p)

def areas (n : ℕ) : Set ℕ := {v | v = 0 ∨
  ∃ h H I W, Terrain n h ∧ Island n H h I W ∧ v = I.card}

noncomputable def largest (n : ℕ) := sSup (areas n)

def volumes (n : ℕ) : Set ℕ := {v | ∃ h H I W,
  Terrain n h ∧ Island n H h I W ∧ I.card = largest n ∧ v = volume h H W}

noncomputable def leastWater (n : ℕ) := sInf (volumes n)

open PowerSeries

abbrev Series := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : Series := PowerSeries.mk fun n => (a n:ℤ)

theorem main :
    (∀ (n : ℕ) (hn : 4 ≤ n), (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28) ∧
    (∀ (n : ℕ) (hn : 2 < n), (leastWater n:ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3)) ∧
    (series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2)) := by
  sorry

end OMA.S_oeis_a286430
