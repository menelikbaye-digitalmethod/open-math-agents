import Mathlib

/-!
# Highest elevation of an island above its waterline (OEIS A286429)
Source: https://oeis.org/A286429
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

namespace OMA.S_oeis_a286429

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

def elevations (n : ℕ) : Set ℕ := {v | v = 0 ∨
  ∃ h H I W, Terrain n h ∧ Island n H h I W ∧ ∃ p ∈ I, v = h p-H}

noncomputable def highest (n : ℕ) := sSup (elevations n)

open PowerSeries

abbrev Series := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : Series := PowerSeries.mk fun n => (a n:ℤ)

theorem main :
    (∀ (n : ℕ) (hn : 4 ≤ n), (highest n : ℤ) = (n:ℤ)^2+2*n-8) ∧
    (∀ (n : ℕ) (hn : 6 < n), (highest n:ℤ) = 3*(highest (n-1):ℤ)-3*(highest (n-2):ℤ)+highest (n-3)) ∧
    (series highest*(1-X)^3 = X^4*(16-21*X+7*X^2)) := by
  sorry

end OMA.S_oeis_a286429
