import Mathlib

/-!
# Tatami tilings and the ordinary monomer-dimer partition function

Source: https://mathoverflow.net/questions/103165 (Alejandro Erickson).
Credit: @ECqwq

The source requests direct connections with other areas of mathematics. This
identity expresses the whole weighted tatami enumerator in terms of ordinary
matching enumerators on edge-deleted grids. Weights can distinguish horizontal
and vertical dominoes or individual positions. Monomers are the unmatched cells.
The region may have holes; a vertex where four tiles meet is possible only
when all four cells around that vertex belong to the region.
-/

namespace OMA.S_mo_103165

abbrev Cell := ℕ × ℕ
abbrev Edge := Cell × Bool

def cells (e : Edge) : Finset Cell :=
  {e.1, if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)}

def edges (region : Finset Cell) : Finset Edge :=
  (region.product (Finset.univ : Finset Bool)).filter fun e => cells e ⊆ region

def squares (region : Finset Cell) : Finset Cell :=
  region.filter fun p =>
    (p.1 + 1, p.2) ∈ region ∧ (p.1, p.2 + 1) ∈ region ∧ (p.1 + 1, p.2 + 1) ∈ region

def around (p : Cell) : Finset Edge :=
  {(p, false), (p, true), ((p.1 + 1, p.2), true), ((p.1, p.2 + 1), false)}

noncomputable def matchings (region : Finset Cell) : Finset (Finset Edge) := by
  classical
  exact (edges region).powerset.filter fun m =>
    (m : Set Edge).Pairwise fun e f => Disjoint (cells e) (cells f)

abbrev Placement (region : Finset Cell) := ↥(matchings region)

/-- Ordinary grid matchings after deleting all four edges around p. -/
noncomputable def missing (region : Finset Cell) (p : Cell) : Finset (Placement region) := by
  classical
  exact Finset.univ.filter fun m => Disjoint m.val (around p)

/-- Each full square must have a domino across at least one of its four edges. -/
noncomputable def tatami (region : Finset Cell) : Finset (Placement region) := by
  classical
  exact Finset.univ.filter fun m => ∀ p ∈ squares region, ¬ Disjoint m.val (around p)

/-- Ordinary matchings in the graph obtained by deleting the boundaries of
the marked squares. The empty intersection permits every matching. -/
noncomputable def ordinary (region marked : Finset Cell) : Finset (Placement region) := by
  classical
  exact marked.inf (missing region)

def weight {A : Type} [CommRing A] {region : Finset Cell} (w : Edge → A)
    (m : Placement region) : A := ∏ e ∈ m.val, w e

theorem main : ∀ (region : Finset Cell) (A : Type) [CommRing A] (w : Edge → A),
    (∑ m ∈ tatami region, weight w m) =
      ∑ s ∈ (squares region).powerset,
        (-1 : ℤ) ^ s.card • ∑ m ∈ ordinary region s, weight w m := by
  sorry

end OMA.S_mo_103165
