import Mathlib

/-! MathOverflow 427267. Inclusion-exclusion over forbidden board cells.
For each set of forbidden cells only the number of available bar placements
is needed. A cover by floor(mn/k) bars of k cells has no overlaps, since
even the sum of their areas is at most mn. -/
namespace OMA.S_mo_427267

def board (m n : ℕ) := (Finset.range m) ×ˢ (Finset.range n)

def bars (m n k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((board m n).biUnion (fun u =>
    {(Finset.range k).image (fun i => (u.1+i, u.2)),
     (Finset.range k).image (fun j => (u.1, u.2+j))})).filter (· ⊆ board m n)

theorem main : ∀ m n k : ℕ, 2 ≤ k →
    ((((bars m n k).powersetCard (m*n/k)).filter
      (fun C => board m n ⊆ C.biUnion id)).card : ℤ) =
    ∑ D ∈ (board m n).powerset, (-1 : ℤ)^D.card *
      (((bars m n k).filter (fun R => Disjoint D R)).card.choose (m*n/k) : ℤ) := by sorry

end OMA.S_mo_427267
