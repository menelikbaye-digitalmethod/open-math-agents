import Mathlib

/-!
# A334164: ON-cells in completed levels of a triangular wedge of the A151723 automaton

Source: https://oeis.org/A334164
Credit: @gawydion

The automaton lives on the triangular lattice in axial coordinates. A cell
that is ON stays ON, and an OFF cell turns ON exactly when one of its six
neighbours is ON. The single seed is the origin at generation 1. The wedge
has n sites in its n-th completed level, at coordinates (x, n - 1 - x) for
0 <= x < n. The source measures level n after 2^k >= n generations, which is
time sampleGeneration n - 1 in the zero-based iteration below.

Reading of the two bounds. Both oddBound n = (2^n + 2) / (3 * 2^(n + 1) + 1)
and evenBound n = (23 * 2^n - 24) / (2^(n + 5) - 36) decrease monotonically
to their limits 1/6 and 23/32 and are attained along the contact subsequences
3 * 2^(n + 1) + 1 (13, 25, 49, ...) and 2^(n + 5) - 36 (28, 92, 220, ...).
Accordingly, each bound holds as a lower bound on the ON-cell ratio for all
eligible levels up to its n-th contact level (and hence the limits 1/6 and
23/32 are universal lower bounds). Checked in Python against all 64 published
terms of A334164 and all levels up to 512.
-/

open Filter

namespace OMA.S_oeis_a334164

abbrev Site := ℤ × ℤ

def neighbors (p : Site) : Finset Site :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1),
    (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}

def next (on : Finset Site) : Finset Site :=
  on ∪ ((on.biUnion neighbors).filter (fun p => (neighbors p ∩ on).card = 1))

def onAfter : ℕ → Finset Site
  | 0 => {(0, 0)}
  | t + 1 => next (onAfter t)

def sampleGeneration (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

def rowSite (n x : ℕ) : Site := ((x : ℤ), (n : ℤ) - 1 - (x : ℤ))

def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter
    (fun x => rowSite n x ∈ onAfter (sampleGeneration n - 1))).card

def oddBound (n : ℕ) : ℚ :=
  ((2 : ℚ) ^ n + 2) / (3 * (2 : ℚ) ^ (n + 1) + 1)

def evenBound (n : ℕ) : ℚ :=
  (23 * (2 : ℚ) ^ n - 24) / ((2 : ℚ) ^ (n + 5) - 36)

theorem main :
    (∀ n : ℕ, 1 ≤ n → a (2 ^ n + 1) = 2) ∧
    (∀ n : ℕ, 1 ≤ n → a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, Odd m →
      m ≤ 3 * 2 ^ (n + 1) + 1 →
      (∀ j : ℕ, 1 ≤ j → m ≠ 2 ^ j + 1) →
      oddBound n ≤ (a m : ℚ) / (m : ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → a (2 ^ (n + 5) - 36) = 23 * 2 ^ n - 24) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m →
      2 * m ≤ 2 ^ (n + 5) - 36 →
      evenBound n ≤ (a (2 * m) : ℚ) / (2 * m : ℚ)) ∧
    (Tendsto oddBound atTop (nhds (1 / 6 : ℚ)) ∧
      Tendsto evenBound atTop (nhds (23 / 32 : ℚ))) := by
  sorry

end OMA.S_oeis_a334164
