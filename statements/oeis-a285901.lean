import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Sqrt

/-!
# OEIS A285901: Odd-length consecutive-part partitions and octant subparts of the symmetric representation of sigma

Source: https://oeis.org/A285901

`a(n)` is the total number of partitions of all positive integers `k ≤ n` into
an odd number of consecutive positive integer parts.

Omar E. Pol conjectured that `a(n)` also equals the total number of subparts
present (totally or partially) in an octant of the symmetric representations
of `sigma(k)` for all positive integers `k ≤ n` (see A279387, A237593,
A235791, A249223).
-/

namespace OMA.S_oeis_a285901

/-- Number of partitions of `k` into an odd number of consecutive positive integers. -/
def oddConsecPartitions (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p =>
    Odd p.2 ∧ (Finset.range p.2).sum (fun i => p.1 + i) = k).card

/-- OEIS A285901: total number of partitions of all positive integers `≤ n`
into an odd number of consecutive positive parts. -/
def a285901 (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum oddConsecPartitions

/-- Row length `A003056(k) = floor((sqrt(8*k + 1) - 1) / 2)` of the
half-path in the octant of the symmetric representation of `sigma(k)`. -/
def rowLen (k : ℕ) : ℕ :=
  (Nat.sqrt (8 * k + 1) - 1) / 2

/-- OEIS A235791: staircase heights `T(k, j)` defining the `k`-th symmetric Dyck path. -/
def dyckStaircase (k j : ℕ) : ℕ :=
  if j = 0 ∨ k < j * (j + 1) / 2 then 0 else (k - j * (j - 1) / 2) / j

/-- OEIS A237048: step increments `S(k, j) - S(k - 1, j)` between consecutive Dyck paths. -/
def dyckDelta (k j : ℕ) : ℤ :=
  (dyckStaircase k j : ℤ) - (dyckStaircase (k - 1) j : ℤ)

/-- OEIS A249223: width of leg `j` in the octant of the symmetric representation
of `sigma(k)`, given by the alternating partial sum of row `k` of A237048. -/
def srsWidth (k j : ℕ) : ℤ :=
  (Finset.Icc 1 j).sum fun i => (-1 : ℤ) ^ (i - 1) * dyckDelta k i

/-- Maximum width across all legs in the octant of the symmetric representation of `sigma(k)`. -/
def maxWidth (k : ℕ) : ℕ :=
  (Finset.Icc 1 (rowLen k)).sup fun j => (srsWidth k j).toNat

/-- Number of subparts in width-1 layer `h` present (totally or partially) in the
octant of the symmetric representation of `sigma(k)`, counted as maximal contiguous
intervals `[l, r] ⊆ {1, ..., rowLen k}` on which `srsWidth k j ≥ h`. -/
def layerSubparts (k h : ℕ) : ℕ :=
  ((Finset.Icc 1 (rowLen k) ×ˢ Finset.Icc 1 (rowLen k)).filter fun p =>
    p.1 ≤ p.2 ∧
    (∀ j ∈ Finset.Icc p.1 p.2, (h : ℤ) ≤ srsWidth k j) ∧
    (p.1 = 1 ∨ srsWidth k (p.1 - 1) < (h : ℤ)) ∧
    (p.2 = rowLen k ∨ srsWidth k (p.2 + 1) < (h : ℤ))).card

/-- Total number of subparts present (totally or partially) in an octant of the
symmetric representation of `sigma(k)`. -/
def octantSubparts (k : ℕ) : ℕ :=
  (Finset.Icc 1 (maxWidth k)).sum (layerSubparts k)

theorem main :
    ∀ n : ℕ, 1 ≤ n → a285901 n = (Finset.Icc 1 n).sum octantSubparts := by
  sorry

end OMA.S_oeis_a285901
