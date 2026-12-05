import Mathlib

/-!
# OEIS A253279: clockwise spiral, each number shares a factor with its neighbours

Source: https://oeis.org/A253279

Credit: @max-otc

Claim: the sequence is a permutation of the positive integers (Shevelev's conjecture).
Conventions: positions are indexed from 1 along a clockwise spiral (1 at the origin, 2 to its east, 3 south of 2, and so on). Terms a(1)=1, a(2)=2, a(4)=3, a(6)=4, a(8)=5 are preset. Every other a(n) is the least unused positive integer sharing a factor (gcd > 1) with each already-filled lattice neighbour, preset neighbours included. The set `Set.BijOn a (Set.Ici 1) (Set.Ici 1)` expresses the permutation claim.
-/

namespace OMA.S_oeis_a253279

/-- Unit step for spiral segment number s (1 east, 2 south, 3 west, 0 north). -/
def dir (s : ℕ) : ℤ × ℤ :=
  match s % 4 with
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (-1, 0)
  | _ => (0, 1)

/-- Step list of the spiral: segment s (s ≥ 1) has length ceil(s/2) and direction `dir s`. -/
def steps (M : ℕ) : List (ℤ × ℤ) :=
  (List.range M).flatMap (fun k => List.replicate ((k + 2) / 2) (dir (k + 1)))

/-- Lattice position of spiral index n (n ≥ 1), with index 1 at the origin. -/
def pos (n : ℕ) : ℤ × ℤ := ((steps n).take (n - 1)).sum

/-- Two lattice points are N/S/E/W neighbours. -/
def Adj (p q : ℤ × ℤ) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

/-- Preset values at positions 4, 6, 8 (0 means no preset). -/
def preset (q : ℕ) : ℕ :=
  if q = 4 then 3 else if q = 6 then 4 else if q = 8 then 5 else 0

/-- Value at position q (1-indexed) given the filled prefix L; 0 if not yet known. -/
def val (L : List ℕ) (q : ℕ) : ℕ :=
  if q = 0 then 0 else if q ≤ L.length then L.getD (q - 1) 0 else preset q

/-- Next term appended to the prefix L: the preset value if any, else the least unused
positive integer sharing a factor with every known neighbour. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if preset (L.length + 1) ≠ 0 then preset (L.length + 1) else
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
    ∀ q : ℕ, 1 ≤ q → q ≠ L.length + 1 → Adj (pos q) (pos (L.length + 1)) →
      val L q ≠ 0 → 1 < Nat.gcd m (val L q)}

/-- Prefix of the sequence: build k has the first k+2 terms. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => build k ++ [next (build k)]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build n).getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a253279
