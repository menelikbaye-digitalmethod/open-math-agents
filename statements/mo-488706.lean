import Mathlib

/-!
# A factorial formula for OEIS A288208

MathOverflow 488706 asks for a recurrence or closed form for the number of
permutations without a fixed point and without two consecutive entries whose
values differ by one. Positions and values are both indexed starting at zero.
Source: https://mathoverflow.net/questions/488706
Sequence and previously published algorithms: https://oeis.org/A288208
-/

namespace OMA.S_mo_488706

abbrev Cell (n : ℕ) := Fin n × Fin n

def Admissible {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, π i ≠ i) ∧ ∀ i j : Fin n, i.val + 1 = j.val → 1 < Nat.dist (π i).val (π j).val

open Classical in
noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (Admissible (n := n))).card

/-- A forbidden pattern is a diagonal cell or two consecutive rows carrying
consecutive values, in either order. -/
def Forbidden {n : ℕ} (d : Finset (Cell n)) : Prop :=
  (∃ i : Fin n, d = {(i, i)}) ∨
    ∃ i j u v : Fin n, i.val + 1 = j.val ∧
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∧ d = {(i, u), (j, v)}

open Classical in
noncomputable def patterns (n : ℕ) : Finset (Finset (Cell n)) :=
  Finset.univ.filter Forbidden

/-- A prescribed board uses each row and column at most once. -/
def Compatible {n : ℕ} (s : Finset (Cell n)) : Prop :=
  Function.Injective (fun p : s => p.val.1) ∧ Function.Injective (fun p : s => p.val.2)

open Classical in
noncomputable def weight {n : ℕ} (s : Finset (Cell n)) : ℤ :=
  if Compatible s then ((n - s.card).factorial : ℤ) else 0

/-- The sum runs over subsets of the explicitly given forbidden patterns.
Overlapping patterns force each cell in their union only once. -/
theorem main : ∀ n : ℕ, (count n : ℤ) =
    ∑ t ∈ (patterns n).powerset, (-1 : ℤ) ^ t.card * weight (t.biUnion id) := by
  sorry

end OMA.S_mo_488706
