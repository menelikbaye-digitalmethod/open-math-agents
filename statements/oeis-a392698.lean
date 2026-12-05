import Mathlib

/-!
# A392698: partitions with distinct trimmed alternating sums are counted by A000009

Source: https://oeis.org/A392698
Credit: @marcusbuffett

For a finite sequence `q = (q_1, ..., q_r)` the 0-based partial alternating sums are
`pas(q, 0)_j = Σ_{i=1..j} (-1)^(i+j) q_i`, so `pas_1 = q_1`, `pas_2 = -q_1 + q_2`,
`pas_3 = q_1 - q_2 + q_3`, ...; trimming removes the zeroth term `0`. Equivalently
`pas_j = q_j - pas_(j-1)` with `pas_0 = 0`. A392698 lists the numbers whose reversed prime indices
(the parts of a partition in nonincreasing order) have all trimmed sums distinct.

Conjecture (entry comment): integer partitions of this type are counted by A000009. The
entry's example lists the partitions of `1, ..., 9` of this type, with `1, 2, 2, 3, ..., 10`
members, matching `A000009(n+1)`, the number of partitions of `n+1` into distinct parts. So
the conjecture reads: the number of partitions of `n` whose parts, in nonincreasing order, have
distinct trimmed 0-based partial alternating sums equals the number of partitions of `n+1`
into distinct parts.
-/

namespace OMA.S_oeis_a392698

/-- `pas_j = q_j - pas_(j-1)`, starting from `pas_0 = z`, without the zeroth term. -/
def altSums (z : ℤ) : List ℕ → List ℤ
  | [] => []
  | a :: q => ((a : ℤ) - z) :: altSums ((a : ℤ) - z) q

/-- The trimmed 0-based partial alternating sums of `q`. -/
def trimmedSums (q : List ℕ) : List ℤ := altSums 0 q

theorem main : ∀ n : ℕ,
    ((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => (trimmedSums (p.parts.sort (· ≥ ·))).Nodup)).card =
    (Nat.Partition.distincts (n + 1)).card := by
  sorry

end OMA.S_oeis_a392698
