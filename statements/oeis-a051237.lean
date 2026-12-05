import Mathlib

/-!
# A051237: Lexicographically earliest prime pyramid, read by rows.

Source: https://oeis.org/A051237 (see also https://oeis.org/A055265)
Credit: @journeyseeker29-dotcom

Row `n` of a prime pyramid is an arrangement of `1, ..., n` that begins with `1`, ends with `n`,
and in which the sum of any two adjacent entries is prime. A051237 lists, for each `n`, the
lexicographically earliest such row.

Claim (A051237 and A055265, Robert G. Wilson v, 2011): it appears that the limit of the rows of
the lexicographically earliest prime pyramid is A055265, where A055265 is defined by
`a(1) = 1` and `a(n)` = the smallest positive integer not already in the sequence such that
`a(n) + a(n-1)` is prime.

Reading choices:
* The limit of the rows is taken entrywise: for every position `k ≥ 1`, the `k`-th entry of the
  earliest row of size `n` equals `A055265 k` for all sufficiently large `n`. This includes the
  claim that the earliest row exists for all large `n` (equivalently, that a row exists).
* Lexicographic order is Mathlib's order on `List ℕ`.
* A055265 is built greedily as a list (most recent term first); if no admissible next term
  existed, `sInf` of the empty set would give `0`, but by Dirichlet's theorem one always exists.
-/

namespace OMA.S_oeis_a051237

/-- `l` is a row of size `n` of a prime pyramid: a permutation of `1, ..., n` that starts with
`1`, ends with `n`, and whose adjacent entries have prime sums. -/
def IsPyramidRow (n : ℕ) (l : List ℕ) : Prop :=
  l.Perm ((List.range n).map (· + 1)) ∧ l.head? = some 1 ∧ l.getLast? = some n ∧
    List.Chain' (fun a b => (a + b).Prime) l

/-- `l` is the lexicographically earliest prime pyramid row of size `n` (row `n` of A051237). -/
def IsEarliestRow (n : ℕ) (l : List ℕ) : Prop :=
  IsPyramidRow n l ∧ ∀ m : List ℕ, IsPyramidRow n m → l ≤ m

/-- The first `n + 1` terms of A055265, most recent first. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    sInf {m : ℕ | 0 < m ∧ m ∉ seqList n ∧ ((seqList n).headD 0 + m).Prime} :: seqList n

/-- A055265 with offset 1: `A055265 1 = 1`, and each later term is the smallest unused positive
integer whose sum with the previous term is prime. -/
noncomputable def A055265 (n : ℕ) : ℕ := (seqList (n - 1)).headD 0

/-- The rows of the lexicographically earliest prime pyramid converge entrywise to A055265. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ l : List ℕ, IsEarliestRow n l ∧ l[k - 1]? = some (A055265 k) := by
  sorry

end OMA.S_oeis_a051237
