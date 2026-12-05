import Mathlib

/-!
# A324038: Levels of the CfsTree for the modified reduced Collatz map fs

Source: https://oeis.org/A324038
Reference: Wolfdieter Lang, Collatz Trees from Vaillant-Delarue Maps (2019), Section 1, eqs. (2) and (5)
Credit: @AIandLabor

Claim: Every positive odd integer appears in the CfsTree, and because the sets of vertex labels
on the levels are pairwise disjoint, each positive odd integer appears exactly once.

Conventions:
* Level `n : ℕ` is 0-indexed: `row 0 = [1]`, `row 1 = [5]`, and for `n ≥ 1` the children of
  `m ∈ row n` in left-to-right order are given by Lang's successor rule (eq. 5):
  `4*m + 1` if `m ≡ 3 (mod 6)`, `[(4*m - 1)/3, 4*m + 1]` if `m ≡ 1 (mod 6)`, and
  `[(2*m - 1)/3, 4*m + 1]` if `m ≡ 5 (mod 6)` (exact integer divisions).
  Equivalently, `row (n + 1)` lists `{o ∈ ℕ | Odd o ∧ fs o ∈ row n}` for `n ≥ 1`, where `fs` is
  the modified reduced Collatz map of A324036.
* On `ℕ`, `Odd o` holds precisely for the positive odd integers `1, 3, 5, ...`.
* Column indices `Fin (row n).length` are 0-indexed (corresponding to 1-indexed columns `k` in `T(n, k)`).
-/

namespace OMA.S_oeis_a324038

/-- Children of a vertex label `m` at level `n ≥ 1` of `CfsTree`, in left-to-right order. -/
def children (m : ℕ) : List ℕ :=
  match m % 6 with
  | 1 => [(4 * m - 1) / 3, 4 * m + 1]
  | 5 => [(2 * m - 1) / 3, 4 * m + 1]
  | _ => [4 * m + 1]

/-- Row `n` (0-indexed) of OEIS A324038: the vertex labels of level `n` of `CfsTree`. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | 1 => [5]
  | n + 2 => (row (n + 1)).flatMap children

/-- Every positive odd integer appears at a unique `(level, position)` in `CfsTree`. -/
theorem main :
    ∀ o : ℕ, Odd o → ∃! p : (Σ n : ℕ, Fin (row n).length), (row p.1)[p.2] = o := by
  sorry

end OMA.S_oeis_a324038
