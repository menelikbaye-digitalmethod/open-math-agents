import Mathlib

/-!
# Congruences for the total number of parts of partitions with given rank or crank

Source: https://arxiv.org/abs/2005.01272 (J. Lovejoy and R. Osburn, concluding section, the
conjecture that follows the remark on further congruences for NT(m,k,n) and M_omega(m,k,n)).
Credit: @journeyseeker29-dotcom

Definitions (as in the paper):
* the (Dyson) rank of a partition is its largest part minus its number of parts;
* `NT(m,k,n)` is the total number of parts in the partitions of `n` with rank congruent to `m`
  modulo `k`;
* the crank of a partition is its largest part if 1 does not occur, and otherwise the number of
  parts larger than the number of 1's minus the number of 1's;
* `M_omega(m,k,n)` is the number of ones in the partitions of `n` with crank congruent to `m`
  modulo `k` (the total, over those partitions, of their numbers of 1's).

Claim: for all `n ≥ 0` the paper's conjectured congruences and relations hold. This file states every
one of them that involves only finitely many values: the four congruences modulo 11 and 13 for `NT`
and the eight rank/crank relations and congruences modulo 5 and 7 (labels con116, con111, con131,
con133, eqc54, concr504, eqcr52, conrc512, eqcr54, concr713, concr723 in the source).
Reading choices:
* The three q-series product identities of the same conjecture (labels id7125, id7135, idcr54) are
  not stated: they need infinite q-Pochhammer products, which Mathlib does not provide.
* Counts are taken in `ℤ` so that the signed combinations are literal; congruences are `Int.ModEq`.
* The empty partition (n = 0) has largest part 0 under `Multiset.sup`, rank 0 and crank 0.
Numerically, all twelve statements hold for every argument up to 40 (independent computation).
Two earlier attempts at this item were withdrawn for using the rank in place of the crank in the
M_omega relations; here the crank is used exactly where the source has M_omega.
-/

namespace OMA.S_arxiv_2005_01272

/-- Dyson's rank: the largest part minus the number of parts. -/
def rank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  (p.parts.sup : ℤ) - (Multiset.card p.parts : ℤ)

/-- The number of parts equal to 1. -/
def numOnes {n : ℕ} (p : Nat.Partition n) : ℕ := p.parts.count 1

/-- The Andrews-Garvan crank. -/
def crank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  if numOnes p = 0 then (p.parts.sup : ℤ)
  else ((p.parts.filter (fun x => numOnes p < x)).card : ℤ) - (numOnes p : ℤ)

open Classical in
/-- `NT(m,k,n)`: total number of parts in the partitions of `n` with rank congruent to `m` mod `k`. -/
noncomputable def NT (m k n : ℕ) : ℤ :=
  ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
    (Multiset.card p.parts : ℤ)

open Classical in
/-- `M_omega(m,k,n)`: number of ones in the partitions of `n` with crank congruent to `m` mod `k`. -/
noncomputable def Mω (m k n : ℕ) : ℤ :=
  ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p ≡ (m : ℤ) [ZMOD k]),
    (numOnes p : ℤ)

/-- The finite congruences and relations of the conjecture, for every `n`. -/
theorem main : ∀ n : ℕ,
    -- con116
    (NT 1 11 (11 * n + 6) - NT 10 11 (11 * n + 6) + 3 * NT 2 11 (11 * n + 6) - 3 * NT 9 11 (11 * n + 6)
      - 4 * NT 3 11 (11 * n + 6) + 4 * NT 8 11 (11 * n + 6) + 3 * NT 4 11 (11 * n + 6)
      - 3 * NT 7 11 (11 * n + 6) + 3 * NT 5 11 (11 * n + 6) - 3 * NT 6 11 (11 * n + 6) ≡ 0 [ZMOD 11]) ∧
    -- con111
    (NT 1 11 (11 * n + 1) - NT 10 11 (11 * n + 1) - 3 * NT 2 11 (11 * n + 1) + 3 * NT 9 11 (11 * n + 1)
      + 5 * NT 3 11 (11 * n + 1) - 5 * NT 8 11 (11 * n + 1) - 2 * NT 4 11 (11 * n + 1)
      + 2 * NT 7 11 (11 * n + 1) + 4 * NT 5 11 (11 * n + 1) - 4 * NT 6 11 (11 * n + 1) ≡ 0 [ZMOD 11]) ∧
    -- con131
    (NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1) + NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)
      + 6 * NT 3 13 (13 * n + 1) - 6 * NT 10 13 (13 * n + 1) + 3 * NT 6 13 (13 * n + 1)
      - 3 * NT 7 13 (13 * n + 1) ≡ 0 [ZMOD 13]) ∧
    -- con133
    (NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3) + 3 * NT 3 13 (13 * n + 3) - 3 * NT 10 13 (13 * n + 3)
      - 4 * NT 4 13 (13 * n + 3) + 4 * NT 9 13 (13 * n + 3) + NT 5 13 (13 * n + 3)
      - NT 8 13 (13 * n + 3) - 2 * NT 6 13 (13 * n + 3) + 2 * NT 7 13 (13 * n + 3) ≡ 0 [ZMOD 13]) ∧
    -- eqc54
    (Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 2 * Mω 3 5 (5 * n + 4) - 2 * Mω 2 5 (5 * n + 4)) ∧
    -- concr504, for i = 0, 4
    (∀ i ∈ ({0, 4} : Finset ℕ),
      Mω 1 5 (5 * n + i) - Mω 4 5 (5 * n + i) + 2 * NT 2 5 (5 * n + i) - 2 * NT 3 5 (5 * n + i)
        ≡ 0 [ZMOD 5]) ∧
    -- eqcr52
    (Mω 1 5 (5 * n + 2) - Mω 4 5 (5 * n + 2) = 2 * NT 3 5 (5 * n + 2) - 2 * NT 2 5 (5 * n + 2)) ∧
    -- conrc512, for i = 1, 2
    (∀ i ∈ ({1, 2} : Finset ℕ),
      NT 1 5 (5 * n + i) - NT 4 5 (5 * n + i) + 2 * Mω 2 5 (5 * n + i) - 2 * Mω 3 5 (5 * n + i)
        ≡ 0 [ZMOD 5]) ∧
    -- eqcr54
    (Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 4 * NT 4 5 (5 * n + 4) - 4 * NT 1 5 (5 * n + 4)) ∧
    -- concr713, for i = 0, 2, 5, 6
    (∀ i ∈ ({0, 2, 5, 6} : Finset ℕ),
      Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i) + 2 * Mω 3 7 (7 * n + i) - 2 * Mω 4 7 (7 * n + i)
        ≡ 0 [ZMOD 7]) ∧
    -- concr723, for i = 0, 1, 4, 5
    (∀ i ∈ ({0, 1, 4, 5} : Finset ℕ),
      Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i) - 3 * Mω 3 7 (7 * n + i) + 3 * Mω 4 7 (7 * n + i)
        ≡ 0 [ZMOD 7]) := by
  sorry

end OMA.S_arxiv_2005_01272
