import Mathlib

/-!
# A250070: Smallest number k such that the symmetric representation of sigma(k) has at least one part of width n.

Source: https://oeis.org/A250070
Credit: @journeyseeker29-dotcom

Conjecture of Hartmut F. W. Hoft (Jun 10 2024), recorded in A250070:
"The symmetric representation of sigma for every term consists of a single part and it is
unimodal only for a(1), a(2), and a(4)."

Definitions, following the OEIS entries the conjecture refers to:
* `rowLen n = floor((sqrt(8n+1) - 1)/2)` is A003056(n), the number of legs of the Dyck path of `n`.
* `t n j` (for `1 ≤ j ≤ rowLen n`) is A237048(n, j): for `j` odd it is `1` iff `j ∣ n`, for `j`
  even it is `1` iff `j ∣ n - j/2` (formula of H. F. W. Hoft in A237048).
* `width n k = ∑_{j=1}^{k} (-1)^(j+1) t n j` is A249223(n, k), the width of the symmetric
  representation of sigma(n) (SRS(n)) along its `k`-th leg, `1 ≤ k ≤ rowLen n`; `width n (rowLen n)`
  is the width at the diagonal.
* The full width pattern of SRS(n) runs over the `2 * rowLen n - 1` legs from one end of the
  representation to the other, and is symmetric: position `i` has width
  `width n (min i (2 * rowLen n - i))`.
* `maxWidth n` is A250068(n), the largest width in SRS(n), and A250070(n) is the least `k ≥ 1`
  with `maxWidth k = n` (formula of the entry: `a(n) = min(k such that A250068(k) = n)`).
* SRS(n) consists of a single part when no width in its pattern is `0`; it is unimodal when the
  full width pattern weakly increases up to some position and weakly decreases after it.
-/

namespace OMA.S_oeis_a250070

/-- A003056: `floor((sqrt(8n+1) - 1)/2)`, the length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j), by Hoft's formula: for odd `j`, `1` if `j ∣ n`; for even `j`, `1` if
`j ∣ n - j/2`; otherwise `0`. -/
def t (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if (j : ℤ) ∣ (n : ℤ) then 1 else 0)
  else (if (j : ℤ) ∣ (n : ℤ) - ((j / 2 : ℕ) : ℤ) then 1 else 0)

/-- A249223(n, k): the partial alternating sum `∑_{j=1}^{k} (-1)^(j+1) * A237048(n, j)`, the width
of the symmetric representation of sigma(n) along its `k`-th leg. -/
def width (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * t n j

/-- The width at position `i` (`1 ≤ i ≤ 2 * rowLen n - 1`) of the full, symmetric width pattern
of the symmetric representation of sigma(n). -/
def fullWidth (n i : ℕ) : ℤ := width n (min i (2 * rowLen n - i))

/-- `HasMaxWidth n m`: the maximum width of the symmetric representation of sigma(n) is `m`,
i.e. A250068(n) = m. -/
def HasMaxWidth (n : ℕ) (m : ℤ) : Prop :=
  (∃ k ∈ Finset.Icc 1 (rowLen n), width n k = m) ∧ ∀ k ∈ Finset.Icc 1 (rowLen n), width n k ≤ m

/-- `k` is A250070(n): the least `k ≥ 1` whose symmetric representation of sigma has maximum
width `n`. -/
def IsTerm (n k : ℕ) : Prop := IsLeast {k : ℕ | 1 ≤ k ∧ HasMaxWidth k n} k

/-- The symmetric representation of sigma(k) consists of a single part: no width is `0`. -/
def SinglePart (k : ℕ) : Prop := ∀ i ∈ Finset.Icc 1 (2 * rowLen k - 1), fullWidth k i ≠ 0

/-- The full width pattern of the symmetric representation of sigma(k) is unimodal: it weakly
increases up to some position `m` and weakly decreases from `m` on. -/
def Unimodal (k : ℕ) : Prop :=
  ∃ m ∈ Finset.Icc 1 (2 * rowLen k - 1),
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ m → fullWidth k i ≤ fullWidth k j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ 2 * rowLen k - 1 → fullWidth k j ≤ fullWidth k i)

theorem main :
    ∀ n k : ℕ, 1 ≤ n → IsTerm n k → SinglePart k ∧ (Unimodal k ↔ n = 1 ∨ n = 2 ∨ n = 4) := by
  sorry

end OMA.S_oeis_a250070
