import Mathlib

/-!
# OEIS A276206: no 5-term arithmetic progression with a(i)+a(j)+a(k)+a(m) = a(n)

Source: https://oeis.org/A276206
Credit: Sudharsan Rajendiran

A276206: `a(0) = a(1) = a(2) = a(3) = 0`. For `n > 3`, `a(n)` is the smallest nonnegative integer
such that there is no arithmetic progression `i, j, k, m, n` (of length 5) such that
`a(i) + a(j) + a(k) + a(m) = a(n)`. The entry states two conjectures, both of which we state as a
conjunction:
1. If there is no digit 4 in the quinary representation of `n`, then `a(n) = 0`; otherwise, if `i`
   is the position (counting from the right, starting at 1) of the rightmost digit 4, then
   `a(n) = A051039(i)`.
2. The sequence can be generated as follows: start with a zero; take five consecutive copies of all
   you have, replace all zeros in the fifth copy with the next value of A051039, repeat.

Conventions: an arithmetic progression ending at `n` is `n - 4d, n - 3d, n - 2d, n - d, n` with
`d >= 1`. `terms n = [a(0), ..., a(n)]` (oldest first). A051039 is the 4-Stohr sequence
1, 2, 4, 8, 16, 31, 46, ...: `A051039(1) = 1`, and each further term is the least number greater
than the previous one that is not the sum of at most 4 distinct earlier terms (this reproduces
the data). `Nat.digits 5 n` lists the quinary digits starting from the right, so the position of
the rightmost 4 is `(Nat.digits 5 n).idxOf 4 + 1`. In conjecture 2, `gen j` has length `5^j` and
the value inserted in round `j` is `A051039(j)`.
-/

namespace OMA.S_oeis_a276206

/-- The value at position `n` given the earlier values `L = [a(0), ..., a(n-1)]`. -/
noncomputable def next (n : ℕ) (L : List ℕ) : ℕ :=
  sInf {c | ∀ d : ℕ, 1 ≤ d → 4 * d ≤ n →
    L.getD (n - 4 * d) 0 + L.getD (n - 3 * d) 0 + L.getD (n - 2 * d) 0 + L.getD (n - d) 0 ≠ c}

/-- `terms n = [a(0), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | 2 => [0, 0, 0]
  | 3 => [0, 0, 0, 0]
  | n + 4 => terms (n + 3) ++ [next (n + 4) (terms (n + 3))]

/-- A276206(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD n 0

/-- The next term of the 4-Stohr sequence after the terms `L` (oldest first). -/
noncomputable def znext (L : List ℕ) : ℕ :=
  sInf {m | L.getLastD 0 < m ∧
    ¬ ∃ s ⊆ L.toFinset, 1 ≤ s.card ∧ s.card ≤ 4 ∧ ∑ x ∈ s, x = m}

/-- `zterms k = [A051039(1), ..., A051039(k+1)]`. -/
noncomputable def zterms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => zterms k ++ [znext (zterms k)]

/-- A051039(i) for `i ≥ 1`. -/
noncomputable def A051039 (i : ℕ) : ℕ := (zterms (i - 1)).getD (i - 1) 0

/-- The list after `j` rounds of the generation process of conjecture 2. -/
noncomputable def gen : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => gen j ++ gen j ++ gen j ++ gen j ++
      (gen j).map fun v => if v = 0 then A051039 (j + 1) else v

theorem main :
    (∀ n : ℕ, a n =
      if 4 ∈ Nat.digits 5 n then A051039 ((Nat.digits 5 n).idxOf 4 + 1) else 0) ∧
    (∀ j n : ℕ, n < 5 ^ j → a n = (gen j).getD n 0) := by
  sorry

end OMA.S_oeis_a276206
