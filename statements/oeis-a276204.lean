import Mathlib

/-!
# OEIS A276204: no 3-term arithmetic progression k, m, n with a(k) + a(m) = a(n)

Source: https://oeis.org/A276204
Credit: Sudharsan Rajendiran

A276204: `a(0) = a(1) = 0`. For `n > 1`, `a(n)` is the smallest nonnegative integer such that
there is no arithmetic progression `k, m, n` (of length 3) such that `a(k) + a(m) = a(n)`.
The entry states two conjectures, both of which we state as a conjunction:
1. If there is no digit 2 in the ternary representation of `n`, then `a(n) = 0`; otherwise, if `i`
   is the position (counting from the right, starting at 1) of the rightmost digit 2, then
   `a(n) = A033627(i)`.
2. The sequence can be generated as follows: start with a zero; take three consecutive copies of
   all you have, replace all zeros in the third copy with the next value of A033627, repeat.

Conventions: an arithmetic progression `k, m, n` has `m = n - d`, `k = n - 2d` with `d >= 1`.
`terms n = [a(0), ..., a(n)]` (oldest first). A033627 (the 0-additive sequence
1, 2, 4, 7, 10, ...) is: `A033627(1) = 1`, and each further term is the least number greater
than the previous one that is not the sum of two distinct earlier terms. `Nat.digits 3 n` lists
the ternary digits starting from the right, so the position of the rightmost 2 is
`(Nat.digits 3 n).idxOf 2 + 1`. In conjecture 2, after `j` rounds the list `gen j` has length
`3^j` and the value inserted in round `j` is `A033627(j)`; the claim is that `gen j` is the
initial segment `a(0), ..., a(3^j - 1)`.
-/

namespace OMA.S_oeis_a276204

/-- The value at position `n` given the earlier values `L = [a(0), ..., a(n-1)]`. -/
noncomputable def next (n : ℕ) (L : List ℕ) : ℕ :=
  sInf {c | ∀ d : ℕ, 1 ≤ d → 2 * d ≤ n → L.getD (n - 2 * d) 0 + L.getD (n - d) 0 ≠ c}

/-- `terms n = [a(0), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | n + 2 => terms (n + 1) ++ [next (n + 2) (terms (n + 1))]

/-- A276204(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD n 0

/-- The next term of A033627 after the terms `L` (oldest first). -/
noncomputable def znext (L : List ℕ) : ℕ :=
  sInf {m | L.getLastD 0 < m ∧ ¬ ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x + y = m}

/-- `zterms k = [A033627(1), ..., A033627(k+1)]`. -/
noncomputable def zterms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => zterms k ++ [znext (zterms k)]

/-- A033627(i) for `i ≥ 1`. -/
noncomputable def A033627 (i : ℕ) : ℕ := (zterms (i - 1)).getD (i - 1) 0

/-- The list after `j` rounds of the generation process of conjecture 2. -/
noncomputable def gen : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => gen j ++ gen j ++ (gen j).map fun v => if v = 0 then A033627 (j + 1) else v

theorem main :
    (∀ n : ℕ, a n =
      if 2 ∈ Nat.digits 3 n then A033627 ((Nat.digits 3 n).idxOf 2 + 1) else 0) ∧
    (∀ j n : ℕ, n < 3 ^ j → a n = (gen j).getD n 0) := by
  sorry

end OMA.S_oeis_a276204
