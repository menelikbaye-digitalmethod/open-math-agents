import Mathlib

/-!
# OEIS A330731: a greedy binary sequence that stays as normal as possible

Source: https://oeis.org/A330731
Credit: Sudharsan Rajendiran

A330731 (offset 0) is the binary sequence created by greedily remaining as normal as possible:
starting with the empty sequence, repeatedly find the longest tail (suffix) which is followed by one
digit more frequently than the other, and append the digit which follows said tail less often; `0` is
appended if no such inequality is found. The entry (Aresh Pourkavoos) records the conjecture that the
sequence is normal. We state normality in base 2: every binary block `u` occurs with limiting
frequency `1/2^(length u)`.

Conventions: for a word `w` of length `n` and a tail length `L`, `freq w L d` counts the earlier
occurrences of the length-`L` suffix of `w`, starting at positions `i < n - L` (so that a digit
follows them inside `w`), that are followed by the digit `d`. The longest `L ≤ n` with
`freq w L 0 ≠ freq w L 1` is found by `Nat.findGreatest`; if no `L` qualifies it returns `0` with
equal counts, and the default digit `0` is used. This reading reproduces all listed terms.
A block `u` occurs at position `i` when `a (i + j) = u[j]` for all `j < length u`.
-/

namespace OMA.S_oeis_a330731

/-- The number of earlier occurrences of the length-`L` suffix of `w` followed by the digit `d`. -/
def freq (w : List ℕ) (L d : ℕ) : ℕ :=
  ((Finset.range (w.length - L)).filter fun i =>
    (w.drop i).take L = w.drop (w.length - L) ∧ w.getD (i + L) 0 = d).card

/-- The digit appended after the word `w`. -/
def next (w : List ℕ) : ℕ :=
  let L := Nat.findGreatest (fun L => freq w L 0 ≠ freq w L 1) w.length
  if freq w L 1 < freq w L 0 then 1 else 0

/-- The first `n` terms. -/
def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

/-- A330731(n). -/
def a (n : ℕ) : ℕ := (tab (n + 1)).getD n 0

/-- The number of positions `i < N` at which the block `u` occurs in `a`. -/
def occ (u : List ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => ∀ j < u.length, a (i + j) = u.getD j 0).card

theorem main : ∀ u : List ℕ, (∀ x ∈ u, x < 2) →
    Filter.Tendsto (fun N : ℕ => (occ u N : ℝ) / N) Filter.atTop
      (nhds (1 / 2 ^ u.length)) := by
  sorry

end OMA.S_oeis_a330731
