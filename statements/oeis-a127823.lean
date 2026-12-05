import Mathlib

/-!
# OEIS A127823: weighted Catalan numbers (plane Morse links)

Source: https://oeis.org/A127823
Credit: Sudharsan Rajendiran

A127823(n) is the weighted Catalan number `C_n^b` for the weights `b_i = (2i+1)^2`: the sum over all
Dyck paths `P` of length `2n` of `wt(P) = b_{h_1} ... b_{h_n}`, where `h_i` is the height at which the
i-th ascent (up-step) of `P` starts; equivalently its o.g.f. is the continued fraction
`1/(1 - x/(1 - 3^2 x/(1 - 5^2 x/(1 - ...))))`. It counts combinatorial types of plane Morse links.
Postnikov conjectured that `a(n)` has the same number of factors of `2` as the Catalan number
`C_n = A000108(n)`; this was settled by Postnikov and Sagan. We state: for every `n`, the 2-adic
valuation of `a(n)` equals that of `catalan n`.

Conventions: `w m h` is the total weight of lattice paths with `m` steps `+1`/`-1` that start at
height `h`, end at height `0` and never go below `0`, where an up-step starting at height `j` has
weight `(2j+1)^2` and down-steps have weight `1`; then `a(n) = w (2n) 0`.
-/

namespace OMA.S_oeis_a127823

/-- Total weight of nonnegative `±1` paths with `m` steps from height `h` down to height `0`, an
up-step from height `j` having weight `(2j+1)^2`. -/
def w : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | m + 1, h => (2 * h + 1) ^ 2 * w m (h + 1) + (if h = 0 then 0 else w m (h - 1))

/-- A127823(n): the weighted Catalan number with weights `b_i = (2i+1)^2`. -/
def a (n : ℕ) : ℕ := w (2 * n) 0

theorem main : ∀ n : ℕ, padicValNat 2 (a n) = padicValNat 2 (catalan n) := by
  sorry

end OMA.S_oeis_a127823
