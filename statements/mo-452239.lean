import Mathlib

/-!
# Nearest-neighbour digraph of a 1-dimensional Poisson process: conditional probabilities

Source: https://mathoverflow.net/questions/452239

Credit: Sudharsan Rajendiran

Sample a homogeneous Poisson point process on the line and send each point to its nearest
neighbour. Recording left-pointing edges as `0` and right-pointing ones as `1` gives a doubly
infinite `0/1` string. Let `a(s)` be the conditional probability that a point points left (`0`),
given that the next `s` points (to its right) read `1010...` (length `s`). The asker computed
`a(s)` exactly up to `s = 36` and asks for proofs of:
(a) `a(s) → 2/π` as `s → ∞`;
(b) `a(s) = (2/π) ∑_{j ≥ 0} (-1)^(j s) c(2j+1) / (2j+1)^(s+3)`, where `c` is multiplicative,
`c(n) = 0` for even `n`, and `c(p^α) = -4 ⌊p/4⌉ χ(p)^(α+1)` for odd primes `p`, `α ≥ 1`, with
`⌊x⌉` the nearest integer and `χ(4k ± 1) = ±1`. We state both claims.

Formalization conventions.
* The gaps between consecutive points are i.i.d. exponential. Point `j` has left gap `g j` and
  right gap `g (j+1)`; it points right (`1`) iff `g (j+1) < g j`. The point itself and the next
  `s` points only depend on the gaps `g 0, …, g (s+1)`, whose relative order is a uniformly
  random permutation of `s + 2` elements. Hence `a(s) = A s / B s`, where `B s` counts the
  permutations `σ` of `Fin (s+2)` with, for each `k < s`, `σ (k+2) < σ (k+1)` iff `k` is even
  (the `k`-th following bit is `1` iff `k` is even), and `A s` counts those that also satisfy
  `σ 0 < σ 1` (the point points left).
* This gives `a(0), …, a(5) = 1/2, 2/3, 5/8, 16/25, 61/96, 272/427`. The question prints the list
  `1/2, 2/3, 16/25, 61/96, 272/427, 1385/2176` for `s = 0` to `5`, which omits `5/8`; the formula
  in (b) gives `5/8` at `s = 2` (and matches the values above), so we follow the formula.
* `c` is defined through the prime factorization of odd `n` (`c 1 = 1`), with the nearest
  integer `round ((p : ℚ) / 4)` (never a tie for odd `p`). The sum in (b) is a `tsum` over `j`.
-/

namespace OMA.S_mo_452239

/-- The relative order of the gaps, read as a function on `ℕ` (junk `0` outside the range). -/
def rk {s : ℕ} (σ : Equiv.Perm (Fin (s + 2))) (i : ℕ) : ℕ :=
  if h : i < s + 2 then (σ ⟨i, h⟩ : ℕ) else 0

/-- The following `s` bits read `1010...`: bit `k` is `1` (right-pointing) iff `k` is even. -/
def Follow {s : ℕ} (σ : Equiv.Perm (Fin (s + 2))) : Prop :=
  ∀ k < s, (rk σ (k + 2) < rk σ (k + 1) ↔ k % 2 = 0)

open Classical in
/-- Number of gap orders compatible with the conditioning string. -/
noncomputable def B (s : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin (s + 2)) => Follow σ).card

open Classical in
/-- Number of those gap orders in which the point itself points left. -/
noncomputable def A (s : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin (s + 2)) => Follow σ ∧ rk σ 0 < rk σ 1).card

/-- `a(s)`: the conditional probability of `0` given the following string `1010...` of length `s`. -/
noncomputable def a (s : ℕ) : ℚ := (A s : ℚ) / (B s : ℚ)

/-- `χ(p) = 1` if `p ≡ 1 (mod 4)` and `-1` otherwise (used for odd primes). -/
def chi (p : ℕ) : ℤ := if p % 4 = 1 then 1 else -1

/-- The multiplicative function `c`: `0` on even `n`, `c(p^α) = -4 ⌊p/4⌉ χ(p)^(α+1)`. -/
def c (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0
  else n.factorization.prod fun p α => -4 * round ((p : ℚ) / 4) * chi p ^ (α + 1)

theorem main :
    Filter.Tendsto (fun s : ℕ => (a s : ℝ)) Filter.atTop (nhds (2 / Real.pi)) ∧
      ∀ s : ℕ, (a s : ℝ) =
        2 / Real.pi * ∑' j : ℕ,
          (-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3) := by
  sorry

end OMA.S_mo_452239
