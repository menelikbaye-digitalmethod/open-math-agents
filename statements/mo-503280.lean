import Mathlib

/-!
# QR code problem

Source: https://mathoverflow.net/questions/503280
Credit: @pankajarm

What is stated: for a 0/1 colouring `c` of the `n x n` grid, `HasSquare n c k` says that `c` has a
`k`-square (some `k x k` block of the grid on which `c` is constant, with `1 ≤ k`), `M n c` is the
largest such `k`, and `E n` is the average of `M n c` over all `2 ^ (n ^ 2)` colourings, exactly
the quantity `E_n` of the question. `main` answers the last question of the post, what is the
value of limsup of `E_n / log n`: that value is `0`.
Reading choices: the grid `[n] x [n]` is `Fin n × Fin n` and colours are `Bool`. Corners are
0-based: the source square `S(x, y, k)` with `1 ≤ x`, `x + k - 1 ≤ n` is the block of cells with
row index in `[x', x' + k)` for `x' = x - 1`, and the source constraint becomes `x' + k ≤ n`
(same for columns); `k` in `[n]` is `1 ≤ k` together with `x' + k ≤ n`. `M n c` is the supremum
in the natural numbers of the set of such `k`; this set is nonempty for `n ≥ 1` (every single
cell is a 1-square) and bounded by `n`, so the supremum is the maximum, and for `n = 0` it is `0`
(this does not affect the limsup). `log` is the natural logarithm `Real.log` (the answer `0` is
the same for every base), and limsup is `Filter.limsup` along `Filter.atTop` on the naturals; the
sequence is bounded, so this is the usual limsup. In fact the sequence converges to `0`, which is
what the proof shows (the true size of `E_n` is of order `sqrt (log n)`).
Asks left out: whether there is a closed formula for `E_n`.
How it is settled: proved in the proof file by a union bound: at most `2 (n+1)^2 2^(n^2 - k^2)`
colourings contain a monochromatic `k x k` block, so `E_n ≤ k + 2` once `2^(k^2) ≥ (n+1)^3`, and
`k` can be taken about `sqrt (5 log (n+1))`.
-/

namespace OMA.S_mo_503280

/-- `c` is constant on the `k x k` block with 0-based lower corner `(x, y)`. -/
def ConstOn (n : ℕ) (c : Fin n × Fin n → Bool) (x y k : ℕ) : Prop :=
  ∃ b : Bool, ∀ p : Fin n × Fin n,
    x ≤ (p.1 : ℕ) → (p.1 : ℕ) < x + k → y ≤ (p.2 : ℕ) → (p.2 : ℕ) < y + k → c p = b

/-- `c` has a `k`-square: `1 ≤ k` and `c` is constant on some `k x k` block inside the grid. -/
def HasSquare (n : ℕ) (c : Fin n × Fin n → Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ x y : ℕ, x + k ≤ n ∧ y + k ≤ n ∧ ConstOn n c x y k

/-- `M(c)`: the largest `k` such that `c` has a `k`-square. -/
noncomputable def M (n : ℕ) (c : Fin n × Fin n → Bool) : ℕ := sSup {k | HasSquare n c k}

/-- `E_n`: the average of `M(c)` over all colourings of the `n x n` grid. -/
noncomputable def E (n : ℕ) : ℝ := (∑ c : Fin n × Fin n → Bool, (M n c : ℝ)) / 2 ^ (n ^ 2)

theorem main : Filter.limsup (fun n : ℕ => E n / Real.log n) Filter.atTop = 0 := by sorry

end OMA.S_mo_503280
