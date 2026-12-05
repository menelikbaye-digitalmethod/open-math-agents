import Mathlib

/-!
# Density of ones in the Ehrenfeucht–Mycielski sequence

Source: https://mathoverflow.net/questions/479710
Credit: @jarrettbranch

Let `f : ℕ → {0, 1}` be the Ehrenfeucht–Mycielski sequence `0100110101110001000011…` and
`s(k) = Σ_{i=0}^k f(i)`. The question recalls: *It is conjectured that
`lim_{n→∞} s(n)/n = 1/2`* (and asks whether `liminf = limsup` is known).

Conventions:
* The sequence starts with `0`. Given the word `w` of length `n` built so far, take the largest
  `k ≤ n - 1` such that the suffix of `w` of length `k` also occurs ending at an earlier position
  `e` (that is, `w[e-k, e) = w[n-k, n)` with `k ≤ e < n`), take the largest such `e` (the most
  recent earlier occurrence), and append the complement `1 - w[e]` of the bit that followed it.
  This reproduces the terms listed above.
* `pre n` is the word of the first `n + 1` terms and `f n` its last letter.
* `main` states the conjecture.
-/

namespace OMA.S_mo_479710

open Filter Topology

/-- The suffix of `w` of length `k` occurs ending at position `e < w.length`. -/
abbrev Occ (w : List ℕ) (k e : ℕ) : Prop :=
  k ≤ e ∧ e < w.length ∧ (w.drop (e - k)).take k = w.drop (w.length - k)

/-- The next bit after the word `w`. -/
def next (w : List ℕ) : ℕ :=
  let K := Nat.findGreatest (fun k => ∃ e < w.length, Occ w k e) (w.length - 1)
  1 - w.getD (Nat.findGreatest (fun e => Occ w K e) (w.length - 1)) 0

/-- The first `n + 1` terms. -/
def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => pre n ++ [next (pre n)]

/-- The Ehrenfeucht–Mycielski sequence. -/
def f (n : ℕ) : ℕ := (pre n).getLastD 0

/-- The conjecture recalled in mo-479710. -/
theorem main : Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range (n + 1), f i : ℕ) : ℝ) / n) atTop
    (𝓝 (1 / 2)) := by
  sorry

end OMA.S_mo_479710
