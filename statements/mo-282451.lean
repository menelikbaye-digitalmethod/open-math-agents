import Mathlib

/-!
# MO 282451: Dividing a finite arithmetic progression into two sets of same sum

Source: https://mathoverflow.net/questions/282451
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Fix coprime `d > r`. For `m ∈ ℕ`, consider the set `{d - r, 2d - r, …, md - r}` and the number
`f_{d,r}(m)` of its partitions into two sets with the same sum. Only those `m` are considered for
which solutions are possible, i.e. `m(m+1)d - 2mr ≡ 0 (mod 4)` (the total sum is even). The
conjecture (boxed in the post, suggested by A. Quas and supported by the author's numerics):
`f_{d,r}(m) ~ sqrt(6/π) · (1/d) · 2^m / m^(3/2)` as `m → ∞`.

Conventions:
* `f_{d,r}(m)` counts the subsets `A` of the progression whose sum is half the total, i.e. the
  sign choices in `±(d-r) ± (2d-r) ± ⋯ ± (md-r) = 0`. This is the normalization of the post's
  base cases: `f_{1,0}` is A063865 (number of solutions of `±1±2±⋯±n = 0`, values
  `2, 2, 8, 14, 70, 124` for `n = 3, 4, 7, 8, 11, 12`), whose asymptotics
  `sqrt(6/π) · 2^n / n^(3/2)` the post quotes; counting unordered partitions would halve the
  constant. Subsets are taken of the index set `{1, …, m}`; since `d ≥ 1` the terms `kd - r` are
  distinct and positive.
* `d, r` are natural numbers with `r < d` and `gcd(d, r) = 1` (so `r = 0` forces `d = 1`).
* `~` means the ratio tends to `1` as `m → ∞` along the admissible `m` (those with even total
  sum), expressed with the filter `atTop ⊓ 𝓟 {m | Even (total sum)}`.
-/

namespace OMA.S_mo_282451

open Filter Topology

/-- The `k`-th term `kd - r` of the progression. -/
def term (d r k : ℕ) : ℕ := k * d - r

/-- The total sum of `{d - r, 2d - r, …, md - r}`. -/
def total (d r m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 m, term d r k

/-- `f_{d,r}(m)`: the number of subsets of the progression with half the total sum. -/
def f (d r m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter fun A => 2 * ∑ k ∈ A, term d r k = total d r m).card

/-- `f_{d,r}(m) ~ sqrt(6/π) · (1/d) · 2^m / m^(3/2)` along the `m` with even total sum. -/
theorem main : ∀ d r : ℕ, r < d → Nat.Coprime d r →
    Tendsto (fun m : ℕ => (f d r m : ℝ) /
        (Real.sqrt (6 / Real.pi) * (1 / (d : ℝ)) * 2 ^ m / (m : ℝ) ^ ((3 : ℝ) / 2)))
      (atTop ⊓ 𝓟 {m | Even (total d r m)}) (𝓝 1) := by
  sorry

end OMA.S_mo_282451
