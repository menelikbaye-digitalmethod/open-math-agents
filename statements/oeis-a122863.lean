import Mathlib

/-!
# A122863: Smallest integer not the sum of nonzero powers of previous terms

Source: https://oeis.org/A122863
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(n)` is the smallest positive integer that is not a sum of nonzero powers of previous terms,
where at most one power of each previous term is allowed in the sum. The sequence (offset 1)
starts 1, 2, 6, 12, 24, 54, 108, 246, 510, 1218, ... (e.g. with previous terms 1, 2 the sums
are `1`, `2^j` and `1 + 2^j`, so `a(3) = 6`).

Conjecture (Ya-Ping Lu, Feb 18 2022): `lim_{n->infinity} a(n+1)/a(n) = e` and
`lim_{n->infinity} a(n)/e^(n-1) = 1`.

Formalization notes:
* `Rep S m`: `m` is a sum `∑_{t ∈ T} t^(e t)` over a subset `T` of the set `S` of previous
  terms with all exponents `e t ≥ 1` (a nonzero power; at most one power of each term).
* `terms k` is the set `{a(1), ..., a(k)}` and `a n` is the least positive integer that is not
  representable from `terms (n - 1)`.
-/

namespace OMA.S_oeis_a122863

/-- `m` is a sum of nonzero powers of distinct elements of `S`. -/
def Rep (S : Finset ℕ) (m : ℕ) : Prop :=
  ∃ T : Finset ℕ, T ⊆ S ∧ ∃ e : ℕ → ℕ, (∀ t ∈ T, 1 ≤ e t) ∧ m = ∑ t ∈ T, t ^ e t

/-- The least positive integer that is not representable from `S`. -/
noncomputable def leastMissing (S : Finset ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ Rep S m}

/-- `terms k = {a(1), ..., a(k)}`. -/
noncomputable def terms : ℕ → Finset ℕ
  | 0 => ∅
  | (k + 1) => insert (leastMissing (terms k)) (terms k)

/-- A122863(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  leastMissing (terms (n - 1))

/-- `a(n+1)/a(n) → e` and `a(n)/e^(n-1) → 1`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds (Real.exp 1)) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / Real.exp ((n : ℝ) - 1)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a122863
