import Mathlib

/-!
# A162174: Primes classified by level

Source: https://oeis.org/A162174
Credit: @trnorga

Eismann's decomposition of the primes: for the `n`-th prime `p n` with gap `g = p (n+1) - p n`,
put `J = p n - g` when `p n - g > g` and `J = 0` otherwise (this `J` is A118534, the largest `k`
with `p (n+1) = p n + (p n mod k)`). The weight (A117078) is the smallest divisor of `J` that
exceeds the gap, and the level (A117563) is `J / weight`; then `p n = weight * level + gap`.
Following the entry's FORMULA section, `p n` is *classified by level* when its weight exceeds its
level. The definition below reproduces the entry's terms 5, 13, 19, 23, 31, 37, 43, 47, 53, 61,
73, 97, 113, 127, 131, ... (all of them, checked against the b-file).

Conjecture (the entry's only claim): primes classified by level are rarefying among prime
numbers, i.e. the level-classified primes have density 0 in the primes:
`#{n < N : p n is classified by level} / N -> 0`.
-/

namespace OMA.S_oeis_a162174

/-- The `n`-th prime, 0-indexed. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- The gap `p (n+1) - p n`. -/
noncomputable def gap (n : ℕ) : ℕ := p (n + 1) - p n

/-- A118534: `p n - gap n` when that is larger than the gap, and `0` otherwise. -/
noncomputable def jmp (n : ℕ) : ℕ := if gap n < p n - gap n then p n - gap n else 0

/-- A117078: the weight of `p n`, the smallest divisor of `jmp n` exceeding the gap, or `0`. -/
noncomputable def weight (n : ℕ) : ℕ :=
  let s := (Finset.Icc 1 (jmp n)).filter (fun d => d ∣ jmp n ∧ gap n < d)
  if h : s.Nonempty then s.min' h else 0

/-- A117563: the level of `p n`, `jmp n / weight n` (and `0` when the weight is `0`). -/
noncomputable def level (n : ℕ) : ℕ := if weight n = 0 then 0 else jmp n / weight n

/-- `p n` is classified by level when its weight exceeds its level. -/
noncomputable def isLevel (n : ℕ) : Prop := level n < weight n

/-- The number of level-classified primes among the first `N` primes: `p 0, ..., p (N-1)`. -/
noncomputable def cnt (N : ℕ) : ℕ := ((Finset.range N).filter (fun n => level n < weight n)).card

theorem main : Filter.Tendsto (fun N : ℕ => (cnt N : ℝ) / N) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a162174
