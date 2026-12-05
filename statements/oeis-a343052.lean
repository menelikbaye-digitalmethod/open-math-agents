import Mathlib

/-!
# OEIS A343052: minimum vertex sum of perimeter-magic polygons

Source: https://oeis.org/A343052
Credit: Sudharsan Rajendiran

A343052 is the table `T(k, n)` (`k ≥ 3`, `n ≥ 3`): the minimum vertex sum in a perimeter-magic `k`-gon
of order `n`. The entry (Stefano Spezia, Apr 2021) records the conjecture `T(k, 3) = A265225(k-1)`,
where A265225(m) is the total number of ON cells after `m` iterations of the Rule 54 elementary
cellular automaton started from a single ON cell. We state it for all `k ≥ 3`.

Conventions: a perimeter-magic `k`-gon of order `3` places the integers `1, ..., 2k`, each exactly
once, on the perimeter of a `k`-gon with `3` numbers on each side: a number `v i` at each vertex and
a number `m i` in the middle of side `i`, which joins vertex `i` to vertex `i + 1` (mod `k`), so that
all side sums `v i + m i + v (i+1)` are equal. `T3 k` is the least vertex sum `Sum_i v i`.
Rule 54 maps a neighborhood `(l, c, r)` to ON exactly for `001, 010, 100, 101`, i.e. to
`(l || r) xor c`. `gen t x` is the state of cell `x` at time `t`; the ON cells at time `t` lie in
`[-t, t]`, and A265225(m) is the total `Sum_{t=0..m}` of the numbers of ON cells (A265225(0) = 1).
-/

namespace OMA.S_oeis_a343052

/-- A perimeter-magic `k`-gon of order `3` with vertex labels `v` and side-middle labels `m`. -/
def IsMagic (k : ℕ) (v m : Fin k → ℕ) : Prop :=
  Function.Injective (Sum.elim v m) ∧ (∀ x, Sum.elim v m x ∈ Finset.Icc 1 (2 * k)) ∧
    ∃ S : ℕ, ∀ i, v i + m i + v (finRotate k i) = S

/-- `T(k, 3)`: the minimum vertex sum in a perimeter-magic `k`-gon of order `3`. -/
noncomputable def T3 (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i = s}

/-- Rule 54 elementary cellular automaton, started from a single ON cell at `0`. -/
def gen : ℕ → ℤ → Bool
  | 0 => fun x => decide (x = 0)
  | t + 1 => fun x => xor (gen t (x - 1) || gen t (x + 1)) (gen t x)

/-- A265225(m): the total number of ON cells in generations `0..m` of Rule 54. -/
noncomputable def A265225 (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (m + 1), ((Finset.Icc (-(t : ℤ)) t).filter fun x => gen t x = true).card

theorem main : ∀ k : ℕ, 3 ≤ k → T3 k = A265225 (k - 1) := by
  sorry

end OMA.S_oeis_a343052
