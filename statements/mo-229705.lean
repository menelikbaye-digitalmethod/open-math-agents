import Mathlib

/-!
# Density of ratios of an arbitrary increasing sequence of prime numbers

Source: https://mathoverflow.net/questions/229705 (Giuliano Basso, 30 January 2016).
Credit: @yhay81

The set of ratios `p / q` of primes is dense in the positive reals. The question asks which
conditions on a strictly increasing sequence of primes `p_1 < p_2 < ...` make its ratio set
`A(p) = {p_n / p_m : m, n ≥ 1}` dense in `ℝ_{>0}`; implicitly, whether every such sequence
works. A comment on the question settles that part in the negative: choose `p_{n+1} ≥ 2 p_n`
at every step (always possible, there are infinitely many primes); then every ratio is `1`,
at most `1/2`, or at least `2`. This statement records that counterexample: there is a strictly
increasing sequence of primes none of whose ratios lies in the open interval `(1/2, 1)`, so its
ratio set is not dense in `ℝ_{>0}`. Indices start at `0` here instead of `1`.

Not stated here: any positive sufficient condition for density (for instance in terms of
relative asymptotic density in the primes), which the source leaves open.
-/

namespace OMA.S_mo_229705

/-- There is a strictly increasing sequence of primes whose ratio set `{p n / p m}` misses the
interval `(1/2, 1)`, hence is not dense in the positive reals. -/
theorem main :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, (p n).Prime) ∧
      ∀ m n : ℕ, ((p n : ℝ) / (p m : ℝ)) ∉ Set.Ioo (1 / 2 : ℝ) 1 := by
  sorry

end OMA.S_mo_229705
