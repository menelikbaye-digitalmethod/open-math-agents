import OMAStatements.S_oeis_a038589

/-!
# A038589 via the divisor sum: reduce the lattice discrepancy to a Dirichlet-type problem

R1 (reductions/oeis-a038589.R1.lean) splits the count through vertical chords. This is an
arithmetic alternative. The number of representations of `m` by `x^2 + x*y + y^2` is
`6 * (d1 m - d2 m)`, where `d1 m` counts divisors of `m` congruent to `1` mod `3` and `d2 m`
counts those congruent to `2` mod `3`; summing over `m <= n` and exchanging the order of
summation turns `a n` into the elementary divisor sum of `H1`. The main term of that sum is
`(pi / (3 * sqrt 3)) * n`, so the original conjecture is exactly the claim that the
Dirichlet-type error term of the divisor sum is `O(n^(1/4 + eps))` (`H2`). `H2` is the open
core; `H1` is a purely arithmetic identity (class number / Eisenstein integer theory) and
does not need any analytic estimate.
-/

namespace OMA.R_oeis_a038589_R2

open Filter Asymptotics

/-- The exact divisor-sum identity for `a n`: every lattice point is counted once, and the
multiples of `3*k+1` below `n` are exactly the sites of divisors congruent to `1` mod `3`. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (OMA.S_oeis_a038589.a n : ℝ) =
      1 + 6 * ∑ k ∈ Finset.range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))

/-- The Dirichlet-type error term: the floor divisor sum departs from its linear main term
`(pi/(3*sqrt 3)) * n` by `O(n^(1/4 + eps))`. This is the open core, in arithmetic form. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))) -
        Real.pi / (3 * Real.sqrt 3) * n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a038589.main := by
  intro h1 h2 ε hε
  have hs := h2 ε hε
  have hconst : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Real.norm_eq_abs, abs_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 4 + ε) := (Real.one_rpow _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
        Real.rpow_le_rpow zero_le_one (by exact_mod_cast hn) (by positivity)
  have hsum : (fun n : ℕ =>
      6 * ((∑ k ∈ Finset.range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))) -
        Real.pi / (3 * Real.sqrt 3) * n) + 1) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
    (hs.const_mul_left 6).add hconst
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  have hEq : (fun n : ℕ => (OMA.S_oeis_a038589.a n : ℝ) -
        2 * Real.pi / Real.sqrt 3 * n) =
      fun n : ℕ =>
        6 * ((∑ k ∈ Finset.range (n + 1),
          (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))) -
          Real.pi / (3 * Real.sqrt 3) * n) + 1 := by
    funext n
    rw [h1 n]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp
    ring
  rw [hEq]
  exact hsum

end OMA.R_oeis_a038589_R2
