import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2

-- Credit: @Oceanswave

/-!
# Odd-Order Chowla Dilation Input: Coprime Residue-Class Cancellation Form

`ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H2` asks that for every even `k`,
strictly increasing positive shifts `g : Fin k → ℕ`, and prime `p`,
`(∑_{1 ≤ n ≤ p*M, p ∣ n} F(n)) / (p * M) - (∑_{1 ≤ n ≤ p*M} F(n)) / (p * (p * M)) → 0`
as `M → ∞`, where `F(n) = λ(n) ∏_{i < k} λ(n + p * g i)`.

This reduction decomposes `[1, p * M]` into multiples and non-multiples of `p`, applies the exact
odd-order Liouville prime-scaling sign-flip (`∑_{p ∣ n} F(n) = -∑_{1 ≤ m ≤ M} G(m)`), and
bijects the coprime integers `{n ∈ [1, p * M] | ¬ p ∣ n}` with `(Ico 1 p) × (range M)` via
`(r, m) ↦ p * m + r`. Cancelling the self-overlap of the `p ∣ n` sum exposes the exact factor
`-(p - 1) / p ^ 2`, reducing the dilation hypothesis equivalently to cancellation between the
unscaled correlation and the coprime residue-class average mod `p`:
`A(M, g) + (1 / ((p - 1) * M)) * ∑_{r = 1}^{p - 1} ∑_{m = 0}^{M - 1} λ(p*m + r) ∏ λ(p*m + p*g i + r) → 0`.

* `H1`: Exact algebraic identity relating the `R2.H2` difference to `-(p - 1) / p ^ 2` times the
  sum of the unscaled correlation and the `(p - 1)`-class coprime average for all `M ≥ 1`.
* `H2`: Coprime residue-class dilation cancellation for all even `k`, strictly increasing positive
  shifts `g`, and primes `p`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1

/-- Exact algebraic identity: for even `k`, prime `p`, and `M ≥ 1`, the `R2.H2` dilation difference
equals `-(p - 1) / p ^ 2` times the sum of the unscaled correlation on `[1, M]` and the average
over the `p - 1` coprime residue classes `p * m + r` (`1 ≤ r < p`, `0 ≤ m < M`). -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, ∀ p : ℕ, p.Prime → ∀ M : ℕ, 1 ≤ M →
    (∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / ((p * M : ℕ) : ℝ) -
    (∑ n ∈ Finset.Icc 1 (p * M),
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) /
      ((p : ℝ) * ((p * M : ℕ) : ℝ)) =
    -(((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) *
      ((∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.liouville m : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)) / (M : ℝ) +
      (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
        (ArithmeticFunction.liouville (p * m + r) : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
        (((p - 1 : ℕ) : ℝ) * (M : ℝ)))

/-- Coprime residue-class dilation cancellation: for even `k`, strictly increasing positive shifts
`g`, and prime `p`, the average correlation over the `p - 1` coprime residue classes mod `p`
cancels the unscaled correlation as `M → ∞`. -/
def H2 : Prop :=
  ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∀ p : ℕ, p.Prime →
      Filter.Tendsto
        (fun M : ℕ =>
          (∑ m ∈ Finset.Icc 1 M,
            (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)) / (M : ℝ) +
          (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
            (ArithmeticFunction.liouville (p * m + r) : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
            (((p - 1 : ℕ) : ℝ) * (M : ℝ)))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2.H2 := by
  intro h1 h2 k hk g hg hpos p hp
  have hlim := (h2 k hk g hg hpos p hp).const_mul (-(((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)))
  rw [mul_zero] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (h1 k hk g p hp M hM).symm

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1
