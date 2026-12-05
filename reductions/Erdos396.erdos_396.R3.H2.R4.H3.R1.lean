import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4

-- Reduction Erdos396.erdos_396.R3.H2.R4.H3.R1 of step Erdos396.erdos_396.R3.H2.R4.H3
-- Credit: @Hankyone
-- The same reformulation (runs of integers dividing their own central binomial coefficient) was
-- registered on 28 Nov 2026 by Ben Carman (repository benthecarman/erdos-389-396-hypothesis-h,
-- theorem erdos_396_of_arbitrarily_long_runs_in_A). The proof below was written independently, in
-- the carry form used by this project.

/-!
# Erdős 396, the core as runs in the set of `N` dividing `C(2N, N)`

The step asks, for every `k`, for `k + 1` consecutive integers ending at
`n = ((k + 1)!) ^ 2 * (t + 1) - 1`, each of which pays for its primes `p > k + 1` with the base-`p`
carries of its own cofactor. Here the residue condition on `n` and the cofactors disappear: it is
enough that the set `A = {N : N ∣ C(2N, N)}` (OEIS A014847, of density about `0.114` by Ford and
Konyagin) contains arbitrarily long runs of consecutive integers.

* `H1` (a lemma, Kummer's theorem for one integer): if `N ∣ C(2N, N)` then at every prime `p` the
  exponent of `p` in `N` is at most the number of carries when `N` is added to itself in base `p`.
* `H2` (a lemma, shifting digits): the carries of `N` are carries of its cofactor `N / p ^ v`, where
  `v` is the exponent of `p` in `N`, because the lowest `v` base-`p` digits of `N` are zero.
* `H3` (the remaining core): for every `K` there are `K` consecutive positive integers each dividing
  its own central binomial coefficient.

A run of length `((k + 1)!) ^ 2 + k + 1` contains a window of `k + 1` integers ending just below a
multiple of `((k + 1)!) ^ 2`, which is all the step needs. The new core no longer mentions `k`,
factorials, cofactors or carries: it is a statement about one classical set.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1

open Finset

/-- Kummer for one integer: a divisor of its own central binomial coefficient has, at each prime,
exponent at most the number of base-`p` carries of `N + N`. -/
def H1 : Prop :=
  ∀ N p : ℕ, p.Prime → 0 < N → N ∣ N.centralBinom →
    padicValNat p N ≤ ((Ico 1 (2 * N + 1)).filter fun j => p ^ j ≤ 2 * (N % p ^ j)).card

/-- The carries of `N` in base `p` are carries of the cofactor `N / p ^ v`, `v` the exponent of
`p` in `N`. -/
def H2 : Prop :=
  ∀ N p : ℕ, p.Prime → 0 < N →
    let v := padicValNat p N
    let m := N / p ^ v
    ((Ico 1 (2 * N + 1)).filter fun j => p ^ j ≤ 2 * (N % p ^ j)).card ≤
      ((Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card

/-- The core: arbitrarily long runs of consecutive integers each dividing its own central binomial
coefficient. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ a : ℕ, ∀ j < K, (a + 1 + j) ∣ (a + 1 + j).centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R4.H3 := by
  intro h1 h2 h3 k
  obtain ⟨a, ha⟩ := h3 ((k + 1).factorial ^ 2 + k + 1)
  have hMpos : 0 < (k + 1).factorial ^ 2 := by positivity
  have hlt : a + k + 1 < (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2 + 1) :=
    Nat.lt_mul_div_succ _ hMpos
  have hle : (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2) ≤ a + k + 1 :=
    Nat.mul_div_le _ _
  have hsplit : (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2 + 1) =
      (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2) + (k + 1).factorial ^ 2 := by
    ring
  refine ⟨(a + k + 1) / (k + 1).factorial ^ 2, ?_⟩
  dsimp only
  refine ⟨by omega, ?_⟩
  intro i hi p hp _ _
  have hj : (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2 + 1) - 1 - i - (a + 1) <
      (k + 1).factorial ^ 2 + k + 1 := by omega
  have hN : a + 1 + ((k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2 + 1) - 1 - i -
      (a + 1)) = (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2 + 1) - 1 - i := by
    omega
  have hdiv := ha _ hj
  rw [hN] at hdiv
  have hpos : 0 < (k + 1).factorial ^ 2 * ((a + k + 1) / (k + 1).factorial ^ 2 + 1) - 1 - i := by
    omega
  exact le_trans (h1 _ p hp hpos hdiv) (h2 _ p hp hpos)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1

