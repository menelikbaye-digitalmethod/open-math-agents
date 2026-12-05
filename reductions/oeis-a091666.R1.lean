import OMAStatements.S_oeis_a091666

-- Reduction oeis-a091666.R1 of A091666: Difference between prime(n)^2 and the next prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A091666, split into two classical inputs and two open inputs

The target is the conjunction of two statements:

* `A`: a Cramer-type bound `gap (primeAt n) ≤ C * (log n)^2` eventually;
* `B`: the Cesaro-type limit `(∑ a(n)) / (∑ log p_n) → 2`.

This file proves the target from `H1`–`H4`.

* `H1` is `A` stated at the prime scale, `gap (primeAt n) ≤ C * (log (primeAt n))^2`.
  Since `log (primeAt n) ≥ log n`, this is weaker than `A`; `H2` converts it back.
* `H2` is the standard bound `log p_n = O(log n)` (e.g. from `p_n ≤ n^2` or the prime number
  theorem). It is not in Mathlib at this version.
* `H3` is the open average-gap conjecture, normalized by `N log N`.
* `H4` is the prime number theorem in the form `∑_{n≤N} log p_n ~ N log N`.
  It is not in Mathlib: it needs the prime number theorem.

The work done here is the transfer `H1 + H2 ⇒ A` (the log substitution) and
`H3 + H4 ⇒ B` (the quotient of the two normalizations).
-/

namespace OMA.R_oeis_a091666_R1

open Filter
open OMA.S_oeis_a091666 (gap primeAt)

/-- The Cramer-type bound at the prime scale (weaker than the target's `log n` bound). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (gap (primeAt n) : ℝ) ≤ C * (Real.log (primeAt n)) ^ 2

/-- `log (primeAt n) = O(log n)`; a standard consequence of the prime number theorem. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    Real.log (primeAt n) ≤ K * Real.log n

/-- The open average-gap conjecture, normalized by `N log N`. -/
def H3 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.Icc 1 N, (gap (primeAt n) : ℝ)) / (N * Real.log N)) atTop (nhds 2)

/-- The prime number theorem for `∑ log p_n`, normalized by `N log N`. -/
def H4 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.Icc 1 N, Real.log (primeAt n)) / (N * Real.log N)) atTop (nhds 1)

private lemma one_le_primeAt_cast (n : ℕ) : (1 : ℝ) ≤ (primeAt n : ℝ) := by
  have h := Nat.add_two_le_nth_prime (n - 1)
  have h2 : 2 ≤ Nat.nth Nat.Prime (n - 1) := by omega
  have h2' : (2 : ℝ) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) := by exact_mod_cast h2
  unfold primeAt
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a091666.main := by
  intro H1 H2 H3 H4
  rcases H1 with ⟨C, hC, hb⟩
  rcases H2 with ⟨K, hK, hg⟩
  constructor
  · refine ⟨C * K ^ 2, by positivity, ?_⟩
    filter_upwards [hb, hg, eventually_ge_atTop (3 : ℕ)] with n hbn hgn hn
    have hl : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hp : 0 ≤ Real.log (primeAt n) :=
      Real.log_nonneg (one_le_primeAt_cast n)
    have hsq : (Real.log (primeAt n)) ^ 2 ≤ (K * Real.log (n : ℝ)) ^ 2 := by
      have h := mul_self_le_mul_self hp hgn
      simpa [pow_two] using h
    calc (gap (primeAt n) : ℝ)
        ≤ C * (Real.log (primeAt n)) ^ 2 := hbn
      _ ≤ C * (K * Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hC)
      _ = C * K ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
  · have hquot : Tendsto (fun N : ℕ =>
        ((∑ n ∈ Finset.Icc 1 N, (gap (primeAt n) : ℝ)) / (N * Real.log N)) /
        ((∑ n ∈ Finset.Icc 1 N, Real.log (primeAt n)) / (N * Real.log N)))
        atTop (nhds (2 / 1)) :=
      H3.div H4 (by norm_num)
    have hEq : (fun N : ℕ =>
        ((∑ n ∈ Finset.Icc 1 N, (gap (primeAt n) : ℝ)) / (N * Real.log N)) /
        ((∑ n ∈ Finset.Icc 1 N, Real.log (primeAt n)) / (N * Real.log N)))
        =ᶠ[atTop] (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (gap (primeAt n) : ℝ)) /
        ∑ n ∈ Finset.Icc 1 N, Real.log (primeAt n)) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hlog : Real.log (N : ℝ) ≠ 0 := by
        have h1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
        exact ne_of_gt (Real.log_pos h1)
      have hc : (N : ℝ) * Real.log (N : ℝ) ≠ 0 := mul_ne_zero hN0 hlog
      field_simp
    have hlim : Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (gap (primeAt n) : ℝ)) /
        ∑ n ∈ Finset.Icc 1 N, Real.log (primeAt n)) atTop (nhds 2) := by
      have h := Tendsto.congr' hEq hquot
      simpa using h
    exact hlim

end OMA.R_oeis_a091666_R1
