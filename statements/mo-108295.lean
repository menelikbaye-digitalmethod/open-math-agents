import Mathlib

/-!
# A polynomial bound for positive solutions of a degree-sequence system

Source: https://mathoverflow.net/questions/108295
Credit: @MBMMurad

Let `d_1 ≥ ⋯ ≥ d_n` be integers with `2 ≤ d_i ≤ n - 1`, even sum, and the strict Erdős–Gallai
inequalities `∑_{i ≤ k} d_i < k(k-1) + ∑_{i > k} min(d_i, k)` for every `1 ≤ k ≤ n`, and let
`r_i > 0` be reals with `d_i = ∑_{j=1}^{n} r_i r_j / (1 + r_i r_j)` for each `i`. The asker wants a
bound on the `r_i` "of the form n^c for some constant c (that doesn't depend on n, r_i or d_i)".
We state that such a bound exists.

Conventions: indices are `Fin n` (zero-based); the sum over `j` runs over all `j`, including
`j = i`, exactly as written in the question and in the Math.SE question it links (192549); Brendan
McKay's star computation in the comments (`r_n ≈ n² - 3n + 3/2`) is consistent with this reading.
-/

namespace OMA.S_mo_108295

/-- The strict Erdős–Gallai inequality at `k`: `∑_{i<k} d_i < k(k-1) + ∑_{i≥k} min(d_i, k)`
(zero-based indices). -/
def StrictEG {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), d i <
    k * (k - 1) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k

/-- The hypotheses on the integer sequence `d`. -/
def Admissible {n : ℕ} (d : Fin n → ℕ) : Prop :=
  (∀ i, 2 ≤ d i ∧ d i ≤ n - 1) ∧ (∀ i j, i ≤ j → d j ≤ d i) ∧ Even (∑ i, d i) ∧
    ∀ k ∈ Finset.Icc 1 n, StrictEG d k

/-- `r` is a positive real solution of `d_i = ∑_j r_i r_j / (1 + r_i r_j)` for all `i`. -/
def IsSolution {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i, (d i : ℝ) = ∑ j, r i * r j / (1 + r i * r j)

theorem main : ∃ c : ℝ, ∀ n : ℕ, ∀ d : Fin n → ℕ, ∀ r : Fin n → ℝ,
    Admissible d → IsSolution d r → ∀ i, r i ≤ (n : ℝ) ^ c := by
  sorry

end OMA.S_mo_108295
