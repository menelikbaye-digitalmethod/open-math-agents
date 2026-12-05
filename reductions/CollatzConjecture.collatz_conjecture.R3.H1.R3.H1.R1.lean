import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

-- Credit: @Oceanswave

/-!
# Collatz Positive Lower Density: Dyadic Odd-Integer Reduction with 2-Adic Halving Lift

`CollatzConjecture.collatz_conjecture.R3.H1.R3.H1` asks for `d, N : ℕ` (`0 < d`) such that
`X ≤ d * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = 1)).card` for all
`X ≥ N`.

This reduction passes to scale-invariant dyadic blocks `[2^k, 2^(k+1))` restricted strictly to
**odd** integers, exploiting 2-adic halving closure (`collatzStep (2 * m) = m`):
1. If `m` reaches `1`, then `2 * m` reaches `1` in one additional step.
2. For any `X ∈ [2^(r+2), 2^(r+3))` (`k₀ ≤ r`), `Finset.range X` contains three pairwise disjoint
   sets of convergent integers: odd convergent integers in `[2^(r+1), 2^(r+2))`, odd convergent
   integers in `[2^r, 2^(r+1))`, and the doubled (even) images `2 * n` of the latter inside
   `[2^(r+1), 2^(r+2))`. Their cardinalities sum to at least `(2^(r+1) + 2^r + 2^r) / c = 2^(r+2) / c`,
   giving `X ≤ 2 * c * card` (halving the naive `4 * c` dyadic constant).

* `H1`: Bridge proving the 2-adic doubling lift and dyadic odd-density sufficiency with constant
  `2 * c` and explicit threshold `N = 2 ^ (k₀ + 2)`.
* `H2`: Scale-invariant odd dyadic-block density: `∃ c k₀, 0 < c ∧ ∀ k ≥ k₀,
  2^k ≤ c * #{n ∈ [2^k, 2^(k+1)) | Odd n ∧ ∃ t, collatzStep^[t] n = 1}`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1

/-- Bridge: any positive density bound `(c, k₀)` for odd convergent integers on dyadic blocks
`[2^k, 2^(k+1))` yields positive lower natural density with constant `2 * c` for all
`X ≥ 2 ^ (k₀ + 2)`. -/
def H1 : Prop :=
  ∀ c k₀ : ℕ, 0 < c →
    (∀ k : ℕ, k₀ ≤ k →
      2 ^ k ≤ c * ({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧ Odd n ∧
        ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard) →
    ∀ X : ℕ, 2 ^ (k₀ + 2) ≤ X →
      X ≤ 2 * c * ({n : ℕ | n < X ∧
        ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard

/-- Scale-invariant dyadic odd-integer Collatz density: there exist `c > 0` and `k₀` such that
every dyadic block `[2^k, 2^(k+1))` (`k ≥ k₀`) contains at least `2^k / c` odd integers reaching
`1` under `collatzStep`. -/
def H2 : Prop :=
  ∃ c k₀ : ℕ, 0 < c ∧ ∀ k : ℕ, k₀ ≤ k →
    2 ^ k ≤ c * ({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧ Odd n ∧
      ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H1 := by
  intro h1 h2
  classical
  obtain ⟨c, k₀, hc, hdyad⟩ := h2
  refine ⟨2 * c, 2 ^ (k₀ + 2), by omega, fun X hX => ?_⟩
  have hle := h1 c k₀ hc hdyad X hX
  have hcard : ({n : ℕ | n < X ∧ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard =
      ((Finset.range X).filter
        (fun n => ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact Iff.rfl
  rw [← hcard]
  exact hle

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1
