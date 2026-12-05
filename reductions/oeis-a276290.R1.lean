import OMAStatements.S_oeis_a276290
-- Reduction oeis-a276290.R1 of A276290: Products of odd primes p and q such that either p or q is in the trajectory of (p*q)+1 under the Collatz 3x+1 map (A014682).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 of A276290 (trajectory of `3q + 1` avoids `3` and `q`)

* `H1` (provable): the trajectory of `3q + 1` never reaches `3`. The only preimage of `3 * 2 ^ m`
  under `T` is `3 * 2 ^ (m + 1)` (an odd `x` would need `3x + 1 = 3 * 2 ^ (m+1)`), so every number
  whose trajectory reaches `3` is `3 * 2 ^ m`, while `3q + 1 ≡ 1 (mod 3)`.
* `H2` (the open core, Collatz-cycle type): no odd prime lies on a cycle of `T`.
* `main`: `T (3q + 1) = (3q + 1) / 2 = T q`, so `T^[k] (3q + 1) = q` with `k ≥ 1` gives
  `T^[k] q = T^[k-1] (T q) = T^[k-1] (T (3q+1)) = q`, a cycle through `q`.
-/

namespace OMA.R_oeis_a276290_R1

open OMA.S_oeis_a276290

/-- The trajectory of `3q + 1` never reaches `3`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ k : ℕ, OMA.S_oeis_a276290.T^[k] (3 * q + 1) ≠ 3

/-- No odd prime lies on a cycle of the Collatz map `T`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a276290.T^[k] q ≠ q

/-- `T (3q + 1) = T q` for odd `q`. -/
lemma T_three_mul_add_one (q : ℕ) (hq : q % 2 = 1) : T (3 * q + 1) = T q := by
  have h1 : (3 * q + 1) % 2 = 0 := by omega
  have h2 : ¬ q % 2 = 0 := by omega
  simp only [T, h1, h2, if_true, if_false]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276290.main := by
  intro h1 h2 q hq hq2 k
  refine ⟨h1 q hq hq2 k, fun hk => ?_⟩
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  rcases k with _ | k
  · simp only [Function.iterate_zero, id] at hk
    omega
  · apply h2 q hq hq2 (k + 1) (by omega)
    rw [Function.iterate_succ_apply, ← T_three_mul_add_one q hodd, ← Function.iterate_succ_apply]
    exact hk

end OMA.R_oeis_a276290_R1
