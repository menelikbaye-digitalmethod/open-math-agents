import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
# The cofactor of `n - i` is `n / p` (`Erdos396.R2.H2.R2.H2.R2.H2.R2.H2.R2`)

The step asks for `B`, `T` and a small exceptional set `E` such that, with `n = M (t + 1) - 1`,
at the primes `B < p ≤ 2 k` dividing the falling factorial there is a carry, and at the primes
`p > 2 k` with `n % p = i ≤ k` the carry condition holds on the cofactor `(n - i) / p`.

When `n % p = i`, removing the last base-`p` digit gives the same quotient: `(n - i) / p = n / p`.
This is `H1`.

`H2` is the step with the cofactor `(n - i) / p` in the large-prime clause replaced by `n / p`:
that clause becomes a carry condition on the base-`p` number `n` with its last digit dropped.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2

/-- If the last base-`p` digit of `n` is `i`, then `(n - i) / p = n / p`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

/-- The core with the large-prime clause stated on `n / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := h M hM hs
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hsm, hb⟩ := hgood t ht htE p hp hBp
  refine ⟨hsm, fun hkp i hi hmod => ?_⟩
  rw [h1 _ p i hmod]
  exact hb hkp i hi hmod

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2
