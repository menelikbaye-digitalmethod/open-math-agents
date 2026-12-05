import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Large-prime cofactor carries from digits (`R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that at medium primes the
endpoint `n` has a carry, and at each prime `p > 2 k` with `n % p = i` (`i ≤ k`) the cofactor
`(n - i) / p` has a carry in base `p`: `p ^ j ≤ 2 ((n - i) / p % p ^ j)` for some `j ≥ 1`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step with the large-prime clause asking for an upper-half digit of the cofactor
`(n - i) / p` instead of a carry. By `H1` (with `j = r + 1`) the clause of `H2` gives the clause
of the step; the medium-prime clause is unchanged, so `H2` gives the step. (A carry always comes
from some upper-half digit, so the two clauses are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2

open Finset

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the large-prime clause asking for an upper-half cofactor digit. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i → 2 * i < p →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p) / p ^ r % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, E, hE, hc, hg⟩ := h M hM hs
  refine ⟨T, E, hE, hc, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hmed, hlarge⟩ := hg t ht htE p hp hBp
  refine ⟨hmed, fun hkp i hi hres => ?_⟩
  obtain ⟨r, hr⟩ := hlarge hkp i hi hres
  exact ⟨r + 1, by omega, h1 p _ r hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2
