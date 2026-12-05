import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# First carrying digit for `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2`

The step asks that `n = M (t + 1) - 1` have, for the relevant large primes `p`, a base-`p` digit `d`
with `p ≤ 2 d` (the lowest digit `n mod p = i` or a higher one). A carry in `n + n` (some `j ≥ 1` with
`p ^ j ≤ 2 (n mod p ^ j)`) must start at such a digit: if every digit below position `j` had `2 d < p`,
then `2 (n mod p ^ j) < p ^ j` by induction on `j`.

`H1` (unconditional): a carry yields a digit `d` with `p ≤ 2 d`.
`H2`: the remaining sieve core, stated with the carry condition.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

/-- A base-`p` carry of `n + n` starts at a digit `d` with `p ≤ 2 d`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p))

/-- The sieve core with the explicit carry condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, hM⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hkM hs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hs
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hmod => ?_⟩
  have := h1 p _ hp (hgood t ht p hp hBp i hi hmod)
  rwa [hmod] at this

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1
