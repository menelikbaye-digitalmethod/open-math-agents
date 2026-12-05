import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R2.H2.R1.H2.R1.H2.R3`)

The step asks for many `t` such that, with `n = M (t + 1) - 1`, every prime `p > B` dividing a
shifted factor `n - i` (`i ≤ k`) satisfies `p ≤ 2 i` or has a base-`p` digit of `n` of size at
least `p / 2` at some position `r ≥ 1`.

If `i < n` and `p ∣ n - i`, then `n - i` is a positive multiple of `p`, so `p ≤ n`. This is
`H1`. (Here `n ≥ M - 1 > k ≥ i`.) So no prime above `n` ever triggers the clause.

`H2` is the step with the prime clause restricted to the primes `B < p ≤ n`, a finite range for
each `t`: the open core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3

open Finset

/-- A prime dividing `n - i` with `i < n` is at most `n`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < n → p ∣ n - i → p ≤ n

/-- The digit-carry sieve with the prime clause restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hdig⟩ := h M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hdig t ht p hp hBp (h1 (M * (t + 1) - 1) p i (by omega) hdvd) i hi hdvd

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3
