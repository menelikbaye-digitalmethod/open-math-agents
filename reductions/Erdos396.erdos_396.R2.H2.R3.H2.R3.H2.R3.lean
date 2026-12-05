import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R2.H2.R3.H2.R3.H2.R3`)

The step asks for `B`, `T` and a large set `G` such that, with `n = M (t + 1) - 1`, every prime
`p > B` dividing a factor `n - i` (`i ≤ k`) has strict digit-sum subadditivity in base `p`:
`s_p(2 n) < 2 s_p(n)`.

If `i < n` and `p ∣ n - i`, then `n - i` is a positive multiple of `p`, so `p ≤ n`. This is
`H1`. (Here `n ≥ M - 1 > k ≥ i`.) So no prime above `n` ever triggers the clause.

`H2` is the step with the prime clause restricted to the primes `B < p ≤ n`, a finite range for
each `t`: the open core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3

open Finset

/-- A prime dividing `n - i` with `i < n` is at most `n`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < n → p ∣ n - i → p ≤ n

/-- The digit-sum sieve with the prime clause restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (Nat.digits p (2 * (M * (t + 1) - 1))).sum <
          2 * (Nat.digits p (M * (t + 1) - 1)).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := h M hM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hG t ht p hp hBp (h1 (M * (t + 1) - 1) p i (by omega) hdvd) i hik hdvd

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3
