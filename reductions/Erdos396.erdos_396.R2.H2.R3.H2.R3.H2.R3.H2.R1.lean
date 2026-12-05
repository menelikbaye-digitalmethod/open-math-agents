import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Kummer carry criterion for `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2`

The step asks, for the relevant large primes `p` and `n = M (t + 1) - 1`, for the digit-sum
inequality `s_p(2n) < 2 s_p(n)`. By Legendre/Kummer, `(p - 1) v_p(C(2n, n)) = 2 s_p(n) - s_p(2n)`
and `v_p(C(2n, n))` counts the carries of `n + n` in base `p`, i.e. the `j ≥ 1` with
`p ^ j ≤ 2 (n mod p ^ j)`.

`H1` (unconditional): one carry index forces `s_p(2n) < 2 s_p(n)`.
`H2`: the remaining sieve core, with the digit-sum inequality replaced by the explicit carry condition.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1

open Finset

/-- Kummer: a base-`p` carry in `n + n` makes the digit sum drop: `s_p(2n) < 2 s_p(n)`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum

/-- The sieve core with the explicit carry condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB, hM⟩ := h2 k
  refine ⟨B, hB, fun M hkM hs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hs
  exact ⟨T, G, hG, hcard, fun t ht p hp hBp hpn i hi hd => h1 p _ hp (hgood t ht p hp hBp hpn i hi hd)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1
