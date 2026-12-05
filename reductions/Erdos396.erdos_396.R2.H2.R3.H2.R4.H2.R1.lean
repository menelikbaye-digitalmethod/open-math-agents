import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4
import Mathlib

/-!
# Erdős 396, step `R2.H2.R3.H2.R4.H2`: a carry gives the Legendre quotient jump

The step asks, on a `B`-smooth progression `n = M * (t + 1) - 1`, for many `t` such that every
prime `p > B` dividing some `n - i` (`i ≤ k`) has a Legendre quotient jump
`2 * (n / p ^ j) < (2 * n) / p ^ j` at some scale `j ≥ 2`.

* `H1` (a lemma, proved in a companion pull request): for `p > 0`, a base-`p` carry
  `p ^ j ≤ 2 * (n % p ^ j)` gives the jump `2 * (n / p ^ j) < (2 * n) / p ^ j`, because
  `2 n = p ^ j * (2 (n / p ^ j)) + 2 (n % p ^ j)`.
* `H2` (the remaining core): the same sieve asking for a carry `p ^ j ≤ 2 * (n % p ^ j)` at some
  scale `j ≥ 2`, a condition on the base-`p` digits of `n` alone.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1

open Finset

/-- A carry `p ^ j ≤ 2 (n % p ^ j)` gives the Legendre quotient jump at scale `j`. -/
def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → p ^ j ≤ 2 * (n % p ^ j) → 2 * (n / p ^ j) < (2 * n) / p ^ j

/-- The carry sieve at scales `j ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hBM⟩ := h2 k
  refine ⟨B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  obtain ⟨j, hj2, hc⟩ := hG t ht p hp hBp i hik hdvd
  exact ⟨j, hj2, h1 _ p j hp.pos hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1
