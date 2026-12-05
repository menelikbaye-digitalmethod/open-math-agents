import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3
import Mathlib

/-!
# Middle-band digit tests as carry tests (`R2.H2.R1.H2.R2.H3.R2.H2.R3.H2.R1`)

The step asks for sets `I` of smooth windows, a fixed fraction of all smooth windows, such that
with `n = M (t + 1) - 1` every middle-band prime `p` with `p ^ 2 ≤ n` dividing a block term has an
upper-half base-`p` digit of `n`.

`H1` finds an upper-half digit below a carry: if `p ^ j ≤ 2 (m % p ^ j)`, then some digit
`m / p ^ r % p` of `m` satisfies `p ≤ 2 (m / p ^ r % p)`.

`H2` is the step with the digit test written as a carry of `n + n` at some place `j ≥ 1`. By `H1`
the set `I` given by `H2` serves for the step. (Conversely an upper-half digit gives a carry, so
the two tests are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R1

open Finset Classical

/-- Below a base-`p` carry of `m + m` there is an upper-half digit of `m`. -/
def H1 : Prop :=
  ∀ p m j : ℕ, p ^ j ≤ 2 * (m % p ^ j) → ∃ r : ℕ, p ≤ 2 * (m / p ^ r % p)

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      ∃ I : Finset ℕ, I ⊆ range (4 ^ m) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
          p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        ((range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card ≤ L * I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨L, B₀, hL, hB0, h⟩ := h2 k
  refine ⟨L, B₀, hL, hB0, fun B hB hB2 hkB M hM hs C hC => ?_⟩
  obtain ⟨H, hH⟩ := h B hB hB2 hkB M hM hs C hC
  refine ⟨H, fun m hm => ?_⟩
  obtain ⟨I, hI, h1c, h2c, hcard⟩ := hH m hm
  refine ⟨I, hI, h1c, fun t ht p hp hBp hpm hsq i hi hd => ?_, hcard⟩
  obtain ⟨j, _, hc⟩ := h2c t ht p hp hBp hpm hsq i hi hd
  exact h1 p _ j hc

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R1
