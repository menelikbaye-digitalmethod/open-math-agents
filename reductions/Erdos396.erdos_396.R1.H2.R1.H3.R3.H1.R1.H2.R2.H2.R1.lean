import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2
import Mathlib

/-!
# Bounded carries from digits (`R1.H2.R1.H3.R3.H1.R1.H2.R2.H2.R1`)

The step asks for many `a < b ^ J` such that every prime `p > b` dividing a block term `a + i + 1` gives a carry of `(a + i + 1) + (a + i + 1)` at some place `s ∈ [1, J + 1]`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step asking for an upper-half digit in a position `r ≤ J` instead of a carry at a place `s ≤ J + 1`. By `H1` (with `s = r + 1`) every `a` counted by `H2` is counted by the step. (A carry always comes from some upper-half digit, so the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2_H2_R1

open Finset
open scoped Classical BigOperators

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∀ J₀ : ℕ, ∃ J ≥ J₀, 0 < J ∧ ∀ B : ℕ, ∃ b ≥ B,
      (k+4)*b^J ≤ 2^(J/2)*((range (b^J)).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ,
          p.Prime → b < p → p ∣ a+i+1 → ∃ r : ℕ, r ≤ J ∧ p ≤ 2*((a+i+1) / p^r % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2 k hk hex J₀
  obtain ⟨J, hJ, hJ0, h⟩ := h2 k hk hex J₀
  refine ⟨J, hJ, hJ0, fun B => ?_⟩
  obtain ⟨b, hb, hle⟩ := h B
  refine ⟨b, hb, hle.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, fun i hi p hp hbp hd => ?_⟩
  obtain ⟨r, hr, hdig⟩ := ha.2 i hi p hp hbp hd
  exact ⟨r + 1, by omega, by omega, h1 p _ r hdig⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2_H2_R1
