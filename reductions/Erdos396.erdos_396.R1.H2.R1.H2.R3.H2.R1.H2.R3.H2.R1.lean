import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Carries from upper-half digits (`R1.H2.R1.H2.R3.H2.R1.H2.R3.H2.R1`)

The step asks, for arbitrarily large digit scales `d`, for a positive upper density of
endpoints `n` such that each prime `p` with `N < p ^ d` dividing one of the 18 terms `n - i`
gives a carry in `n + n` at some base-`p` place `j ≥ 1`: `p ^ j ≤ 2 (n % p ^ j)`.

`H1` produces such a carry from a digit: if the base-`p` digit of `n` in position `r`,
`n / p ^ r % p`, is in the upper half, `p ≤ 2 (n / p ^ r % p)`, then
`p ^ (r + 1) ≤ 2 (n % p ^ (r + 1))`.

`H2` is the step with the carry condition replaced by the existence of an upper-half digit
`n / p ^ r % p`. By `H1` (with `j = r + 1`) every endpoint counted by `H2` is counted by the
step, so `H2` gives the step. (A carry always comes from some upper-half digit, so the two
conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1

open Finset
open scoped Classical

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the carry condition written as an upper-half digit of `n`. -/
def H2 : Prop :=
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
        ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3.H2 := by
  intro h1 h2 d₀
  obtain ⟨d, hd, h⟩ := h2 d₀
  refine ⟨d, hd, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left d (card_le_card ?_))⟩
  intro n hn
  rw [mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, fun p hp hNp i hi hdv => ?_⟩
  obtain ⟨r, hr⟩ := hn.2.2 p hp hNp i hi hdv
  exact ⟨r + 1, by omega, h1 p n r hr⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1
