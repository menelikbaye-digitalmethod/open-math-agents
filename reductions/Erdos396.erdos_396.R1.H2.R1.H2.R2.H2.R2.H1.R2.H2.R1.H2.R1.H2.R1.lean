import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Window carries from digits (`R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R1.H2.R1.H2.R1`)

The step asks for a positive upper density of centres `m` such that every large prime `p` with `N < p ^ k` dividing a term `t` of the window gives a carry of `t + t`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step asking for an upper-half digit of `t` instead of a carry. By `H1` (with `j = r + 1`) every centre counted by `H2` is counted by the step. (A carry always comes from some upper-half digit, so the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 4 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
        N < p ^ k → p ∣ t → ∃ r : ℕ, p ≤ 2 * (t / p ^ r % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC, h⟩ := h2
  refine ⟨C, hC, fun k hk L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h k hk L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, hm.2.2.1, fun t ht p hp hCp hNp hd => ?_⟩
  obtain ⟨r, hr⟩ := hm.2.2.2 t ht p hp hCp hNp hd
  exact ⟨r + 1, by omega, h1 p _ r hr⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1
