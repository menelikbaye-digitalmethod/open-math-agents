import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Locating a prime in the falling factorial (`R1.H2.R1.H2.R2.H2.R1.H2.R3`)

The step asks for a positive upper density of `m ≥ 9` such that for `n ∈ {m, m + 9}` every prime
`p > 17` with `2 n < p ^ 3` dividing the falling factorial `n (n - 1) ⋯ (n - 8)` gives a carry
`p ^ 2 ≤ 2 (n % p ^ 2)`.

`H1` locates the prime: a prime dividing the falling factorial `n.descFactorial (k + 1)` divides
one of its factors `n - i` with `i ≤ k`.

`H2` is the step with the hypothesis that `p` divides the falling factorial replaced by the
hypothesis that `p` divides one of its factors.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3



/-- A prime dividing a falling factorial divides one of its factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i

/-- The step with the divisibility condition stated factor by factor. -/
def H2 : Prop :=
  by
    classical
    exact ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L, N < C * ((Finset.range N).filter
      (fun m => 9 ≤ m ∧ ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
            ∀ i ≤ 8, p ∣ n - i → p^2 ≤ 2*(n % p^2))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := hC L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (Finset.card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, fun n hn p hp h17 h3 hd => ?_⟩
  obtain ⟨i, hi, hpi⟩ := h1 n 8 p hp hd
  exact hm.2.2 n hn p hp h17 h3 i hi hpi

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3
