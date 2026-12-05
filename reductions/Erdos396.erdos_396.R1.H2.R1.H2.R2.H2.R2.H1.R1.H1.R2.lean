import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1
import Mathlib

/-!
# Kummer test of the cofactor as a carry test (`R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R2`)

The step asks for a positive upper density of centres `m` such that, at every site `t` of the window whose greatest prime factor `p > 17` satisfies `N < p ^ k`, the prime `p` divides the central binomial coefficient of the cofactor `t / p`.

`H1` is the carry direction of Kummer theorem: if `v + v` has a carry at base-`p` place
`j ≥ 1`, that is `p ^ j ≤ 2 (v % p ^ j)`, then `p` divides `v.centralBinom`.

`H2` is the step with that divisibility written as a carry of `t / p + t / p` at some place `j ≥ 1`. By `H1` every centre counted by `H2` is counted by the step. (By Kummer theorem the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R2

open Finset

/-- A carry in `v + v` at a base-`p` place `j ≥ 1` makes `p` divide `v.centralBinom`. -/
def H1 : Prop :=
  ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  by
  classical
  exact ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((t/p) % p ^ j))).card

-- The second test is a relative density bound for ordered pairs of
-- distinct prime factors. Its smaller prime is at most the square root
-- of the site. Both tests use the central binomial of the cofactor.

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1.H1 := by
  classical
  rintro h1 ⟨C, h⟩
  refine ⟨C, fun k hk L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h k hk L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, fun t ht p hp hd h17 hNp hmax => ?_⟩
  obtain ⟨j, hj, hc⟩ := hm.2.2 t ht p hp hd h17 hNp hmax
  exact h1 p _ j hp hj hc

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R2
