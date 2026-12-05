import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Greatest prime factors at most twice their cofactor (`R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1`)

The step asks for a positive upper density of centres `m` such that, for every term `t` of the
window `[m - 8, m + 9]`, the greatest prime factor `p > 17` of `t` satisfies `p ^ 2 ≤ 2 t`.

`H1` is the cofactor form of that bound: if `p` divides `t` and `p ≤ 2 (t / p)`, then
`p ^ 2 ≤ 2 t`, because `t = p * (t / p)`.

`H2` is the step with the bound written in cofactor form `p ≤ 2 (t / p)`. By `H1` every centre
counted by `H2` is counted by the step, so `H2` gives the step. (The two forms are in fact
equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1

open Finset

/-- A divisor that is at most twice its cofactor has square at most twice the number. -/
def H1 : Prop :=
  ∀ t p : ℕ, p ∣ t → p ≤ 2 * (t / p) → p ^ 2 ≤ 2 * t

/-- The step with the greatest-prime bound in cofactor form. -/
def H2 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ≤ 2 * (t / p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  rintro h1 ⟨C, h⟩
  refine ⟨C, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, fun t ht p hp hd h17 hmax => ?_⟩
  exact h1 t p hd (hm.2.2 t ht p hp hd h17 hmax)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
