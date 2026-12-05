import OMAReductions.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1
import Mathlib

-- Step Erdos218.erdos_218.variants.infinite_equal_prime_gap.R1.H1: hypothesis H1 of reduction Erdos218.erdos_218.variants.infinite_equal_prime_gap.R1
-- Credit: @ehsanmok

namespace OMA.Erdos218H1

open Nat in
theorem next_eq {n q : ℕ} (hq : q.Prime) (hlt : nth Nat.Prime n < q)
    (hno : ∀ m, nth Nat.Prime n < m → m < q → ¬ m.Prime) :
    nth Nat.Prime (n + 1) = q := by
  have hmono := nth_strictMono infinite_setOfPred_prime
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hlt) (le_nth_of_lt_nth_succ h hq)
  · by_contra! h
    exact hno _ (hmono (Nat.lt_succ_self n)) h (nth_mem_of_infinite infinite_setOfPred_prime _)

end OMA.Erdos218H1

open Nat in
theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, d, hN, hd, hp, hq, hr, h1, h2⟩ := h (nth Nat.Prime (a + 1))
  have ep := nth_count hp
  have eq := OMA.Erdos218H1.next_eq (n := count Nat.Prime p) hq (by rw [ep]; omega) (by rwa [ep])
  have er := OMA.Erdos218H1.next_eq (n := count Nat.Prime p + 1) hr (by rw [eq]; omega) (by rwa [eq])
  refine ⟨count Nat.Prime p, ?_, ?_⟩
  · show primeGap _ = primeGap _
    simp only [primeGap, ep, eq, er]
    omega
  · rw [← ep] at hN
    exact (nth_le_nth infinite_setOfPred_prime).mp hN
