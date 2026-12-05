import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1
import Mathlib

/-!
If y ^ 2 = 4 * n! + 1 then y = 2 a + 1 and n! = a * (a + 1), a factorisation with spread 1,
so f n = 1. Arbitrarily large such n make the set infinite.
-/

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, y, hy⟩ := h (N + 1)
  refine ⟨n, ?_, by omega⟩
  have hodd : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · exfalso
      have h2 : y ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
      omega
    · exact h1
  obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a + 1 := ⟨y / 2, by omega⟩
  have hprod : a * (a + 1) = n.factorial := by nlinarith [hy]
  have hmem : (1 : ℕ) ∈ {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n.factorial} := by
    refine ⟨le_rfl, a, {a, a + 1}, ?_, by simp, by simp, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.prod_pair (by omega)]
      exact hprod
  show Erdos393.f n = 1
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ fun m hm => hm.1)
