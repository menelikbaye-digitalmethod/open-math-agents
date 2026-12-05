import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3
import Mathlib

-- Credit (first proof): @IgorReszczynski
-- p^m ∣ n + 1 gives n % p^m + 1 = p^m, so for j ≤ a the base-p digit j - 1 of n is p - 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3.H2 := by
  intro p L n hp hn hdvd
  have hm m (h : p ^ m ∣ n + 1) : n % p ^ m + 1 = p ^ m :=
    le_antisymm (Nat.mod_lt _ (pow_pos hp.pos m)) (Nat.le_of_dvd (Nat.succ_pos _)
      ((Nat.dvd_add_right (dvd_mul_right _ (n / p ^ m))).1 (by rw [← add_assoc, Nat.div_add_mod]; exact h)))
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hd := (pow_dvd_pow p hj.2).trans hdvd
    have h1 := hm _ hd
    have h2 := hm i ((pow_dvd_pow p i.le_succ).trans hd)
    have h3 : n % p ^ (i + 1) = _ := pow_succ p i ▸ Nat.mod_mul
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i)
      (show p ^ i * p = p ^ i * (n / p ^ i % p + 1) by rw [mul_add, mul_one, ← pow_succ]; omega)
    have := Nat.pow_lt_pow_succ (n := i) hp.one_lt
    have := Nat.le_log_of_pow_le hp.one_lt (show p ^ i ≤ n by have := n.mod_le (p ^ (i + 1)); omega)
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
    have := hp.two_le
    omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
