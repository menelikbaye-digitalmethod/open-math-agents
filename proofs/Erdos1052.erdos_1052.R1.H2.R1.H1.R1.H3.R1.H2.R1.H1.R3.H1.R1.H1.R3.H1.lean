import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R3

open Finset

lemma proper_eq (n : ℕ) (hn : n ≠ 0) : Erdos1052.properUnitaryDivisors n =
    (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, ⟨h3, hn⟩, h4⟩
  · rintro ⟨hne, ⟨h3, -⟩, h4⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.pos_of_ne_zero hn),
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3) hne⟩, h3, h4⟩

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R3.H1 := by
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  refine ⟨hpos, ?_⟩
  have hmem : n ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
    rw [mem_filter, Nat.mem_divisors, Nat.div_self hpos]
    exact ⟨⟨dvd_rfl, hpos.ne'⟩, Nat.coprime_one_right n⟩
  have h := add_sum_erase (n.divisors.filter (fun d => d.Coprime (n / d)))
    (fun d : ℕ => d) hmem
  rw [← proper_eq n hpos.ne'] at h
  rw [← h, hsum]
  ring
