import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H4.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H4.R2.H1.R1.H2
-- Credit: @carlgauss221

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1_H2_R2

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)

/-- In either complete core 3 and 5 are forced, and the two cores are incompatible. -/
theorem complete_cores_disjoint {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hm : padicValNat 2 n % 4 = 2)
    (hCore : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) (h3391 : 3391 ∣ n) :
    (3 : ℕ) ∣ n ∧ (5 : ℕ) ∣ n ∧ ¬ ((6781 : ℕ) ∣ n ∧ (8191 : ℕ) ∣ n) := by
  classical
  have hn : n ≠ 0 := h.2.ne'
  obtain ⟨hzD, hsimple⟩ := simple_of_unique_repeated hn hS
  have hz : Nat.Prime 53 := by norm_num
  have hzM : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzD, hn⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({53} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one h hzM (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP hz (by decide) E hm
  have to_dvd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have to_mem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  refine ⟨to_dvd h3P, to_dvd h5P, ?_⟩
  rintro ⟨h6781, h8191⟩
  let T : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 8191}
  have hTP : T ⊆ P := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact to_mem (by norm_num) (by decide) (by decide) (hCore 7 (by decide))
    · exact to_mem (by norm_num) (by decide) (by decide) (hCore 13 (by decide))
    · exact to_mem (by norm_num) (by decide) (by decide) (hCore 127 (by decide))
    · exact to_mem (by norm_num) (by decide) (by decide) (hCore 211 (by decide))
    · exact to_mem (by norm_num) (by decide) (by decide) (hCore 421 (by decide))
    · exact to_mem (by norm_num) (by decide) (by decide) h3391
    · exact to_mem (by norm_num) (by decide) (by decide) h6781
    · exact to_mem (by norm_num) (by decide) (by decide) h8191
  have hTwo : (2 : ℚ) ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ)) := by
    norm_num [T, Finset.prod_insert, Finset.prod_singleton]
  exact lower_kill hP hz E hTP hTwo

/-- The complete core containing 6781, with its forced divisors 3 and 5. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    21 < padicValNat 2 n →
    (∀ p ∈ ({3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567} : Finset ℕ), p ∣ n) →
    ¬ 8191 ∣ n → padicValNat 2 n ≤ A

/-- The complete core containing 8191, with its forced divisors 3 and 5. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    21 < padicValNat 2 n →
    (∀ p ∈ ({3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567} : Finset ℕ), p ∣ n) →
    ¬ 6781 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 21 (max A B), fun n h hS he h20 h28 hm hCore h3391 hCs => ?_⟩
  by_cases hSmall : padicValNat 2 n ≤ 21
  · exact hSmall.trans (le_max_left _ _)
  have hLarge := Nat.lt_of_not_ge hSmall
  obtain ⟨h3, h5, hDisj⟩ := complete_cores_disjoint h hS hm hCore h3391
  obtain ⟨C, hC, hDiv⟩ := hCs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · have h6781 := hDiv 6781 (by decide)
    have h8191 : ¬ (8191 : ℕ) ∣ n := fun h8191 => hDisj ⟨h6781, h8191⟩
    have hEnlarged : ∀ p ∈ ({3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567} : Finset ℕ), p ∣ n := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h3
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h5
      · exact hDiv p hp
    exact (hA n h hS he h20 h28 hm hLarge hEnlarged h8191).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h8191 := hDiv 8191 (by decide)
    have h6781 : ¬ (6781 : ℕ) ∣ n := fun h6781 => hDisj ⟨h6781, h8191⟩
    have hEnlarged : ∀ p ∈ ({3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567} : Finset ℕ), p ∣ n := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h3
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h5
      · exact hDiv p hp
    exact (hB n h hS he h20 h28 hm hLarge hEnlarged h6781).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1_H2_R2
