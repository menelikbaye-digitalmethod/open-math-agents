import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1

/-! A factor of 2^488 + 1 forces a second prime whose successor is divisible by 3. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

lemma OMA.prime_factor_two_mod_three (d : ℕ) :
    d % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q % 3 = 2 := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro h
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p a, hp2⟩
    · have hp01 : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rw [Nat.mul_mod] at h
      rcases hp01 with h0 | h1
      · simp [h0] at h
      · obtain ⟨q, hq, hqa, hq2⟩ := ih (by simpa [h1] using h)
        exact ⟨q, hq, hqa.trans (dvd_mul_left a p), hq2⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro e
  refine ⟨0, ?_⟩
  intro n perfect repeated _ _ _ _ h5 _ _ _ _ _ _ _ _ _ _ _ _ _ forced
  exfalso
  let D : ℕ := 1035817877926014488587133818491976759389034764353
  have hD : D ∣ 2 ^ 488 + 1 := by dsimp only [D]; decide +kernel
  have hcop : D.Coprime 2570 := by dsimp only [D]; decide +kernel
  obtain ⟨q, hq, hqD, hmod⟩ := OMA.prime_factor_two_mod_three D (by dsimp only [D])
  have ne_of_dvd {r : ℕ} (hr : r ∣ 2570) : q ≠ r := by
    rintro rfl
    exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop hqD hr)
  have hqn := forced q hq (ne_of_dvd (by decide)) (hqD.trans hD)
  have hn : n ≠ 0 := perfect.2.ne'
  obtain ⟨h257, simple⟩ := simple_of_unique_repeated hn repeated
  have hz : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h257, hn⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect hz (by decide) simple
  obtain ⟨_, _, unique, _⟩ := facts primes (prime_dvd_prime_pow (by norm_num)) balance
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2) (hz' : p ≠ 257) :
      p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩, by simpa using hz'⟩
  have hqmem := mem hq hqn (ne_of_dvd (by decide)) (ne_of_dvd (by decide))
  have h5mem := mem (by norm_num : Nat.Prime 5) h5 (by decide) (by decide)
  have h3q : 3 ∣ q + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod]
  exact ne_of_dvd (by decide : 5 ∣ 2570)
    (unique 3 (by norm_num) (by decide) (by simp) q hqmem 5 h5mem h3q (by decide))
