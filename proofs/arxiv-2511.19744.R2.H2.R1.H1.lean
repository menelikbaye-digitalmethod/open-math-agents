import OMAReductions.R_arxiv_2511_19744_R2_H2_R1

-- Step arxiv-2511.19744.R2.H2.R1.H1: hypothesis H1 of reduction arxiv-2511.19744.R2.H2.R1
-- Credit: @josusanmartin
-- Some prime of 7, 13, 29, 43, 53, 79, 157, 547, 1093 does not divide n; the first such q in this order has q - 1 dividing 4 times a product of earlier primes dividing n, and q does not divide 4n, so q is a Toda prime other than 5.

open OMA.S_arxiv_2511_19744

lemma oma_toda (n q d : ℕ) (hq : q.Prime) (hodd : Odd q) (hq4 : ¬ q ∣ 4) (hqn : ¬ q ∣ n)
    (hd : d ∣ n) (hdq : q - 1 ∣ 4 * d) : IsTodaPrime n q := by
  have h1 : q - 1 ∣ 4 * n := dvd_trans hdq (Nat.mul_dvd_mul_left 4 hd)
  refine ⟨hq, hodd, h1, ?_⟩
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hdiv
  have h2 : q ∣ 4 * n := dvd_trans hdiv (Nat.div_dvd_of_dvd h1)
  rcases (Nat.Prime.dvd_mul hq).mp h2 with h | h
  · exact hq4 h
  · exact hqn h

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H2_R1.H1 := by
  intro n _ _ h3 _ _ hN
  by_cases h7 : 7 ∣ n
  swap
  · exact ⟨7, by norm_num, oma_toda n 7 3 (by norm_num) (by decide) (by norm_num) h7 h3 (by norm_num)⟩
  by_cases h13 : 13 ∣ n
  swap
  · exact ⟨13, by norm_num, oma_toda n 13 3 (by norm_num) (by decide) (by norm_num) h13 h3 (by norm_num)⟩
  have h21 : 3 * 7 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h7
  have h39 : 3 * 13 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h13
  have h273 : 3 * 7 * 13 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h21 h13
  by_cases h29 : 29 ∣ n
  swap
  · exact ⟨29, by norm_num, oma_toda n 29 7 (by norm_num) (by decide) (by norm_num) h29 h7 (by norm_num)⟩
  by_cases h43 : 43 ∣ n
  swap
  · exact ⟨43, by norm_num, oma_toda n 43 (3 * 7) (by norm_num) (by decide) (by norm_num) h43 h21 (by norm_num)⟩
  by_cases h53 : 53 ∣ n
  swap
  · exact ⟨53, by norm_num, oma_toda n 53 13 (by norm_num) (by decide) (by norm_num) h53 h13 (by norm_num)⟩
  by_cases h79 : 79 ∣ n
  swap
  · exact ⟨79, by norm_num, oma_toda n 79 (3 * 13) (by norm_num) (by decide) (by norm_num) h79 h39 (by norm_num)⟩
  by_cases h157 : 157 ∣ n
  swap
  · exact ⟨157, by norm_num, oma_toda n 157 (3 * 13) (by norm_num) (by decide) (by norm_num) h157 h39 (by norm_num)⟩
  by_cases h547 : 547 ∣ n
  swap
  · exact ⟨547, by norm_num, oma_toda n 547 (3 * 7 * 13) (by norm_num) (by decide) (by norm_num) h547 h273 (by norm_num)⟩
  by_cases h1093 : 1093 ∣ n
  swap
  · exact ⟨1093, by norm_num, oma_toda n 1093 (3 * 7 * 13) (by norm_num) (by decide) (by norm_num) h1093 h273 (by norm_num)⟩
  exfalso
  apply hN
  have a1 : 3 * 7 * 13 * 29 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h273 h29
  have a2 : 3 * 7 * 13 * 29 * 43 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a1 h43
  have a3 : 3 * 7 * 13 * 29 * 43 * 53 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a2 h53
  have a4 : 3 * 7 * 13 * 29 * 43 * 53 * 79 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a3 h79
  have a5 : 3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a4 h157
  have a6 : 3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a5 h547
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a6 h1093
