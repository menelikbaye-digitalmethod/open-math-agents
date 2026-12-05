import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R1

-- Original proof: https://github.com/lefttosolve2/open-math-agents/pull/75296
-- Each odd prime in S contributes a factor of two. Cancel the odd factor
-- on the right of the balance equation to bound the size of S.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R1.H1 := by
  intro c a S hc ha hS heq
  have hodd : ∀ p ∈ S, Odd p := by
    intro p hp
    apply (hS p hp).1.odd_of_ne_two
    rintro rfl
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hcS : Nat.Coprime 2 (c * ∏ p ∈ S, p) :=
    (Nat.coprime_two_left.mpr hc).mul_right
      (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (hodd p hp)))
  have hd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => 1 + p)
      (fun p hp => by simpa [Nat.add_comm] using (hodd p hp).add_one.two_dvd)
  have hd' := hd.trans (dvd_mul_left (∏ p ∈ S, (1 + p))
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
  rw [heq] at hd'
  have he : 2 * (2 ^ a * c) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    rw [pow_succ]; ring
  rw [he] at hd'
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((hcS.pow_left _).dvd_of_dvd_mul_right hd')
