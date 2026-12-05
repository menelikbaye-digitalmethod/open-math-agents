import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H3 := by
  intro r M hr hr3 hM
  have hprime : ∀ q ∈ M, Prime q := fun q hq => (hM q hq).1.prime
  have hPdvd : ∏ q ∈ M, q ∣ 1 + r :=
    Finset.prod_primes_dvd (1 + r) hprime (fun q hq => (hM q hq).2.2)
  have hcop : Nat.Coprime (∏ q ∈ M, q) 2 :=
    Nat.Coprime.prod_left (fun q hq =>
      (Nat.coprime_primes (hM q hq).1 Nat.prime_two).2 (by have := (hM q hq).2.1; omega))
  have h2 : 2 ∣ 1 + r := by
    have hodd : Odd r := hr.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have h2P : 2 * ∏ q ∈ M, q ∣ 1 + r := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm h2 hPdvd
  have hle : 2 * ∏ q ∈ M, q ≤ 1 + r := Nat.le_of_dvd (by omega) h2P
  have hPpos : 0 < ∏ q ∈ M, q := Finset.prod_pos (fun q hq => (hM q hq).1.pos)
  refine ⟨?_, hle, ?_⟩
  · have h7 : 7 ^ M.card ≤ ∏ q ∈ M, q :=
      Finset.pow_card_le_prod M (fun q => q) 7 (fun q hq => (hM q hq).2.1)
    have hdecomp : 2 ^ (1 + r).factorization 2 * ((1 + r) / 2 ^ (1 + r).factorization 2) = 1 + r :=
      Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
    have hd : ∏ q ∈ M, q ∣ (1 + r) / 2 ^ (1 + r).factorization 2 := by
      have : ∏ q ∈ M, q ∣ 2 ^ (1 + r).factorization 2 * ((1 + r) / 2 ^ (1 + r).factorization 2) := by
        rw [hdecomp]; exact hPdvd
      exact (Nat.Coprime.pow_right _ hcop).dvd_of_dvd_mul_left this
    have hpos : 0 < (1 + r) / 2 ^ (1 + r).factorization 2 := Nat.ordCompl_pos 2 (by omega)
    exact h7.trans (Nat.le_of_dvd hpos hd)
  · intro q hq
    have hqP : q ≤ ∏ q ∈ M, q := Nat.le_of_dvd hPpos (Finset.dvd_prod_of_mem (fun q => q) hq)
    have h7 := (hM q hq).2.1
    constructor <;> omega
