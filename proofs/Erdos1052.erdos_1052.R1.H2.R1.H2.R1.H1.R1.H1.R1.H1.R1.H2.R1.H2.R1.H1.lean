import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`.

Since `19 ∣ n` and every prime in `S` is at least `128`, `19 ∉ S`, so `n.factorization 19 = 1`
and `5 ∣ 19 ^ n.factorization 19 + 1 = 20`. Meanwhile `137089 ^ 2 ∣ n` with odd exponent
`n.factorization 137089 % 2 = 1`, and `5 ∣ 137089 + 1 = 137090`, so
`5 ∣ 137089 ^ n.factorization 137089 + 1`. By `Fermat6New.square_from_two`, `5 ^ 2 ∣ n`,
forcing `5 ∈ S` and contradicting `128 ≤ 5`.
-/

namespace OMA.P_Erdos1052_47879_H1

private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_137089 : Nat.Prime 137089 := by norm_num
private lemma dvd_5_137090 : 5 ∣ 137089 ^ 1 + 1 := by norm_num
private lemma cop_25_2 : Nat.Coprime (5 ^ 2) 2 := by norm_num
private lemma ne_19_137089 : (19 : ℕ) ≠ 137089 := by norm_num
private lemma not_128_le_19 : ¬ (128 ≤ 19) := by decide
private lemma not_128_le_5 : ¬ (128 ≤ 5) := by decide

private lemma contradiction_core {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h19 : 19 ∣ n)
    (h137089sq : 137089 ^ 2 ∣ n)
    (hodd : n.factorization 137089 % 2 = 1) : False := by
  have h19notS : 19 ∉ S := fun hm => not_128_le_19 (hSmin 19 hm).1
  have h19e : n.factorization 19 = 1 := by
    have hpos : 0 < n.factorization 19 := prime_19.factorization_pos_of_dvd hn.2.ne' h19
    by_contra hne
    have h2le : 2 ≤ n.factorization 19 := by omega
    have hsq : 19 ^ 2 ∣ n := (prime_19.pow_dvd_iff_le_factorization hn.2.ne').2 h2le
    exact h19notS ((hS 19).2 ⟨prime_19, by decide, hsq⟩)
  have h137dvd : 137089 ∣ n := (dvd_pow_self 137089 (by decide : 2 ≠ 0)).trans h137089sq
  have h5sq : 5 ^ 2 ∣ n := Fermat6New.square_from_two hn prime_19 prime_137089 h19
    h137dvd ne_19_137089 cop_25_2
    (by rw [h19e]; norm_num)
    (Fermat6New.residue_dvd (d := 1) (by simpa using hodd) dvd_5_137090)
  have h5S : 5 ∈ S := (hS 5).2 ⟨prime_5, by decide, h5sq⟩
  exact not_128_le_5 (hSmin 5 h5S).1

end OMA.P_Erdos1052_47879_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hSmin _ _ _ _ _ h19 _ _ _ _ _ _ _ _ _ _ _ _ h137089sq hodd _
  exact False.elim (OMA.P_Erdos1052_47879_H1.contradiction_core hn hS hSmin h19 h137089sq hodd)
