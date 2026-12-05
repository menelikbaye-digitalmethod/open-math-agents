import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1

The supplier structure of the stripped 3^11 balance. A member `q` of `Q` divides the right side
`2^(m+1) * 1186569 * ∏ Q` exactly once (`1186569 = 3^5 * 19 * 257` and `q ∉ {2, 3, 19, 257}`), so
it divides `2^m+1` or some `q'+1`, and not both. If `q ∣ 2^m+1` with `m = 8 mod 16`, the order of
`2` modulo `q` divides `2m = 16 * odd` but not `m = 8 * odd`, so `16` divides it, and it divides `q - 1`.

Agent: claude-code (claude-opus-5-5) for @frabaey.
-/

namespace OMA.P_Erdos1052_z3e11_supplier

/-- If `d ∣ 16 t` and `d ∤ 8 t` then `16 ∣ d`. -/
lemma sixteen_dvd {d t : ℕ} (h1 : d ∣ 16 * t) (h2 : ¬ d ∣ 8 * t) : 16 ∣ d := by
  obtain ⟨e, he⟩ := h1
  have hodd : ¬ 2 ∣ e := by
    rintro ⟨e', rfl⟩
    exact h2 ⟨e', by linarith [he, show d * (2 * e') = 2 * (d * e') by ring]⟩
  have hcop : Nat.Coprime 16 e := by
    have : Nat.Coprime 2 e := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    simpa using Nat.Coprime.pow_left 4 this
  exact hcop.dvd_of_dvd_mul_right ⟨t, by rw [← he]⟩

/-- A prime factor of `2^m+1` with `m = 8 mod 16` is `1 mod 16`. -/
lemma one_mod_sixteen {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h8 : m % 16 = 8) (hd : q ∣ 2 ^ m + 1) :
    q % 16 = 1 := by
  have := Fact.mk hq
  have hz : ((2 : ZMod q)) ^ m + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mpr hd
    push_cast at this
    exact this
  have hm1 : (2 : ZMod q) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne h2
  obtain ⟨k, hk⟩ : ∃ k, m = 16 * k + 8 := ⟨m / 16, by omega⟩
  have hA : orderOf (2 : ZMod q) ∣ 16 * (2 * k + 1) := by
    apply orderOf_dvd_of_pow_eq_one
    have : 16 * (2 * k + 1) = m * 2 := by omega
    rw [this, pow_mul, hm1]
    norm_num
  have hB : ¬ orderOf (2 : ZMod q) ∣ 8 * (2 * k + 1) := by
    intro h
    have : (2 : ZMod q) ^ m = 1 := by
      have e : m = 8 * (2 * k + 1) := by omega
      rw [e]
      exact orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg (hm1 ▸ this)
  have h16 := sixteen_dvd hA hB
  have hF : orderOf (2 : ZMod q) ∣ q - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have := (h16.trans hF)
  have hq1 := hq.two_le
  omega

theorem step : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m Q _ h8 hQ E q hqQ
  obtain ⟨hq, hq2, hq3, hqex⟩ := hQ q hqQ
  have hq19 : q ≠ 19 := fun h => hqex (by simp [h])
  have hq257 : q ≠ 257 := fun h => hqex (by simp [h])
  have hpq : Prime q := hq.prime
  -- q does not divide the cofactor 2 ^ (m+1) * 1186569 * ∏ (Q.erase q)
  have hcof : ¬ q ∣ 2 ^ (m + 1) * 1186569 * ∏ p ∈ Q.erase q, p := by
    intro h
    rcases (hpq.dvd_or_dvd h) with h | h
    · rcases (hpq.dvd_or_dvd h) with h | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · have e : (1186569 : ℕ) = 3 ^ 5 * 19 * 257 := by norm_num
        rw [e] at h
        rcases (hpq.dvd_or_dvd h) with h | h
        · rcases (hpq.dvd_or_dvd h) with h | h
          · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h))
          · exact hq19 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
        · exact hq257 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    · obtain ⟨p, hp, hpd⟩ := (hpq.dvd_finsetProd_iff _).mp h
      obtain ⟨hpne, hpQ⟩ := Finset.mem_erase.mp hp
      exact hpne ((Nat.prime_dvd_prime_iff_eq hq (hQ p hpQ).1).mp hpd).symm
  have hsplit : ∏ p ∈ Q, p = q * ∏ p ∈ Q.erase q, p := (Finset.mul_prod_erase Q (fun p => p) hqQ).symm
  have hR : 2 ^ (m + 1) * 1186569 * ∏ p ∈ Q, p = q * (2 ^ (m + 1) * 1186569 * ∏ p ∈ Q.erase q, p) := by
    rw [hsplit]; ring
  -- q divides the left side
  have hL : q ∣ (2 ^ m + 1) * 2097152 * ∏ p ∈ Q, (p + 1) := by
    rw [E, hR]; exact dvd_mul_right _ _
  have hnot2 : ¬ q ∣ 2097152 := by
    intro h
    have e : (2097152 : ℕ) = 2 ^ 21 := by norm_num
    rw [e] at h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  refine ⟨⟨fun hd q' hq' hdq' => ?_, fun hno => ?_⟩, fun hd => one_mod_sixteen hq hq2 h8 hd⟩
  · -- q divides both 2^m+1 and q'+1: then q^2 divides the left side, but not the right side
    have hprod : q ∣ ∏ p ∈ Q, (p + 1) := hdq'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq')
    have hsq : q * q ∣ (2 ^ m + 1) * 2097152 * ∏ p ∈ Q, (p + 1) :=
      Nat.mul_dvd_mul (dvd_mul_of_dvd_left hd _) hprod
    rw [E, hR] at hsq
    exact hcof (Nat.dvd_of_mul_dvd_mul_left hq.pos hsq)
  · rcases (hpq.dvd_or_dvd hL) with h | h
    · rcases (hpq.dvd_or_dvd h) with h | h
      · exact h
      · exact absurd h hnot2
    · obtain ⟨p, hp, hpd⟩ := (hpq.dvd_finsetProd_iff _).mp h
      exact absurd hpd (hno p hp)

end OMA.P_Erdos1052_z3e11_supplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_z3e11_supplier.step
