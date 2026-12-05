import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2

open scoped Classical

/-- A positive proportion along arbitrarily large scales survives the sieve
that asks for a single carry for every large prime factor in the window. -/
def H1 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    2 ^ (d * t) ≤ C * ((Finset.range (2 ^ (d * t))).filter fun m =>
      ∀ j : ℕ, 0 < j → j ≤ L → ∀ p : ℕ, p.Prime → 2 * L < p →
        p ∣ m + j → ∃ s ∈ Finset.Ico 1 (Nat.log p ((m+j)+(m+j)) + 1),
          p ^ s ≤ (m+j) % p ^ s + (m+j) % p ^ s).card

/-- The single-term exceptions coming from repeated primes have density zero,
uniformly over any fixed finite window of translates. -/
def H2 : Prop :=
  ∀ L K : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    K * ((Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
        2 ≤ (m+j).factorization p ∧
        (m+j).centralBinom.factorization p < (m+j).factorization p).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2.H2 := by
  classical
  intro hcarry hexc L hL d hd T
  obtain ⟨C, hC⟩ := hcarry L hL d hd
  obtain ⟨B, hB⟩ := hexc L (2*C)
  obtain ⟨t, ht, ha⟩ := hC (max T (max B (2*C)))
  have hg : 2*C < 2^t := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := t))
  let N := 2 ^ (d*t)
  have hN : B ≤ N := by
    apply le_trans (b := d*t)
    · have : t ≤ d*t := Nat.le_mul_of_pos_left t (by omega)
      omega
    · exact (Nat.lt_two_pow_self).le
  specialize hB N hN
  let A := ((Finset.range N).filter fun m =>
      ∀ j : ℕ, 0 < j → j ≤ L → ∀ p : ℕ, p.Prime → 2 * L < p →
        p ∣ m + j → ∃ s ∈ Finset.Ico 1 (Nat.log p ((m+j)+(m+j)) + 1),
          p ^ s ≤ (m+j) % p ^ s + (m+j) % p ^ s)
  let E := ((Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
        2 ≤ (m+j).factorization p ∧
        (m+j).centralBinom.factorization p < (m+j).factorization p)
  change N ≤ C*A.card at ha
  change 2*C*E.card ≤ N at hB
  refine ⟨t, by omega, lt_of_lt_of_le ?_ (Finset.card_le_card (s := A \ E) ?_)⟩
  · have hadd := Finset.card_sdiff_add_card_inter A E
    have hinter : (A ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    have hsize : A.card ≤ (A \ E).card + E.card := by omega
    have hmul := Nat.mul_le_mul_left C hsize
    rw [Nat.mul_add] at hmul
    have hpow : N = 2^((d-1)*t) * 2^t := by
      dsimp [N]
      rw [← pow_add, ← Nat.succ_mul]
      congr 2 <;> omega
    by_contra! h
    have hle := Nat.mul_le_mul_left C h
    have hlt := Nat.mul_lt_mul_of_pos_left hg (by positivity : 0 < 2^((d-1)*t))
    nlinarith
  · intro m hm
    obtain ⟨hmA, hmE⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hmN, hsingle⟩ := Finset.mem_filter.mp hmA
    refine Finset.mem_filter.mpr ⟨hmN, ?_⟩
    intro j hj hjL p hp hpL
    by_contra! hbad
    have hn : m+j ≠ 0 := by omega
    have hpos : 0 < (m+j).factorization p := by omega
    have hdvd := (hp.pow_dvd_iff_le_factorization hn).2 hpos
    rw [pow_one] at hdvd
    obtain ⟨s, hs, hc⟩ := hsingle j hj hjL p hp hpL hdvd
    have hone : 0 < (m+j).centralBinom.factorization p := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
        Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p ((m+j)+(m+j))))]
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hc⟩⟩
    exact hmE (Finset.mem_filter.mpr ⟨hmN, j, hj, hjL, p, hp, hpL, by omega, hbad⟩)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2
