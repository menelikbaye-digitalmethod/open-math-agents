import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-! Cancel the unitary-perfect cores 60 and 87360 in the balance. The residual
odd numerator has a prime divisor whose multiplicative order controls the stripped index. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2

/-- Bound the least prime divisor of the residual dyadic numerator after cancelling the core 60. -/
def H1 : Prop := ∃ B : ℕ, ∀ t z e V : ℕ, ∀ Q : Finset ℕ,
    1 < t → Odd t → ¬ 3 ∣ t → z.Prime → (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    0 < e → e % 32 = 0 → (2 * t) % 20 ≠ 10 → (2 * t) % 28 ≠ 14 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5} : Finset ℕ)) →
    4 ^ t + 1 = 5 * V → ¬ z ∣ V →
    V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q →
    V.minFac ≤ B

/-- Bound the least prime divisor of the residual dyadic numerator after cancelling the core 87360. -/
def H2 : Prop := ∃ B : ℕ, ∀ t z e V : ℕ, ∀ Q : Finset ℕ,
    1 < t → Odd t → ¬ 3 ∣ t → z.Prime → (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    0 < e → e % 32 = 0 → (6 * t) % 20 ≠ 10 → (6 * t) % 28 ≠ 14 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5, 7, 13} : Finset ℕ)) →
    64 ^ t + 1 = 65 * V → ¬ z ∣ V →
    V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1) = 64 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q →
    V.minFac ≤ B



/-- A prime divisor of a signed odd power gives an index divisor bounded by the prime. -/
theorem signedIndex {x t q : ℕ} (hq : q.Prime) (ht : Odd t)
    (hd : q ∣ x ^ t + 1) (hb : ¬ q ∣ x + 1) : t.minFac ≤ q - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hcast : (x : ZMod q) ^ t + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x ^ t + 1) q).2 hd
  have hpow : (-(x : ZMod q)) ^ t = 1 := by rw [ht.neg_pow]; linear_combination -hcast
  have hne : -(x : ZMod q) ≠ 0 := by
    intro h
    have hpos := ht.pos
    simpa [h, zero_pow hpos.ne'] using hpow
  have hnot : -(x : ZMod q) ≠ 1 := by
    intro h
    apply hb
    apply (ZMod.natCast_eq_zero_iff (x + 1) q).1
    push_cast
    linear_combination -h
  have h1 := orderOf_dvd_of_pow_eq_one hpow
  have h2 := ZMod.orderOf_dvd_card_sub_one hne
  have hpos := Nat.pos_of_dvd_of_pos h2 (by have := hq.two_le; omega)
  have hn : orderOf (-(x : ZMod q)) ≠ 1 := fun h => hnot (orderOf_eq_one_iff.mp h)
  exact (Nat.minFac_le_of_dvd (by omega) h1).trans (Nat.le_of_dvd (by have := hq.two_le; omega) h2)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_index_sieve odd_half_divisor)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by

  classical
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 823 (max B C), ?_⟩
  intro n h z hz hl hS he h20 h28 hm
  let a := padicValNat 2 n
  change a % 4 = 2 at hm
  change a % 20 ≠ 10 at h20
  change a % 28 ≠ 14 at h28
  change (if 3 ∣ a / 2 then a / 2 / 3 else a / 2).minFac ≤ _
  have hz23 : 23 ≤ z ∧ z < 823 := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    · omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hep := hz.factorization_pos_of_dvd h.2.ne' hzn
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+z^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*z^e*(∏ q ∈ P,q) at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have hK : ∀ q : ℕ, q.Prime → q ∣ z ^ e → q ∈ ({z} : Finset ℕ) := fun q hq hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨nextP, seedP, _, _, sq, _⟩ := facts hP hK E
  obtain ⟨h3,h5,_⟩ := setup5 hP hz (by omega) E hm
  have h9 := odd_index_sieve hP hz hl E hm (d := 9) (by decide)
  by_cases ha : a ≤ 6
  · have : a = 2 ∨ a = 6 := by omega
    rcases this with hh | hh <;> rw [hh] <;> norm_num
  by_cases hdiv : 3 ∣ a / 2
  · rw [if_pos hdiv]
    let t := a / 2 / 3
    change t.minFac ≤ _
    have hat : a = 6 * t := by dsimp [t]; omega
    have ht : 1 < t := by omega
    have ho : Odd t := Nat.odd_iff.mpr (by omega)
    have ht3 : ¬ 3 ∣ t := by dsimp [t]; omega
    have hpow : 2 ^ a = 64 ^ t := by rw [hat, pow_mul]; rfl
    have hpow' : 2 ^ (a+1) = 128 * 64 ^ (t-1) := by
      rw [pow_succ, hpow, show t = t - 1 + 1 from by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    have hseed : 65 ∣ 2^a+1 := by
      rw [hpow]
      simpa using ho.nat_add_dvd_pow_add_pow (64 : ℕ) 1
    obtain ⟨V,hV⟩ := hseed
    have hV' : 64^t+1 = 65*V := by rwa [← hpow]
    have hlarge : 64 < 64^t := by
      simpa using (Nat.pow_lt_pow_right (by decide : 1 < 64) ht)
    have hVp : V ≠ 1 := by omega
    have htransfer : ∀ q : ℕ, q.Prime → q ∣ V → t.minFac ≤ q-1 := by
      intro q hq hqV
      have hd : q ∣ 2^a+1 := hV ▸ dvd_mul_of_dvd_right hqV _
      apply signedIndex (x := 64) hq ho (hpow ▸ hd)
      intro hd0
      have hcases : q = 5 ∨ q = 13 := by
        have hd65 : q ∣ 5*13 := hd0
        rcases hq.dvd_mul.mp hd65 with hh | hh
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)
      exact sq q hq (by omega) (by simp only [Finset.mem_singleton]; omega)
        (hV ▸ Nat.mul_dvd_mul hd0 hqV)
    by_cases hzV : z ∣ V
    · have := htransfer z hz hzV
      omega
    have h13 : 13 ∈ P := seedP 13 (by decide) (by decide) (by simp; omega)
        (hV ▸ dvd_mul_of_dvd_left (by decide : 13 ∣ 65) _)
    have h7 : 7 ∈ P := nextP 7 (by decide) (by decide) (by simp; omega) 13 h13 (by decide)
    let S : Finset ℕ := {3, 5, 7, 13}
    have hsub : S ⊆ P := by
      intro q hq
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    let Q := P \ S
    have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ S := by
      intro q hq
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hq
      exact ⟨(hP q hp).1, (hP q hp).2, fun hh => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr hh), hn⟩
    have e1 := Finset.prod_sdiff (f := fun q : ℕ => q+1) hsub
    have e2 := Finset.prod_sdiff (f := fun q : ℕ => q) hsub
    rw [← e1, ← e2,hV,hpow'] at E
    have s1 : (∏ q ∈ S, (q+1)) = 2688 := by decide
    have s2 : (∏ q ∈ S, q) = 1365 := by decide
    rw [s1,s2] at E
    have bal : V*(1+z^e)*(∏ q ∈ Q,(q+1)) = 64^(t-1)*z^e*(∏ q ∈ Q,q) := by
      dsimp only [Q]
      nlinarith only [E]
    have hb := hC t z e V Q ht ho ht3 hz hl hep he (hat ▸ h20) (hat ▸ h28) hQ hV' hzV bal
    have := htransfer V.minFac (Nat.minFac_prime hVp) (Nat.minFac_dvd _)
    omega
  · rw [if_neg hdiv]
    let t := a / 2
    change t.minFac ≤ _
    have hat : a = 2 * t := by dsimp [t]; omega
    have ht : 1 < t := by omega
    have ho : Odd t := Nat.odd_iff.mpr (by omega)
    have ht3 : ¬ 3 ∣ t := by dsimp [t]; omega
    have hpow : 2 ^ a = 4 ^ t := by rw [hat, pow_mul]; rfl
    have hpow' : 2 ^ (a+1) = 8 * 4 ^ (t-1) := by
      rw [pow_succ, hpow, show t = t - 1 + 1 from by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    have hseed : 5 ∣ 2^a+1 := by
      rw [hpow]
      simpa using ho.nat_add_dvd_pow_add_pow (4 : ℕ) 1
    obtain ⟨V,hV⟩ := hseed
    have hV' : 4^t+1 = 5*V := by rwa [← hpow]
    have hlarge : 4 < 4^t := by
      simpa using (Nat.pow_lt_pow_right (by decide : 1 < 4) ht)
    have hVp : V ≠ 1 := by omega
    have htransfer : ∀ q : ℕ, q.Prime → q ∣ V → t.minFac ≤ q-1 := by
      intro q hq hqV
      have hd : q ∣ 2^a+1 := hV ▸ dvd_mul_of_dvd_right hqV _
      apply signedIndex (x := 4) hq ho (hpow ▸ hd)
      intro hd0
      have hcases : q = 5 := by
        exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd0
      exact sq q hq (by omega) (by simp only [Finset.mem_singleton]; omega)
        (hV ▸ Nat.mul_dvd_mul hd0 hqV)
    by_cases hzV : z ∣ V
    · have := htransfer z hz hzV
      omega
    let S : Finset ℕ := {3, 5}
    have hsub : S ⊆ P := by
      intro q hq
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    let Q := P \ S
    have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ S := by
      intro q hq
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hq
      exact ⟨(hP q hp).1, (hP q hp).2, fun hh => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr hh), hn⟩
    have e1 := Finset.prod_sdiff (f := fun q : ℕ => q+1) hsub
    have e2 := Finset.prod_sdiff (f := fun q : ℕ => q) hsub
    rw [← e1, ← e2,hV,hpow'] at E
    have s1 : (∏ q ∈ S, (q+1)) = 24 := by decide
    have s2 : (∏ q ∈ S, q) = 15 := by decide
    rw [s1,s2] at E
    have bal : V*(1+z^e)*(∏ q ∈ Q,(q+1)) = 4^(t-1)*z^e*(∏ q ∈ Q,q) := by
      dsimp only [Q]
      nlinarith only [E]
    have hb := hB t z e V Q ht ho ht3 hz hl hep he (hat ▸ h20) (hat ▸ h28) hQ hV' hzV bal
    have := htransfer V.minFac (Nat.minFac_prime hVp) (Nat.minFac_dvd _)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2
