import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H2.R1.H1
-- Credit: @survexman
-- Split by the seed of the top prime t = 2^k (q-1) + 1 of the ascent. In the 3-seed case
-- with odd exponent, -3 is a square mod t and t = 1 mod 4, so t = 1 mod 3 and hence q = 1 mod 3.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1

theorem two_nonsquare : ∀ w : ZMod 3, (2 : ZMod 3) ≠ w * w := by decide

theorem seed_three {t e : ℕ} (ht : t.Prime) (h4 : t % 4 = 1) (ho : e % 2 = 1)
    (hd : t ∣ 1 + 3^e) : t % 3 = 1 := by
  have := Fact.mk ht
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h0 : ((1 + 3^e : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  obtain ⟨m, rfl⟩ : ∃ m, e = 2*m+1 := ⟨e/2, by omega⟩
  have hneg3 : IsSquare (-3 : ZMod t) := ⟨3^(m+1), by linear_combination (-3 : ZMod t) * h0⟩
  have hneg1 : IsSquare (-1 : ZMod t) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have h3 : IsSquare ((3 : ℕ) : ZMod t) := by
    obtain ⟨u, hu⟩ := hneg3
    obtain ⟨y, hy⟩ := hneg1
    exact ⟨u*y, by push_cast; linear_combination (-1 : ZMod t) * hu + u*u * hy⟩
  have h := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num : (3:ℕ) ≠ 2)).mp h3
  obtain ⟨z, hz⟩ := h
  rw [← ZMod.natCast_mod t 3] at hz
  have hlt : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hcases with h | h | h
  · have h3t : 3 ∣ t := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h3t
    omega
  · exact h
  · rw [h] at hz
    have hz' : (2 : ZMod 3) = z * z := by exact_mod_cast hz
    exact absurd hz' (two_nonsquare z)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n q k : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
    800 < n.factorization 3 ∧
    n.factorization 3 % 4 ≠ 2 ∧
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) ∧
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d)) → (q ∈ n.primeFactors ∧ ¬4 ∣ q+1 ∧ ¬((q+1)/2).Prime ∧
    ∀ p ∈ n.primeFactors, ¬4 ∣ p+1 → ¬((p+1)/2).Prime → p ≤ q) → 3 < q →
    (∀ i ≤ k, (2^i * (q - 1) + 1) ∈ n.primeFactors) →
    k < q → (q % 3 = 2 → k = 0) → (2^k * (q - 1) + 1) ∣ 1 + 2^n.factorization 2 → q ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n q k : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
    800 < n.factorization 3 ∧
    n.factorization 3 % 4 ≠ 2 ∧
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) ∧
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d)) → (q ∈ n.primeFactors ∧ ¬4 ∣ q+1 ∧ ¬((q+1)/2).Prime ∧
    ∀ p ∈ n.primeFactors, ¬4 ∣ p+1 → ¬((p+1)/2).Prime → p ≤ q) → 3 < q →
    (∀ i ≤ k, (2^i * (q - 1) + 1) ∈ n.primeFactors) →
    k < q → (q % 3 = 2 → k = 0) → (2^k * (q - 1) + 1) ∣ 1 + 3^n.factorization 3 →
    (n.factorization 3 % 2 = 1 → q % 3 = 1) → q ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n q k hn hq hq3 hchain hk hk0 hseed
  rcases hseed with hs | hs
  · exact le_trans (h1 n q k hn hq hq3 hchain hk hk0 hs) (le_max_left _ _)
  · refine le_trans (h2 n q k hn hq hq3 hchain hk hk0 hs ?_) (le_max_right _ _)
    intro ho
    have hqP := Nat.prime_of_mem_primeFactors hq.1
    have htP := Nat.prime_of_mem_primeFactors (hchain k le_rfl)
    have hq4 : ¬ 4 ∣ q + 1 := hq.2.1
    have hqodd : q % 2 = 1 := by
      rcases hqP.eq_two_or_odd with h | h <;> omega
    obtain ⟨j, hj⟩ : ∃ j, q - 1 = 4 * j := ⟨(q - 1) / 4, by omega⟩
    have ht4 : (2^k * (q - 1) + 1) % 4 = 1 := by
      have : 2^k * (q - 1) = 4 * (2^k * j) := by rw [hj]; ring
      omega
    have ht3 := seed_three htP ht4 ho hs
    have hq0 : q % 3 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    by_contra hne
    have h2' : q % 3 = 2 := by omega
    have hk' := hk0 h2'
    rw [hk'] at ht3
    simp only [pow_zero, one_mul] at ht3
    have : q - 1 + 1 = q := by omega
    rw [this] at ht3
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
