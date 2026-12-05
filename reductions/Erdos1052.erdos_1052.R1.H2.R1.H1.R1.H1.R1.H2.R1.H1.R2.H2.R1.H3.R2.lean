import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-! Reduce the 128-divisible exponent case using the prime suppliers from the
unitary-divisor product. The two finite-prime statements require no residue
sieve and are independent. Original balance and source-uniqueness lemmas
are due to contributors to the imported reductions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 64 ≤ padicValNat 2 n → 11 ∣ n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 64 ≤ padicValNat 2 n → (19 ∣ n ∨ 29 ∣ n ∨ 79 ∣ n)

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    128 ∣ padicValNat 2 n → 11 ∣ n →
    (∃ q ∈ ({19,29,79} : Finset ℕ), q ∣ n ∧ (∀ r : ℕ, r.Prime → r ∣ n → 5 ∣ r+1 → r=q)
      ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem identify_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (sources : 19 ∣ n ∨ 29 ∣ n ∨ 79 ∣ n) :
    ∃ q ∈ ({19,29,79} : Finset ℕ), q ∣ n ∧ (∀ r : ℕ, r.Prime → r ∣ n → 5 ∣ r+1 → r=q)
      ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he, ha] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have put {r : ℕ} (hr : r.Prime) (hd : r ∣ n) (hf : 5 ∣ r+1) : r ∈ P := by
    have h2 : r ≠ 2 := by rintro rfl; norm_num at hf
    have h3 : r ≠ 3 := by rintro rfl; norm_num at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hr,hd,hn0⟩⟩,
      by simpa using h3⟩
  obtain ⟨_, _, unique, disjoint, _, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 11) (by decide)) E
  have make (q : ℕ) (hset : q ∈ ({19,29,79} : Finset ℕ)) (hq : q.Prime) (hd : q ∣ n)
      (hf : 5 ∣ q+1) : ∃ q ∈ ({19,29,79} : Finset ℕ), q ∣ n ∧
      (∀ r : ℕ, r.Prime → r ∣ n → 5 ∣ r+1 → r=q) ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hqP := put hq hd hf
    refine ⟨q, hset, hd, ?_, ?_⟩
    · intro r hr hdr hfr
      exact unique 5 (by decide) (by decide) (by decide) r (put hr hdr hfr) q hqP hfr hf
    · intro hroot
      exact disjoint 5 (by decide) (by decide) (by decide) hroot q hqP hf
  rcases sources with h19 | h29 | h79
  · exact make 19 (by decide) (by decide) h19 (by decide)
  · exact make 29 (by decide) (by decide) h29 (by decide)
  · exact make 79 (by decide) (by decide) h79 (by decide)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H3 := by
  rintro h11 hprime ⟨A, bound⟩
  refine ⟨A, ?_⟩
  intro n hp hu he s1 s2 s3 h5 large s4 high
  have lower : 64 ≤ padicValNat 2 n := by omega
  have forced := h11 n hp hu he h5 lower
  have supplier := identify_supplier hp hu he (hprime n hp hu he h5 lower)
  exact bound n hp hu he s1 s2 s3 h5 large s4 high forced supplier

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2
