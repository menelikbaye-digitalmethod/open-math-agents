import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1
-- Credit: @muhuuh

/-!
Extends the sieve on c = n.factorization 11 / 2 from the primes below 29 to 28 more primes
below 400, and splits the branch by whether c is prime.

Sieve. Let k be one of the listed primes and suppose k ∣ c. As c is odd, 1 + 11^(2k) divides
1 + 11^b (b = n.factorization 11). Each k comes with a certified prime q ∣ 1 + 11^(2k),
q ∉ {2, 5, 11}. Then q is a simple prime of n (a seed of the factor 1 + 11^b), and one of:
* q = 2 (mod 3): 3 ∣ q + 1 and 3 ∣ 5 + 1, two suppliers of the simple prime 3 (5 is simple,
  being a seed of 2^a + 1);
* q = 4 (mod 5): 5 ∣ q + 1, but 5 already divides the seed 2^a + 1 and is simple;
* q = 12 (mod 13): 13 ∣ q + 1 ∣ 2n, against ¬ 13 ∣ n.
All three are contradictions. Each excluded k removes an infinite family of exponents b.

Split. After the sieve every prime factor of c is at least 31 (c is odd, avoids the old list,
and 29 does not divide it). H1: c is prime (so c ≥ 31). H2: c is composite, so c ≥ 31^2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-- The branch where half the exponent of 11 is prime, after the extended sieve. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    padicValNat 2 n / 2 % 8 = 1 →
    (∀ k ∈ ([29, 37, 41, 43, 73, 107, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179, 181, 199, 229, 251, 269, 293, 307, 313, 337, 353, 373, 383] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (n.factorization 11 / 2).Prime → 31 ≤ n.factorization 11 / 2 →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

/-- The branch where half the exponent of 11 is composite, after the extended sieve: all its
prime factors are at least 31, so it is at least 31^2. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    padicValNat 2 n / 2 % 8 = 1 →
    (∀ k ∈ ([29, 37, 41, 43, 73, 107, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179, 181, 199, 229, 251, 269, 293, 307, 313, 337, 353, 373, 383] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (n.factorization 11 / 2).Prime → 31 ^ 2 ≤ n.factorization 11 / 2 →
    (∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 31 ≤ p) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

theorem half_odd_mul_mod {e k : ℕ} (he4 : e % 4 = 2) (hk_odd : k % 2 = 1) (hk : k ∣ e / 2) :
    e % (2 * (2 * k)) = 2 * k := by
  obtain ⟨q, hq⟩ := hk
  have he : e = 2 * (e / 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · exfalso
    have : (e / 2) % 2 = 0 := by rw [hq, Nat.mul_mod, hq0]; simp
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
    have he' : e = (2 * (2 * k)) * t + 2 * k := by rw [he, hq]; ring
    rw [he', Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A prime q ∉ {2, 5, 11} dividing 1 + 11^b with q = 2 (mod 3), q = 4 (mod 5) or
q = 12 (mod 13) is impossible. -/
theorem eleven_seed_bad {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n)
    (hq : q.Prime) (hq' : 2 < q ∧ q ≠ 5 ∧ q ≠ 11)
    (hdvd : q ∣ 1 + 11 ^ n.factorization 11)
    (hbad : q % 3 = 2 ∨ q % 5 = 4 ∨ q % 13 = 12) : False := by
  classical
  obtain ⟨h11n, hsimp⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, h11n, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h11f (by decide) hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + 11 ^ n.factorization 11) *
      ∏ p ∈ P, (p + 1) = 2 ^ (n.factorization 2 + 1) *
      11 ^ n.factorization 11 * ∏ p ∈ P, p at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := n.factorization 11) (z := 11) (by decide)
  obtain ⟨close, seed, uniq, seedfree, _, _, seed11, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have h5d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one hm
  have h5P := seed 5 (by decide) (by decide) (by decide) h5d
  have hq11 : q ∉ ({11} : Finset ℕ) := fun h => hq'.2.2 (Finset.mem_singleton.mp h)
  have hqP : q ∈ P := seed11 q hq (by omega) hq11 hdvd
  rcases hbad with h | h | h
  · have := uniq 3 (by decide) (by decide) (by decide) q hqP 5 h5P (by omega) (by decide)
    exact hq'.2.1 this
  · exact seedfree 5 (by decide) (by decide) (by decide) h5d q hqP (by omega)
  · have h13P : 13 ∈ P := close 13 (by norm_num) (by decide) (by decide) q hqP (by omega)
    have := (Finset.mem_filter.mp h13P).1
    exact h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase this))

set_option maxHeartbeats 4000000 in
/-- The extended sieve: none of the listed primes divides half the exponent of 11. -/
theorem sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2) (he : n.factorization 11 % 4 = 2) (h13 : ¬ 13 ∣ n) :
    ∀ k ∈ ([29, 37, 41, 43, 73, 107, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179, 181, 199, 229, 251, 269, 293, 307, 313, 337, 353, 373, 383] : List ℕ), ¬ k ∣ n.factorization 11 / 2 := by
  have key : ∀ k q : ℕ, k % 2 = 1 → q.Prime → (2 < q ∧ q ≠ 5 ∧ q ≠ 11) →
      q ∣ 1 + 11 ^ (2 * k) → (q % 3 = 2 ∨ q % 5 = 4 ∨ q % 13 = 12) →
      ¬ k ∣ n.factorization 11 / 2 := by
    intro k q hk hq hq' hqd hbad hdiv
    have hmod := half_odd_mul_mod he hk hdiv
    have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11) hmod
    exact eleven_seed_bad hn hu hm h13 hq hq' (hqd.trans hd) hbad
  intro k hk
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 29 349 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 37 149 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 41 2789 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 43 173 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 73 293 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 107 715189 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 113 3617 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 127 33529 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 131 1049 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 137 2741 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 139 557 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 149 1789 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 157 60917 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 163 16301 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 173 3461 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 179 1433 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 181 2897 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 199 5573 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 229 2749 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 251 162649 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 269 5381 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 293 9377 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 307 1229 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 313 5009 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 337 9437 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 353 288049 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 373 1493 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 383 13789 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)

/-- Every prime factor of an odd c avoiding the old list and 29 is at least 31. -/
theorem factors_ge {c : ℕ} (hc : c % 2 = 1)
    (hs : ∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ c) (h29 : ¬ 29 ∣ c) :
    ∀ p : ℕ, p.Prime → p ∣ c → 31 ≤ p := by
  intro p hp hpc
  by_contra! hlt
  have h2 : p ≠ 2 := by
    rintro rfl
    omega
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨
      p = 29 := by
    interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h29 hpc
    | exact hs _ (List.mem_cons_self ..) hpc
    | exact hs _ (by simp) hpc

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu h6 he hm h20 h28 h7 h13 hs hp h151 h8
  have hsv := sieve hn hu hm he h13
  have hodd : n.factorization 11 / 2 % 2 = 1 := by omega
  have hge := factors_ge hodd hs (hsv 29 (by simp))
  by_cases hc : (n.factorization 11 / 2).Prime
  · exact (hA n hn hu h6 he hm h20 h28 h7 h13 hs hp h151 h8 hsv hc
      (hge _ hc dvd_rfl)).trans (le_max_left _ _)
  · have h1 : n.factorization 11 / 2 ≠ 1 := by omega
    have hmin := Nat.minFac_prime h1
    have hmle : 31 ≤ (n.factorization 11 / 2).minFac := hge _ hmin (Nat.minFac_dvd _)
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have h961 : 31 ^ 2 ≤ n.factorization 11 / 2 :=
      le_trans (Nat.pow_le_pow_left hmle 2) hsq
    exact (hB n hn hu h6 he hm h20 h28 h7 h13 hs hp h151 h8 hsv hc h961 hge).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
