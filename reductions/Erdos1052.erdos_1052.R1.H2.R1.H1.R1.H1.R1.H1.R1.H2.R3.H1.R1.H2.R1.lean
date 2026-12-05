import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts S_sq prime_dvd_three_pow one_add_pow_dvd_of_odd_mul)

/-- A seed prime cannot duplicate either of the forced donors 547 and 137. -/
theorem donor_obstructions {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (seven : n.factorization 3 = 7) :
    ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2 ^ padicValNat 2 n + 1 →
      (¬ 137 ∣ q + 1) ∧ (¬ 23 ∣ q + 1) := by
  have nn : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun g =>
      r3 ((kernel r).mp ⟨hp, r2, (hp.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (p := 3) (n := n) (by omega), nn⟩
  obtain ⟨hp, E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [Nat.factorization_def _ Nat.prime_two, seven] at E
  obtain ⟨child, seed, unique, separate, _, _, seed3, _⟩ :=
    facts hp (prime_dvd_three_pow (e := 7)) E
  have p547 := seed3 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := child 137 (by norm_num) (by decide) (by decide) 547 p547 (by decide)
  have n547 : ¬ 547 ∣ 2 ^ padicValNat 2 n + 1 := by
    intro h
    exact S_sq hp (prime_dvd_three_pow (e := 7)) E
      (c := 547) (by norm_num) (by decide) (by decide)
      ((mul_dvd_mul h (show 547 ∣ 1 + 3 ^ 7 by decide)).mul_right _)
  have n137 : ¬ 137 ∣ 2 ^ padicValNat 2 n + 1 := fun h =>
    separate 137 (by norm_num) (by decide) (by decide) h 547 p547 (by decide)
  intro q hq q2 q3 hqd
  have qp := seed q hq q2 (by simpa using q3) hqd
  constructor
  · intro h
    have eq := unique 137 (by norm_num) (by decide) (by decide) q qp 547 p547 h (by decide)
    exact n547 (eq ▸ hqd)
  · intro h
    have eq := unique 23 (by norm_num) (by decide) (by decide) q qp 137 p137 h (by decide)
    exact n137 (eq ▸ hqd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem extra_sieve {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (seven : n.factorization 3 = 7) :
    ∀ d ∈ ({3449, 4049, 4213, 4421, 5027, 5317, 5437, 5455, 6761, 8101, 8297, 8693, 8969, 9677, 9981, 10533} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d := by
  have obstruction := donor_obstructions perfect kernel seven
  have reject {d q : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3)
      (hdvd : q ∣ 1 + 2 ^ d)
      (bad : 137 ∣ q + 1 ∨ 23 ∣ q + 1) :
      padicValNat 2 n % (2 * d) ≠ d := by
    intro hm
    have hpow := hdvd.trans (one_add_pow_dvd_of_odd_mul hm)
    have h := obstruction q hq q2 q3 (by simpa [Nat.add_comm] using hpow)
    exact bad.elim h.1 h.2
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply reject (q := 6899) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 3449 = (2 ^ 200) ^ 17 * 2 ^ 49 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 72883) (by norm_num) (by decide) (by decide) ?_ (Or.inl (by decide))
    rw [show (2 : ℕ) ^ 4049 = (2 ^ 200) ^ 20 * 2 ^ 49 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 143243) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 4213 = (2 ^ 200) ^ 21 * 2 ^ 13 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 79579) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 4421 = (2 ^ 200) ^ 22 * 2 ^ 21 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 70379) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 5027 = (2 ^ 200) ^ 25 * 2 ^ 27 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 180779) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 5317 = (2 ^ 200) ^ 26 * 2 ^ 117 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 54371) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 5437 = (2 ^ 200) ^ 27 * 2 ^ 37 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 120011) (by norm_num) (by decide) (by decide) ?_ (Or.inl (by decide))
    rw [show (2 : ℕ) ^ 5455 = (2 ^ 200) ^ 27 * 2 ^ 55 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 13523) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 6761 = (2 ^ 200) ^ 33 * 2 ^ 161 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 145819) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 8101 = (2 ^ 200) ^ 40 * 2 ^ 101 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 66377) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 8297 = (2 ^ 200) ^ 41 * 2 ^ 97 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 17387) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 8693 = (2 ^ 200) ^ 43 * 2 ^ 93 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 17939) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 8969 = (2 ^ 200) ^ 44 * 2 ^ 169 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 77417) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 9677 = (2 ^ 200) ^ 48 * 2 ^ 77 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 19963) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 9981 = (2 ^ 200) ^ 49 * 2 ^ 181 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel
  · apply reject (q := 21067) (by norm_num) (by decide) (by decide) ?_ (Or.inr (by decide))
    rw [show (2 : ℕ) ^ 10533 = (2 ^ 200) ^ 52 * 2 ^ 133 by
      rw [← pow_mul, ← pow_add]]
    first | norm_num | decide +kernel

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 → 11 ∣ padicValNat 2 n →
    (∀ d ∈ ({3449, 4049, 4213, 4421, 5027, 5317, 5437, 5455, 6761, 8101, 8297, 8693, 8969, 9677, 9981, 10533} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 → ¬ 11 ∣ padicValNat 2 n → 13 ∣ padicValNat 2 n →
    (∀ d ∈ ({3449, 4049, 4213, 4421, 5027, 5317, 5437, 5455, 6761, 8101, 8297, 8693, 8969, 9677, 9981, 10533} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 → ¬ 11 ∣ padicValNat 2 n → ¬ 13 ∣ padicValNat 2 n →
    (∀ d ∈ ({3449, 4049, 4213, 4421, 5027, 5317, 5437, 5455, 6761, 8101, 8297, 8693, 8969, 9677, 9981, 10533} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n perf ker seven hi sieve ferm odd no1291 nohigh r4
  have extra := extra_sieve perf ker seven
  by_cases h11 : 11 ∣ padicValNat 2 n
  · exact (hA n perf ker seven hi sieve ferm odd no1291 nohigh r4 h11 extra).trans
      (le_max_left _ _)
  · by_cases h13 : 13 ∣ padicValNat 2 n
    · exact (hB n perf ker seven hi sieve ferm odd no1291 nohigh r4 h11 h13 extra).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC n perf ker seven hi sieve ferm odd no1291 nohigh r4 h11 h13 extra).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1
