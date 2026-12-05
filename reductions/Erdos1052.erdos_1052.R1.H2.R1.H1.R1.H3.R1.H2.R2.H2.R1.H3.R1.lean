import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Classify the smallest exceptional index and narrow the remaining range. -/

-- Credit: @FeralDrak

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H3_R1

/-- For the isolated index 101, the other repeated prime is fixed, and its exponent
satisfies additional restrictions from the prime shifts at 29, 17, and 257. -/
def H1 : Prop := ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    101 ≤ d →
    (let e := n.factorization 5; e = 2 ∨ e % 8 = 4 ∨
      (1024 ∣ e ∧ e % 4096 ≠ 2048 ∧ e % 16384 ≠ 8192 ∧ e % 65536 ≠ 32768)) → d = 101 → y = 845100400152152934331135470251 →
    (let e := n.factorization y; 4 ∣ e ∧ e % 16 ≠ 8 ∧ e % 64 ≠ 32) → a ≤ A

/-- For the isolated index 167, the other repeated prime is fixed and its exponent is divisible by eight. -/
def H2 : Prop := ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    101 ≤ d →
    (let e := n.factorization 5; e = 2 ∨ e % 8 = 4 ∨
      (1024 ∣ e ∧ e % 4096 ≠ 2048 ∧ e % 16384 ≠ 8192 ∧ e % 65536 ≠ 32768)) → d = 167 → y = 62357403192785191176690552862561408838653121833643 →
    (let e := n.factorization y; 8 ∣ e ∧ e % 256 ≠ 128) → a ≤ A

/-- After excluding 173 and 179, all other exceptional indices are at least 191. -/
def H3 : Prop := ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    101 ≤ d →
    (let e := n.factorization 5; e = 2 ∨ e % 8 = 4 ∨
      (1024 ∣ e ∧ e % 4096 ≠ 2048 ∧ e % 16384 ≠ 8192 ∧ e % 65536 ≠ 32768)) → 191 ≤ d → a ≤ A

lemma lucas_with_list (n : ℕ) (a : ZMod n) (factors : List ℕ)
    (hprod : factors.prod = n - 1) (hpow : a ^ (n - 1) = 1)
    (hchecks : ∀ q ∈ factors, q.Prime ∧ a ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  apply lucas_primality n a hpow
  intro p hp hd
  rw [← hprod] at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨hqprime, htest⟩ := hchecks q hq
  rwa [(Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq]

set_option maxHeartbeats 1500000 in
lemma prime_155377 : Nat.Prime 155377 := by
  apply lucas_with_list _ (5 : ZMod 155377) [2, 2, 2, 2, 3, 3, 13, 83]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_623531 : Nat.Prime 623531 := by
  apply lucas_with_list _ (2 : ZMod 623531) [2, 5, 23, 2711]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      constructor
      · norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_1247063 : Nat.Prime 1247063 := by
  apply lucas_with_list _ (5 : ZMod 1247063) [2, 623531]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    all_goals
      constructor
      · first | exact prime_623531 | norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_13455809771 : Nat.Prime 13455809771 := by
  apply lucas_with_list _ (6 : ZMod 13455809771) [2, 5, 13, 83, 1247063]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_1247063 | norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_19628971 : Nat.Prime 19628971 := by
  apply lucas_with_list _ (2 : ZMod 19628971) [2, 3, 5, 73, 8963]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_2812085643403 : Nat.Prime 2812085643403 := by
  apply lucas_with_list _ (3 : ZMod 2812085643403) [2, 3, 3, 3, 7, 379, 19628971]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_19628971 | norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_11248342573613 : Nat.Prime 11248342573613 := by
  apply lucas_with_list _ (2 : ZMod 11248342573613) [2, 2, 2812085643403]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_2812085643403 | norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  apply lucas_with_list _ (6 : ZMod 57912614113275649087721) [2, 2, 2, 5, 83, 383, 4049, 11248342573613]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_11248342573613 | norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma w167_prime : Nat.Prime 62357403192785191176690552862561408838653121833643 := by
  apply lucas_with_list _ (5 : ZMod 62357403192785191176690552862561408838653121833643) [2, 167, 499, 1163, 2657, 155377, 13455809771, 57912614113275649087721]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_155377 | exact prime_13455809771 | exact prime_57912614113275649087721 | norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 1500000 in
lemma prime_58745093521 : Nat.Prime 58745093521 := by
  apply lucas_with_list _ (19 : ZMod 58745093521) [2, 2, 2, 2, 3, 5, 29, 61, 179, 773]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · norm_num
      · reduce_mod_char; decide +kernel

set_option maxHeartbeats 2500000 in
lemma w101_prime : Nat.Prime 845100400152152934331135470251 := by
  apply lucas_with_list _ (6 : ZMod 845100400152152934331135470251)
    [2, 5, 5, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501]
  · decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · norm_num
      · reduce_mod_char; decide +kernel

lemma w101_eq_y {y : ℕ} (hy : y.Prime) (hymod : y % 3 = 2) (hdiv : y ∣ 2 ^ 101 + 1) :
    y = 845100400152152934331135470251 := by
  have hcalc : (2 : ℕ) ^ 101 + 1 = 3 * 845100400152152934331135470251 := by norm_num
  rw [hcalc] at hdiv
  rcases hy.dvd_mul.mp hdiv with h3 | hw
  · have hy3 := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_three).mp h3
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hy w101_prime).mp hw

lemma w167_eq_y {y : ℕ} (hy : y.Prime) (hymod : y % 3 = 2) (hdiv : y ∣ 2 ^ 167 + 1) :
    y = 62357403192785191176690552862561408838653121833643 := by
  have hcalc : (2 : ℕ) ^ 167 + 1 = 3 * 62357403192785191176690552862561408838653121833643 := by norm_num
  rw [hcalc] at hdiv
  rcases hy.dvd_mul.mp hdiv with h3 | hw
  · have hy3 := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_three).mp h3
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hy w167_prime).mp hw

lemma odd_dvd_of_component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have h := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hpm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
  exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left (hd.trans h)

lemma odd_dvd_of_binary {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ 2 ^ padicValNat 2 n + 1) : q ∣ n := by
  have ht : 2 ∣ n := by
    simpa only [pow_one] using
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) hn.2.ne').mpr ha
  apply odd_dvd_of_component hn Nat.prime_two ht hq hq2
  rwa [Nat.factorization_def n Nat.prime_two, Nat.add_comm]

lemma simple_fac {n y p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ q, q ∈ ({5, y} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpy : p ≠ y) :
    n.factorization p = 1 := by
  have hp0 := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have hp2n : ¬ p ^ 2 ∣ n := by
    intro h
    have hm := (hker p).mpr ⟨hp, hp2, h⟩
    simp [hp5, hpy] at hm
  have hpbound := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hp2n
  omega

lemma follow_simple {n y p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ r, r ∈ ({5, y} : Finset ℕ) ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hymod : y % 3 = 2) (hp : p.Prime) (hpn : p ∣ n) (hpmod : p % 3 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + p) : q ∣ n := by
  have hfac := simple_fac hn hker hp hpn (by omega) (by omega) (by omega)
  apply odd_dvd_of_component hn hp hpn hq hq2
  rwa [hfac, pow_one]

lemma residue_conflict {n y p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ ({5, y} : Finset ℕ) → q % 3 = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hpmod : p % 3 = 2) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpy : p < y) : False := by
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have h := hall p hpm hp2 (by omega) (by simp [hp5, hpy.ne])
  omega

lemma double_seven_conflict {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ q, q ∈ ({5, y} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hymod : y % 3 = 2) (hy7 : 7 < y) (h13 : 13 ∣ n) (h91237 : 91237 ∣ n) : False := by
  have p13 : Nat.Prime 13 := by decide
  have p91237 : Nat.Prime 91237 := by norm_num
  have e13 := simple_fac hn hker p13 h13 (by decide) (by decide) (by omega)
  have e91237 := simple_fac hn hker p91237 h91237 (by decide) (by decide) (by omega)
  let f := fun p => 1 + p ^ n.factorization p
  have sub : ({13, 91237} : Finset ℕ) ⊆ n.primeFactors := by
    refine Finset.insert_subset_iff.mpr ⟨Nat.mem_primeFactors.mpr ⟨p13, h13, hn.2.ne'⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨p91237, h91237, hn.2.ne'⟩)
  have hprod := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_pair (by decide : (13 : ℕ) ≠ 91237)] at hprod
  change f 13 * f 91237 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hprod
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have h13d : 7 ∣ f 13 := by simp only [f, e13, pow_one]; decide
  have h91237d : 7 ∣ f 91237 := by simp only [f, e91237, pow_one]; decide
  have hsq : 7 ^ 2 ∣ 2 * n := by simpa only [pow_two] using (Nat.mul_dvd_mul h13d h91237d).trans hprod
  have hsq' := (by decide : Nat.Coprime (7 ^ 2) 2).dvd_of_dvd_mul_left hsq
  have hmem := (hker 7).mpr ⟨by decide, by decide, hsq'⟩
  simp [hy7.ne] at hmem

lemma prime_dvd_of_modular_zero {p d : ℕ} (he : (2 : ZMod p) ^ d + 1 = 0) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  exact he

set_option maxHeartbeats 2500000 in
lemma no_six_indices {n y d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ q, q ∈ ({5, y} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hymod : y % 3 = 2) (hysize : 2 * d + 1 ≤ y) (ha : 0 < padicValNat 2 n)
    (hD : 2 ^ d + 1 ∣ 2 ^ padicValNat 2 n + 1)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ ({5, y} : Finset ℕ) → q % 3 = 1) :
    d ≠ 107 ∧ d ≠ 113 ∧ d ≠ 131 ∧ d ≠ 137 ∧ d ≠ 149 ∧ d ≠ 173 := by
  have root {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ d + 1) : p ∣ n :=
    odd_dvd_of_binary hn ha hp hp2 (hd.trans hD)
  have step {p q : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hpmod : p % 3 = 1) (hq : q.Prime)
      (hq2 : q ≠ 2) (hd : q ∣ 1 + p) : q ∣ n := follow_simple hn hker hymod hp hpn hpmod hq hq2 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have h := root (p := 643) (by norm_num) (by decide) (prime_dvd_of_modular_zero (by reduce_mod_char))
    have h23 := step (q := 23) (by norm_num) h (by decide) (by decide) (by decide) (by decide)
    exact residue_conflict hn hall (by decide) h23 (by decide) (by decide) (by decide) (by omega)
  · rintro rfl
    have h := root (p := 48817) (by norm_num) (by decide) (prime_dvd_of_modular_zero (by reduce_mod_char))
    have h11 := step (q := 11) (by norm_num) h (by decide) (by decide) (by decide) (by decide)
    exact residue_conflict hn hall (by decide) h11 (by decide) (by decide) (by decide) (by omega)
  · rintro rfl
    have hp : Nat.Prime 4744297 := by norm_num
    have h := root hp (by decide) (prime_dvd_of_modular_zero (by reduce_mod_char))
    have h13 := step (q := 13) hp h (by decide) (by decide) (by decide) (by decide)
    have hp' : Nat.Prime 182473 := by norm_num
    have h182473 := step hp h (by decide) hp' (by decide) (by decide)
    have h91237 := step (q := 91237) hp' h182473 (by decide) (by norm_num) (by decide) (by decide)
    exact double_seven_conflict hn hker hymod (by omega) h13 h91237
  · rintro rfl
    have h := root (p := 15619) (by norm_num) (by decide) (prime_dvd_of_modular_zero (by reduce_mod_char))
    have h11 := step (q := 11) (by norm_num) h (by decide) (by decide) (by decide) (by decide)
    exact residue_conflict hn hall (by decide) h11 (by decide) (by decide) (by decide) (by omega)
  · rintro rfl
    have h := root (p := 650833) (by norm_num) (by decide) (prime_dvd_of_modular_zero (by reduce_mod_char))
    have h41 := step (q := 41) (by norm_num) h (by decide) (by decide) (by decide) (by decide)
    exact residue_conflict hn hall (by decide) h41 (by decide) (by decide) (by decide) (by omega)
  · rintro rfl
    have h := root (p := 4153) (by norm_num) (by decide) (prime_dvd_of_modular_zero (by reduce_mod_char))
    have h67 := step (q := 67) (by norm_num) h (by decide) (by decide) (by decide) (by decide)
    have h17 := step (q := 17) (by norm_num) h67 (by decide) (by decide) (by decide) (by decide)
    exact residue_conflict hn hall (by decide) h17 (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
lemma enumerate_indices : ∀ d : Fin 167, 101 ≤ d.val → d.val % 3 = 2 → d.val.Prime →
    d.val = 101 ∨ d.val = 107 ∨ d.val = 113 ∨ d.val = 131 ∨ d.val = 137 ∨ d.val = 149 := by
  decide +kernel

lemma odd_power_shift {b e k : ℕ} (h : e % (2 * k) = k) : b ^ k + 1 ∣ b ^ e + 1 := by
  have he := Nat.mod_add_div e (2 * k)
  rw [h] at he
  have hdecomp : e = k * (2 * (e / (2*k)) + 1) := by
    calc
      e = k + 2 * k * (e / (2*k)) := he.symm
      _ = _ := by ring
  have ho : Odd (2 * (e / (2*k)) + 1) := ⟨_, rfl⟩
  rw [hdecomp, pow_mul]
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (b ^ k) 1

lemma forbidden_exponent_residue {n y q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ p, p ∈ ({5, y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hall : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5, y} : Finset ℕ) → p % 3 = 1)
    (hyp : y.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2)
    (hqy : q < y) (hd : (y : ZMod q) ^ k + 1 = 0) :
    n.factorization y % (2 * k) ≠ k := by
  intro he
  have hysq : y ^ 2 ∣ n := ((hker y).mp (by simp)).2.2
  have hyn : y ∣ n := (dvd_pow_self y (by decide : 2 ≠ 0)).trans hysq
  have hq' : q ∣ y ^ k + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    exact hd
  have hshift := hq'.trans (odd_power_shift (b := y) he)
  have hqn := odd_dvd_of_component hn hyp hyn hq hq2 (by simpa only [Nat.add_comm] using hshift)
  exact residue_conflict hn hall hq hqn hq3 hq2 hq5 hqy

set_option maxHeartbeats 2000000 in
lemma w101_exponent_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ q, q ∈ ({5, 845100400152152934331135470251} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 →
      q ∉ ({5, 845100400152152934331135470251} : Finset ℕ) → q % 3 = 1)
    (he : Even (n.factorization 845100400152152934331135470251)) :
    let e := n.factorization 845100400152152934331135470251
    4 ∣ e ∧ e % 16 ≠ 8 ∧ e % 64 ≠ 32 := by
  let e := n.factorization 845100400152152934331135470251
  have h2 : e % 4 ≠ 2 :=
    forbidden_exponent_residue (q := 29) (k := 2) hn hker hall w101_prime
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have h8 : e % 16 ≠ 8 :=
    forbidden_exponent_residue (q := 17) (k := 8) hn hker hall w101_prime
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have h32 : e % 64 ≠ 32 :=
    forbidden_exponent_residue (q := 257) (k := 32) hn hker hall w101_prime
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have heven : 2 ∣ e := even_iff_two_dvd.mp he
  change 4 ∣ e ∧ e % 16 ≠ 8 ∧ e % 64 ≠ 32
  exact ⟨by omega, h8, h32⟩

set_option maxHeartbeats 2000000 in
lemma w167_exponent_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ q, q ∈ ({5, 62357403192785191176690552862561408838653121833643} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 →
      q ∉ ({5, 62357403192785191176690552862561408838653121833643} : Finset ℕ) → q % 3 = 1)
    (he : Even (n.factorization 62357403192785191176690552862561408838653121833643)) :
    let e := n.factorization 62357403192785191176690552862561408838653121833643
    8 ∣ e ∧ e % 256 ≠ 128 := by
  let e := n.factorization 62357403192785191176690552862561408838653121833643
  have h2 : e % 4 ≠ 2 :=
    forbidden_exponent_residue (q := 100361) (k := 2) hn hker hall w167_prime
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have h4 : e % 8 ≠ 4 :=
    forbidden_exponent_residue (q := 17) (k := 4) hn hker hall w167_prime
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have h128 : e % 256 ≠ 128 :=
    forbidden_exponent_residue (q := 257) (k := 128) hn hker hall w167_prime
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have heven : 2 ∣ e := even_iff_two_dvd.mp he
  change 8 ∣ e ∧ e % 256 ≠ 128
  exact ⟨by omega, h128⟩

lemma no_index_179 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ q, q ∈ ({5, y} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hymod : y % 3 = 2) (hysize : 2 * 179 + 1 ≤ y) (ha : 0 < padicValNat 2 n)
    (hD : 2 ^ 179 + 1 ∣ 2 ^ padicValNat 2 n + 1)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ ({5, y} : Finset ℕ) → q % 3 = 1) : False := by
  have hr : (58745093521 : ℕ) ∣ 2 ^ 179 + 1 :=
    prime_dvd_of_modular_zero (by reduce_mod_char)
  have hrn := odd_dvd_of_binary hn ha prime_58745093521 (by decide) (hr.trans hD)
  have hs : Nat.Prime 126457 := by norm_num
  have hsn := follow_simple hn hker hymod prime_58745093521 hrn (by decide) hs (by decide) (by decide)
  have h53 := follow_simple (q := 53) hn hker hymod hs hsn (by decide) (by decide) (by decide) (by decide)
  exact residue_conflict hn hall (by decide) h53 (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
lemma enumerate_167_to_190 : ∀ d : Fin 191, 167 ≤ d.val → d.val % 3 = 2 → d.val.Prime →
    d.val = 167 ∨ d.val = 173 ∨ d.val = 179 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
lemma five_exponent_sieve {n y d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hker : ∀ p, p ∈ ({5, y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hy3 : y % 3 = 2) (hybound : 2 * d + 1 ≤ y) (hyord : orderOf (2 : ZMod y) = 2 * d)
    (hd : d.Prime) (hd3 : d % 3 = 2) (hmin : 101 ≤ d)
    (hall : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5, y} : Finset ℕ) → p % 3 = 1)
    (he : Even (n.factorization 5))
    (hl : 6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) :
    let e := n.factorization 5
    e = 2 ∨ e % 8 = 4 ∨
      (1024 ∣ e ∧ e % 4096 ≠ 2048 ∧ e % 16384 ≠ 8192 ∧ e % 65536 ≠ 32768) := by
  let e := n.factorization 5
  have hsquare : (5 : ℕ) ^ 2 ∣ n := ((hker 5).mp (by simp)).2.2
  have hfive : 5 ∣ n := (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans hsquare
  have force {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hmod : (5 : ZMod p) ^ k + 1 = 0) (h : e % (2 * k) = k) : p ∣ n := by
    have hp' : p ∣ 5 ^ k + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      exact hmod
    have hr := hp'.trans (odd_power_shift (b := 5) h)
    exact odd_dvd_of_component hn Nat.prime_five hfive hp hp2 (by simpa only [Nat.add_comm] using hr)
  have conflict {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2)
      (hp5 : p ≠ 5) (hp3 : p % 3 = 2) (hpy : p ≠ y) : False := by
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    have h := hall p hm hp2 (by omega) (by simp [hp5, hpy])
    omega
  have not_small_order {q t : ℕ} (ht : 0 < t) (ht' : t < 202)
      (hpow : (2 : ZMod q) ^ t = 1) : q ≠ y := by
    rintro rfl
    have h := orderOf_dvd_of_pow_eq_one hpow
    rw [hyord] at h
    have h' := Nat.le_of_dvd ht h
    omega
  have not_mixed_order {q r k : ℕ} (hr : r.Prime) (hne : d ≠ r)
      (hpow : (2 : ZMod q) ^ (2 ^ k * r) = 1) : q ≠ y := by
    rintro rfl
    have h := orderOf_dvd_of_pow_eq_one hpow
    rw [hyord] at h
    have h' : d ∣ 2 ^ k * r := (dvd_mul_left d 2).trans h
    rcases hd.dvd_mul.mp h' with h2 | hdiv
    · have heq := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h2)
      omega
    · exact hne ((Nat.prime_dvd_prime_iff_eq hd hr).mp hdiv)
  have no3 : e % 16 ≠ 8 := by
    intro h
    have hp : Nat.Prime 17 := by norm_num
    have hpn := force (k := 8) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (by omega)
  have no4 : e % 32 ≠ 16 := by
    intro h
    have prime_2593 : Nat.Prime 2593 := by norm_num
    have divides_2593 := force (k := 16) prime_2593 (by decide) (by reduce_mod_char) h
    have prime_1297 : Nat.Prime 1297 := by norm_num
    have divides_1297 := follow_simple hn hker hy3 prime_2593 divides_2593
      (by decide) prime_1297 (by decide) (by decide)
    have prime_11 : Nat.Prime 11 := by norm_num
    have divides_11 := follow_simple hn hker hy3 prime_1297 divides_1297
      (by decide) prime_11 (by decide) (by decide)
    exact conflict prime_11 divides_11 (by decide) (by decide) (by decide) (by omega)
  have no5 : e % 64 ≠ 32 := by
    intro h
    have hp : Nat.Prime 641 := by norm_num
    have hpn := force (k := 32) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (not_small_order (q := 641) (t := 64) (by decide) (by decide) (by reduce_mod_char))
  have no6 : e % 128 ≠ 64 := by
    intro h
    have prime_769 : Nat.Prime 769 := by norm_num
    have divides_769 := force (k := 64) prime_769 (by decide) (by reduce_mod_char) h
    have prime_11 : Nat.Prime 11 := by norm_num
    have divides_11 := follow_simple hn hker hy3 prime_769 divides_769
      (by decide) prime_11 (by decide) (by decide)
    exact conflict prime_11 divides_11 (by decide) (by decide) (by decide) (by omega)
  have no7 : e % 256 ≠ 128 := by
    intro h
    have hp : Nat.Prime 257 := by norm_num
    have hpn := force (k := 128) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (not_small_order (q := 257) (t := 16) (by decide) (by decide) (by reduce_mod_char))
  have no8 : e % 512 ≠ 256 := by
    intro h
    have prime_1655809 : Nat.Prime 1655809 := by norm_num
    have divides_1655809 := force (k := 256) prime_1655809 (by decide) (by reduce_mod_char) h
    have prime_47 : Nat.Prime 47 := by norm_num
    have divides_47 := follow_simple hn hker hy3 prime_1655809 divides_1655809
      (by decide) prime_47 (by decide) (by decide)
    exact conflict prime_47 divides_47 (by decide) (by decide) (by decide) (by omega)
  have no9 : e % 1024 ≠ 512 := by
    intro h
    have hp : Nat.Prime 19457 := by norm_num
    have hpn := force (k := 512) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (not_mixed_order (q := 19457) (r := 19) (k := 8) (by decide) (by omega) (by reduce_mod_char))
  have no11 : e % 4096 ≠ 2048 := by
    intro h
    have hp : Nat.Prime 1503233 := by norm_num
    have hpn := force (k := 2048) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (not_mixed_order (q := 1503233) (r := 367) (k := 10) (by norm_num) (by omega) (by reduce_mod_char))
  have no13 : e % 16384 ≠ 8192 := by
    intro h
    have hp : Nat.Prime 163841 := by norm_num
    have hpn := force (k := 8192) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (not_mixed_order (q := 163841) (r := 5) (k := 14) Nat.prime_five (by omega) (by reduce_mod_char))
  have no15 : e % 65536 ≠ 32768 := by
    intro h
    have hp : Nat.Prime 65537 := by norm_num
    have hpn := force (k := 32768) hp (by decide) (by reduce_mod_char) h
    exact conflict hp hpn (by decide) (by decide) (by decide)
      (not_small_order (q := 65537) (t := 32) (by decide) (by decide) (by reduce_mod_char))
  have h2 : 2 ≤ e := (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mp hsquare
  have heven : 2 ∣ e := even_iff_two_dvd.mp he
  change e = 2 ∨ e % 8 = 4 ∨
      (1024 ∣ e ∧ e % 4096 ≠ 2048 ∧ e % 16384 ≠ 8192 ∧ e % 65536 ≠ 32768)
  by_cases he2 : e = 2
  · exact Or.inl he2
  have h4 : 4 ∣ e := by
    by_contra hBad
    have h6 : 6 ≤ e := by clear * - h2 heven he2 hBad; omega
    have hm4 : e % 4 = 2 := by clear * - heven hBad; omega
    have heq := (hl h6 hm4).1
    omega
  by_cases hm : e % 8 = 4
  · exact Or.inr (Or.inl hm)
  have h8 : 8 ∣ e := by clear * - h4 hm; omega
  have h16 : 16 ∣ e := by clear * - h8 no3; omega
  have h32 : 32 ∣ e := by clear * - h16 no4; omega
  have h64 : 64 ∣ e := by clear * - h32 no5; omega
  have h128 : 128 ∣ e := by clear * - h64 no6; omega
  have h256 : 256 ∣ e := by clear * - h128 no7; omega
  have h512 : 512 ∣ e := by clear * - h256 no8; omega
  have h1024 : 1024 ∣ e := by clear * - h512 no9; omega
  exact Or.inr (Or.inr ⟨h1024, no11, no13, no15⟩)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.H3 := by
  intro small middle large
  obtain ⟨A, hA⟩ := small
  obtain ⟨B, hB⟩ := middle
  obtain ⟨C, hC⟩ := large
  refine ⟨max A (max B C), ?_⟩
  intro n a d m y hn ha hker h3 had h6 hd hd3 hdm hm6 hmprime hdsmall hu
    hyp hy3 hybound hyord hyd he5 hey h5large hall h5s hcop hsplit hyodd hyr hmin
  have hb : 0 < padicValNat 2 n := by
    clear * - ha h6
    omega
  have hD : 2 ^ d + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [← ha]
    obtain ⟨Q, hQ, _, _⟩ := hsplit
    exact ⟨Q, hQ⟩
  obtain ⟨hd107, hd113, hd131, hd137, hd149, hd173⟩ := no_six_indices hn hker hy3 hybound hb hD hall
  have hd179 : d ≠ 179 := by
    rintro rfl
    exact no_index_179 hn hker hy3 hybound hb hD hall
  have he5sieve := five_exponent_sieve hn hker hy3 hybound hyord hd hd3 hmin hall he5 h5large
  by_cases hlow : d < 167
  · have hd101 : d = 101 := by
      rcases enumerate_indices ⟨d, hlow⟩ hmin hd3 hd with h | h | h | h | h | h
      · exact h
      · exact (hd107 h).elim
      · exact (hd113 h).elim
      · exact (hd131 h).elim
      · exact (hd137 h).elim
      · exact (hd149 h).elim
    have hyW : y = 845100400152152934331135470251 :=
      w101_eq_y hyp hy3 (by simpa only [hd101] using hyd)
    have hsieve : let e := n.factorization y; 4 ∣ e ∧ e % 16 ≠ 8 ∧ e % 64 ≠ 32 := by
      subst y
      exact w101_exponent_sieve hn hker hall hey
    exact (hA n a d m y hn ha hker h3 had h6 hd hd3 hdm hm6 hmprime hdsmall hu hyp hy3 hybound
      hyord hyd he5 hey h5large hall h5s hcop hsplit hyodd hyr hmin he5sieve hd101 hyW hsieve).trans (le_max_left A (max B C))
  · have h167 : 167 ≤ d := Nat.le_of_not_gt hlow
    by_cases h191 : 191 ≤ d
    · exact (hC n a d m y hn ha hker h3 had h6 hd hd3 hdm hm6 hmprime hdsmall hu hyp hy3 hybound
        hyord hyd he5 hey h5large hall h5s hcop hsplit hyodd hyr hmin he5sieve h191).trans
        ((le_max_right B C).trans (le_max_right A (max B C)))
    · have hd167 : d = 167 := by
        rcases enumerate_167_to_190 ⟨d, Nat.lt_of_not_ge h191⟩ h167 hd3 hd with h | h | h
        · exact h
        · exact (hd173 h).elim
        · exact (hd179 h).elim
      have hyW : y = 62357403192785191176690552862561408838653121833643 :=
        w167_eq_y hyp hy3 (by simpa only [hd167] using hyd)
      have hsieve : let e := n.factorization y; 8 ∣ e ∧ e % 256 ≠ 128 := by
        subst y
        exact w167_exponent_sieve hn hker hall hey
      exact (hB n a d m y hn ha hker h3 had h6 hd hd3 hdm hm6 hmprime hdsmall hu hyp hy3 hybound
        hyord hyd he5 hey h5large hall h5s hcop hsplit hyodd hyr hmin he5sieve hd167 hyW hsieve).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H3_R1
