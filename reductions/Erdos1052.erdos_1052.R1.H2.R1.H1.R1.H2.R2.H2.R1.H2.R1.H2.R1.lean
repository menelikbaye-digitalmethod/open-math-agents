import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @Nutcasey


/-!
At the fixed 23 core, the two power components supply none of the four
remaining simple primes 733, 823, 8191 and 8461. The balance forces larger
simple suppliers outside the fixed core. Three smaller repeated-exponent
layers are also impossible. Separate shared suppliers from disjoint ones.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul five_dvd_two_pow_add_one)

private theorem cast_power_eq_neg_one {q b a : ℕ} (h : q ∣ 1 + b ^ a) :
    (b : ZMod q) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hz
  linear_combination hz

private theorem not_even_power {q b a : ℕ} (hq : q.Prime) (hmod : q % 4 = 3)
    (ha : Even a) : ¬ q ∣ 1 + b ^ a := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := ha
  intro h
  have hz := cast_power_eq_neg_one h
  rw [pow_add] at hz
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(b : ZMod q) ^ t, hz.symm⟩ hmod

private theorem repeated_source_impossible {q t e : ℕ} (hq : q.Prime) (hlarge : 2 < q)
    (ht : Odd t) (hpow : (23 : ZMod q) ^ (8 * t) = 1) (he : 8 ∣ e) :
    ¬ q ∣ 1 + 23 ^ e := by
  have : Fact q.Prime := ⟨hq⟩
  intro h
  have hz : (23 : ZMod q) ^ e = -1 := cast_power_eq_neg_one h
  obtain ⟨k, rfl⟩ := he
  have hleft : (23 : ZMod q) ^ (8 * k * t) = -1 := by
    rw [pow_mul, hz, ht.neg_one_pow]
  have hright : (23 : ZMod q) ^ (8 * k * t) = 1 := by
    rw [show 8 * k * t = (8 * t) * k by ring, pow_mul, hpow, one_pow]
  have htwo : (2 : ZMod q) = 0 := by linear_combination hright.symm.trans hleft
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast htwo)
  exact hlarge.not_ge (Nat.le_of_dvd (by decide) hd)

private theorem multiplier_of_binary_source {q k l a : ℕ}
    (hl : l.Prime) (hk : Even k)
    (hpow : (2 : ZMod q) ^ (k * l) = 1) (hne : (2 : ZMod q) ^ k ≠ 1)
    (hsource : q ∣ 1 + 2 ^ a) : l ∣ a := by
  have hd : orderOf ((2 : ZMod q) ^ k) ∣ l := orderOf_dvd_of_pow_eq_one
    (by simpa only [← pow_mul] using hpow)
  have hord := (hl.eq_one_or_self_of_dvd _ hd).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  have hp : (2 : ZMod q) ^ a = -1 := cast_power_eq_neg_one hsource
  have hd' : orderOf ((2 : ZMod q) ^ k) ∣ a := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm k a, pow_mul, hp, hk.neg_one_pow])
  rwa [hord] at hd'

private theorem divides_binary_lift {a d : ℕ} (ha : a % 4 = 2) (hd : Odd d)
    (hda : d ∣ a) : 1 + 2 ^ (2 * d) ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hda
  have hdmod := Nat.odd_iff.mp hd
  have hkmod : k % 4 = 2 := by
    have hmod := congrArg (fun t : ℕ => t % 4) hk
    rw [Nat.mul_mod] at hmod
    have hdBound : d % 4 < 4 := Nat.mod_lt _ (by decide)
    have hkBound : k % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : d % 4 <;> interval_cases hi : k % 4 <;> omega
  have hres : a % (2 * (2 * d)) = 2 * d := by
    obtain ⟨u, hu⟩ : ∃ u : ℕ, k = 4 * u + 2 := ⟨k / 4, by omega⟩
    rw [hk, hu]
    rw [show d * (4 * u + 2) = (2 * (2 * d)) * u + 2 * d by ring]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt]
    have hdpos := hd.pos
    omega
  simpa only [Nat.add_comm (2 ^ a) 1] using one_add_pow_dvd_of_odd_mul (z := 2) hres

private theorem no_source_733 {a : ℕ} (ha : a % 4 = 2)
    (hbad : ¬ 1709 ∣ 2 ^ a + 1) : ¬ 733 ∣ 1 + 2 ^ a := by
  intro hs
  have hd := multiplier_of_binary_source (q := 733) (k := 4) (l := 61)
    (by norm_num) (by decide) (by reduce_mod_char) (by reduce_mod_char; decide) hs
  exact hbad ((by norm_num : 1709 ∣ 1 + 2 ^ (2 * 61)).trans
    (divides_binary_lift ha (by decide) hd))

private theorem no_source_8461 {a : ℕ} (ha : a % 4 = 2)
    (hbad : ¬ 3761 ∣ 2 ^ a + 1) : ¬ 8461 ∣ 1 + 2 ^ a := by
  intro hs
  have hd := multiplier_of_binary_source (q := 8461) (k := 36) (l := 47)
    (by norm_num) (by decide) (by reduce_mod_char) (by reduce_mod_char; decide) hs
  exact hbad ((by norm_num : 3761 ∣ 1 + 2 ^ (2 * 47)).trans
    (divides_binary_lift ha (by decide) hd))

private theorem supplier_data {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 23)
    (ha : padicValNat 2 n % 4 = 2) (he8 : 8 ∣ n.factorization 23)
    (hcore : ∀ q ∈ ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), q ∣ n) :
    let fixedPrimes := ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)
    let requiredPrimes := ({733, 823, 8191, 8461} : Finset ℕ)
    let supplies (q r : ℕ) :=
      r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r ∉ fixedPrimes ∧ q < r ∧ q ∣ r + 1
    64 ∣ n.factorization 23 ∧ ∀ q ∈ requiredPrimes, ∃ r, supplies q r := by
  dsimp only
  let fixedPrimes := ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)
  let requiredPrimes := ({733, 823, 8191, 8461} : Finset ℕ)
  let supplies (q r : ℕ) :=
    r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r ∉ fixedPrimes ∧ q < r ∧ q ∣ r + 1
  have h23 : Nat.Prime 23 := by norm_num
  obtain ⟨h23n, simple⟩ := OMA.ZW8S.simple_of_unique_repeated hn.2.ne' hUnique
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨h23, h23n, hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  obtain ⟨follow, fromSeed, unique, _, _, noSquare, fromRepeated, _⟩ :=
    facts hP (prime_dvd_prime_pow h23) balance
  have five : 5 ∈ P :=
    fromSeed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have reject_three {q : ℕ} (hq : q ∈ P) (hne : q ≠ 5) (hd : 3 ∣ q + 1) : False :=
    hne (unique 3 Nat.prime_three (by decide) (by decide) q hq 5 five hd (by decide))
  have no_bad_seed {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq23 : q ≠ 23)
      (hne : q ≠ 5) (hd3 : 3 ∣ q + 1) : ¬ q ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hd
    exact reject_three (fromSeed q hq hq2 (by simpa using hq23) hd) hne hd3
  have h8layer : n.factorization 23 % 16 ≠ 8 := by
    intro he
    have hroot : 17 ∈ P := fromRepeated 17 (by norm_num) (by decide) (by decide)
      ((by norm_num : 17 ∣ 1 + 23 ^ 8).trans (one_add_pow_dvd_of_odd_mul he))
    exact reject_three hroot (by decide) (by decide)
  have h16layer : n.factorization 23 % 32 ≠ 16 := by
    intro he
    have hroot : 193 ∈ P := fromRepeated 193 (by norm_num) (by decide) (by decide)
      ((by norm_num : 193 ∣ 1 + 23 ^ 16).trans (one_add_pow_dvd_of_odd_mul he))
    have h97 : 97 ∈ P := follow 97 (by norm_num) (by decide) (by decide) 193 hroot (by decide)
    exact noSquare 7 (by norm_num) (by decide) (by decide) 97 h97 (by decide)
  have h32layer : n.factorization 23 % 64 ≠ 32 := by
    intro he
    have hroot : 257 ∈ P := fromRepeated 257 (by norm_num) (by decide) (by decide)
      ((by norm_num : 257 ∣ 1 + 23 ^ 32).trans (one_add_pow_dvd_of_odd_mul he))
    exact reject_three hroot (by decide) (by decide)
  have he64 : 64 ∣ n.factorization 23 := by omega
  refine ⟨he64, ?_⟩
  intro q hqOpen
  have hq : q.Prime := by
    rcases (by simpa [requiredPrimes] using hqOpen :
      q = 733 ∨ q = 823 ∨ q = 8191 ∨ q = 8461) with rfl | rfl | rfl | rfl <;> norm_num
  have hqLarge : 23 < q := by
    simp at hqOpen
    omega
  have hq2 : q ≠ 2 := by omega
  have hq23 : q ≠ 23 := by omega
  have hqmem := Nat.mem_primeFactors.mpr
    ⟨hq, hcore q ((show requiredPrimes ⊆ fixedPrimes by decide) hqOpen), hn.2.ne'⟩
  have hqP : q ∈ P := by simp [P, hqmem, hq2, hq23]
  have hroots : (¬ q ∣ 2 ^ padicValNat 2 n + 1) ∧ (¬ q ∣ 1 + 23 ^ n.factorization 23) := by
    have haEven : Even (padicValNat 2 n) := even_iff_two_dvd.mpr (by omega)
    simp at hqOpen
    rcases hqOpen with rfl | rfl | rfl | rfl
    · exact ⟨by
        simpa only [Nat.add_comm] using no_source_733 ha
          (no_bad_seed (q := 1709) (by norm_num) (by decide) (by decide) (by decide) (by decide)),
        repeated_source_impossible hq (by decide) (t := 183) (by decide) (by reduce_mod_char) he8⟩
    · exact ⟨by simpa only [Nat.add_comm] using not_even_power (b := 2) hq (by decide) haEven,
        repeated_source_impossible hq (by decide) (t := 411) (by decide) (by reduce_mod_char) he8⟩
    · exact ⟨by simpa only [Nat.add_comm] using not_even_power (b := 2) hq (by decide) haEven,
        repeated_source_impossible hq (by decide) (t := 1365) (by decide) (by reduce_mod_char) he8⟩
    · exact ⟨by
        simpa only [Nat.add_comm] using no_source_8461 ha
          (no_bad_seed (q := 3761) (by norm_num) (by decide) (by decide) (by decide) (by decide)),
        repeated_source_impossible hq (by decide) (t := 2115) (by decide) (by reduce_mod_char) he8⟩
  have hdiv : q ∣ (2 ^ padicValNat 2 n + 1) * (1 + 23 ^ n.factorization 23) *
      ∏ r ∈ P, (r + 1) := by
    rw [balance]
    exact (Finset.dvd_prod_of_mem (fun r => r) hqP).mul_left _
  have hpSucc := (hq.dvd_mul.mp hdiv).resolve_left
    (fun h => (hq.dvd_mul.mp h).elim hroots.1 hroots.2)
  obtain ⟨r, hr, hs⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hpSucc
  have hrmem := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
  have hr2 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1
  have hr23 : r ≠ 23 := by simpa using (Finset.mem_filter.mp hr).2
  have hrOdd := ((hP r hr).1.odd_of_ne_two hr2).add_odd odd_one
  have hle := Nat.le_of_dvd (Nat.succ_pos r)
    (Nat.Prime.dvd_mul_of_dvd_ne hq2 hq Nat.prime_two hs (even_iff_two_dvd.mp hrOdd))
  have hnotFixed : r ∉ fixedPrimes := by
    have hfinite : ∀ q ∈ requiredPrimes, ∀ r ∈ fixedPrimes, ¬ q ∣ r + 1 := by decide
    exact fun hrf => hfinite q hqOpen r hrf hs
  exact ⟨r, hrmem, simple r hrmem hr2 hr23, hnotFixed, by omega, hs⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({23} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    let fixedPrimes := ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)
    let requiredPrimes := ({733, 823, 8191, 8461} : Finset ℕ)
    let supplies (q r : ℕ) :=
      r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r ∉ fixedPrimes ∧ q < r ∧ q ∣ r + 1
    256 < padicValNat 2 n → 64 ∣ n.factorization z →
    (∀ q ∈ requiredPrimes, ∃ r, supplies q r) →
    (∃ q ∈ requiredPrimes, ∃ p ∈ requiredPrimes, q < p ∧
      ∃ r, supplies q r ∧ supplies p r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({23} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    let fixedPrimes := ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)
    let requiredPrimes := ({733, 823, 8191, 8461} : Finset ℕ)
    let supplies (q r : ℕ) :=
      r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r ∉ fixedPrimes ∧ q < r ∧ q ∣ r + 1
    256 < padicValNat 2 n → 64 ∣ n.factorization z →
    (∀ q ∈ requiredPrimes, ∃ r, supplies q r) →
    (∀ q ∈ requiredPrimes, ∀ p ∈ requiredPrimes, ∀ r,
      supplies q r → supplies p r → q = p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 256 (max A B), ?_⟩
  intro n hn z hz hUnique he8 ha ha20 ha28 h3 h5 h7 h13 hledger hcore
  by_cases haSmall : padicValNat 2 n ≤ 256
  · exact haSmall.trans (le_max_left _ _)
  have hz23 := Finset.mem_singleton.mp hz
  subst z
  let fixedPrimes := ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)
  let requiredPrimes := ({733, 823, 8191, 8461} : Finset ℕ)
  let supplies (q r : ℕ) :=
    r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r ∉ fixedPrimes ∧ q < r ∧ q ∣ r + 1
  have fixed : ∀ q ∈ fixedPrimes, q ∣ n := by
    intro q hq
    have hmem : q = 3 ∨ q = 5 ∨
        q ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) := by
      simpa [fixedPrimes] using hq
    rcases hmem with rfl | rfl | hq
    · exact h3
    · exact h5
    · exact hcore q hq
  obtain ⟨he64, supply⟩ := supplier_data hn hUnique ha (Nat.dvd_of_mod_eq_zero he8) fixed
  have high := Nat.lt_of_not_ge haSmall
  by_cases shared : ∃ q ∈ requiredPrimes, ∃ p ∈ requiredPrimes, q < p ∧
      ∃ r, supplies q r ∧ supplies p r
  · exact (hA n hn 23 (by simp) hUnique he8 ha ha20 ha28 h3 h5 h7 h13 hledger hcore
      high he64 supply shared).trans ((le_max_left A B).trans (le_max_right _ _))
  · have separate : ∀ q ∈ requiredPrimes, ∀ p ∈ requiredPrimes, ∀ r,
        supplies q r → supplies p r → q = p := by
      intro q hq p hp r hrq hrp
      rcases lt_trichotomy q p with h | h | h
      · exact (shared ⟨q, hq, p, hp, h, r, hrq, hrp⟩).elim
      · exact h
      · exact (shared ⟨p, hp, q, hq, h, r, hrp, hrq⟩).elim
    exact (hB n hn 23 (by simp) hUnique he8 ha ha20 ha28 h3 h5 h7 h13 hledger hcore
      high he64 supply separate).trans ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
