import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-!
Orthogonal stripped-budget reduction of step H3 of Erdos1052 e5 Fermat-level tail
Case where 3 is the sole repeated odd prime factor of n, n.factorization 3 = 5,
and 2^33 divides padicValNat 2 n.

Proves unconditionally:
  1. 31 and 61 divide n with full source saturation (no simple odd prime p != 3
     has 61 | p + 1, and no simple odd prime p != 3, 61 has 31 | p + 1).
  2. From 2^33 dividing padicValNat 2 n, 2^(padicValNat 2 n) + 1 = 2 mod 3 has
     a simple odd prime divisor R of n with R mod 3 = 2 and 2^34 + 1 <= R,
     leaving total 3-adic exponent sum 5 across P and <= 4 outside {31, 61, R}.
  3. Excludes Fermat level k = 117 (padicValNat 2 n mod (2 times 2^117) != 2^117)
     via Proth-prime Lucas certificate on 7 times 2^120 + 1 and collision on 31.
  4. 4-way split on 367 | n and 5503 | n, propagating forced 2-adic parent chains,
     tightened 3-adic budgets (<= 2, 3, 3, 4), and mutual exclusion of 5 | n and 17 | n in H1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels (facts)

-- H1: both 367 and 5503 divide n, forcing {11, 23, 31, 43, 61, 367, 5503}, budget <= 2, not (5 | n and 17 | n).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    (∀ p ∈ ({11, 23, 31, 43, 61, 367, 5503} : Finset ℕ), p ∣ n) →
    ¬ (5 ∣ n ∧ 17 ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R},
        (q + 1).factorization 3 ≤ 2) →
    padicValNat 2 n ≤ A

-- H2: 367 divides n and 5503 does not divide n, forcing {23, 31, 61, 367} and budget <= 3.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 5503 ∣ n →
    (∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
        (q + 1).factorization 3 ≤ 3) →
    padicValNat 2 n ≤ A

-- H3: 367 does not divide n and 5503 divides n, forcing {11, 31, 43, 61, 5503} and budget <= 3.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 367 ∣ n →
    (∀ p ∈ ({11, 31, 43, 61, 5503} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {11, 31, 43, 61, 5503, R},
        (q + 1).factorization 3 ≤ 3) →
    padicValNat 2 n ≤ A

-- H4: neither 367 nor 5503 divides n, with 31 and 61 dividing n and budget <= 4.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 367 ∣ n → ¬ 5503 ∣ n →
    31 ∣ n → 61 ∣ n →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {31, 61, R},
        (q + 1).factorization 3 ≤ 4) →
    padicValNat 2 n ≤ A

-- Section 1. Level-117 Proth certificate and collision on 31.

lemma prime_9304595970494411110326649421962412033 : Nat.Prime 9304595970494411110326649421962412033 := by
  refine lucas_primality 9304595970494411110326649421962412033 (3 : ZMod 9304595970494411110326649421962412033) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 9304595970494411110326649421962412033 - 1 = [2 ^ 120, 7 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

lemma odd_multiple {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = d * (2 * t + 1) := ⟨m / (2 * d), by
    have hdiv := Nat.div_add_mod m (2 * d)
    rw [h] at hdiv
    nlinarith [hdiv]⟩
  simpa [← pow_mul] using (show Odd (2 * t + 1) from ⟨t, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ d) 1

lemma iter_sq_mod (p k : ℕ) : (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

lemma dvd_of_iter (p k : ℕ) (h : (fun r => r ^ 2 % p)^[k] (2 % p) + 1 = p) :
    p ∣ 2 ^ (2 ^ k) + 1 := by
  rw [iter_sq_mod] at h
  have split := Nat.div_add_mod (2 ^ (2 ^ k)) p
  refine ⟨2 ^ (2 ^ k) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

lemma hK_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) := by
  intro c hc hd
  have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
  simp [eq]

lemma not_mem_three {c : ℕ} (h : c ≠ 3) : c ∉ ({3} : Finset ℕ) :=
  fun h' => h (Finset.mem_singleton.mp h')

lemma exclude_117 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ q ∈ P, q)
    (hmod : m % (2 * 2 ^ 117) = 2 ^ 117) : False := by
  have seed : 9304595970494411110326649421962412033 ∣ 2 ^ m + 1 :=
    (dvd_of_iter 9304595970494411110326649421962412033 117 (by decide +kernel)).trans (odd_multiple hmod)
  obtain ⟨S1, S2, S3, -, -, -, S7, -⟩ := facts hP hK_three E
  have gp : 9304595970494411110326649421962412033 ∈ P :=
    S2 9304595970494411110326649421962412033 prime_9304595970494411110326649421962412033 (by norm_num) (not_mem_three (by norm_num)) seed
  have g61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have g1 : 767783 ∈ P := S1 767783 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 9304595970494411110326649421962412033 gp (by norm_num)
  have g2 : 31991 ∈ P := S1 31991 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 767783 g1 (by norm_num)
  exact (by norm_num : 61 ≠ 31991) (S3 31 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 61 g61 31991 g2 (by norm_num) (by norm_num))

-- Section 2. Root prime R >= 2^34 + 1 and 3-adic budget bounds.

lemma zmod_zero_iff_dvd {a r : ℕ} : ((a : ℕ) : ZMod r) = 0 ↔ r ∣ a := by
  have h := ZMod.natCast_eq_natCast_iff a 0 r
  rw [Nat.cast_zero] at h
  exact h.trans ⟨fun hm => Nat.dvd_of_mod_eq_zero hm, fun hd => Nat.mod_eq_zero_of_dvd hd⟩

lemma fermat_root_ge_two_pow_34 {m R : ℕ} (hd33 : 2 ^ 33 ∣ m) (hR : R.Prime) (hR2 : R ≠ 2)
    (hRd : R ∣ 2 ^ m + 1) : 2 ^ 34 + 1 ≤ R := by
  obtain ⟨t, rfl⟩ := hd33
  set x : ZMod R := (2 : ZMod R) ^ t
  have hz0 : ((2 ^ (2 ^ 33 * t) + 1 : ℕ) : ZMod R) = 0 := zmod_zero_iff_dvd.mpr hRd
  push_cast at hz0
  have hx33_zero : x ^ (2 ^ 33) + 1 = 0 := by
    dsimp [x]
    rw [← pow_mul, mul_comm t _]
    exact hz0
  have hx33 : x ^ (2 ^ 33) = -1 := eq_neg_of_add_eq_zero_left hx33_zero
  have hx34 : x ^ (2 ^ 34) = 1 := by
    rw [show (2 : ℕ) ^ 34 = 2 ^ 33 * 2 from by norm_num, pow_mul, hx33]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ 34 := orderOf_dvd_of_pow_eq_one hx34
  have hord_ndvd : ¬ orderOf x ∣ 2 ^ 33 := by
    intro hd
    have hx1 : x ^ (2 ^ 33) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have h2z : ((2 : ℕ) : ZMod R) = 0 := by
      rw [hx1] at hx33_zero
      exact_mod_cast hx33_zero
    have hR_dvd_2 : R ∣ 2 := zmod_zero_iff_dvd.mp h2z
    exact hR2 ((Nat.prime_dvd_prime_iff_eq hR Nat.prime_two).mp hR_dvd_2)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj34 : j = 34 := by
    by_contra hj_ne
    have hj33 : j ≤ 33 := by omega
    exact hord_ndvd (hj_eq ▸ pow_dvd_pow 2 hj33)
  have hord_eq : orderOf x = 2 ^ 34 := hj_eq.trans (hj34 ▸ rfl)
  have hcop2R : (2 : ℕ).Coprime R := ((Nat.coprime_primes hR Nat.prime_two).mpr hR2).symm
  have hflt_mod : 2 ^ (R - 1) ≡ 1 [MOD R] := by
    rw [← Nat.totient_prime hR]
    exact Nat.ModEq.pow_totient hcop2R
  have hflt_z : ((2 ^ (R - 1) : ℕ) : ZMod R) = ((1 : ℕ) : ZMod R) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hflt_mod
  push_cast at hflt_z
  have hx_rm1 : x ^ (R - 1) = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm t (R - 1), pow_mul, hflt_z, one_pow]
  have hdvd_rm1 : 2 ^ 34 ∣ R - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hx_rm1
  have hR_ge3 : 3 ≤ R := by
    have := hR.two_le
    omega
  have hle_rm1 : 2 ^ 34 ≤ R - 1 := Nat.le_of_dvd (by omega) hdvd_rm1
  omega

lemma two_pow_even_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 from by ring, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_add_one_mod3_of_even {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have hmod := two_pow_even_mod3 k
  omega

lemma fac3_eq_zero_of_not_dvd {x : ℕ} (h : ¬ 3 ∣ x) : x.factorization 3 = 0 := by
  by_contra h0
  exact h (Nat.dvd_of_factorization_pos h0)

lemma fac3_three_pow_five : ((3 ^ 5 : ℕ)).factorization 3 = 5 := by
  have hle : 5 ≤ ((3 ^ 5 : ℕ)).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp dvd_rfl
  have hlt : ¬ 6 ≤ ((3 ^ 5 : ℕ)).factorization 3 := fun h6 =>
    (by norm_num : ¬ 3 ^ 6 ∣ 3 ^ 5)
      ((Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mpr h6)
  omega

lemma factorization_prod_three (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization 3 = ∑ x ∈ s, (f x).factorization 3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx =>
      hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert has, Finset.sum_insert has, Nat.factorization_mul ha0 hs0,
      Finsupp.coe_add, Pi.add_apply, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma sum_v3_eq_five {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hno3 : ∀ p ∈ P, p ≠ 3) (hm_even : m % 2 = 0)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 3 = 5 := by
  have hcon := congrArg (fun x => x.factorization 3) E
  have hl1 : 2 ^ m + 1 ≠ 0 := by positivity
  have hl2 : (1 + 3 ^ 5 : ℕ) ≠ 0 := by norm_num
  have hl3 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hr1 : (2 ^ (m + 1) : ℕ) ≠ 0 := by positivity
  have hr2 : (3 ^ 5 : ℕ) ≠ 0 := by norm_num
  have hr3 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hl1 hl2) hl3, Nat.factorization_mul hl1 hl2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    factorization_prod_three P (fun p => p + 1) (fun p _ => by omega)] at hcon
  rw [Nat.factorization_mul (mul_ne_zero hr1 hr2) hr3, Nat.factorization_mul hr1 hr2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    factorization_prod_three P (fun p => p) (fun p hp => (hP p hp).1.ne_zero)] at hcon
  have hz_2m1 : (2 ^ m + 1).factorization 3 = 0 := by
    apply fac3_eq_zero_of_not_dvd
    have hmod := two_pow_add_one_mod3_of_even hm_even
    omega
  have hz_244 : ((1 + 3 ^ 5 : ℕ)).factorization 3 = 0 := fac3_eq_zero_of_not_dvd (by norm_num)
  have hz_2pow : ((2 ^ (m + 1) : ℕ)).factorization 3 = 0 := by
    apply fac3_eq_zero_of_not_dvd
    intro hd
    have := Nat.prime_three.dvd_of_dvd_pow hd
    norm_num at this
  have hz_prodP : ∑ p ∈ P, p.factorization 3 = 0 := Finset.sum_eq_zero fun p hp =>
    fac3_eq_zero_of_not_dvd fun hd =>
      hno3 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm
  rw [hz_2m1, hz_244, hz_2pow, fac3_three_pow_five, hz_prodP] at hcon
  omega

lemma sum_erase_le {s : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ} (ha : a ∈ s) (hfa : 1 ≤ f a)
    (hsum : ∑ x ∈ s, f x ≤ b + 1) : ∑ x ∈ s.erase a, f x ≤ b := by
  have h := Finset.add_sum_erase s f ha
  omega

lemma fac3_pos_of_mod3_two {q : ℕ} (hq : q % 3 = 2) : 1 ≤ (q + 1).factorization 3 :=
  Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)

lemma kill_five_seventeen {Q : Finset ℕ}
    (hbud : ∑ q ∈ Q, (q + 1).factorization 3 ≤ 2)
    (h5 : 5 ∈ Q) (h17 : 17 ∈ Q) : False := by
  have hsub : ({5, 17} : Finset ℕ) ⊆ Q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h5
    · rw [Finset.mem_singleton.mp hx]; exact h17
  have hle := (Finset.sum_le_sum_of_subset hsub).trans hbud
  rw [Finset.sum_pair (by norm_num)] at hle
  have hf5 : 1 ≤ ((5 + 1 : ℕ)).factorization 3 := fac3_pos_of_mod3_two (by norm_num)
  have hf17 : 2 ≤ ((17 + 1 : ℕ)).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
  omega

lemma eq_one_of_pos_not_ge_two {x : ℕ} (h1 : 1 ≤ x) (h2 : ¬ 2 ≤ x) : x = 1 := by omega

-- Section 3. Main reduction theorem.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n hn hiff he hd33 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hm_pos : 1 ≤ padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    exact eq_one_of_pos_not_ge_two hpos hlt2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hP_def
  have hP_eq : P = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [hP_def, Finset.mem_erase, and_comm]
  have hno3 : ∀ p ∈ P, p ≠ 3 := by
    intro p hp
    rw [hP_eq] at hp
    exact (Finset.mem_erase.mp hp).1
  have memP_iff_dvd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := by
    intro p hpp hp2 hp3
    rw [hP_eq, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, _, _, hdn, _⟩ => hdn, fun hdn => ⟨hp3, hp2, hpp, hdn, hn0⟩⟩
  have hnot117 : padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 := fun hm117 => exclude_117 hP E hm117
  obtain ⟨S1, S2, S3, -, -, -, S7, S8⟩ := facts hP hK_three E
  have h61P : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have h31P : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 61 h61P (by norm_num)
  have h61n : 61 ∣ n := (memP_iff_dvd 61 (by norm_num) (by norm_num) (by norm_num)).mp h61P
  have h31n : 31 ∣ n := (memP_iff_dvd 31 (by norm_num) (by norm_num) (by norm_num)).mp h31P
  have hsat : ∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1) := by
    intro p hp
    have hpP : p ∈ P := hP_eq.symm ▸ hp
    refine ⟨S8 61 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num) p hpP, ?_⟩
    intro hp61 hd31
    exact hp61 (S3 31 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) p hpP 61 h61P hd31 (by norm_num))
  have hm_even : padicValNat 2 n % 2 = 0 := by
    have h2m : 2 ∣ padicValNat 2 n := (by norm_num : 2 ∣ 2 ^ 33).trans hd33
    exact Nat.mod_eq_zero_of_dvd h2m
  have h2m_mod3 : (2 ^ padicValNat 2 n + 1) % 3 = 2 := two_pow_add_one_mod3_of_even hm_even
  obtain ⟨R, hRp, hRd, hR3⟩ := exists_prime_mod3 (2 ^ padicValNat 2 n + 1) h2m_mod3
  have hR2 : R ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (Nat.ne_of_gt hm_pos)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hRd
    norm_num at h21
  have hR_ne3 : R ≠ 3 := by rintro rfl; norm_num at hR3
  have hRP : R ∈ P := S2 R hRp hR2 (not_mem_three hR_ne3) hRd
  have hR_ge : 2 ^ 34 + 1 ≤ R := fermat_root_ge_two_pow_34 hd33 hRp hR2 hRd
  have hsum5 : ∑ q ∈ P, (q + 1).factorization 3 = 5 := sum_v3_eq_five hP hno3 hm_even E
  have hb_R : ∑ q ∈ P.erase R, (q + 1).factorization 3 ≤ 4 :=
    sum_erase_le hRP (fac3_pos_of_mod3_two hR3) hsum5.le
  have hRP_er : R ∈ (n.primeFactors.erase 2).erase 3 := hP_eq ▸ hRP
  have h23_ne_R : 23 ≠ R := by rintro rfl; norm_num at hR_ge
  have h11_ne_R : 11 ≠ R := by rintro rfl; norm_num at hR_ge
  have h5_ne_R : 5 ≠ R := by rintro rfl; norm_num at hR_ge
  have h17_ne_R : 17 ≠ R := by rintro rfl; norm_num at hR_ge
  by_cases h367 : 367 ∣ n
  · have h367P : 367 ∈ P := (memP_iff_dvd 367 (by norm_num) (by norm_num) (by norm_num)).mpr h367
    have h23P : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 367 h367P (by norm_num)
    have h23n : 23 ∣ n := (memP_iff_dvd 23 (by norm_num) (by norm_num) (by norm_num)).mp h23P
    have h23_erR : 23 ∈ P.erase R := Finset.mem_erase.mpr ⟨h23_ne_R, h23P⟩
    have hb_R23 : ∑ q ∈ (P.erase R).erase 23, (q + 1).factorization 3 ≤ 3 :=
      sum_erase_le h23_erR (fac3_pos_of_mod3_two (by norm_num)) hb_R
    by_cases h5503 : 5503 ∣ n
    · have h5503P : 5503 ∈ P := (memP_iff_dvd 5503 (by norm_num) (by norm_num) (by norm_num)).mpr h5503
      have h43P : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 5503 h5503P (by norm_num)
      have h11P : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 43 h43P (by norm_num)
      have h43n : 43 ∣ n := (memP_iff_dvd 43 (by norm_num) (by norm_num) (by norm_num)).mp h43P
      have h11n : 11 ∣ n := (memP_iff_dvd 11 (by norm_num) (by norm_num) (by norm_num)).mp h11P
      have h11_er : 11 ∈ (P.erase R).erase 23 :=
        Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨h11_ne_R, h11P⟩⟩
      have hb_R2311 : ∑ q ∈ ((P.erase R).erase 23).erase 11, (q + 1).factorization 3 ≤ 2 :=
        sum_erase_le h11_er (fac3_pos_of_mod3_two (by norm_num)) hb_R23
      have hsub1 : ((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R} ⊆
          ((P.erase R).erase 23).erase 11 := by
        intro x hx
        rw [← hP_eq] at hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxN⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN
        exact Finset.mem_erase.mpr ⟨hxN.1, Finset.mem_erase.mpr ⟨hxN.2.1, Finset.mem_erase.mpr ⟨hxN.2.2.2.2.2.2.2, hxP⟩⟩⟩
      have hbud1 : ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R},
          (q + 1).factorization 3 ≤ 2 :=
        (Finset.sum_le_sum_of_subset hsub1).trans hb_R2311
      have hn517 : ¬ (5 ∣ n ∧ 17 ∣ n) := by
        rintro ⟨h5n, h17n⟩
        have h5P : 5 ∈ (n.primeFactors.erase 2).erase 3 :=
          hP_eq ▸ (memP_iff_dvd 5 (by norm_num) (by norm_num) (by norm_num)).mpr h5n
        have h17P : 17 ∈ (n.primeFactors.erase 2).erase 3 :=
          hP_eq ▸ (memP_iff_dvd 17 (by norm_num) (by norm_num) (by norm_num)).mpr h17n
        have h5Q : 5 ∈ ((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R} := by
          refine Finset.mem_sdiff.mpr ⟨h5P, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, h5_ne_R, or_false]
          norm_num
        have h17Q : 17 ∈ ((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R} := by
          refine Finset.mem_sdiff.mpr ⟨h17P, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, h17_ne_R, or_false]
          norm_num
        exact kill_five_seventeen hbud1 h5Q h17Q
      have hall1 : ∀ p ∈ ({11, 23, 31, 43, 61, 367, 5503} : Finset ℕ), p ∣ n := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact (h1 n hn hiff he hd33 hnot117 hall1 hn517 hsat ⟨R, hRP_er, hR3, hR_ge, hRd, hbud1⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hsub2 : ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R} ⊆
          (P.erase R).erase 23 := by
        intro x hx
        rw [← hP_eq] at hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxN⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN
        exact Finset.mem_erase.mpr ⟨hxN.1, Finset.mem_erase.mpr ⟨hxN.2.2.2.2, hxP⟩⟩
      have hbud2 : ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
          (q + 1).factorization 3 ≤ 3 :=
        (Finset.sum_le_sum_of_subset hsub2).trans hb_R23
      have hall2 : ∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      exact (h2 n hn hiff he hd33 hnot117 h5503 hall2 hsat ⟨R, hRP_er, hR3, hR_ge, hRd, hbud2⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · by_cases h5503 : 5503 ∣ n
    · have h5503P : 5503 ∈ P := (memP_iff_dvd 5503 (by norm_num) (by norm_num) (by norm_num)).mpr h5503
      have h43P : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 5503 h5503P (by norm_num)
      have h11P : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 43 h43P (by norm_num)
      have h43n : 43 ∣ n := (memP_iff_dvd 43 (by norm_num) (by norm_num) (by norm_num)).mp h43P
      have h11n : 11 ∣ n := (memP_iff_dvd 11 (by norm_num) (by norm_num) (by norm_num)).mp h11P
      have h11_erR : 11 ∈ P.erase R := Finset.mem_erase.mpr ⟨h11_ne_R, h11P⟩
      have hb_R11 : ∑ q ∈ (P.erase R).erase 11, (q + 1).factorization 3 ≤ 3 :=
        sum_erase_le h11_erR (fac3_pos_of_mod3_two (by norm_num)) hb_R
      have hsub3 : ((n.primeFactors.erase 2).erase 3) \ {11, 31, 43, 61, 5503, R} ⊆
          (P.erase R).erase 11 := by
        intro x hx
        rw [← hP_eq] at hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxN⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN
        exact Finset.mem_erase.mpr ⟨hxN.1, Finset.mem_erase.mpr ⟨hxN.2.2.2.2.2, hxP⟩⟩
      have hbud3 : ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {11, 31, 43, 61, 5503, R},
          (q + 1).factorization 3 ≤ 3 :=
        (Finset.sum_le_sum_of_subset hsub3).trans hb_R11
      have hall3 : ∀ p ∈ ({11, 31, 43, 61, 5503} : Finset ℕ), p ∣ n := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
      exact (h3 n hn hiff he hd33 hnot117 h367 hall3 hsat ⟨R, hRP_er, hR3, hR_ge, hRd, hbud3⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hsub4 : ((n.primeFactors.erase 2).erase 3) \ {31, 61, R} ⊆ P.erase R := by
        intro x hx
        rw [← hP_eq] at hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxN⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxN
        exact Finset.mem_erase.mpr ⟨hxN.2.2, hxP⟩
      have hbud4 : ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {31, 61, R},
          (q + 1).factorization 3 ≤ 4 :=
        (Finset.sum_le_sum_of_subset hsub4).trans hb_R
      exact (h4 n hn hiff he hd33 hnot117 h367 h5503 h31n h61n hsat ⟨R, hRP_er, hR3, hR_ge, hRd, hbud4⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2
