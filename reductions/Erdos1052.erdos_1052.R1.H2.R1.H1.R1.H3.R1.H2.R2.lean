import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
Structural reduction of step H2 of Erdos1052 H3 R1
Case where S has cardinality at least 2, S is not admissible, 3 divides n once,
and padicValNat 2 n is odd.

Proves unconditionally:
  1. Quantitative non-admissibility small-member theorem: some z in S satisfies
     z < 526 S.card (S.card + 3), and when S.card = 2 some z in S satisfies z <= 5251.
  2. Multiplicative-order and distinct-source theorem: for every prime d = 2 mod 3
     dividing padicValNat 2 n, some repeated odd prime r in S with r = 2 mod 3 and
     Even (n.factorization r) divides 2^d + 1, satisfies orderOf (2 : ZMod r) = 2 d
     and 2 d + 1 <= r, and maps injectively from d to r, bounding the count of
     2 mod 3 prime factors of padicValNat 2 n by the count of 2 mod 3 members of S.
  3. 3-simple odd-exponent ledger: 3 does not divide padicValNat 2 n, every simple odd
     prime factor p != 3 of n satisfies p mod 3 = 1, every z in S with z mod 3 = 2 has
     even exponent, and every z in S either has z^2 dividing 2^(padicValNat 2 n) + 1 or
     divides 1 + p^(n.factorization p) for an odd prime factor p != z of n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2)

-- H1: S has size 2 (min S <= 5251) and padicValNat 2 n has only 1 mod 3 prime factors (a = 1 mod 6).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → (∃ z ∈ S, z ≤ 5251) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H2: S has size 2 (min S <= 5251) and padicValNat 2 n has a 2 mod 3 prime divisor d.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → (∃ z ∈ S, z ≤ 5251) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    (∃ d : ℕ, d.Prime ∧ d % 3 = 2 ∧ d ∣ padicValNat 2 n) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ Even (n.factorization r) ∧
        orderOf (2 : ZMod r) = 2 * d ∧ 2 * d + 1 ≤ r ∧ r ∣ 2 ^ d + 1) →
    ((padicValNat 2 n).primeFactors.filter (fun d => d % 3 = 2)).card ≤
      (S.filter (fun r => r % 3 = 2)).card →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H3: S has size at least 3, with a member below 526 S.card (S.card + 3) and distinct-source bounds.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → (∃ z ∈ S, z < 526 * S.card * (S.card + 3)) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ Even (n.factorization r) ∧
        orderOf (2 : ZMod r) = 2 * d ∧ 2 * d + 1 ≤ r ∧ r ∣ 2 ^ d + 1) →
    ((padicValNat 2 n).primeFactors.filter (fun d => d % 3 = 2)).card ≤
      (S.filter (fun r => r % 3 = 2)).card →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- Section 1. Quantitative non-admissibility bounds.

lemma ratio_antitone {k a b : ℚ} (hk : 0 ≤ k) (ha : 2 + k < a) (hab : a ≤ b) :
    (b + 1) / (b - 2 - k) ≤ (a + 1) / (a - 2 - k) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma pow_z0_bound {k : ℕ} (hk : 2 ≤ k) :
    ∀ j : ℕ, j ≤ k →
      (((526 * (k : ℚ) * ((k : ℚ) + 3)) + 1) /
        ((526 * (k : ℚ) * ((k : ℚ) + 3)) - 2 - (k : ℚ))) ^ j ≤
        (2101 * (k : ℚ)) / (2101 * (k : ℚ) - 4 * (j : ℚ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hk_pos : (0 : ℚ) < 2101 * (k : ℚ) := by positivity
    simp [div_self hk_pos.ne']
  | succ j ih =>
    intro hjk
    have hih := ih (by omega)
    have hk_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hj_q : (0 : ℚ) ≤ (j : ℚ) := by positivity
    have hj1_le : (j : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hjk
    set z0 : ℚ := 526 * (k : ℚ) * ((k : ℚ) + 3)
    have hz0_den : 0 < z0 - 2 - (k : ℚ) := by nlinarith
    have hden_j : 0 < 2101 * (k : ℚ) - 4 * (j : ℚ) := by linarith
    have hden_j1 : 0 < 2101 * (k : ℚ) - 4 * ((j + 1 : ℕ) : ℚ) := by
      push_cast
      linarith
    have hstep : (z0 + 1) / (z0 - 2 - (k : ℚ)) ≤
        (2101 * (k : ℚ) - 4 * (j : ℚ)) / (2101 * (k : ℚ) - 4 * ((j + 1 : ℕ) : ℚ)) := by
      rw [div_le_div_iff₀ hz0_den hden_j1]
      push_cast
      nlinarith
    rw [pow_succ]
    have hr_nn : 0 ≤ (z0 + 1) / (z0 - 2 - (k : ℚ)) := div_nonneg (by nlinarith) hz0_den.le
    have hmul : ((z0 + 1) / (z0 - 2 - (k : ℚ))) ^ j * ((z0 + 1) / (z0 - 2 - (k : ℚ))) ≤
        ((2101 * (k : ℚ)) / (2101 * (k : ℚ) - 4 * (j : ℚ))) *
          ((2101 * (k : ℚ) - 4 * (j : ℚ)) / (2101 * (k : ℚ) - 4 * ((j + 1 : ℕ) : ℚ))) :=
      mul_le_mul hih hstep hr_nn (div_nonneg (by positivity) hden_j.le)
    have hcancel :
        ((2101 * (k : ℚ)) / (2101 * (k : ℚ) - 4 * (j : ℚ))) *
          ((2101 * (k : ℚ) - 4 * (j : ℚ)) / (2101 * (k : ℚ) - 4 * ((j + 1 : ℕ) : ℚ))) =
        (2101 * (k : ℚ)) / (2101 * (k : ℚ) - 4 * ((j + 1 : ℕ) : ℚ)) := by
      have h1 : 2101 * (k : ℚ) - 4 * (j : ℚ) ≠ 0 := hden_j.ne'
      have h2 : 2101 * (k : ℚ) - 4 * ((j + 1 : ℕ) : ℚ) ≠ 0 := hden_j1.ne'
      field_simp
    exact hmul.trans_eq hcancel

lemma exists_small_member {S : Finset ℕ} (hc : 2 ≤ S.card)
    (hna : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    ∃ z ∈ S, z < 526 * S.card * (S.card + 3) := by
  by_contra hall
  have hall' : ∀ z ∈ S, 526 * S.card * (S.card + 3) ≤ z :=
    fun z hz => Nat.not_lt.mp fun hlt => hall ⟨z, hz, hlt⟩
  apply hna
  refine ⟨fun z hz => by have := hall' z hz; exact ⟨by nlinarith, by nlinarith⟩, ?_⟩
  set k := S.card
  have hk_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hc
  set z0 : ℚ := 526 * (k : ℚ) * ((k : ℚ) + 3)
  have hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ≤
      ∏ _z ∈ S, ((z0 + 1) / (z0 - 2 - (k : ℚ))) := by
    apply Finset.prod_le_prod
    · intro z hz
      have hz_ge : z0 ≤ (z : ℚ) := by
        dsimp [z0]
        exact_mod_cast hall' z hz
      exact div_nonneg (by nlinarith) (by nlinarith)
    · intro z hz
      have hz_ge : z0 ≤ (z : ℚ) := by
        dsimp [z0]
        exact_mod_cast hall' z hz
      exact ratio_antitone (by positivity) (by nlinarith) hz_ge
  rw [Finset.prod_const] at hprod
  have hpow := pow_z0_bound hc k (le_refl k)
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  have hfin : (2101 * (k : ℚ)) / (2101 * (k : ℚ) - 4 * (k : ℚ)) = 2101 / 2097 := by
    field_simp
    ring
  exact hprod.trans (hpow.trans_eq hfin)

lemma exists_le_5251_of_card_two {S : Finset ℕ} (hc2 : S.card = 2)
    (hna : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    ∃ z ∈ S, z ≤ 5251 := by
  by_contra hall
  have hall' : ∀ z ∈ S, 5252 ≤ z :=
    fun z hz => Nat.lt_of_not_ge fun hle => hall ⟨z, hz, hle⟩
  apply hna
  refine ⟨fun z hz => by have := hall' z hz; omega, ?_⟩
  rw [hc2]
  have hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((2 : ℕ) : ℚ))) ≤
      ∏ _z ∈ S, ((5253 : ℚ) / 5248) := by
    apply Finset.prod_le_prod
    · intro z hz
      have hz_ge : (5252 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hall' z hz
      push_cast
      exact div_nonneg (by linarith) (by linarith)
    · intro z hz
      have hz_ge : (5252 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hall' z hz
      push_cast
      have hstep := ratio_antitone (k := 2) (by norm_num) (a := 5252) (b := (z : ℚ)) (by norm_num) hz_ge
      norm_num at hstep ⊢
      exact hstep
  rw [Finset.prod_const, hc2] at hprod
  exact hprod.trans (by norm_num)

-- Section 2. Multiplicative order of 2 modulo r and distinct-source cardinality bound.

lemma eq_two_mul_of_dvd_two_mul_prime {m d : ℕ} (hd : d.Prime) (hm : m ∣ 2 * d)
    (hm2 : ¬ m ∣ 2) (hmd : ¬ m ∣ d) : m = 2 * d := by
  have hd_dvd_m : d ∣ m := by
    by_contra hnd
    have hcop : Nat.Coprime m d := (hd.coprime_iff_not_dvd.mpr hnd).symm
    exact hm2 (hcop.dvd_of_dvd_mul_right hm)
  obtain ⟨k, rfl⟩ := hd_dvd_m
  have hk2 : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hd.pos (by rw [mul_comm 2 d] at hm; exact hm)
  have hkle : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk2
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hm
    exact hd.ne_zero hm
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hmd
    exact hmd dvd_rfl
  have hk_eq : k = 2 := by omega
  rw [hk_eq, mul_comm]

lemma zmod_zero_iff_dvd {a r : ℕ} : ((a : ℕ) : ZMod r) = 0 ↔ r ∣ a := by
  have h := ZMod.natCast_eq_natCast_iff a 0 r
  rw [Nat.cast_zero] at h
  exact h.trans ⟨fun hm => Nat.dvd_of_mod_eq_zero hm, fun hd => Nat.mod_eq_zero_of_dvd hd⟩

lemma orderOf_two_eq_two_mul {d r : ℕ} (hd : d.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hrd : r ∣ 2 ^ d + 1) : orderOf (2 : ZMod r) = 2 * d ∧ 2 * d + 1 ≤ r := by
  have hz0 : ((2 ^ d + 1 : ℕ) : ZMod r) = 0 := zmod_zero_iff_dvd.mpr hrd
  push_cast at hz0
  have h2d_neg : (2 : ZMod r) ^ d = -1 := eq_neg_of_add_eq_zero_left hz0
  have hpow2d : (2 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm 2 d, pow_mul, h2d_neg]
    norm_num
  have hdvd2d : orderOf (2 : ZMod r) ∣ 2 * d := orderOf_dvd_of_pow_eq_one hpow2d
  have hnd2 : ¬ orderOf (2 : ZMod r) ∣ 2 := by
    intro h2
    have hp2 : (2 : ZMod r) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp h2
    have h3z : ((3 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination hp2
    have hr_dvd_3 : r ∣ 3 := zmod_zero_iff_dvd.mp h3z
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr_dvd_3)
  have hndd : ¬ orderOf (2 : ZMod r) ∣ d := by
    intro hdd
    have hpd : (2 : ZMod r) ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp hdd
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      rw [hpd] at hz0
      exact_mod_cast hz0
    have hr_dvd_2 : r ∣ 2 := zmod_zero_iff_dvd.mp h2z
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_dvd_2)
  have hord : orderOf (2 : ZMod r) = 2 * d := eq_two_mul_of_dvd_two_mul_prime hd hdvd2d hnd2 hndd
  have hcop2r : (2 : ℕ).Coprime r := (cop2 hr hr2).symm
  have hflt_mod : 2 ^ (r - 1) ≡ 1 [MOD r] := by
    rw [← Nat.totient_prime hr]
    exact Nat.ModEq.pow_totient hcop2r
  have hflt_z : ((2 ^ (r - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hflt_mod
  push_cast at hflt_z
  have hdvd_rm1 : 2 * d ∣ r - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hflt_z
  have hr_ge3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hle_rm1 : 2 * d ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd_rm1
  exact ⟨hord, by omega⟩

lemma card_divisors_mod3_le {a : ℕ} {S : Finset ℕ}
    (hsrc : ∀ d : ℕ, d.Prime → d ∣ a → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ orderOf (2 : ZMod r) = 2 * d) :
    (a.primeFactors.filter (fun d => d % 3 = 2)).card ≤
      (S.filter (fun r => r % 3 = 2)).card := by
  set D := a.primeFactors.filter (fun d => d % 3 = 2)
  set R := S.filter (fun r => r % 3 = 2)
  have hex : ∀ d ∈ D, ∃ r ∈ R, orderOf (2 : ZMod r) = 2 * d := by
    intro d hdD
    obtain ⟨hd_pf, hd3⟩ := Finset.mem_filter.mp hdD
    obtain ⟨r, hrS, hr3, hord⟩ :=
      hsrc d (Nat.prime_of_mem_primeFactors hd_pf) (Nat.dvd_of_mem_primeFactors hd_pf) hd3
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hr3⟩, hord⟩
  refine Finset.card_le_card_of_injOn
    (fun d => if h : ∃ r ∈ R, orderOf (2 : ZMod r) = 2 * d then Classical.choose h else 0) ?_ ?_
  · intro d hdD
    have hd_ex := hex d hdD
    simp only [dif_pos hd_ex]
    exact Finset.mem_coe.mpr (Classical.choose_spec hd_ex).1
  · intro d1 hd1 d2 hd2 heq
    have h1 := hex d1 (Finset.mem_coe.mp hd1)
    have h2 := hex d2 (Finset.mem_coe.mp hd2)
    simp only [dif_pos h1, dif_pos h2] at heq
    have ho1 := (Classical.choose_spec h1).2
    have ho2 := (Classical.choose_spec h2).2
    rw [heq] at ho1
    omega

-- Section 3. Ledger invariants and repeated-prime sources.

lemma source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz2 : z ≠ 2)
    (hzz : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf] at E
  by_cases hex : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p
  · exact Or.inr hex
  · left
    have hR : ¬ z ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      intro hd
      obtain ⟨p, hp, hzp⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
      have hp1 := Finset.mem_of_mem_erase hp
      by_cases hpz : p = z
      · subst hpz
        have he := fact_pos hp1
        have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
        have : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rw [add_comm]; exact hzp)
        exact hz.one_lt.ne' (Nat.dvd_one.mp this)
      · exact hex ⟨p, hp1, Finset.ne_of_mem_erase hp, hpz, hzp⟩
    have hcop : Nat.Coprime (z ^ 2) (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hz).mpr hR)
    have hd : z ^ 2 ∣ (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [E]
      exact Dvd.dvd.mul_left hzz 2
    have := hcop.dvd_of_dvd_mul_right hd
    rwa [add_comm, fact2_eq n] at this

lemma mod6_and_all_mod3_one {a : ℕ} (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0)
    (hno : ¬ ∃ d : ℕ, d.Prime ∧ d % 3 = 2 ∧ d ∣ a) :
    a % 6 = 1 ∧ (∀ d : ℕ, d.Prime → d ∣ a → d % 3 = 1) := by
  have ha3_ne2 : a % 3 ≠ 2 := by
    intro h2
    obtain ⟨d, hd, hda, hd3⟩ := exists_prime_mod3 a h2
    exact hno ⟨d, hd, hd3, hda⟩
  refine ⟨by omega, fun d hd hda => ?_⟩
  have hd3_ne0 : d % 3 ≠ 0 := by
    intro h0
    have hd3_eq : d = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    subst hd3_eq
    exact ha3 (Nat.mod_eq_zero_of_dvd hda)
  have hd3_ne2 : d % 3 ≠ 2 := fun h2 => hno ⟨d, hd, h2, hda⟩
  omega

-- Section 4. Main reduction theorem.

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n hn S hS hc hna hf3 ha2 ha3 hsimp2 hz2 hd_old => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnd3 : ¬ 3 ∣ padicValNat 2 n := fun hd => ha3 (Nat.mod_eq_zero_of_dvd hd)
  have h3_not_S : 3 ∉ S := by
    intro h3S
    obtain ⟨_, _, h9⟩ := (hS 3).mp h3S
    have hge2 : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9
    omega
  have hp_mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1 := by
    intro p hp hp2 hp3 hpS
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hfp1 : n.factorization p = 1 := by
      have hge1 := fact_pos hp
      have hlt2 : ¬ 2 ≤ n.factorization p := fun hge2 =>
        hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hge2⟩)
      omega
    have hp_ne2_mod3 := hsimp2 p hp hp2 hfp1
    have hp_ne0_mod3 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  have hz_even : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    fun z hz hzm => Nat.even_iff.mpr (hz2 z hz hzm)
  have hsrc_rep : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
    intro z hz
    obtain ⟨hzp, hz_ne2, hzz⟩ := (hS z).mp hz
    exact source_of_repeated hn hzp hz_ne2 hzz
  have hd_full : ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ Even (n.factorization r) ∧
        orderOf (2 : ZMod r) = 2 * d ∧ 2 * d + 1 ≤ r ∧ r ∣ 2 ^ d + 1 := by
    intro d hdp hda hd3
    obtain ⟨r, hrS, hr3, hrd⟩ := hd_old d hdp hda hd3
    obtain ⟨hrp, hr2, _⟩ := (hS r).mp hrS
    have hr_ne3 : r ≠ 3 := fun h => h3_not_S (h ▸ hrS)
    obtain ⟨hord, hle⟩ := orderOf_two_eq_two_mul hdp hrp hr2 hr_ne3 hrd
    exact ⟨r, hrS, hr3, hz_even r hrS hr3, hord, hle, hrd⟩
  have hcard_le :
      ((padicValNat 2 n).primeFactors.filter (fun d => d % 3 = 2)).card ≤
        (S.filter (fun r => r % 3 = 2)).card :=
    card_divisors_mod3_le (fun d hdp hda hd3 => by
      obtain ⟨r, hrS, hr3, _, hord, _, _⟩ := hd_full d hdp hda hd3
      exact ⟨r, hrS, hr3, hord⟩)
  rcases eq_or_lt_of_le hc with hc_eq2 | hc_gt2
  · have hc2 : S.card = 2 := hc_eq2.symm
    have hz5251 : ∃ z ∈ S, z ≤ 5251 := exists_le_5251_of_card_two hc2 hna
    by_cases hd2_ex : ∃ d : ℕ, d.Prime ∧ d % 3 = 2 ∧ d ∣ padicValNat 2 n
    · exact (h2 n hn S hS hc2 hz5251 hna hf3 ha2 hnd3 hd2_ex hd_full hcard_le hp_mod3 hz_even hsrc_rep).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨ha6, hd_all1⟩ := mod6_and_all_mod3_one ha2 ha3 hd2_ex
      exact (h1 n hn S hS hc2 hz5251 hna hf3 ha6 hd_all1 hp_mod3 hz_even hsrc_rep).trans
        (le_max_left _ _)
  · have hc3 : 3 ≤ S.card := hc_gt2
    have hz_sm : ∃ z ∈ S, z < 526 * S.card * (S.card + 3) := exists_small_member hc hna
    exact (h3 n hn S hS hc3 hz_sm hna hf3 ha2 hnd3 hd_full hcard_le hp_mod3 hz_even hsrc_rep).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2
