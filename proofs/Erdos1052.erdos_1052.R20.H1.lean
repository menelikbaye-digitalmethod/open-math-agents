import OMAReductions.R_Erdos1052_erdos_1052_R20

/-!
# Exact Modulo-5 Cyclotomic Criterion and 5-Adic Valuation Conservation for Unitary Perfect Numbers

Proves `OMA.R_Erdos1052_erdos_1052_R20.H1`:

1. For every prime `p ≠ 5` and integer `e ≥ 1`, `5 ∣ 1 + p ^ e` holds if and only if either
   `p ≡ 4 (mod 5)` and `e` is odd, or `p ≡ 2, 3 (mod 5)` and `e ≡ 2 (mod 4)`.
2. For any `n > 0` satisfying `∏_{p ∈ n.primeFactors} (1 + p ^ v_p(n)) = 2 * n`, extracting the
   `5`-adic valuation yields exact conservation `v_5(n) = ∑_{p ∈ D₅(n)} v_5(1 + p ^ v_p(n))`,
   the cardinality bound `D₅(n).card ≤ v_5(n)`, non-divisibility equivalence `¬ 5 ∣ n ↔ D₅(n) = ∅`,
   the congruence forcing `v_2(n) % 4 = 2 → 5 ∣ n`, and the singleton donor characterization when
   `v_5(n) = 1`.
-/

open Finset
open scoped BigOperators

lemma r20_pow_mod_five (p e : ℕ) (hp : p % 5 ≠ 0) :
    p ^ e % 5 = (p % 5) ^ (e % 4) % 5 := by
  have hr : p % 5 < 5 := Nat.mod_lt p (by decide)
  have hpow4 : (p % 5) ^ 4 % 5 = 1 := by
    interval_cases h : p % 5
    · contradiction
    all_goals decide
  conv_lhs => rw [Nat.pow_mod, ← Nat.div_add_mod e 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
    hpow4, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

lemma r20_five_dvd_one_add_pow (p e : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (_he : 1 ≤ e) :
    5 ∣ 1 + p ^ e ↔
      (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2) := by
  have hp0 : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · omega
    · exact hp5 h.symm
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, r20_pow_mod_five p e hp0]
  have he2 : e % 2 = (e % 4) % 2 := by omega
  rw [he2]
  have hr : p % 5 < 5 := Nat.mod_lt p (by decide)
  have hm : e % 4 < 4 := Nat.mod_lt e (by decide)
  interval_cases h1 : p % 5 <;> interval_cases h2 : e % 4
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  all_goals decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R20.H1 := by
  refine ⟨r20_five_dvd_one_add_pow, ?_⟩
  intro n hn hprod
  dsimp only
  set D₅ := (n.primeFactors.erase 5).filter (fun p =>
    (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
    ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2))
  have h5p : Nat.Prime 5 := by decide
  have hfac_eq : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 =
      n.factorization 5 := by
    have hcongr := congrArg (fun m : ℕ => m.factorization 5) hprod
    have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    have hrhs : (2 * n).factorization 5 = n.factorization 5 := by
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]
    rw [hlhs, hrhs] at hcongr
    exact hcongr
  have hfac_erase : n.factorization 5 =
      ∑ p ∈ n.primeFactors.erase 5, (1 + p ^ n.factorization p).factorization 5 := by
    rw [← hfac_eq]
    by_cases h5 : 5 ∈ n.primeFactors
    · have h5_pos : 1 ≤ n.factorization 5 :=
        (h5p.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors h5)
      have hnot5 : ¬ 5 ∣ 1 + 5 ^ n.factorization 5 := by
        intro hdvd
        have h1 : 5 ∣ (1 + 5 ^ n.factorization 5) - 5 ^ n.factorization 5 :=
          Nat.dvd_sub hdvd (dvd_pow_self 5 (by omega))
        rw [Nat.add_sub_cancel] at h1
        exact h5p.not_dvd_one h1
      have hval0 : (1 + 5 ^ n.factorization 5).factorization 5 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnot5
      rw [← Finset.add_sum_erase n.primeFactors
        (fun p => (1 + p ^ n.factorization p).factorization 5) h5, hval0, zero_add]
    · rw [Finset.erase_eq_of_notMem h5]
  have hmem_D5 : ∀ p ∈ n.primeFactors.erase 5,
      p ∈ D₅ ↔ 5 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne5 : p ≠ 5 := Finset.ne_of_mem_erase hp
    have hp_pos : 1 ≤ n.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp_mem)
    rw [Finset.mem_filter]
    exact ⟨fun h => (r20_five_dvd_one_add_pow p (n.factorization p) hp_prime hp_ne5 hp_pos).mpr h.2,
      fun h => ⟨hp, (r20_five_dvd_one_add_pow p (n.factorization p) hp_prime hp_ne5 hp_pos).mp h⟩⟩
  have hsum : n.factorization 5 =
      ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 := by
    rw [hfac_erase]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp_erase hp_not
    have hnot : ¬ 5 ∣ 1 + p ^ n.factorization p := by
      intro hdvd
      exact hp_not ((hmem_D5 p hp_erase).mpr hdvd)
    exact Nat.factorization_eq_zero_of_not_dvd hnot
  have hcard : D₅.card ≤ n.factorization 5 := by
    rw [hsum]
    calc D₅.card
        = ∑ _p ∈ D₅, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_erase : p ∈ n.primeFactors.erase 5 := (Finset.mem_filter.mp hp).1
          have hdvd : 5 ∣ 1 + p ^ n.factorization p := (hmem_D5 p hp_erase).mp hp
          exact (h5p.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  have hndvd : ¬ 5 ∣ n ↔ D₅ = ∅ := by
    constructor
    · intro hnot5
      have h0 : n.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot5
      have hcard0 : D₅.card = 0 := by omega
      exact Finset.card_eq_zero.mp hcard0
    · intro hempty hdvd5
      have h1 : 1 ≤ n.factorization 5 := (h5p.dvd_iff_one_le_factorization hn.ne').mp hdvd5
      rw [hempty, Finset.sum_empty] at hsum
      omega
  have htwo : padicValNat 2 n % 4 = 2 → 5 ∣ n := by
    intro hmod2
    have hfac2 : n.factorization 2 = padicValNat 2 n :=
      Nat.factorization_def n Nat.prime_two
    have hpos2 : 1 ≤ n.factorization 2 := by omega
    have hdvd2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr hpos2
    have h2_mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd2, hn.ne'⟩
    have h2_erase : 2 ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h2_mem⟩
    have h2_D5 : 2 ∈ D₅ := Finset.mem_filter.mpr
      ⟨h2_erase, Or.inr ⟨Or.inl rfl, by omega⟩⟩
    have hne : D₅ ≠ ∅ := Finset.ne_empty_of_mem h2_D5
    by_contra hnot5
    exact hne (hndvd.mp hnot5)
  have hsingleton : n.factorization 5 = 1 ↔
      ∃ p₀ : ℕ, D₅ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 5 = 1 := by
    constructor
    · intro h1
      have hne : D₅.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        rw [hempty, Finset.sum_empty] at hsum
        omega
      have hc1 : D₅.card = 1 := by
        have hpos := Finset.card_pos.mpr hne
        omega
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
      rw [hp₀, Finset.sum_singleton] at hsum
      exact ⟨p₀, hp₀, hh1_eq h1 hsum⟩
    · rintro ⟨p₀, hp₀, hval⟩
      rw [hsum, hp₀, Finset.sum_singleton, hval]
  exact ⟨hsum, hcard, hndvd, htwo, hsingleton⟩
where
  hh1_eq {a b : ℕ} (ha : a = 1) (hab : a = b) : b = 1 := hab.symm.trans ha
