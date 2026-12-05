import OMAReductions.R_Erdos1052_erdos_1052_R5

/-!
# Reduction of `Erdos1052.erdos_1052.R5.H2`: exact 2-adic balance and exponent-parity dichotomy

Target `OMA.R_Erdos1052_erdos_1052_R5.H2` asks for a threshold `A` such that whenever `n` is
unitary perfect with `A < padicValNat 2 n`, every prime factor `q ∣ n` satisfies
`q ≤ 2 * padicValNat 2 n`.

We prove unconditionally:
1. Exact 2-adic balance (`sum_padicValNat_two_eq`):
   `∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1`.
2. Odd-exponent divisibility & 2-adic budget (`odd_exp_succ_dvd` and `odd_exp_two_adic_budget`):
   if an odd prime `q ∣ n` has `Odd (n.factorization q)`, then `q + 1 ∣ 2 * n` and
   `padicValNat 2 (q + 1) + ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n + 1`.
3. Even-exponent quadratic-reciprocity structure (`even_exp_structure`):
   if an odd prime `q ∣ n` has `Even (n.factorization q)`, then `q ^ 2 ∣ n`,
   `padicValNat 2 (1 + q ^ n.factorization q) = 1`, `(1 + q ^ n.factorization q) / 2 ∣ n`, and
   every prime factor `r` of `(1 + q ^ n.factorization q) / 2` satisfies `r ∣ n`, `r % 4 = 1`,
   and `r ≠ q`.
4. The prime `q = 2` automatically satisfies `2 ≤ 2 * padicValNat 2 n` via `one_le_padicValNat_two`.

This splits `R5.H2` into:
- `H1`: bounding odd-exponent prime factors `q ∣ n` given exact 2-adic balance, `q + 1 ∣ 2 * n`,
  and the 2-adic budget `v_2(q + 1) + (ω_odd(n) - 1) ≤ v_2(n) + 1`.
- `H2`: bounding even-exponent prime factors `q ∣ n` given exact 2-adic balance, `q ^ 2 ∣ n`,
  `v_2(1 + q ^ e) = 1`, `(1 + q ^ e) / 2 ∣ n`, and every prime divisor of `(1 + q ^ e) / 2`
  dividing `n`, distinct from `q`, and congruent to `1 (mod 4)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2

open OMA.R_Erdos1052_erdos_1052_R5

/-- Odd-exponent regime: no large prime factor `q > 2 * v_2(n)` occurs with odd exponent in `n`,
given exact 2-adic balance, `q + 1 ∣ 2 * n`, and the 2-adic valuation budget. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ∣ n → Odd (n.factorization q) →
      q + 1 ∣ 2 * n →
      padicValNat 2 (q + 1) + ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n + 1 →
      q ≤ 2 * padicValNat 2 n

/-- Even-exponent regime: no large prime factor `q > 2 * v_2(n)` occurs with even exponent in `n`,
given exact 2-adic balance, `q ^ 2 ∣ n`, `v_2(1 + q^e) = 1`, `(1 + q^e) / 2 ∣ n`, and all prime
factors of `(1 + q^e) / 2` dividing `n`, distinct from `q`, and congruent to `1 (mod 4)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
      q ^ 2 ∣ n →
      padicValNat 2 (1 + q ^ n.factorization q) = 1 →
      (1 + q ^ n.factorization q) / 2 ∣ n →
      (∀ r : ℕ, r.Prime → r ∣ (1 + q ^ n.factorization q) / 2 →
        r ∣ n ∧ r % 4 = 1 ∧ r ≠ q) →
      q ≤ 2 * padicValNat 2 n

lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma padicValNat_two_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : a ≠ 0 := fun h0 => hb (zero_dvd_iff.mp (h0 ▸ hab))
  exact (padicValNat_dvd_iff_le hb).mp ((pow_padicValNat_dvd (p := 2) (n := a)).trans hab)

lemma one_le_padicValNat_two_of_odd_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.pow.add_one
  exact one_le_padicValNat_of_dvd (by positivity) hdvd

/-- Exact 2-adic balance identity for any unitary perfect number `n`. -/
theorem sum_padicValNat_two_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hval
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have he : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact ha1
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_left h2pow).mp hdiv
    norm_num at this
  have hzero : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd hodd2
  rw [hzero, zero_add, padicValNat_two_prod (fun _ _ => by positivity)] at hval
  omega

lemma succ_dvd_one_add_pow_odd {q e : ℕ} (hq : 1 ≤ q) (he : Odd e) :
    q + 1 ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    simp [add_comm]
  | succ k ih =>
    have hstep : 1 + q ^ (2 * (k + 1) + 1) =
        (q - 1) * (q + 1) * q ^ (2 * k + 1) + (1 + q ^ (2 * k + 1)) := by
      have hsq : (q - 1) * (q + 1) + 1 = q ^ 2 := by
        zify [hq]
        ring
      have hpow : q ^ (2 * (k + 1) + 1) = q ^ 2 * q ^ (2 * k + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← hsq]
      ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left (q + 1) (q - 1)) _) ih

/-- Odd-exponent prime factors satisfy `q + 1 ∣ 2 * n` and consume `v_2(q + 1)` from the 2-adic
balance budget. -/
theorem odd_exp_budget {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : q ≠ 2) (hodd : Odd (n.factorization q)) :
    q + 1 ∣ 2 * n ∧
    padicValNat 2 (q + 1) + ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := hn.2
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩
  have hqerase : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hqmem⟩
  have hdvd1 : q + 1 ∣ 1 + q ^ n.factorization q := succ_dvd_one_add_pow_odd hq.one_lt.le hodd
  have hdvd2 : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqmem
  refine ⟨hdvd1.trans hdvd2, ?_⟩
  have hsum := sum_padicValNat_two_eq hn
  rw [← Finset.add_sum_erase _ _ hqerase] at hsum
  have hle1 : padicValNat 2 (q + 1) ≤ padicValNat 2 (1 + q ^ n.factorization q) :=
    padicValNat_two_le_of_dvd (by positivity) hdvd1
  have hle2 : ((n.primeFactors.erase 2).erase q).card ≤
      ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat 2 (1 + p ^ n.factorization p) := by
    calc ((n.primeFactors.erase 2).erase q).card
        = ∑ _p ∈ (n.primeFactors.erase 2).erase q, 1 := by simp
      _ ≤ ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat 2 (1 + p ^ n.factorization p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
          exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hp'.2) hp'.1
  omega

/-- Even-exponent prime factors satisfy `q ^ 2 ∣ n`, `v_2(1 + q^e) = 1`, `(1 + q^e) / 2 ∣ n`,
and every prime factor of `(1 + q^e) / 2` divides `n`, is `≡ 1 (mod 4)`, and is distinct from `q`. -/
theorem even_exp_structure {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : q ≠ 2) (heven : Even (n.factorization q)) :
    q ^ 2 ∣ n ∧
    padicValNat 2 (1 + q ^ n.factorization q) = 1 ∧
    (1 + q ^ n.factorization q) / 2 ∣ n ∧
    (∀ r : ℕ, r.Prime → r ∣ (1 + q ^ n.factorization q) / 2 →
      r ∣ n ∧ r % 4 = 1 ∧ r ≠ q) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩
  have hepos : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hpos.ne' hqn
  obtain ⟨m, hm⟩ := heven
  have hm2 : 2 ≤ n.factorization q := by omega
  have hq2dvd : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hpos.ne').mpr hm2
  have hpow_sq : q ^ n.factorization q = (q ^ m) ^ 2 := by
    rw [hm, ← two_mul, mul_comm, pow_mul]
  have hqm_odd : Odd (q ^ m) := (hq.odd_of_ne_two hq2).pow
  have hmod4 : (1 + q ^ n.factorization q) % 4 = 2 := by
    rw [hpow_sq]
    obtain ⟨t, ht⟩ := hqm_odd
    rw [ht]
    have hsq : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
    omega
  have h2dvd : 2 ∣ 1 + q ^ n.factorization q := by omega
  have h4ndvd : ¬ 4 ∣ 1 + q ^ n.factorization q := by omega
  have hv2_ge : 1 ≤ padicValNat 2 (1 + q ^ n.factorization q) :=
    one_le_padicValNat_of_dvd (by positivity) h2dvd
  have hv2_lt : padicValNat 2 (1 + q ^ n.factorization q) < 2 := by
    by_contra hge
    have hle2 : 2 ≤ padicValNat 2 (1 + q ^ n.factorization q) := by omega
    have h4 : 2 ^ 2 ∣ 1 + q ^ n.factorization q :=
      (padicValNat_dvd_iff_le (by positivity)).mpr hle2
    exact h4ndvd (by simpa using h4)
  have hv2 : padicValNat 2 (1 + q ^ n.factorization q) = 1 := by omega
  have hhalf_mul : 2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q :=
    Nat.mul_div_cancel' h2dvd
  have hdiv_prod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqmem
  have hhalf_dvd : (1 + q ^ n.factorization q) / 2 ∣ n := by
    rw [← hhalf_mul] at hdiv_prod
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdiv_prod
  refine ⟨hq2dvd, hv2, hhalf_dvd, ?_⟩
  intro r hr hrhalf
  have hrn : r ∣ n := hrhalf.trans hhalf_dvd
  have hr_full : r ∣ 1 + q ^ n.factorization q := by
    rw [← hhalf_mul]
    exact dvd_mul_of_dvd_right hrhalf 2
  have hr_ne_q : r ≠ q := by
    intro hreq
    subst hreq
    have hqpow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    have h1 := (Nat.dvd_add_left hqpow).mp hr_full
    exact hr.not_dvd_one h1
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    subst hr2
    have h4 : 4 ∣ 1 + q ^ n.factorization q := by
      rw [← hhalf_mul]
      obtain ⟨u, hu⟩ := hrhalf
      exact ⟨u, by linarith⟩
    exact h4ndvd h4
  have hr_mod4 : r % 4 = 1 := by
    haveI : Fact r.Prime := ⟨hr⟩
    have hzero : ((1 + (q ^ m) ^ 2 : ℕ) : ZMod r) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← hpow_sq]
      exact hr_full
    have hsq : ((q ^ m : ℕ) : ZMod r) ^ 2 = -1 := by
      push_cast at hzero ⊢
      linear_combination hzero
    have hne3 : r % 4 ≠ 3 :=
      (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp ⟨((q ^ m : ℕ) : ZMod r), by
        simpa [sq] using hsq.symm⟩
    have hrodd : r % 2 = 1 := hr.mod_two_eq_one_iff_ne_two.mpr hr_ne_2
    omega
  exact ⟨hrn, hr_mod4, hr_ne_q⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n hn hgt q hq hqn => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    have ha1 := one_le_padicValNat_two hn
    omega
  · have hsum := sum_padicValNat_two_eq hn
    rcases Nat.even_or_odd (n.factorization q) with heven | hodd
    · obtain ⟨hq2dvd, hv2, hhalf, hprimes⟩ := even_exp_structure hn hq hqn hq2 heven
      exact hA2 n hn (lt_of_le_of_lt (le_max_right _ _) hgt) hsum q hq hqn heven
        hq2dvd hv2 hhalf hprimes
    · obtain ⟨hsucc, hbud⟩ := odd_exp_budget hn hq hqn hq2 hodd
      exact hA1 n hn (lt_of_le_of_lt (le_max_left _ _) hgt) hsum q hq hqn hodd hsucc hbud

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2
