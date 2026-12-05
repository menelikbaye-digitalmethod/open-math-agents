import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1

/-!
Dyadic-sum conservation and Mersenne/composite dichotomy reduction for
`Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H2`.

Unconditionally proved below:
1. `prime_pow_of_card_one`: Rewrites `d` as `q ^ j` (`q` odd prime, `j ≥ 1`) with `2 ^ k * q ≠ q ^ j * (q + 1)`.
2. `sum_two_adic_eq`: Proves `∑ p ∈ T, (p + 1).factorization 2 = a + 1 - k`.
3. `mersenne_gt_three_parent`: Any Mersenne prime `p ∈ T` with `3 ≤ (p + 1).factorization 2`
   cannot divide `2 ^ a + 1`, so it must divide `1 + r` for some `r ∈ T`.
4. `non_mersenne_odd_divisor`: Any non-Mersenne prime `p ∈ T` (`ordCompl[2] (p + 1) ≠ 1`)
   has an odd prime factor of `p + 1` belonging to `{q}` or `T`.

This splits the jump bound `H2` cleanly into:
- `H1`: Uniform dyadic valuation bound for Mersenne primes `p ∈ T`, and
- `H2`: Uniform dyadic valuation bound for non-Mersenne primes `p ∈ T`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1

private lemma prime_pow_of_card_one {d : ℕ} (hodd : Odd d) (_hgt : 1 < d)
    (hcard : d.primeFactors.card = 1) :
    ∃ q j : ℕ, q.Prime ∧ q ≠ 2 ∧ 1 ≤ j ∧ d = q ^ j := by
  have hd0 : d ≠ 0 := hodd.pos.ne'
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hcard
  have hq_mem : q ∈ d.primeFactors := by rw [hq_pf]; exact Finset.mem_singleton_self q
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq2 : q ≠ 2 := by
    intro h2
    have hd2 : 2 ∣ d := h2 ▸ Nat.dvd_of_mem_primeFactors hq_mem
    obtain ⟨m, hm⟩ := hodd
    omega
  set j : ℕ := d.factorization q
  have hj1 : 1 ≤ j := hq.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hq_mem)
  have hd_eq : d = q ^ j := by
    have hprod := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization, hq_pf, Finset.prod_singleton] at hprod
    exact hprod.symm
  exact ⟨q, j, hq, hq2, hj1, hd_eq⟩

private lemma factorization_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  classical
  have hne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ T, p.factorization r = ∑ p ∈ T, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hT p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq T r (fun _ => (1 : ℕ))]

private lemma sum_two_adic_eq {q j k a : ℕ} {T : Finset ℕ}
    (ha1 : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    ∑ p ∈ T, (p + 1).factorization 2 = a + 1 - k := by
  have h2a_odd : ¬ 2 ∣ 2 ^ a + 1 := by
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hv_seed : (2 ^ a + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2a_odd
  have hprod1_ne : ∏ p ∈ T, (1 + p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hprod_ne : ∏ p ∈ T, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have h2_notin : 2 ∉ T := fun h => (hT 2 h).2.1 rfl
  have hlhs := congrArg (fun n : ℕ => n.factorization 2) heq
  rw [Nat.factorization_mul (by positivity) hprod1_ne,
    Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
    Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    hv_seed, zero_add, Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm,
    factorization_prod_primes (fun p hp => (hT p hp).1) 2] at hlhs
  simp only [h2_notin, ↓reduceIte, add_zero] at hlhs
  rw [Nat.factorization_prod fun p _ => by omega, Finsupp.finsetSum_apply] at hlhs
  have hcongr : ∑ p ∈ T, (1 + p).factorization 2 = ∑ p ∈ T, (p + 1).factorization 2 :=
    Finset.sum_congr rfl fun p _ => by rw [add_comm]
  exact hcongr ▸ hlhs

private lemma mersenne_gt_three_parent {q j k a p : ℕ} {T : Finset ℕ}
    (_ha1 : 1 ≤ a) (_hq : q.Prime)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (heq : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r)
    (hp : p ∈ T) (hmers : ordCompl[2] (p + 1) = 1) (hm3 : 3 ≤ (p + 1).factorization 2) :
    ∃ r ∈ T, p ∣ 1 + r := by
  have hp1 : p.Prime := (hT p hp).1
  have hnot_seed : ¬ p ∣ 2 ^ a + 1 := by
    intro hdvd
    set m := (p + 1).factorization 2
    have hsplit : 2 ^ m = p + 1 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
      rw [hmers, mul_one] at h
      exact h
    set b := a / m
    set rem := a % m
    have ha_eq : a = m * b + rem := (Nat.div_add_mod a m).symm
    have hrem_lt : rem < m := Nat.mod_lt a (by omega)
    have h1_le : 1 ≤ 2 ^ (m * b) := Nat.one_le_pow _ 2 (by decide)
    have hpow_dvd : p ∣ 2 ^ (m * b) - 1 := by
      induction b with
      | zero => simp
      | succ n ih =>
        have hn1 : 1 ≤ 2 ^ (m * n) := Nat.one_le_pow _ 2 (by decide)
        have hsub : (2 ^ m - 1) * 2 ^ (m * n) = 2 ^ (m * (n + 1)) - 2 ^ (m * n) := by
          rw [Nat.sub_mul, one_mul, Nat.mul_succ, pow_add, mul_comm (2 ^ (m * n)) (2 ^ m)]
        have hle_pow : 2 ^ (m * n) ≤ 2 ^ (m * (n + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m (Nat.le_succ n))
        have hstep : 2 ^ (m * (n + 1)) - 1 = (2 ^ m - 1) * 2 ^ (m * n) + (2 ^ (m * n) - 1) := by
          rw [hsub]
          omega
        rw [hstep]
        exact dvd_add (dvd_mul_of_dvd_left (by rw [show 2 ^ m - 1 = p by omega]) _) ih
    have hdiff_dvd : p ∣ 2 ^ a - 2 ^ rem := by
      obtain ⟨w, hw⟩ := hpow_dvd
      refine ⟨w * 2 ^ rem, ?_⟩
      have hmul_sub : (2 ^ (m * b) - 1) * 2 ^ rem = 2 ^ a - 2 ^ rem := by
        rw [Nat.sub_mul, one_mul, ← pow_add, ← ha_eq]
      calc
        2 ^ a - 2 ^ rem = (2 ^ (m * b) - 1) * 2 ^ rem := hmul_sub.symm
        _ = (p * w) * 2 ^ rem := by rw [hw]
        _ = p * (w * 2 ^ rem) := by ring
    obtain ⟨v, hv⟩ := hdvd
    obtain ⟨u, hu⟩ := hdiff_dvd
    have hpow_le : 2 ^ rem ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    have hrem1 : 1 ≤ 2 ^ rem := Nat.one_le_pow _ 2 (by decide)
    have hlt_mul : p * u < p * v := by
      rw [← hu, ← hv]
      omega
    have huv : u ≤ v := by
      by_contra hcon
      have hv_lt : v < u := by omega
      have : p * v < p * u := Nat.mul_lt_mul_of_pos_left hv_lt hp1.pos
      omega
    have hrem_dvd : p ∣ 2 ^ rem + 1 := by
      refine ⟨v - u, ?_⟩
      rw [Nat.mul_sub, ← hv, ← hu]
      omega
    have hle_p : p ≤ 2 ^ rem + 1 := Nat.le_of_dvd (by positivity) hrem_dvd
    have h2r_le : 2 ^ rem ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4_le : 4 ≤ 2 ^ (m - 1) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    omega
  have hp_rhs : p ∣ (2 ^ a + 1) * ∏ r ∈ T, (1 + r) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hp) _
  have hcop : Nat.Coprime p (2 ^ a + 1) := hp1.coprime_iff_not_dvd.mpr hnot_seed
  have hp_prod : p ∣ ∏ r ∈ T, (1 + r) := hcop.dvd_of_dvd_mul_left hp_rhs
  exact (hp1.prime.dvd_finsetProd_iff (fun r => 1 + r)).mp hp_prod

private lemma non_mersenne_odd_divisor {q j k a p : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (heq : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r)
    (hp : p ∈ T) (hcomp : ordCompl[2] (p + 1) ≠ 1) :
    q ∣ p + 1 ∨ ∃ r ∈ T, r ∣ p + 1 := by
  obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hcomp
  have hr2 : r ≠ 2 := fun h2 =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : p + 1 ≠ 0) (h2 ▸ hrdvd)
  have hr_dvd : r ∣ p + 1 := hrdvd.trans (Nat.ordCompl_dvd (p + 1) 2)
  by_cases hrq : r = q
  · exact Or.inl (hrq ▸ hr_dvd)
  · right
    have hr_rhs : r ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x := by
      rw [← heq]
      have hr_1p : r ∣ 1 + p := by rwa [add_comm]
      exact dvd_mul_of_dvd_right (hr_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _
    have hcop2 : Nat.Coprime r (2 ^ (a + 1 - k)) :=
      (hrp.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
    have hcopq : Nat.Coprime r (q ^ j) :=
      (hrp.coprime_iff_not_dvd.mpr fun h => hrq ((hq.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
    have hr_prod : r ∣ ∏ x ∈ T, x := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hr_rhs
    obtain ⟨x, hxT, hrx⟩ := (hrp.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp hr_prod
    have hreq : r = x := ((hT x hxT).1.dvd_iff_eq hrp.ne_one).mp hrx |>.symm
    exact ⟨x, hxT, hreq ▸ hr_dvd⟩

/-- Uniform bound on `(p + 1).factorization 2` for Mersenne primes `p ∈ T`. -/
def H1 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ J : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      ∑ p ∈ T, (p + 1).factorization 2 = a + 1 - k →
      (∀ p ∈ T, ordCompl[2] (p + 1) = 1 → 3 ≤ (p + 1).factorization 2 → ∃ r ∈ T, p ∣ 1 + r) →
      ∀ p ∈ T, ordCompl[2] (p + 1) = 1 → (p + 1).factorization 2 ≤ J

/-- Uniform bound on `(p + 1).factorization 2` for non-Mersenne primes `p ∈ T`. -/
def H2 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ J : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      ∑ p ∈ T, (p + 1).factorization 2 = a + 1 - k →
      (∀ p ∈ T, ordCompl[2] (p + 1) ≠ 1 → q ∣ p + 1 ∨ ∃ r ∈ T, r ∣ p + 1) →
      ∀ p ∈ T, ordCompl[2] (p + 1) ≠ 1 → (p + 1).factorization 2 ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro hMers hComp d k ⟨hodd, hgt, hlo, hhi, hcard, hgraham⟩
  obtain ⟨q, j, hq, hq2, hj, hd_eq⟩ := prime_pow_of_card_one hodd hgt hcard
  have hq_mem : q ∈ d.primeFactors := by
    rw [hd_eq]
    exact Nat.mem_primeFactors.mpr ⟨hq, dvd_pow_self q (by omega), pow_ne_zero j hq.ne_zero⟩
  have hne : 2 ^ k * q ≠ q ^ j * (q + 1) := by
    intro heq
    apply hgraham
    refine ⟨{q}, Finset.singleton_subset_iff.mpr hq_mem, ?_⟩
    simpa [hd_eq] using heq
  rw [hd_eq] at hlo hhi
  obtain ⟨J₁, hJ₁⟩ := hMers q j k hq hq2 hj hlo hhi hne
  obtain ⟨J₂, hJ₂⟩ := hComp q j k hq hq2 hj hlo hhi hne
  refine ⟨max J₁ J₂, ?_⟩
  intro a T ⟨ha, hT_raw, heq_raw⟩ p hp
  have ha1 : 1 ≤ a := by omega
  have hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q := by
    intro r hr
    obtain ⟨hr1, hr2, hrnd⟩ := hT_raw r hr
    exact ⟨hr1, hr2, fun h => hrnd (by rw [hd_eq, h]; exact dvd_pow_self q (by omega))⟩
  have heq : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r := by
    simpa [hd_eq] using heq_raw
  have hsum := sum_two_adic_eq ha1 hq hq2 hT heq
  by_cases hm : ordCompl[2] (p + 1) = 1
  · have hpar : ∀ x ∈ T, ordCompl[2] (x + 1) = 1 →
        3 ≤ (x + 1).factorization 2 → ∃ r ∈ T, x ∣ 1 + r :=
      fun x hx hxm hx3 => mersenne_gt_three_parent ha1 hq hT heq hx hxm hx3
    exact (hJ₁ a T ha hT heq hsum hpar p hp hm).trans (le_max_left J₁ J₂)
  · have hdiv : ∀ x ∈ T, ordCompl[2] (x + 1) ≠ 1 → q ∣ x + 1 ∨ ∃ r ∈ T, r ∣ x + 1 :=
      fun x hx hxc => non_mersenne_odd_divisor hq hT heq hx hxc
    exact (hJ₂ a T ha hT heq hsum hdiv p hp hm).trans (le_max_right J₁ J₂)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1
