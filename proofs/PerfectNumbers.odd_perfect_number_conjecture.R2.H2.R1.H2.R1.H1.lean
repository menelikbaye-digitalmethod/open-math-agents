import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R1.H2.R1.H1` (Euler 1747)

We prove Euler's Odd Perfect Number Theorem: every odd perfect number `n` satisfies
`n = p ^ e * m ^ 2` with `p.Prime`, `p % 4 = 1`, `e % 4 = 1`, `Odd m`, `1 < m`, and `¬ p ∣ m`.

Using `2 * n = ∑ d ∈ n.divisors, d = ∏ q ∈ n.primeFactors, ∑ k ∈ Finset.range (v_q(n) + 1), q ^ k`:
1. Since `n` is odd, `2 ∣ 2 * n` and `¬ 4 ∣ 2 * n`, so a unique prime factor `p ∈ n.primeFactors`
   has `2 ∣ σ(p^e)` (and `¬ 4 ∣ σ(p^e)`), while every other `q ∈ n.primeFactors` has `Odd (σ(q^a))`.
2. Mod-2 arithmetic forces every `q ≠ p` to have even exponent `v_q(n)` and `p` to have odd `e`.
3. Mod-4 arithmetic rules out `p ≡ 3 (mod 4)` (since `4 ∣ σ(p^e)` for odd `e`) and forces
   `p ≡ 1 (mod 4)` and `e ≡ 1 (mod 4)`.
4. Setting `m = ∏_{q ≠ p} q ^ (v_q(n) / 2)` gives `n = p ^ e * m ^ 2`, `Odd m`, `¬ p ∣ m`, and
   `1 < m` since `σ(p^e) < 2 * p^e` for any odd prime `p`.
-/

private lemma odd_of_dvd_odd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.odd_iff] at hb ⊢
  rw [Nat.mul_mod] at hb
  by_cases ha : a % 2 = 0
  · rw [ha, zero_mul, Nat.zero_mod] at hb
    omega
  · omega

private lemma geomSum_mod_two {q : ℕ} (hq : Odd q) (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), q ^ k) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hpow : (q ^ (a + 1)) % 2 = 1 := Nat.odd_iff.mp hq.pow
    omega

private lemma pow_mod_four_of_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) (k : ℕ) :
    (q ^ k) % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma geomSum_mod_four_of_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), q ^ k) % 4 = (a + 1) % 4 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hpow : (q ^ (a + 1)) % 4 = 1 := pow_mod_four_of_mod_four_eq_one hq (a + 1)
    omega

private lemma four_dvd_geomSum_of_mod_four_eq_three {q a : ℕ} (hq : q % 4 = 3) (ha : Odd a) :
    4 ∣ ∑ k ∈ Finset.range (a + 1), q ^ k := by
  obtain ⟨t, rfl⟩ := ha
  induction t with
  | zero =>
    change 4 ∣ ∑ k ∈ Finset.range 2, q ^ k
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  | succ t ih =>
    have hidx : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 1 + 1 := by omega
    rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1) =
        q ^ (2 * t + 1 + 1) * (1 + q) := by ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) _)

private lemma geomSum_lt_two_mul_pow {q : ℕ} (hq : 3 ≤ q) (a : ℕ) :
    ∑ k ∈ Finset.range (a + 1), q ^ k < 2 * q ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hqa : 0 < q ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by omega))
    have h2q : 2 * q ^ a < q * q ^ a := Nat.mul_lt_mul_of_pos_right (by omega : 2 < q) hqa
    have hpow : q ^ (a + 1) = q * q ^ a := by ring
    omega

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro n hn hodd
  have hn_pos : 0 < n := hn.2
  have hdiv_eq : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hn
  have hprod_eq : ∏ q ∈ n.primeFactors,
      (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) = 2 * n := by
    rw [← Nat.sum_divisors hn_pos.ne', hdiv_eq]
  have h2dvd : 2 ∣ ∏ q ∈ n.primeFactors,
      (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) := by
    rw [hprod_eq]
    exact dvd_mul_right 2 n
  have h4ndvd : ¬ 4 ∣ ∏ q ∈ n.primeFactors,
      (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) := by
    rw [hprod_eq]
    intro h4
    have h4' : (2 * n) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4
    have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  obtain ⟨p, hpS, h2p⟩ :=
    (Nat.prime_two.prime.dvd_finsetProd_iff
      (fun q => ∑ k ∈ Finset.range (n.factorization q + 1), q ^ k)).mp h2dvd
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hp_odd : Odd p := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hpS) hodd
  have h4np : ¬ 4 ∣ ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
    intro h4
    have hdvd_prod : (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k) ∣
        ∏ q ∈ n.primeFactors, (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) :=
      Finset.dvd_prod_of_mem _ hpS
    exact h4ndvd (h4.trans hdvd_prod)
  have hother_odd : ∀ q ∈ n.primeFactors.erase p,
      ¬ 2 ∣ ∑ k ∈ Finset.range (n.factorization q + 1), q ^ k := by
    intro q hq h2q
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqS : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hsplit : (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k) *
        (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) ∣
        ∏ r ∈ n.primeFactors, (∑ k ∈ Finset.range (n.factorization r + 1), r ^ k) := by
      rw [← Finset.mul_prod_erase n.primeFactors _ hpS]
      have hq_er : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hqS⟩
      rw [← Finset.mul_prod_erase (n.primeFactors.erase p) _ hq_er, ← mul_assoc]
      exact dvd_mul_right _ _
    have h4 : 4 ∣ (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k) *
        (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) := by
      have : (2 : ℕ) * 2 = 4 := by norm_num
      rw [← this]
      exact mul_dvd_mul h2p h2q
    exact h4ndvd (h4.trans hsplit)
  let e : ℕ := n.factorization p
  have h2p_mod : (∑ k ∈ Finset.range (e + 1), p ^ k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2p
  have h4np_mod : (∑ k ∈ Finset.range (e + 1), p ^ k) % 4 ≠ 0 :=
    fun h => h4np (Nat.dvd_iff_mod_eq_zero.mpr h)
  have he_odd : Odd e := by
    have hm := geomSum_mod_two hp_odd e
    exact Nat.odd_iff.mpr (by omega)
  have hp4 : p % 4 = 1 := by
    have hpm2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · exact h1
    · exact False.elim (h4np (four_dvd_geomSum_of_mod_four_eq_three h3 he_odd))
  have he4 : e % 4 = 1 := by
    have hm := geomSum_mod_four_of_mod_four_eq_one hp4 e
    omega
  have heven_other : ∀ q ∈ n.primeFactors.erase p, 2 ∣ n.factorization q := by
    intro q hq
    have hqS : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_odd : Odd q := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hqS) hodd
    have hndvd2 : (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) % 2 ≠ 0 :=
      fun h => hother_odd q hq (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hm := geomSum_mod_two hq_odd (n.factorization q)
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  let m : ℕ := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  have hn_eq : n = p ^ e * m ^ 2 := by
    have hfac := Nat.prod_primeFactors_pow_factorization hn_pos.ne'
    rw [hfac, ← Finset.mul_prod_erase n.primeFactors _ hpS]
    congr 1
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h2q : 2 ∣ n.factorization q := heven_other q hq
    have hexp : n.factorization q = (n.factorization q / 2) * 2 := by omega
    rw [← pow_mul, ← hexp]
  have hm_odd : Odd m := by
    have hmdvd : m ∣ n := by
      rw [hn_eq, pow_two]
      exact ⟨p ^ e * m, by ring⟩
    exact odd_of_dvd_odd hmdvd hodd
  have hndvd_p : ¬ p ∣ m := by
    intro hdvd
    obtain ⟨q, hq_mem, hq_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_mem).1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_mem).2
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hq_dvd
    have heq : p = q := (hq_p.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    exact hq_ne heq.symm
  have hm_gt1 : 1 < m := by
    have hm_ne0 : m ≠ 0 := by
      intro h0
      rw [h0] at hn_eq
      simp at hn_eq
      omega
    have hm_ne1 : m ≠ 1 := by
      intro h1
      rw [h1, one_pow, mul_one] at hn_eq
      have hsig : ∑ d ∈ (p ^ e).divisors, d = 2 * p ^ e := by
        rw [← hn_eq]
        exact hdiv_eq
      have hgeom : ∑ d ∈ (p ^ e).divisors, d = ∑ k ∈ Finset.range (e + 1), p ^ k := by
        rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      have hp3 : 3 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        omega
      have hlt := geomSum_lt_two_mul_pow hp3 e
      omega
    omega
  exact ⟨p, e, m, hp, hp4, he4, hm_odd, hm_gt1, hndvd_p, hn_eq⟩
