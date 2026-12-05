import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1

Credit: @saientropy

Squarefree-obstruction elimination and exponent-parity decomposition for the single-prime
powerful core branch `c = q ^ e` (`q` odd prime, `2 ≤ e`, `c ≠ 9`) of Erdős Problem 1052
(step `Erdos1052.erdos_1052.R2.H2.R1.H2`).

We prove unconditionally:
1. `exists_prime_pow_of_card_one`: every odd powerful `c` with `c.primeFactors.card = 1`
   has the form `c = q ^ e` with `q.Prime`, `q ≠ 2`, and `2 ≤ e`.
2. `u_eq_mul_of_prime_pow`: for `b = 2 ^ a * q ^ e` (`a ≥ 5`), the balance factor expands to
   `u = (1 + 2 ^ a) * (1 + q ^ e)` and the balance equation becomes
   `(1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p`.
3. `no_sq_dvd_lhs_outside`: no square `r ^ 2` of an odd prime `r ≠ q` can divide the left-hand
   side `(1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)`.
   Consequently:
   * Every core `(q, e)` for which some odd prime `r ≠ q` satisfies `r ^ 2 ∣ 1 + q ^ e` has an
     EMPTY solution set and is closed unconditionally in `main` (ruling out infinitely many cores
     such as `5 ^ 3`, `7 ^ 2`, `41 ^ 2`, etc.).
   * For every surviving `(q, e)` and `a`, `1 + 2 ^ a` is squarefree outside `{2, q}`,
     `1 + 2 ^ a` and `1 + q ^ e` share no odd prime factor `r ≠ q`, and every odd prime `r ≠ q`
     dividing `1 + 2 ^ a` or `1 + q ^ e` is forced into `S`.
4. `even_exp_mod_four`: for even `e`, `(1 + q ^ e) % 4 = 2`.
5. `one_add_dvd_one_add_pow_odd` and `even_a_of_odd_exp_mod_three`: for odd `e`,
   `1 + q ∣ 1 + q ^ e`, and whenever `q % 3 = 2` (so `q ≠ 3` and `3 ∣ 1 + q ^ e`), the
   coprimality obstruction forces `Even a`.

The remaining square-obstruction-free cores split cleanly by the parity of `e` into two
strictly weaker open hypotheses:
* `H1`: even-exponent cores (`Even e`, `2 ≤ e`, `q ^ e ≠ 9`, `(1 + q ^ e) % 4 = 2`),
* `H2`: odd-exponent cores (`Odd e`, `3 ≤ e`, `1 + q ∣ 1 + q ^ e`, `q % 3 = 2 → Even a`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1

-- H1: finiteness for square-obstruction-free single-prime cores with even exponent e ≥ 2, q^e ≠ 9.
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

-- H2: finiteness for square-obstruction-free single-prime cores with odd exponent e ≥ 3.
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (q % 3 = 2 → Even a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

-- Extract c = q ^ e for an odd powerful integer with exactly one distinct prime factor.
theorem exists_prime_pow_of_card_one {c : ℕ} (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) (hcard : c.primeFactors.card = 1) :
    ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e ∧ c = q ^ e := by
  have hc0 : c ≠ 0 := by
    obtain ⟨t, rfl⟩ := hodd
    omega
  obtain ⟨q, hqset⟩ := Finset.card_eq_one.mp hcard
  have hqmem : q ∈ c.primeFactors := hqset.symm ▸ Finset.mem_singleton_self q
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hd2 : 2 ∣ c := Nat.dvd_of_mem_primeFactors hqmem
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd2)
  have he : 2 ≤ c.factorization q := hpow q hqmem
  refine ⟨q, c.factorization q, hqp, hq2, he, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hc0
  rw [Finsupp.prod, Nat.support_factorization, hqset, Finset.prod_singleton] at hprod
  exact hprod.symm

-- Expansion of the balance factor u for b = 2 ^ a * q ^ e.
theorem u_eq_mul_of_prime_pow {a q e : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (he : 1 ≤ e) :
    let b := 2 ^ a * q ^ e
    ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r) = (1 + 2 ^ a) * (1 + q ^ e) := by
  intro b
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hpf : b.primeFactors = ({2, q} : Finset ℕ) := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hqe0,
      Nat.primeFactors_prime_pow (by omega : a ≠ 0) Nat.prime_two,
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq]
    ext x
    simp
  have hf2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqe0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm, add_zero]
  have hfq : b.factorization q = e := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqe0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same, zero_add]
  rw [hpf, Finset.prod_pair hq2.symm, hf2, hfq]

-- No square of an odd prime r ≠ q divides 2^(a+1) * q^e * ∏_{p ∈ S} p.
theorem no_sq_dvd_rhs {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) :
    ¬ r ^ 2 ∣ 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) := by
  intro hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopq : Nat.Coprime r (q ^ e) :=
    ((Nat.coprime_primes hr hq).mpr hrq).pow_right e
  have hcop : Nat.Coprime (r ^ 2) (2 ^ (a + 1) * q ^ e) :=
    (hcop2.mul_right hcopq).pow_left 2
  have hdS : r ^ 2 ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hd
  have hrS_dvd : r ∣ ∏ p ∈ S, p := (dvd_pow_self r (by norm_num : 2 ≠ 0)).trans hdS
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrS_dvd
  have hr_eq_p : r = p := (Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp
  have hrS : r ∈ S := hr_eq_p ▸ hpS
  rw [← Finset.mul_prod_erase S (fun x => x) hrS, pow_two] at hdS
  have hd_erase : r ∣ ∏ p ∈ S.erase r, p := Nat.dvd_of_mul_dvd_mul_left hr.pos hdS
  obtain ⟨p', hp'E, hrp'⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd_erase
  have hp'S : p' ∈ S := Finset.mem_of_mem_erase hp'E
  have hr_eq_p' : r = p' := (Nat.prime_dvd_prime_iff_eq hr (hS p' hp'S).1).mp hrp'
  exact Finset.ne_of_mem_erase hp'E hr_eq_p'.symm

-- Every odd prime r ≠ q dividing the right-hand side belongs to S.
theorem mem_S_of_dvd_rhs {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) : r ∈ S := by
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopq : Nat.Coprime r (q ^ e) :=
    ((Nat.coprime_primes hr hq).mpr hrq).pow_right e
  have hdS : r ∣ ∏ p ∈ S, p := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdS
  have hr_eq_p : r = p := (Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp
  exact hr_eq_p ▸ hpS

-- For any odd prime q and even exponent e, (1 + q ^ e) % 4 = 2.
theorem even_exp_mod_four {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : Even e) :
    (1 + q ^ e) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := he
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hqk_odd : q ^ k % 2 = 1 := by
    rw [Nat.pow_mod, hodd, one_pow]
    rfl
  rw [pow_add, Nat.add_mod, Nat.mul_mod]
  have hcases : q ^ k % 4 = 1 ∨ q ^ k % 4 = 3 := by omega
  rcases hcases with h | h <;> simp [h]

-- For any odd exponent e, 1 + q divides 1 + q ^ e.
theorem one_add_dvd_one_add_pow_odd {q e : ℕ} (he : Odd e) : 1 + q ∣ 1 + q ^ e := by
  obtain ⟨m, rfl⟩ := he
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (1 : ℤ) + (q : ℤ) ^ (2 * (m + 1) + 1) =
        (q : ℤ) ^ 2 * ((1 : ℤ) + (q : ℤ) ^ (2 * m + 1)) - ((q : ℤ) - 1) * (1 + (q : ℤ)) := by
      ring
    rw [hstep]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)

-- For odd e with q % 3 = 2, the coprimality obstruction forces Even a.
theorem even_a_of_odd_exp_mod_three {a q e : ℕ} (hq3 : q % 3 = 2) (he : Odd e)
    (hcop3 : ¬ (3 ∣ 1 + 2 ^ a ∧ 3 ∣ 1 + q ^ e)) : Even a := by
  have hd3q : 3 ∣ 1 + q ^ e := (by omega : 3 ∣ 1 + q).trans (one_add_dvd_one_add_pow_odd he)
  have hnd3a : ¬ 3 ∣ 1 + 2 ^ a := fun hd3a => hcop3 ⟨hd3a, hd3q⟩
  by_contra hne
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hne
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    have hpow : 2 ^ (2 * k + 1) = 4 ^ k * 2 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow, Nat.mul_mod, Nat.pow_mod]
    simp
  have hd3a : 3 ∣ 1 + 2 ^ (2 * k + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  exact hnd3a hd3a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H2 := by
  intro h1 h2 c hodd hpow hcard hne9
  obtain ⟨q, e, hq, hq2, he2, rfl⟩ := exists_prime_pow_of_card_one hodd hpow hcard
  have hbal_extract :
      ∀ a : ℕ, 5 ≤ a →
        (∃ S : Finset ℕ, 4 ≤ S.card ∧
          S ⊆ Finset.Icc 3
            (∏ r ∈ (2 ^ a * q ^ e).primeFactors, (1 + r ^ (2 ^ a * q ^ e).factorization r)) ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ e) ∧
          (∏ r ∈ (2 ^ a * q ^ e).primeFactors, (1 + r ^ (2 ^ a * q ^ e).factorization r)) *
              (∏ p ∈ S, (1 + p)) =
            (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p) →
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
        ∃ S : Finset ℕ, 4 ≤ S.card ∧
          S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
          (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
          (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
          (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
          (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
            2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) := by
    intro a ha5 ⟨S, hScard, hSsub, hSp, hE⟩
    have hu := u_eq_mul_of_prime_pow (by omega : 1 ≤ a) hq hq2 (by omega : 1 ≤ e)
    dsimp only at hu
    rw [hu] at hE hSsub
    have hE' : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) := by
      rw [hE]
      ring
    have hSclean : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
      intro p hp
      obtain ⟨hpP, hpnd⟩ := hSp p hp
      refine ⟨hpP, ?_, ?_⟩
      · intro hp2
        subst hp2
        exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) _)
      · intro hpq
        rw [hpq] at hpnd
        exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : e ≠ 0)) _)
    have hnsq_lhs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q →
        ¬ r ^ 2 ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) := by
      intro r hr hr2 hrq
      rw [hE']
      exact no_sq_dvd_rhs hq hSclean hr hr2 hrq
    refine ⟨?_, ?_, ?_, S, hScard, hSsub, hSclean, ?_, ?_, hE'⟩
    · intro r hr hr2 hrq hd
      exact hnsq_lhs r hr hr2 hrq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    · intro r hr hr2 hrq hd
      exact hnsq_lhs r hr hr2 hrq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    · intro r hr hr2 hrq ⟨hd1, hd2⟩
      have hdprod : r ^ 2 ∣ (1 + 2 ^ a) * (1 + q ^ e) := by
        rw [pow_two]
        exact mul_dvd_mul hd1 hd2
      exact hnsq_lhs r hr hr2 hrq (dvd_mul_of_dvd_left hdprod _)
    · intro r hr hr2 hrq hd
      apply mem_S_of_dvd_rhs hq hSclean hr hr2 hrq
      rw [← hE']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    · intro r hr hr2 hrq hd
      apply mem_S_of_dvd_rhs hq hSclean hr hr2 hrq
      rw [← hE']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  by_cases hobs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e
  · rcases Nat.even_or_odd e with heven | hodd_e
    · refine (h1 q e hq hq2 he2 heven hne9 (even_exp_mod_four hq hq2 heven) hobs).subset ?_
      rintro a ⟨ha5, hS⟩
      obtain ⟨_, h2, h3, h4⟩ := hbal_extract a ha5 hS
      exact ⟨ha5, h2, h3, h4⟩
    · have he3 : 3 ≤ e := by
        obtain ⟨k, rfl⟩ := hodd_e
        omega
      refine (h2 q e hq hq2 he3 hodd_e (one_add_dvd_one_add_pow_odd hodd_e) hobs).subset ?_
      rintro a ⟨ha5, hS⟩
      obtain ⟨_, h2, h3, h4⟩ := hbal_extract a ha5 hS
      refine ⟨ha5, ?_, h2, h3, h4⟩
      intro hq3
      have h3ne_q : (3 : ℕ) ≠ q := by omega
      exact even_a_of_odd_exp_mod_three hq3 hodd_e (h3 3 (by norm_num) (by norm_num) h3ne_q)
  · refine Set.finite_empty.subset ?_
    rintro a ⟨ha5, hS⟩
    obtain ⟨hnoobs, _, _, _⟩ := hbal_extract a ha5 hS
    exact hobs hnoobs

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1
