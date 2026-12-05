import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2

/-!
# Prime-power square-obstruction closure and odd/even exponent split

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1` by proving unconditionally that:
1. Every odd powerful core `c` with `c.primeFactors.card = 1` has the form `c = q ^ e`
   (`q.Prime`, `q ≠ 2`, `2 ≤ e`), and `u = (2 ^ a + 1) * (1 + q ^ e)`.
2. Since `∏ p ∈ S, p` is squarefree and coprime to `2 * q`, no odd prime `r ≠ q` can have
   `r ^ 2` dividing the LHS `(2 ^ a + 1) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)`.
   - Consequently, any core `c = q ^ e` with `∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ^ 2 ∣ 1 + q ^ e`
     has an EMPTY solution set and is closed vacuously with `M = 0`.
   - For every surviving core, `¬ r ^ 2 ∣ 2 ^ a + 1` for all odd primes `r ≠ q`.
3. Splitting the surviving cores by the parity of `a`:
   - `H1` (`Even a`): `¬ 3 ∣ 2 ^ a + 1`.
   - `H2` (`Odd a`): `3 ∣ 2 ^ a + 1`, forcing `q = 3 ∨ (3 ∈ S ∧ ¬ 3 ∣ a)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2

/-- Extract `c = q ^ e` for an odd powerful integer with a single prime factor. -/
lemma exists_prime_pow_of_card_one {c : ℕ} (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) (hcard : c.primeFactors.card = 1) :
    ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e ∧ c = q ^ e := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨q, hqset⟩ := Finset.card_eq_one.mp hcard
  have hqmem : q ∈ c.primeFactors := hqset.symm ▸ Finset.mem_singleton_self q
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hqmem))
  refine ⟨q, c.factorization q, hqp, hq2, hpow q hqmem, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hc0
  rw [Finsupp.prod, Nat.support_factorization, hqset, Finset.prod_singleton] at hprod
  exact hprod.symm

/-- Expand `u` for `b = 2 ^ a * q ^ e`. -/
lemma u_eq_mul_of_prime_pow {a q e : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (he : 1 ≤ e) :
    let b := 2 ^ a * q ^ e
    ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r) = (2 ^ a + 1) * (1 + q ^ e) := by
  intro b
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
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
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm, add_zero]
  have hfq : b.factorization q = e := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqe0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same, zero_add]
  rw [hpf, Finset.prod_pair hq2.symm, hf2, hfq, add_comm 1 (2 ^ a)]

/-- No square of an odd prime `r ≠ q` divides the RHS `2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p`. -/
lemma no_sq_dvd_rhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hS : ∀ p ∈ S, p.Prime) :
    ¬ r ^ 2 ∣ 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
  intro hdvd
  have hcop2 : Nat.Coprime (r ^ 2) (2 * 2 ^ a) :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).mul_right
      (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a)).pow_left 2
  have hcopq : Nat.Coprime (r ^ 2) (q ^ e) :=
    (((Nat.coprime_primes hr hq).mpr hrq).pow_right e).pow_left 2
  have hcop : Nat.Coprime (r ^ 2) (2 * (2 ^ a * q ^ e)) := by
    rw [show 2 * (2 ^ a * q ^ e) = (2 * 2 ^ a) * q ^ e by ring]
    exact hcop2.mul_right hcopq
  have hr2_prod : r ^ 2 ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hdvd
  have hsq : Squarefree (∏ p ∈ S, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx) (hS y hy)).mpr hxy))
      (fun x hx => (hS x hx).squarefree)
  have hru : IsUnit r := hsq r (by simpa only [sq] using hr2_prod)
  exact hr.ne_one (Nat.isUnit_iff.mp hru)

/-- For even `a`, `3` does not divide `2 ^ a + 1`. -/
lemma not_three_dvd_two_pow_add_one_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := ha
  have hmod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2 : 2 ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact hmod m
  omega

/-- Branch 1: square-obstruction-free single-prime core `c = q ^ e` with `Even a`. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → q ^ e ≠ 9 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card ≤ M

/-- Branch 2: square-obstruction-free single-prime core `c = q ^ e` with `Odd a`, forcing
`q = 3 ∨ (3 ∈ S ∧ ¬ 3 ∣ a)`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → q ^ e ≠ 9 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → (q = 3 ∨ (3 ∈ S ∧ ¬ 3 ∣ a)) → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 c hc hpow hcard hne9
  obtain ⟨q, e, hq, hq2, he2, rfl⟩ := exists_prime_pow_of_card_one hc hpow hcard
  by_cases hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e
  · obtain ⟨M1, hM1⟩ := h1 q e hq hq2 he2 hne9 hnosq
    obtain ⟨M2, hM2⟩ := h2 q e hq hq2 he2 hne9 hnosq
    refine ⟨max M1 M2, ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal
    have hu : u = (2 ^ a + 1) * (1 + q ^ e) := u_eq_mul_of_prime_pow (by omega) hq hq2 (by omega)
    have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
      simpa only [b, hu] using hbal
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · exact (hM1 a S ha5 ha_even (not_three_dvd_two_pow_add_one_of_even ha_even)
        hScard hSsub hSprime hbal).trans (le_max_left _ _)
    · have h3branch : q = 3 ∨ (3 ∈ S ∧ ¬ 3 ∣ a) := by
        by_cases hq3 : q = 3
        · exact Or.inl hq3
        · right
          have h3p : Nat.Prime 3 := by decide
          have h3seed : 3 ∣ 2 ^ a + 1 := by
            simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
          have h3rhs : 3 ∣ 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p :=
            hbal' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3seed _) _
          have h3prod : 3 ∣ ∏ p ∈ S, p := by
            rcases h3p.dvd_mul.mp h3rhs with h3l | h3r
            · rcases h3p.dvd_mul.mp h3l with h32 | h3bc
              · exfalso; norm_num at h32
              · rcases h3p.dvd_mul.mp h3bc with h3pow | h3qpow
                · exfalso; have := h3p.dvd_of_dvd_pow h3pow; norm_num at this
                · exfalso
                  have h3q : 3 ∣ q := h3p.dvd_of_dvd_pow h3qpow
                  exact hq3 ((Nat.prime_dvd_prime_iff_eq h3p hq).mp h3q).symm
            · exact h3r
          obtain ⟨p, hpS, h3pdvd⟩ := (h3p.prime.dvd_finsetProd_iff _).mp h3prod
          have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq h3p (hSprime p hpS).1).mp h3pdvd).symm
          have h3mem : 3 ∈ S := hp3 ▸ hpS
          have hno3a : ¬ 3 ∣ a := by
            intro h3a
            obtain ⟨m, rfl⟩ := h3a
            have hm_odd : Odd m := by
              rcases Nat.even_or_odd m with ⟨t, ht⟩ | hO
              · have : Even (3 * m) := ⟨3 * t, by rw [ht]; ring⟩
                exact (Nat.not_even_iff_odd.mpr ha_odd this).elim
              · exact hO
            have h9 : 3 ^ 2 ∣ 2 ^ (3 * m) + 1 := by
              rw [pow_mul]
              have h8 := hm_odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1
              rw [one_pow] at h8
              exact (by decide : 3 ^ 2 ∣ 2 ^ 3 + 1).trans h8
            have h9rhs : 3 ^ 2 ∣ 2 * (2 ^ (3 * m) * q ^ e) * ∏ p ∈ S, p :=
              hbal' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _
            exact no_sq_dvd_rhs hq h3p (by decide) (Ne.symm hq3) (fun p hp => (hSprime p hp).1) h9rhs
          exact ⟨h3mem, hno3a⟩
      exact (hM2 a S ha5 ha_odd h3branch hScard hSsub hSprime hbal).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    push Not at hnosq
    obtain ⟨r, hr, hr2, hrq, hr2_dvd⟩ := hnosq
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * (1 + q ^ e) := u_eq_mul_of_prime_pow (by omega) hq hq2 (by omega)
    have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
      simpa only [b, hu] using hbal
    have hr2_rhs : r ^ 2 ∣ 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p :=
      hbal' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr2_dvd _) _
    exact (no_sq_dvd_rhs hq hr hr2 hrq (fun p hp => (hSprime p hp).1) hr2_rhs).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2
