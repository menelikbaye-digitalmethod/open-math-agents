import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3

/-!
# Core-deficiency closure and exponent-parity split for multi-prime odd powerful cores

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1` by proving unconditionally that:
1. For every odd core `c` and `5 ≤ a`, `u = (2 ^ a + 1) * σ` where
   `σ = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`.
2. Every balance solution forces strict core deficiency `σ < 2 * c` (crediting note #231183),
   closing all abundant and unitary-perfect odd cores (`2 * c ≤ σ`) vacuously with `M = 0`.
3. For strictly deficient cores (`σ < 2 * c`), we split by the parity of `a`:
   - `H1` (`Even a`): `¬ 3 ∣ 2 ^ a + 1`.
   - `H2` (`Odd a`): `3 ∣ 2 ^ a + 1`, which forces `3 ∣ c ∨ 3 ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2

/-- Factorization of `u` for `b = 2 ^ a * c` with `Odd c` and `a ≠ 0`. -/
lemma u_eq_seed_mul_sigma {c a : ℕ} (hc : Odd c) (ha : a ≠ 0) :
    let b := 2 ^ a * c
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have h2ndvd : ¬ 2 ∣ c := by intro h; obtain ⟨k, hk⟩ := hc; omega
  have h2nmem : 2 ∉ c.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hcfac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2ndvd
  let b := 2 ^ a * c
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 ha,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hcfac2, add_zero]
  have hb_fac_odd : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => h2nmem (h ▸ hq)
    have hqndvd : ¬ q ∣ 2 ^ a := by
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd) with h1 | h2
      · exact hqp.ne_one h1
      · exact hq2 h2
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqndvd, zero_add]
  dsimp only
  change (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) = _
  rw [hb_pf, Finset.prod_insert h2nmem, hb_fac2, add_comm 1 (2 ^ a)]
  congr 1
  exact Finset.prod_congr rfl (fun q hq => by rw [hb_fac_odd q hq])

/-- Balance forces strict core deficiency `σ < 2 * c` (crediting note #231183). -/
lemma core_deficient {c a σ : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hp : ∀ p ∈ S, 0 < p)
    (h : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    σ < 2 * c := by
  by_contra! large
  have prodpos : 0 < ∏ p ∈ S, p := Finset.prod_pos hp
  have mono : (∏ p ∈ S, p) ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left p 1)
  have strict : (2 ^ a) * (2 * c) < (2 ^ a + 1) * σ := calc
    (2 ^ a) * (2 * c) < (2 ^ a + 1) * (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    _ ≤ (2 ^ a + 1) * σ := Nat.mul_le_mul_left _ large
  have hh := (Nat.mul_lt_mul_of_pos_right strict prodpos).trans_le
    (Nat.mul_le_mul_left _ mono)
  rw [h] at hh
  nlinarith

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

/-- For odd `a`, `3` divides `2 ^ a + 1`, hence `3 ∣ c ∨ 3 ∈ S`. -/
lemma three_dvd_core_or_mem_of_odd {c a σ : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hS : ∀ p ∈ S, p.Prime)
    (h : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    3 ∣ c ∨ 3 ∈ S := by
  have h3p : Nat.Prime 3 := by decide
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have h3rhs : 3 ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) :=
    h ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3seed _) _
  rcases h3p.dvd_mul.mp h3rhs with h3left | h3prod
  · rcases h3p.dvd_mul.mp h3left with h32 | h3bc
    · exfalso; norm_num at h32
    · rcases h3p.dvd_mul.mp h3bc with h3pow | h3c
      · exfalso
        have h32 : 3 ∣ 2 := h3p.dvd_of_dvd_pow h3pow
        norm_num at h32
      · exact Or.inl h3c
  · right
    obtain ⟨p, hpS, h3p_dvd⟩ := (h3p.prime.dvd_finsetProd_iff _).mp h3prod
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq h3p (hS p hpS)).mp h3p_dvd).symm
    exact hp3 ▸ hpS

/-- Branch 1: strictly deficient odd powerful core (`σ < 2 * c`) with even `a`
(`¬ 3 ∣ 2 ^ a + 1`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Even a → ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card ≤ M

/-- Branch 2: strictly deficient odd powerful core (`σ < 2 * c`) with odd `a`
(forcing `3 ∣ c ∨ 3 ∈ S`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Odd a → (3 ∣ c ∨ 3 ∈ S) → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H1 := by
  intro h1 h2 c hc hpow hcard
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hdef : σ < 2 * c
  · obtain ⟨M1, hM1⟩ := h1 c hc hpow hcard hdef
    obtain ⟨M2, hM2⟩ := h2 c hc hpow hcard hdef
    refine ⟨max M1 M2, ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      simpa only [b, hu] using hbal
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · exact (hM1 a S ha5 ha_even (not_three_dvd_two_pow_add_one_of_even ha_even)
        hScard hSsub hSprime hbal).trans (le_max_left _ _)
    · have h3or : 3 ∣ c ∨ 3 ∈ S :=
        three_dvd_core_or_mem_of_odd ha_odd (fun p hp => (hSprime p hp).1) hbal'
      exact (hM2 a S ha5 ha_odd h3or hScard hSsub hSprime hbal).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      simpa only [b, hu] using hbal
    have hlt := core_deficient hc.pos (fun p hp => (hSprime p hp).1.pos) hbal'
    exact (hdef hlt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2
