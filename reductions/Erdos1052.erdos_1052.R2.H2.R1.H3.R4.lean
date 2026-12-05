import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

/-!
# Odd-square elimination and seed-core coprimality dichotomy for multi-prime cores

Reduction of `Erdos1052.erdos_1052.R2.H2.R1.H3` (finiteness of admissible 2-adic exponents
`a >= 5` for every odd powerful core `c` with at least two distinct prime factors).

Credit: @Narden91.

Given an odd powerful integer `c` with `2 <= c.primeFactors.card`, set
`sigma = prod_{q in c.primeFactors} (1 + q ^ c.factorization q)`.
For any valid pair `(a, S)` with `5 <= a`, we prove unconditionally:
1. Explicit balance equation:
   `(2 ^ a + 1) * sigma * prod_{p in S} (1 + p) = 2 ^ (a + 1) * c * prod_{p in S} p`,
   with every `p in S` an odd prime not dividing `c`.
2. Exact 2-adic valuation balance:
   `sigma.factorization 2 + sum_{p in S} (1 + p).factorization 2 = a + 1`.
3. Exact non-core odd-prime valuation law: for every odd prime `r` with `not (r | c)`,
   `(2 ^ a + 1).factorization r + sigma.factorization r + sum_{p in S} (1 + p).factorization r
     = if r in S then 1 else 0`.
4. Unconditional elimination: whenever `sigma` is divisible by the square `r ^ 2` of some
   odd prime `r` not dividing `c`, the set of admissible exponents `a` is empty.
5. Forced simple-prime membership and seed exclusion: every odd prime `r | sigma` with
   `not (r | c)` satisfies `r in S` and `not (r | 2 ^ a + 1)`.

For all surviving cores `c`, we split valid exponents `a >= 5` by seed-core coprimality:
- `H1` (seed-coupled regime): some prime `q in c.primeFactors` divides `2 ^ a + 1`.
- `H2` (seed-decoupled regime): `Nat.Coprime c (2 ^ a + 1)`, which unconditionally forces:
  (i) `Squarefree (2 ^ a + 1)`,
  (ii) `(2 ^ a + 1).primeFactors subseteq S`, and
  (iii) `c | sigma * prod_{p in S} (1 + p)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4

open scoped BigOperators

private lemma factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

private lemma factorization_prod_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [factorization_prod_apply S (fun p => p) (fun p hp => (hS p hp).ne_zero) r]
  have hcongr : ∑ p ∈ S, p.factorization r = ∑ p ∈ S, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq S r (fun _ => (1 : ℕ))]

private lemma unpack_multi_balance {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors,
        (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
    (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hc_odd
    omega
  have ha0 : a ≠ 0 := by omega
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2_ndvd_c : ¬ 2 ∣ c := by
    intro hd
    obtain ⟨m, hm⟩ := hc_odd
    obtain ⟨t, ht⟩ := hd
    omega
  have h2_not_c : 2 ∉ c.primeFactors := fun h => h2_ndvd_c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha0 Nat.prime_two]
    ext r
    simp
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c, add_zero]
  have hfc : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2_not_c (h ▸ hq)
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu_eq : ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) =
      (1 + 2 ^ a) * σ := by
    rw [hpf, Finset.prod_insert h2_not_c, hf2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hfc q hq]
  rw [hu_eq] at hbal
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hp_prime, hp_ndvd⟩ := hS p hp
    refine ⟨hp_prime, ?_, ?_⟩
    · rintro rfl
      exact hp_ndvd (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) c)
    · intro hpc
      exact hp_ndvd (dvd_mul_of_dvd_right hpc (2 ^ a))
  · change (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p
    rw [add_comm (2 ^ a) 1, pow_succ]
    linarith

private lemma multi_valuations {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
      (2 ^ a + 1).factorization r + σ.factorization r +
        ∑ p ∈ S, (1 + p).factorization r = if r ∈ S then 1 else 0) := by
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hc_odd
    omega
  have h2_ndvd_c : ¬ 2 ∣ c := by
    intro hd
    obtain ⟨m, hm⟩ := hc_odd
    obtain ⟨t, ht⟩ := hd
    omega
  have hne1 : 2 ^ a + 1 ≠ 0 := by positivity
  have hne2 : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hne3 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hne4 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne6 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hval : ∀ r : ℕ,
      (2 ^ a + 1).factorization r + σ.factorization r +
        ∑ p ∈ S, (1 + p).factorization r =
      (2 ^ (a + 1)).factorization r + c.factorization r +
        (∏ p ∈ S, p).factorization r := by
    intro r
    have h := congrArg (fun m : ℕ => m.factorization r) hbal
    change ((2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p)).factorization r =
      (2 ^ (a + 1) * c * ∏ p ∈ S, p).factorization r at h
    rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2,
      Nat.factorization_mul (mul_ne_zero hne4 hc0) hne6,
      Nat.factorization_mul hne4 hc0,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      factorization_prod_apply S (fun p => 1 + p) (fun _ _ => by positivity) r] at h
    exact h
  have h2_not_S : 2 ∉ S := fun h2 => (hS 2 h2).2.1 rfl
  have h2_not_seed : ¬ 2 ∣ 2 ^ a + 1 := by
    intro hd
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h2pow).mpr hd)
  refine ⟨?_, ?_⟩
  · have hv := hval 2
    rw [Nat.factorization_eq_zero_of_not_dvd h2_not_seed, zero_add,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c, add_zero,
      factorization_prod_primes (fun p hp => (hS p hp).1) 2, if_neg h2_not_S, add_zero] at hv
    exact hv
  · intro r _ hr2 hr_ndvd_c
    have hv := hval r
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr2, zero_add,
      Nat.factorization_eq_zero_of_not_dvd hr_ndvd_c, zero_add,
      factorization_prod_primes (fun p hp => (hS p hp).1) r] at hv
    exact hv

private lemma coprime_seed_consequences {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hcop : Nat.Coprime c (2 ^ a + 1)) :
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    Squarefree (2 ^ a + 1) ∧
    (2 ^ a + 1).primeFactors ⊆ S ∧
    c ∣ σ * ∏ p ∈ S, (1 + p) := by
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  obtain ⟨-, hodd⟩ := multi_valuations hc_odd ha hS hbal
  have hne1 : 2 ^ a + 1 ≠ 0 := by positivity
  have h2_not_seed : ¬ 2 ∣ 2 ^ a + 1 := by
    intro hd
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h2pow).mpr hd)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq
    have hr_dvd : r ∣ 2 ^ a + 1 := (dvd_mul_right r r).trans hsq
    have hr2 : r ≠ 2 := fun h2 => h2_not_seed (h2 ▸ hr_dvd)
    have hr_ndvd_c : ¬ r ∣ c := fun hrc =>
      hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrc hr_dvd)
    have hsq' : r ^ 2 ∣ 2 ^ a + 1 := by simpa [pow_two] using hsq
    have h2le : 2 ≤ (2 ^ a + 1).factorization r := by
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr.ne_zero) hne1).mpr hsq' r
      rw [hr.factorization_pow, Finsupp.single_eq_same] at hle
      exact hle
    have hv := hodd r hr hr2 hr_ndvd_c
    split_ifs at hv <;> omega
  · intro r hr_pf
    obtain ⟨hr, hr_dvd, -⟩ := Nat.mem_primeFactors.mp hr_pf
    have hr2 : r ≠ 2 := fun h2 => h2_not_seed (h2 ▸ hr_dvd)
    have hr_ndvd_c : ¬ r ∣ c := fun hrc =>
      hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrc hr_dvd)
    have h1le : 1 ≤ (2 ^ a + 1).factorization r :=
      (hr.dvd_iff_one_le_factorization hne1).mp hr_dvd
    have hv := hodd r hr hr2 hr_ndvd_c
    by_contra hnot
    rw [if_neg hnot] at hv
    omega
  · have hdvd_all : c ∣ (2 ^ a + 1) * (σ * ∏ p ∈ S, (1 + p)) := by
      have hmul : (2 ^ a + 1) * (σ * ∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
        simpa [σ, mul_assoc] using hbal
      rw [hmul]
      exact ⟨2 ^ (a + 1) * ∏ p ∈ S, p, by ring⟩
    exact hcop.dvd_of_dvd_mul_left hdvd_all

/-- Seed-coupled regime for multi-prime cores: for every odd powerful `c` with at least two
prime factors whose non-core unitary shift is odd-squarefree, only finitely many exponents
`a ≥ 5` with `∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1` pass the unitary balance test. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 5 ≤ a ∧ (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

/-- Seed-decoupled regime for multi-prime cores: for every odd powerful `c` with at least two
prime factors whose non-core unitary shift is odd-squarefree, only finitely many exponents
`a ≥ 5` with `Nat.Coprime c (2 ^ a + 1)` (forcing `Squarefree (2 ^ a + 1)`,
`(2 ^ a + 1).primeFactors ⊆ S`, and `c ∣ σ * ∏ p ∈ S, (1 + p)`) pass the balance test. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 5 ≤ a ∧ Nat.Coprime c (2 ^ a + 1) ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (2 ^ a + 1).primeFactors ⊆ S ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        c ∣ σ * ∏ p ∈ S, (1 + p) ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H3 := by
  intro h1 h2 c hc_odd hc_pow hc_card
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hc_odd
    omega
  have hσne : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  by_cases hsqfree : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ
  · refine ((h1 c hc_odd hc_pow hc_card hsqfree).union
      (h2 c hc_odd hc_pow hc_card hsqfree)).subset ?_
    intro a ha
    obtain ⟨ha5, S, hScard, -, hS, hbal⟩ := ha
    obtain ⟨hS', hbal'⟩ := unpack_multi_balance hc_odd ha5 hS hbal
    obtain ⟨h2bal, hodd⟩ := multi_valuations hc_odd ha5 hS' hbal'
    have hforce : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1 := by
      intro r hr hr2 hrc hrσ
      have h1le : 1 ≤ σ.factorization r := (hr.dvd_iff_one_le_factorization hσne).mp hrσ
      have hv := hodd r hr hr2 hrc
      change (2 ^ a + 1).factorization r + σ.factorization r +
          ∑ p ∈ S, (1 + p).factorization r = if r ∈ S then 1 else 0 at hv
      have hrS : r ∈ S := by
        by_contra hnot
        rw [if_neg hnot] at hv
        omega
      rw [if_pos hrS] at hv
      have h0 : (2 ^ a + 1).factorization r = 0 := by omega
      refine ⟨hrS, fun hd => ?_⟩
      have := (hr.dvd_iff_one_le_factorization (by positivity : 2 ^ a + 1 ≠ 0)).mp hd
      omega
    by_cases hcop : Nat.Coprime c (2 ^ a + 1)
    · obtain ⟨hsq_seed, hsub_seed, hc_dvd⟩ :=
        coprime_seed_consequences hc_odd ha5 hS' hbal' hcop
      exact Or.inr ⟨ha5, hcop, hsq_seed, S, hScard, hS', hsub_seed, hforce, h2bal, hc_dvd, hbal'⟩
    · refine Or.inl ⟨ha5, ?_, S, hScard, hS', hforce, h2bal, hbal'⟩
      have hg_ne1 : Nat.gcd c (2 ^ a + 1) ≠ 1 := hcop
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
      obtain ⟨hqc, hqseed⟩ := Nat.dvd_gcd_iff.mp hq_dvd
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq_prime, hqc, hc0⟩, hqseed⟩
  · refine Set.finite_empty.subset ?_
    intro a ha
    obtain ⟨ha5, S, -, -, hS, hbal⟩ := ha
    obtain ⟨hS', hbal'⟩ := unpack_multi_balance hc_odd ha5 hS hbal
    obtain ⟨-, hodd⟩ := multi_valuations hc_odd ha5 hS' hbal'
    apply hsqfree
    intro r hr hr2 hrc hsq
    have h2le : 2 ≤ σ.factorization r := by
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr.ne_zero) hσne).mpr hsq r
      rw [hr.factorization_pow, Finsupp.single_eq_same] at hle
      exact hle
    have hv := hodd r hr hr2 hrc
    change (2 ^ a + 1).factorization r + σ.factorization r +
        ∑ p ∈ S, (1 + p).factorization r = if r ∈ S then 1 else 0 at hv
    split_ifs at hv <;> omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4
