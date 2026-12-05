import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2.H3.R2 of step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2.H3
-- Credit: @devallibus
-- uses note #257257

/-!
# Orphan simple primes and internal repeated-shift decomposition

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2.H3` by partitioning the repeated odd prime
support `R` according to whether the shifted prime power `1 + q ^ e_q` meets the simple odd prime
support `S` or stays strictly inside `R`, and proving the governing arithmetic invariants in Lean:

1. From `4 ≤ S.card` and the classification of unitary perfect numbers with `v_2(n) < 5`, we prove
   `5 ≤ n.factorization 2`, together with `(2 * ∏ p ∈ S, p - ∏ p ∈ S, (1 + p)) % 4 = 2` under
   simple-prime subcriticality.
2. Any repeated prime `q ∈ R` whose shift `1 + q ^ e_q` has a prime divisor `p ∈ S` forces `p` to
   lie in the orphan simple-prime set
   `S_orphan = {p ∈ S | ¬ (p ∣ 2 ^ a + 1) ∧ ¬ (p ∣ ∏ s ∈ S, (1 + s))}`,
   and prime-square exclusion `v_p(2 * n) = 1` makes the source-to-orphan assignment injective.
   Hence `R_to_S.card ≤ S_orphan.card`, reducing all `S`-feeding repeated primes to `H1` (which
   depends only on `n.factorization 2` and `S`, with no reference to `R` in its target).
3. For every remaining repeated prime `q ∈ R_closed` (where `1 + q ^ e_q` avoids `S`), we prove an
   elementary Catalan-type non-power-of-two theorem `1 + q ^ e ≠ 2 ^ m` for odd `q ≥ 3` and
   `e ≥ 2`, forcing an internal prime divisor `r ∈ R \ {q}` of `1 + q ^ e_q`, and establish
   `(∏ q ∈ Z, ordCompl[2] (1 + q ^ e_q)) ∣ ∏ r ∈ R, r ^ e_r` for any `Z ⊆ R_closed`.
4. Finally, we prove the exact 2-adic valuation dichotomy for `1 + q ^ e_q`:
   - `H2` covers `Even e_q ∨ q % 4 = 1`, where `(1 + q ^ e_q) % 4 = 2`, `v_2(1 + q ^ e_q) = 1`,
     and `(∏ q ∈ U, ((1 + q ^ e_q) / 2)) ∣ ∏ r ∈ R, r ^ e_r`.
   - `H3` covers `Odd e_q ∧ q % 4 = 3`, where `1 + q ∣ 1 + q ^ e_q`, the odd quotient
     `(1 + q ^ e_q) / (1 + q) ≥ 7` is supported strictly inside `R.erase q`, each element costs at
     least `2` in the global 2-adic budget `2 * V.card + ∑_{p ∈ S} v_2(1 + p) ≤ a + 1`, and
     `(∏ q ∈ V, ordCompl[2] (1 + q ^ e_q)) ∣ ∏ r ∈ R, r ^ e_r`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2_H3_R2

/-- Uniform bound on orphan simple primes (simple odd prime factors of `n` dividing neither the
2-part shift `2 ^ a + 1` nor the simple-prime shift product `∏ s ∈ S, (1 + s)`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    5 ≤ n.factorization 2 →
    (2 * (∏ p ∈ S, p) - ∏ p ∈ S, (1 + p)) % 4 = 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    (S.filter (fun p => ¬ (p ∣ 2 ^ n.factorization 2 + 1) ∧ ¬ (p ∣ ∏ s ∈ S, (1 + s)))).card ≤ A

/-- Uniform bound on closed unit-2-valuation repeated primes (`Even e_q ∨ q % 4 = 1` with no
simple prime dividing `1 + q ^ e_q`). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let U := R.filter (fun q => (Even (n.factorization q) ∨ q % 4 = 1) ∧
      ∀ p ∈ S, ¬ (p ∣ 1 + q ^ n.factorization q))
    4 ≤ S.card →
    5 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    (∀ q ∈ U, (1 + q ^ n.factorization q) % 4 = 2 ∧
      (1 + q ^ n.factorization q).primeFactors.erase 2 ⊆ R ∧
      ∃ r ∈ R, r ≠ q ∧ r ∣ 1 + q ^ n.factorization q) →
    (∏ q ∈ U, ((1 + q ^ n.factorization q) / 2)) ∣ (∏ r ∈ R, r ^ n.factorization r) →
    U.card ≤ B

/-- Uniform bound on closed high-2-valuation repeated primes (`Odd e_q ∧ q % 4 = 3` with no
simple prime dividing `1 + q ^ e_q`). -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let V := R.filter (fun q => Odd (n.factorization q) ∧ q % 4 = 3 ∧
      ∀ p ∈ S, ¬ (p ∣ 1 + q ^ n.factorization q))
    4 ≤ S.card →
    5 ≤ n.factorization 2 →
    2 * V.card + (∑ p ∈ S, (1 + p).factorization 2) ≤ n.factorization 2 + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    (∀ q ∈ V, 1 + q ∣ 1 + q ^ n.factorization q ∧
      Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
      7 ≤ (1 + q ^ n.factorization q) / (1 + q) ∧
      ((1 + q ^ n.factorization q) / (1 + q)).primeFactors ⊆ R.erase q) →
    (∏ q ∈ V, ordCompl[2] (1 + q ^ n.factorization q)) ∣ (∏ r ∈ R, r ^ n.factorization r) →
    V.card ≤ C

/-- Having at least four simple odd prime factors forces `5 ≤ n.factorization 2`. -/
theorem five_le_two_factorization {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    5 ≤ n.factorization 2 := by
  by_contra! hlt
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ∣ n) := by
    intro p hp
    obtain ⟨hpF, hp2, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpd, hnz⟩ := Nat.mem_primeFactors.mp hpF
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hp2, hpd⟩
  have hle : 4 ≤ ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ∣ n)).card :=
    h4.trans (Finset.card_le_card hsub)
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hlt with rfl | rfl | rfl <;>
    (revert hle; decide)

/-- Adapted from @proxical (note #257257): the simple-prime integer gap is `2` modulo `4`. -/
theorem simple_prime_gap_mod_four (S : Finset ℕ) (hodd : ∀ p ∈ S, Odd p)
    (hc : 2 ≤ S.card) (hlt : (∏ p ∈ S, (1 + p)) < 2 * ∏ p ∈ S, p) :
    (2 * (∏ p ∈ S, p) - ∏ p ∈ S, (1 + p)) % 4 = 2 := by
  have odd_product : Odd (∏ p ∈ S, p) :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one hodd
  have hsucc (p : ℕ) (hp : p ∈ S) : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hodd p hp
    exact ⟨k + 1, by omega⟩
  have hpow : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => 1 + p) hsucc
  have hfour := (pow_dvd_pow 2 hc).trans hpow
  change 4 ∣ ∏ p ∈ S, (1 + p) at hfour
  obtain ⟨k, hk⟩ := odd_product
  omega

/-- Basic metadata for a repeated odd prime factor of `n`. -/
theorem mem_repeated_props {n q : ℕ} (hn : n ≠ 0)
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqF, hq2, hqe1⟩ := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqF
  have hpos := hqp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqF)
  have h2le := hqp.two_le
  exact ⟨hqp, hqp.odd_of_ne_two hq2, by omega, by omega⟩

/-- Exact unitary divisor-sum split across `2`, `R`, and `S`. -/
theorem split_unitary_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * n := by
  intro S R
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have herase : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hSprod : (∏ p ∈ S, (1 + p ^ n.factorization p)) = ∏ p ∈ S, (1 + p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem,
    herase, Finset.prod_union hdisj, hSprod, ← mul_assoc] at hsum
  exact hsum

/-- An odd prime power `q ^ e` with `Even e ∨ q % 4 = 1` satisfies `(1 + q ^ e) % 4 = 2`. -/
theorem mod_four_one_add_pow {q e : ℕ} (hq : Odd q) (h : Even e ∨ q % 4 = 1) :
    (1 + q ^ e) % 4 = 2 := by
  have hpow : q ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | hq1
    · obtain ⟨j, rfl⟩ := hq
      have hsq : (2 * j + 1) ^ 2 % 4 = 1 := by ring_nf; omega
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      decide
    · rw [Nat.pow_mod, hq1, one_pow]
      decide
  omega

/-- Any integer congruent to `2` modulo `4` has 2-adic factorization equal to `1` and odd half. -/
theorem factorization_two_of_mod_four_two {m : ℕ} (hm : m % 4 = 2) :
    m.factorization 2 = 1 ∧ 2 * (m / 2) = m ∧ Odd (m / 2) ∧ ordCompl[2] m = m / 2 := by
  have hdiv2 : 2 * (m / 2) = m := by omega
  have hodd : Odd (m / 2) := ⟨m / 4, by omega⟩
  have hm0 : m / 2 ≠ 0 := by omega
  have hnot2 : ¬ 2 ∣ m / 2 := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hodd
  have hfac0 : (m / 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
  have hfac1 : m.factorization 2 = 1 := by
    conv_lhs => rw [← hdiv2]
    rw [Nat.factorization_mul (by decide) hm0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfac0]
  have hord : ordCompl[2] m = m / 2 := by
    rw [hfac1, pow_one]
  exact ⟨hfac1, hdiv2, hodd, hord⟩

/-- Elementary factorization of `1 + q ^ (2 * k + 1)` for odd `q`: the quotient `(1 + q ^ e) / (1 + q)`
is odd, and is at least `7` whenever `q ≥ 3` and `k ≥ 1`. -/
theorem odd_exp_quotient_aux {q : ℕ} (hq : Odd q) (k : ℕ) :
    ∃ M : ℕ, 1 + q ^ (2 * k + 1) = (1 + q) * M ∧ Odd M ∧ (3 ≤ q → 1 ≤ k → 7 ≤ M) := by
  obtain ⟨j, rfl⟩ := hq
  induction k with
  | zero =>
    refine ⟨1, by ring, odd_one, fun _ hk => by omega⟩
  | succ k ih =>
    obtain ⟨M, hM, hModd, hM7⟩ := ih
    refine ⟨M + 2 * j * (2 * j + 1) ^ (2 * k + 1), ?_, ?_, ?_⟩
    · calc
        1 + (2 * j + 1) ^ (2 * (k + 1) + 1)
            = (1 + (2 * j + 1) ^ (2 * k + 1)) +
                (1 + (2 * j + 1)) * (2 * j * (2 * j + 1) ^ (2 * k + 1)) := by ring
        _ = (1 + (2 * j + 1)) * M +
                (1 + (2 * j + 1)) * (2 * j * (2 * j + 1) ^ (2 * k + 1)) := by rw [hM]
        _ = (1 + (2 * j + 1)) * (M + 2 * j * (2 * j + 1) ^ (2 * k + 1)) := by ring
    · exact hModd.add_even ⟨j * (2 * j + 1) ^ (2 * k + 1), by ring⟩
    · intro hq3 _
      have hj1 : 1 ≤ j := by omega
      have hpow : 3 ≤ (2 * j + 1) ^ (2 * k + 1) := by
        have h1 : 3 ≤ (2 * j + 1) ^ 1 := by rw [pow_one]; omega
        exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨u, hu⟩ := hModd
      have hMpos : 1 ≤ M := by omega
      have hprod : 6 ≤ 2 * j * (2 * j + 1) ^ (2 * k + 1) := by nlinarith
      omega

/-- Consequences for `1 + q ^ e` when `q ≥ 3` is odd and `e ≥ 3` is odd. -/
theorem odd_exp_shift_props {q e : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (he : Odd e) (he3 : 3 ≤ e) :
    1 + q ∣ 1 + q ^ e ∧
    Odd ((1 + q ^ e) / (1 + q)) ∧
    7 ≤ (1 + q ^ e) / (1 + q) ∧
    (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨k, rfl⟩ := he
  have hk1 : 1 ≤ k := by omega
  obtain ⟨M, hM, hModd, hM7⟩ := odd_exp_quotient_aux hq k
  have hqpos : 0 < 1 + q := by omega
  have hdiv : (1 + q ^ (2 * k + 1)) / (1 + q) = M := by
    rw [hM, Nat.mul_div_cancel_left M hqpos]
  have hdvd : 1 + q ∣ 1 + q ^ (2 * k + 1) := ⟨M, hM⟩
  have h7 : 7 ≤ M := hM7 hq3 hk1
  have hnot2 : ¬ 2 ∣ M := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hModd
  have hfac : (1 + q ^ (2 * k + 1)).factorization 2 = (1 + q).factorization 2 := by
    rw [hM, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  rw [hdiv]
  exact ⟨hdvd, hModd, h7, hfac⟩

/-- Elementary Catalan-type lemma: for odd `q ≥ 3` and `e ≥ 2`, `1 + q ^ e` always has an odd
prime divisor `r ≠ 2`. -/
theorem exists_odd_prime_dvd_one_add_pow {q e : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (he : 2 ≤ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + q ^ e := by
  rcases Nat.even_or_odd e with hev | hod
  · have hmod := mod_four_one_add_pow hq (Or.inl hev)
    obtain ⟨_, hmul, hodd, _⟩ := factorization_two_of_mod_four_two hmod
    have hpow : 9 ≤ q ^ e := by
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    have hlt : 1 < (1 + q ^ e) / 2 := by omega
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hlt.ne'
    have hr2 : r ≠ 2 := by
      rintro rfl
      have hnot : ¬ 2 ∣ (1 + q ^ e) / 2 := by
        rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
        exact hodd
      exact hnot hrd
    exact ⟨r, hrp, hr2, hmul ▸ dvd_mul_of_dvd_right hrd 2⟩
  · have he3 : 3 ≤ e := by
      obtain ⟨k, rfl⟩ := hod
      omega
    obtain ⟨hdvd, hodd, h7, _⟩ := odd_exp_shift_props hq hq3 hod he3
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (show (1 + q ^ e) / (1 + q) ≠ 1 by omega)
    have hr2 : r ≠ 2 := by
      rintro rfl
      have hnot : ¬ 2 ∣ (1 + q ^ e) / (1 + q) := by
        rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
        exact hodd
      exact hnot hrd
    have hmul : (1 + q) * ((1 + q ^ e) / (1 + q)) = 1 + q ^ e := Nat.mul_div_cancel' hdvd
    exact ⟨r, hrp, hr2, hmul ▸ dvd_mul_of_dvd_right hrd (1 + q)⟩

/-- Any odd prime dividing `1 + p ^ e_p` for `p ∈ n.primeFactors` is a prime factor of `n`. -/
theorem shift_odd_prime_mem_primeFactors {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdvd : r ∣ 1 + p ^ n.factorization p) : r ∈ n.primeFactors := by
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hprod : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  have hr2n : r ∣ 2 * n := hdvd.trans hprod
  have hrn : r ∣ n := (hr.dvd_mul.mp hr2n).resolve_left fun hd =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hnpos.ne'⟩

/-- Prime-square exclusion on `2 * n`: a simple odd prime `p ∈ S` cannot satisfy `p ^ 2 ∣ 2 * n`. -/
theorem not_sq_dvd_two_mul_of_mem_simple {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    ¬ (p ^ 2 ∣ 2 * n) := by
  obtain ⟨hpF, hp2, hp1⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpF
  intro hsq
  have hcop : (p ^ 2).Coprime 2 := ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2).pow_left 2
  have hsqn : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  have hle := (hpp.pow_dvd_iff_le_factorization hn).mp hsqn
  omega

/-- Exact characterization: a simple prime `p ∈ S` is an orphan simple prime iff `p` divides
`1 + q ^ e_q` for some repeated prime `q ∈ R`, and that `q ∈ R` is unique. -/
theorem orphan_simple_iff_and_unique {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ n.factorization 2)
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ((¬ (p ∣ 2 ^ n.factorization 2 + 1) ∧ ¬ (p ∣ ∏ s ∈ S, (1 + s))) ↔
      ∃ q ∈ R, p ∣ 1 + q ^ n.factorization q) ∧
    (∀ q₁ ∈ R, ∀ q₂ ∈ R, p ∣ 1 + q₁ ^ n.factorization q₁ →
      p ∣ 1 + q₂ ^ n.factorization q₂ → q₁ = q₂) := by
  intro S R
  have hbal := split_unitary_balance hn ha
  dsimp only at hbal
  obtain ⟨hpF, hp2, _⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpF
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnosq := not_sq_dvd_two_mul_of_mem_simple hn0 hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hnseed, hnsimp⟩
    have hp2n : p ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpF) 2
    rw [← hbal] at hp2n
    have hp_left : p ∣ (1 + 2 ^ n.factorization 2) * ∏ q ∈ R, (1 + q ^ n.factorization q) :=
      (hpp.dvd_mul.mp hp2n).resolve_right hnsimp
    have hp_R : p ∣ ∏ q ∈ R, (1 + q ^ n.factorization q) :=
      (hpp.dvd_mul.mp hp_left).resolve_left (by simpa [add_comm] using hnseed)
    exact (hpp.prime.dvd_finsetProd_iff _).mp hp_R
  · rintro ⟨q, hqR, hpq⟩
    have hp_R : p ∣ ∏ r ∈ R, (1 + r ^ n.factorization r) :=
      hpq.trans (Finset.dvd_prod_of_mem _ hqR)
    refine ⟨?_, ?_⟩
    · intro hseed
      have h1 : p ^ 2 ∣ (1 + 2 ^ n.factorization 2) * ∏ r ∈ R, (1 + r ^ n.factorization r) := by
        rw [sq]
        exact mul_dvd_mul (by simpa [add_comm] using hseed) hp_R
      exact hnosq (h1.trans ⟨∏ s ∈ S, (1 + s), hbal.symm⟩)
    · intro hsimp
      have h2 : p ^ 2 ∣ (∏ r ∈ R, (1 + r ^ n.factorization r)) * ∏ s ∈ S, (1 + s) := by
        rw [sq]
        exact mul_dvd_mul hp_R hsimp
      have h3 : (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ s ∈ S, (1 + s)) ∣ 2 * n :=
        ⟨1 + 2 ^ n.factorization 2, by rw [← hbal]; ring⟩
      exact hnosq (h2.trans h3)
  · intro q₁ hq₁ q₂ hq₂ hd₁ hd₂
    by_contra hne
    have hsub : ({q₁, q₂} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hq₁
      · exact (Finset.mem_singleton.mp hx') ▸ hq₂
    have hpair : p ^ 2 ∣ ∏ q ∈ ({q₁, q₂} : Finset ℕ), (1 + q ^ n.factorization q) := by
      rw [Finset.prod_pair hne, sq]
      exact mul_dvd_mul hd₁ hd₂
    have hR : p ^ 2 ∣ ∏ q ∈ R, (1 + q ^ n.factorization q) :=
      hpair.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have h2n : ∏ q ∈ R, (1 + q ^ n.factorization q) ∣ 2 * n :=
      ⟨(1 + 2 ^ n.factorization 2) * ∏ s ∈ S, (1 + s), by rw [← hbal]; ring⟩
    exact hnosq (hR.trans h2n)

/-- Cardinality bound: the `S`-feeding repeated primes inject into the orphan simple primes. -/
theorem feeder_card_le_orphan {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (R.filter (fun q => ∃ p ∈ S, p ∣ 1 + q ^ n.factorization q)).card ≤
      (S.filter (fun p => ¬ (p ∣ 2 ^ n.factorization 2 + 1) ∧ ¬ (p ∣ ∏ s ∈ S, (1 + s)))).card := by
  classical
  intro S R
  let F := R.filter (fun q => ∃ p ∈ S, p ∣ 1 + q ^ n.factorization q)
  let O := S.filter (fun p => ¬ (p ∣ 2 ^ n.factorization 2 + 1) ∧ ¬ (p ∣ ∏ s ∈ S, (1 + s)))
  have hex : ∀ q ∈ F, ∃ p ∈ S, p ∣ 1 + q ^ n.factorization q :=
    fun q hq => (Finset.mem_filter.mp hq).2
  choose! g hgS hgdvd using hex
  have himg : F.image g ⊆ O := by
    intro p hp
    obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hp
    have hqR := (Finset.mem_filter.mp hqF).1
    have horph := ((orphan_simple_iff_and_unique hn ha (hgS q hqF)).1.mpr ⟨q, hqR, hgdvd q hqF⟩)
    exact Finset.mem_filter.mpr ⟨hgS q hqF, horph⟩
  have hinj : Set.InjOn g (F : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁F : q₁ ∈ F := hq₁
    have hq₂F : q₂ ∈ F := hq₂
    exact (orphan_simple_iff_and_unique hn ha (hgS q₁ hq₁F)).2
      q₁ (Finset.mem_filter.mp hq₁F).1
      q₂ (Finset.mem_filter.mp hq₂F).1
      (hgdvd q₁ hq₁F) (heq ▸ hgdvd q₂ hq₂F)
  calc
    F.card = (F.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ O.card := Finset.card_le_card himg

/-- For any subset `Z` of `R` whose shifts `1 + q ^ e_q` avoid `S`, every odd prime factor of
`1 + q ^ e_q` lies in `R \ {q}`, and the product of odd parts divides the repeated odd core. -/
theorem closed_subset_divisibility {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (Z : Finset ℕ)
    (hZ : Z ⊆ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
      (fun q => ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        ¬ (p ∣ 1 + q ^ n.factorization q))) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∀ q ∈ Z, (1 + q ^ n.factorization q).primeFactors.erase 2 ⊆ R.erase q ∧
      ∃ r ∈ R, r ≠ q ∧ r ∣ 1 + q ^ n.factorization q) ∧
    (∏ q ∈ Z, ordCompl[2] (1 + q ^ n.factorization q)) ∣ (∏ r ∈ R, r ^ n.factorization r) := by
  intro R
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsupport : ∀ q ∈ Z, (1 + q ^ n.factorization q).primeFactors.erase 2 ⊆ R.erase q ∧
      ∃ r ∈ R, r ≠ q ∧ r ∣ 1 + q ^ n.factorization q := by
    intro q hqZ
    obtain ⟨hqR, hnoS⟩ := Finset.mem_filter.mp (hZ hqZ)
    obtain ⟨hqp, hqodd, hq3, hqe2⟩ := mem_repeated_props hn0 hqR
    have hqF := (Finset.mem_filter.mp hqR).1
    have hsub : (1 + q ^ n.factorization q).primeFactors.erase 2 ⊆ R.erase q := by
      intro r hr
      obtain ⟨hr2, hrPF⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrp, hrdvd, _⟩ := Nat.mem_primeFactors.mp hrPF
      have hrnF := shift_odd_prime_mem_primeFactors hn hqF hrp hr2 hrdvd
      have hrR : r ∈ R := by
        refine Finset.mem_filter.mpr ⟨hrnF, hr2, ?_⟩
        intro hr1
        exact hnoS r (Finset.mem_filter.mpr ⟨hrnF, hr2, hr1⟩) hrdvd
      have hrne : r ≠ q := by
        rintro rfl
        have hqpow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
        exact hrp.not_dvd_one ((Nat.dvd_add_iff_left hqpow).mpr hrdvd)
      exact Finset.mem_erase.mpr ⟨hrne, hrR⟩
    obtain ⟨r, hrp, hr2, hrdvd⟩ := exists_odd_prime_dvd_one_add_pow hqodd hq3 hqe2
    have hrmem : r ∈ (1 + q ^ n.factorization q).primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrp, hrdvd, by positivity⟩⟩
    obtain ⟨hrne, hrR⟩ := Finset.mem_erase.mp (hsub hrmem)
    exact ⟨hsub, r, hrR, hrne, hrdvd⟩
  refine ⟨hsupport, ?_⟩
  let L := ∏ q ∈ Z, ordCompl[2] (1 + q ^ n.factorization q)
  let C := ∏ r ∈ R, r ^ n.factorization r
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ =>
    (Nat.ordCompl_pos 2 (by positivity)).ne'
  have hRsub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hC0 : C ≠ 0 := OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero hRsub
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hZsub : Z ⊆ n.primeFactors :=
    fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hZ hq)).1).1
  have hLdvd2n : L ∣ 2 * n := by
    have h1 : L ∣ ∏ q ∈ Z, (1 + q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd _ 2
    have h2 : (∏ q ∈ Z, (1 + q ^ n.factorization q)) ∣
        ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hZsub
    rw [hsum] at h2
    exact h1.trans h2
  rw [← Nat.factorization_le_iff_dvd hL0 hC0]
  intro p
  by_cases hpp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have hnot2 : ¬ 2 ∣ L := by
        intro hd
        obtain ⟨q, _, hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
        exact Nat.not_dvd_ordCompl Nat.prime_two (by positivity) hq2
      rw [Nat.factorization_eq_zero_of_not_dvd hnot2]
      exact Nat.zero_le _
    · by_cases hpR : p ∈ R
      · have hCfac : C.factorization p = n.factorization p := by
          dsimp [C]
          rw [OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart hRsub, if_pos hpR]
        have hle2n := (Nat.factorization_le_iff_dvd hL0 (by positivity)).mpr hLdvd2n p
        rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd
            (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)),
          zero_add] at hle2n
        exact hCfac ▸ hle2n
      · have hnotL : ¬ p ∣ L := by
          intro hd
          obtain ⟨q, hqZ, hqd⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
          have hqd' : p ∣ 1 + q ^ n.factorization q := hqd.trans (Nat.ordCompl_dvd _ 2)
          have hpmem : p ∈ (1 + q ^ n.factorization q).primeFactors.erase 2 :=
            Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, hqd', by positivity⟩⟩
          exact hpR (Finset.mem_of_mem_erase ((hsupport q hqZ).1 hpmem))
        rw [Nat.factorization_eq_zero_of_not_dvd hnotL]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]

/-- Double-cost 2-adic budget for repeated primes with `Odd e_q ∧ q % 4 = 3`. -/
theorem high_two_valuation_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (V : Finset ℕ)
    (hV : V ⊆ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
      (fun q => Odd (n.factorization q) ∧ q % 4 = 3)) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    2 * V.card + (∑ p ∈ S, (1 + p).factorization 2) ≤ n.factorization 2 + 1 := by
  intro S
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have htot : ∑ p ∈ n.primeFactors, w p = n.factorization 2 + 1 := by
    have eqn := congrArg (fun m : ℕ => m.factorization 2) hsum
    rw [Nat.factorization_prod_apply (g := fun p => 1 + p ^ n.factorization p)
      (fun _ _ => by positivity), Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm] at eqn
    exact eqn
  have hVw : ∀ q ∈ V, 2 ≤ w q := by
    intro q hqV
    obtain ⟨hqR, hqodd_e, hqmod3⟩ := Finset.mem_filter.mp (hV hqV)
    obtain ⟨_, hqodd, hq3, hqe2⟩ := mem_repeated_props hnpos.ne' hqR
    have hqe3 : 3 ≤ n.factorization q := by
      obtain ⟨k, hk⟩ := hqodd_e
      omega
    obtain ⟨_, _, _, hfac2⟩ := odd_exp_shift_props hqodd hq3 hqodd_e hqe3
    dsimp [w]
    rw [hfac2]
    have h4 : 2 ^ 2 ∣ 1 + q := ⟨(1 + q) / 4, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  have hSw : ∀ p ∈ S, w p = (1 + p).factorization 2 := by
    intro p hpS
    dsimp [w]
    rw [(Finset.mem_filter.mp hpS).2.2, pow_one]
  have hdisj : Disjoint V S := by
    refine Finset.disjoint_left.mpr fun p hpV hpS => ?_
    have hpR := (Finset.mem_filter.mp (hV hpV)).1
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hsub : V ∪ S ⊆ n.primeFactors :=
    Finset.union_subset
      (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hV hq)).1).1)
      (Finset.filter_subset _ _)
  calc
    2 * V.card + ∑ p ∈ S, (1 + p).factorization 2
        = (∑ _q ∈ V, 2) + ∑ p ∈ S, w p := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_congr rfl hSw]
    _ ≤ (∑ q ∈ V, w q) + ∑ p ∈ S, w p := Nat.add_le_add_right (Finset.sum_le_sum hVw) _
    _ = ∑ p ∈ V ∪ S, w p := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p ∈ n.primeFactors, w p := Finset.sum_le_sum_of_subset hsub
    _ = n.factorization 2 + 1 := htot

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨A + B + C, ?_⟩
  intro n hn
  dsimp only
  intro h4 ha3 hrat hRle hSge h16 hlt2 hsubcrit
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let F := R.filter (fun q => ∃ p ∈ S, p ∣ 1 + q ^ n.factorization q)
  let U := R.filter (fun q => (Even (n.factorization q) ∨ q % 4 = 1) ∧
    ∀ p ∈ S, ¬ (p ∣ 1 + q ^ n.factorization q))
  let V := R.filter (fun q => Odd (n.factorization q) ∧ q % 4 = 3 ∧
    ∀ p ∈ S, ¬ (p ∣ 1 + q ^ n.factorization q))
  have ha5 : 5 ≤ n.factorization 2 := five_le_two_factorization hn h4
  have hSodd : ∀ p ∈ S, Odd p := fun p hp => by
    obtain ⟨hpF, hp2, _⟩ := Finset.mem_filter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpF).odd_of_ne_two hp2
  have hS4 : 4 ≤ S.card := by convert h4
  have hS2 : 2 ≤ S.card := le_trans (by decide) hS4
  have hgap : (2 * (∏ p ∈ S, p) - ∏ p ∈ S, (1 + p)) % 4 = 2 :=
    simple_prime_gap_mod_four S hSodd hS2 (by convert hsubcrit)
  have hF_le : F.card ≤ A :=
    (feeder_card_le_orphan hn (by omega)).trans
      (hA n hn h4 ha5 hgap hrat hRle hSge h16 hlt2 hsubcrit)
  have hU_closed : U ⊆ R.filter (fun q => ∀ p ∈ S, ¬ (p ∣ 1 + q ^ n.factorization q)) := by
    intro q hq
    obtain ⟨hqR, _, hnoS⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqR, hnoS⟩
  obtain ⟨hUsup, hUdvd_ord⟩ := closed_subset_divisibility hn U hU_closed
  have hUprops : ∀ q ∈ U, (1 + q ^ n.factorization q) % 4 = 2 ∧
      (1 + q ^ n.factorization q).primeFactors.erase 2 ⊆ R ∧
      ∃ r ∈ R, r ≠ q ∧ r ∣ 1 + q ^ n.factorization q := by
    intro q hq
    obtain ⟨hqR, hpar, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hqodd, _, _⟩ := mem_repeated_props hn.2.ne' hqR
    obtain ⟨hsub, hex⟩ := hUsup q hq
    exact ⟨mod_four_one_add_pow hqodd hpar, hsub.trans (Finset.erase_subset _ _), hex⟩
  have hUdvd : (∏ q ∈ U, ((1 + q ^ n.factorization q) / 2)) ∣ (∏ r ∈ R, r ^ n.factorization r) := by
    have heq : (∏ q ∈ U, ((1 + q ^ n.factorization q) / 2)) =
        ∏ q ∈ U, ordCompl[2] (1 + q ^ n.factorization q) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      exact (factorization_two_of_mod_four_two (hUprops q hq).1).2.2.2.symm
    rwa [heq]
  have hU_le : U.card ≤ B :=
    hB n hn h4 ha5 hrat hRle h16 hlt2 hUprops hUdvd
  have hV_closed : V ⊆ R.filter (fun q => ∀ p ∈ S, ¬ (p ∣ 1 + q ^ n.factorization q)) := by
    intro q hq
    obtain ⟨hqR, _, _, hnoS⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqR, hnoS⟩
  obtain ⟨hVsup, hVdvd⟩ := closed_subset_divisibility hn V hV_closed
  have hV_high : V ⊆ R.filter (fun q => Odd (n.factorization q) ∧ q % 4 = 3) := by
    intro q hq
    obtain ⟨hqR, hodd_e, hmod3, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqR, hodd_e, hmod3⟩
  have hVbud := high_two_valuation_budget hn V hV_high
  have hVprops : ∀ q ∈ V, 1 + q ∣ 1 + q ^ n.factorization q ∧
      Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
      7 ≤ (1 + q ^ n.factorization q) / (1 + q) ∧
      ((1 + q ^ n.factorization q) / (1 + q)).primeFactors ⊆ R.erase q := by
    intro q hq
    obtain ⟨hqR, hodd_e, _, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hqodd, hq3, _⟩ := mem_repeated_props hn.2.ne' hqR
    have hqe3 : 3 ≤ n.factorization q := by
      obtain ⟨k, hk⟩ := hodd_e
      omega
    obtain ⟨hdvd, hodd_q, h7, _⟩ := odd_exp_shift_props hqodd hq3 hodd_e hqe3
    refine ⟨hdvd, hodd_q, h7, ?_⟩
    intro r hrPF
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hrPF
    have hr2 : r ≠ 2 := by
      rintro rfl
      have hnot : ¬ 2 ∣ (1 + q ^ n.factorization q) / (1 + q) := by
        rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
        exact hodd_q
      exact hnot hrd
    have hmul : (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) =
        1 + q ^ n.factorization q := Nat.mul_div_cancel' hdvd
    have hrd_full : r ∣ 1 + q ^ n.factorization q := hmul ▸ dvd_mul_of_dvd_right hrd (1 + q)
    have hrmem : r ∈ (1 + q ^ n.factorization q).primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrp, hrd_full, by positivity⟩⟩
    exact (hVsup q hq).1 hrmem
  have hV_le : V.card ≤ C :=
    hC n hn h4 ha5 hVbud hrat hRle h16 hlt2 hVprops hVdvd
  have hcov : R ⊆ F ∪ U ∪ V := by
    intro q hqR
    by_cases hhit : ∃ p ∈ S, p ∣ 1 + q ^ n.factorization q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqR, hhit⟩))
    · push Not at hhit
      by_cases hpar : Even (n.factorization q) ∨ q % 4 = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hqR, hpar, hhit⟩))
      · push Not at hpar
        obtain ⟨hneven, hne1⟩ := hpar
        have hodd_e : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hneven
        obtain ⟨_, hqodd, _, _⟩ := mem_repeated_props hn.2.ne' hqR
        obtain ⟨j, hj⟩ := hqodd
        have hmod3 : q % 4 = 3 := by omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqR, hodd_e, hmod3, hhit⟩)
  calc
    R.card ≤ (F ∪ U ∪ V).card := Finset.card_le_card hcov
    _ ≤ (F ∪ U).card + V.card := Finset.card_union_le _ _
    _ ≤ F.card + U.card + V.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ A + B + C := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2_H3_R2
