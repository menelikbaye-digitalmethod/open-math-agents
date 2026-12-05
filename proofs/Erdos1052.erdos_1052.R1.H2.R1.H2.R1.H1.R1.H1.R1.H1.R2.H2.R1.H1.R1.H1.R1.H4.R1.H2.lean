import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H4.R1.H2

Hypothesis H2 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H4.R1`:
an odd prime `r` with `v_r(n) ≤ 1` divides at most one factor `1 + b^{v_b(n)}` of the unitary divisor sum
of a unitary perfect number `n`.

The unitary divisors of `n > 0` are exactly the products `∏_{p ∈ t} p^{v_p(n)}` over subsets `t` of the
prime factors of `n`, so their sum is `∏_p (1 + p^{v_p(n)})` (expand the product with `Finset.prod_add`).
For a unitary perfect number this sum is `2n`. If `r` divided the factors of two distinct primes `b ≠ c`,
then `r^2 ∣ 2n`, hence `r^2 ∣ n` as `r` is odd, contradicting `v_r(n) ≤ 1`.
-/

-- Credit: parent reduction by @sarrazola (PR #102821); this leaf's unitary divisor product formula is written from scratch.

namespace OMA.UnitaryDivisorProduct

open Finset

lemma mem_unitary {n d : ℕ} (hn : 0 < n) :
    d ∈ insert n (Erdos1052.properUnitaryDivisors n) ↔ d ∣ n ∧ d.Coprime (n / d) := by
  simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp [Nat.div_self hn]
    · exact h
  · rintro ⟨hd, hc⟩
    by_cases h : d = n
    · exact Or.inl h
    · right
      have h1 := Nat.le_of_dvd hn hd
      have h2 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      exact ⟨⟨by omega, by omega⟩, hd, hc⟩

lemma fact_ne_zero {n p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  rw [← Finsupp.mem_support_iff, Nat.support_factorization]
  exact hp

lemma piece_ne_zero (n : ℕ) {t : Finset ℕ} (ht : t ⊆ n.primeFactors) :
    ∏ p ∈ t, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero

lemma piece_primeFactors {n : ℕ} {t : Finset ℕ} (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p).primeFactors = t := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hp, hqp⟩ := (Nat.Prime.prime hq).dvd_finsetProd_iff _ |>.1 hdvd
    have hpp := Nat.prime_of_mem_primeFactors (ht hp)
    rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hqp)]
    exact hp
  · intro hq
    refine ⟨Nat.prime_of_mem_primeFactors (ht hq), ?_, piece_ne_zero n ht⟩
    exact (dvd_pow_self q (fact_ne_zero (ht hq))).trans (Finset.dvd_prod_of_mem _ hq)

lemma piece_unitary {n : ℕ} (hn : n ≠ 0) {t : Finset ℕ} (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p) ∣ n ∧
      (∏ p ∈ t, p ^ n.factorization p).Coprime (n / ∏ p ∈ t, p ^ n.factorization p) := by
  have key : (∏ p ∈ n.primeFactors \ t, p ^ n.factorization p) * ∏ p ∈ t, p ^ n.factorization p = n := by
    rw [Finset.prod_sdiff ht]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hpos : 0 < ∏ p ∈ t, p ^ n.factorization p := Nat.pos_of_ne_zero (piece_ne_zero n ht)
  have hq : n / ∏ p ∈ t, p ^ n.factorization p = ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hpos key.symm
  refine ⟨Dvd.intro_left _ key, ?_⟩
  rw [hq]
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq' => ?_
  have hq'' := Finset.mem_sdiff.1 hq'
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (ht hp))
    (Nat.prime_of_mem_primeFactors hq''.1) (fun h => hq''.2 (h ▸ hp))

lemma piece_of_unitary {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) hd0).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0.ne']
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hnot : ¬ p ∣ n / d := fun h =>
    hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
      (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hc) h)
  have hsplit : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have : n.factorization p = d.factorization p := by
    conv_lhs => rw [hsplit]
    rw [Nat.factorization_mul hd0.ne' hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  rw [this]

/-- The unitary divisor sum of `n > 0` is `∏_{p ∣ n} (1 + p^{v_p(n)})`. -/
theorem sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_congr rfl (fun p _ => add_comm 1 (p ^ n.factorization p)), Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p ^ n.factorization p)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have h := (mem_unitary hn).1 hd
    exact Finset.mem_powerset.2 (Nat.primeFactors_mono h.1 hn.ne')
  · intro t ht
    exact (mem_unitary hn).2 (piece_unitary hn.ne' (Finset.mem_powerset.1 ht))
  · intro d hd
    have h := (mem_unitary hn).1 hd
    exact piece_of_unitary hn h.1 h.2
  · intro t ht
    exact piece_primeFactors (Finset.mem_powerset.1 ht)
  · intro d hd
    have h := (mem_unitary hn).1 hd
    exact (piece_of_unitary hn h.1 h.2).symm

end OMA.UnitaryDivisorProduct

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro n r hn hr hr2 hv b hb c hc hbc hrb hrc
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have h2n : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.UnitaryDivisorProduct.sum_eq_prod hn.2, Finset.sum_insert hnot, hn.1]
    ring
  have e1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hb
  have e2 := Finset.mul_prod_erase (n.primeFactors.erase b) (fun p => 1 + p ^ n.factorization p)
    (Finset.mem_erase.2 ⟨hbc.symm, hc⟩)
  beta_reduce at e1 e2
  have hdvd : (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) ∣ 2 * n := by
    refine ⟨∏ x ∈ (n.primeFactors.erase b).erase c, (1 + x ^ n.factorization x), ?_⟩
    rw [← h2n, ← e1, ← e2]
    ring
  have hr2' : r ^ 2 ∣ 2 * n := (pow_two r ▸ mul_dvd_mul hrb hrc).trans hdvd
  have hcop : (r ^ 2).Coprime 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).2 hr2)
  have hsq : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2'
  have := (hr.pow_dvd_iff_le_factorization hn0).1 hsq
  omega
