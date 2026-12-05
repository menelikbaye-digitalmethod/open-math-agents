import OMAReductions.R_Erdos1052_erdos_1052_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R2 of Erdos1052.erdos_1052.R3.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2 traded for the number of prime factors

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number `n`, that
is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

* `H1` (a finiteness theorem in the spirit of Subbarao and Warren): for every `k` only finitely
  many unitary perfect numbers have at most `k` distinct prime factors. Reason: unitary
  perfection says `∏ (1 + 1 / q) = 2` over the prime powers `q` exactly dividing `n`, and an
  equation of this shape in at most `k` unknowns `q ≥ 2` has only finitely many solutions (the
  smallest unknown is bounded in terms of `k`; induct on the number of unknowns with a rational
  right-hand side).
* `H2` (the open core in the new parameter): the number of distinct prime factors of unitary
  perfect numbers is bounded.

Given both, all unitary perfect numbers lie in one finite set, and the bound `A` is the largest
2-adic valuation in that set. `H2` is not stronger than the step: every odd prime power exactly
dividing `n` makes `1 + q` even, so `2` to the number of odd prime factors divides
`∏ (1 + q) = 2 n`, and `n` has at most `padicValNat 2 n + 2` distinct prime factors. So a
bound on the exponent of `2` gives a bound on the number of prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2

/-- Finitely many unitary perfect numbers have at most `k` distinct prime factors. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

/-- The open core: unitary perfect numbers have a bounded number of distinct prime factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  obtain ⟨F, hF⟩ := (h1 K).exists_finset
  refine ⟨F.sup (fun n => padicValNat 2 n), fun n hn => ?_⟩
  have hmem : n ∈ F := (hF n).mpr ⟨hn, hK n hn⟩
  exact Finset.le_sup (f := fun n => padicValNat 2 n) hmem

-- The converse direction, checked here: a bound on the exponent of 2 bounds the number of
-- prime factors, so `H2` is not stronger than the step. The lemmas below compute the sum of the
-- unitary divisors as `∏ (1 + q)` and count the odd prime factors through the factors of 2.

theorem ucnt1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem ucnt1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem ucnt1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (ucnt1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem ucnt1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem ucnt1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, ucnt1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (ucnt1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem ucnt1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem ucnt1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact ucnt1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact ucnt1052_pf_prod n T hT
  · intro d hd
    exact ucnt1052_right_inv n hn d hd
  · intro T _
    rfl

theorem ucnt1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← ucnt1052_sum_eq_prod n h.2, ucnt1052_sum_all n h.2, h.1]
  ring

theorem ucnt1052_card_le (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hn := h.2
  have hform := ucnt1052_formula n h
  set O := n.primeFactors.filter (fun p => p ≠ 2) with hO
  have hsub : O ⊆ n.primeFactors := Finset.filter_subset _ _
  have hd1 : ∏ p ∈ O, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hform]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hd2 : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [hO, Finset.mem_filter] at hp
    have hpp := (Nat.mem_primeFactors.1 hp.1).1
    have hodd : Odd p := hpp.odd_of_ne_two hp.2
    have hodd' : Odd (p ^ n.factorization p) := hodd.pow
    exact even_iff_two_dvd.mp (by rw [add_comm]; exact hodd'.add_one)
  have hd3 : 2 ^ O.card ∣ 2 * n := dvd_trans hd2 hd1
  have hv : O.card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega)).mp hd3
  have hv2 : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
    ring
  have hins : n.primeFactors ⊆ insert 2 O := by
    intro p hp
    by_cases h2 : p = 2
    · rw [h2]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by rw [hO, Finset.mem_filter]; exact ⟨hp, h2⟩)
  have hc := (Finset.card_le_card hins).trans (Finset.card_insert_le _ _)
  omega

/-- The step implies `H2`: at most `A + 2` distinct prime factors when the exponent of 2 is at
most `A`. -/
theorem ucnt1052_H2_of_step : OMA.R_Erdos1052_erdos_1052_R3.H2 → H2 := by
  rintro ⟨A, hA⟩
  exact ⟨A + 2, fun n hn => (ucnt1052_card_le n hn).trans (by have := hA n hn; omega)⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2
