import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1

/-!
The divisor-sum-minus-one map fixes primes. The kernel checks each
starting value from 2 through 128 by a six-step trajectory. Above
that range an even input with an odd exponent at an odd prime
has even divisor sum, so its next iterate is odd. Thus only large
odd starts, even squares, and twice a square remain.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1

open Finset Function

private def F (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - 1

private theorem prime_fixed {p : ℕ} (hp : p.Prime) : F p = p := by
  rw [F, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private theorem step_ge {n : ℕ} (hn : 1 < n) : n ≤ F n := by
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun d _ _ => Nat.zero_le d)
  rw [sum_pair (by omega : (1 : ℕ) ≠ n)] at hsum
  change 1+n ≤ ∑ d ∈ n.divisors, d at hsum
  unfold F
  omega

private theorem bounded_preimage {n : ℕ} (h : ∃ B : ℕ, ∀ i, F^[i] (F n) ≤ B) :
    ∃ B : ℕ, ∀ i, F^[i] n ≤ B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max n B, ?_⟩
  intro i
  cases i with
  | zero => exact le_max_left _ _
  | succ i =>
    rw [iterate_succ_apply]
    exact (hB i).trans (le_max_right _ _)

private theorem bounded_of_prime_iterate {k n : ℕ} (h : (F^[k] n).Prime) :
    ∃ B : ℕ, ∀ i, F^[i] n ≤ B := by
  induction k generalizing n with
  | zero =>
    change n.Prime at h
    exact ⟨n,fun i => (iterate_fixed (prime_fixed h) i).le⟩
  | succ k ih =>
    rw [iterate_succ_apply] at h
    exact bounded_preimage (ih h)

private theorem odd_next {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hm : p ∈ n.primeFactors) (hp2 : p ≠ 2) (he : Odd (n.factorization p)) :
    Odd (F n) := by
  have hval : (∑ d ∈ n.divisors, d) =
      ∏ q ∈ n.primeFactors, ∑ i ∈ range (n.factorization q+1), q^i := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega)]
    simp
  have hpmod : (p : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    simpa using hp.eq_two_or_odd.resolve_left hp2
  have hzero : ((∑ d ∈ n.divisors, d : ℕ) : ZMod 2) = 0 := by
    rw [hval, Nat.cast_prod]
    apply prod_eq_zero hm
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow, hpmod, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    obtain ⟨a,ha⟩ := he
    exact ⟨a+1,by omega⟩
  have hdiv : 2 ∣ ∑ d ∈ n.divisors, d := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  obtain ⟨a,ha⟩ := hdiv
  have hle := step_ge hn
  rw [F, ha] at hle
  exact ⟨a-1,by rw [F, ha]; omega⟩

private def computableStep (n : ℕ) : ℕ :=
  let ps := n.primeFactorsList
  (ps.dedup.map (fun p => ∑ i ∈ range (ps.count p+1), p^i)).prod - 1

private theorem computableStep_eq (n : ℕ) : computableStep n = F n := by
  by_cases hn : n = 0
  · simp [hn, computableStep, F]
  have hlist : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    simp [← Nat.toFinset_factors]
  rw [F, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [Nat.mul_one, computableStep, Nat.primeFactorsList_count_eq]
  rw [← hlist, List.prod_toFinset _ (List.nodup_dedup _)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem small_checked_0 :
    (List.range' 2 32).all (fun n => decide ((computableStep^[6] n).Prime)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem small_checked_1 :
    (List.range' 34 32).all (fun n => decide ((computableStep^[6] n).Prime)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem small_checked_2 :
    (List.range' 66 32).all (fun n => decide ((computableStep^[6] n).Prime)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem small_checked_3 :
    (List.range' 98 31).all (fun n => decide ((computableStep^[6] n).Prime)) = true := by
  decide +kernel

private theorem square_part {n : ℕ} (hn : 1 < n) (heven : Even n)
    (h : ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) :
    ∃ m : ℕ, n = m^2 ∨ n = 2*m^2 := by
  let S := n.primeFactors
  let a := n.factorization
  let m := ∏ p ∈ S, p^(a p / 2)
  refine ⟨m, ?_⟩
  have hf : (∏ p ∈ S, p^(a p)) = n := by
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hm : m^2 = ∏ p ∈ S, p^(a p/2*2) := by
    dsimp only [m]
    rw [← prod_pow]
    simp only [pow_mul]
  have h2 : 2 ∈ S := Nat.prime_two.mem_primeFactors heven.two_dvd (by omega)
  have heq (p : ℕ) (hp : p ∈ S) (hne : p ≠ 2) :
      p^(a p) = p^(a p/2*2) := by
    obtain ⟨x,hx⟩ := h p hp hne
    have : a p = x+x := hx
    congr 1
    omega
  by_cases he : Even (a 2)
  · left
    rw [← hf, hm]
    apply prod_congr rfl
    intro p hp
    by_cases hp₂ : p=2
    · subst p
      obtain ⟨x,hx⟩ := he
      congr 1
      omega
    · exact heq p hp hp₂
  · right
    have hd : a 2 = a 2/2*2+1 := by
      obtain ⟨x,hx⟩ := Nat.not_even_iff_odd.mp he
      omega
    have hrem : (∏ p ∈ S.erase 2, p^(a p)) = ∏ p ∈ S.erase 2, p^(a p/2*2) :=
      prod_congr rfl (fun p hp => heq p (mem_erase.mp hp).2 (mem_erase.mp hp).1)
    rw [← hf, hm, ← mul_prod_erase S (fun p => p^(a p)) h2,
      ← mul_prod_erase S (fun p => p^(a p/2*2)) h2, hrem]
    conv_lhs => rw [hd, pow_succ]
    ring


/-- Large odd starts. -/
def H1 : Prop :=
  ∀ n : ℕ, 128 < n → Odd n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B

/-- Large even squares. -/
def H2 : Prop :=
  ∀ m : ℕ, 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

/-- Large numbers that are twice a square. -/
def H3 : Prop :=
  ∀ m : ℕ, 128 < 2*m^2 → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (2*m^2) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H2 := by
  intro odd_cases even_square twice_square n hn
  show ∃ B : ℕ, ∀ i, F^[i] n ≤ B
  have small (m : ℕ) (hm : 1 < m) (hle : m ≤ 128) : ∃ B : ℕ, ∀ i, F^[i] m ≤ B := by
    have hc : (computableStep^[6] m).Prime := by
      by_cases h0 : m < 34
      · exact of_decide_eq_true (List.all_eq_true.mp small_checked_0 m (List.mem_range'_1.mpr (by omega)))
      by_cases h1 : m < 66
      · exact of_decide_eq_true (List.all_eq_true.mp small_checked_1 m (List.mem_range'_1.mpr (by omega)))
      by_cases h2 : m < 98
      · exact of_decide_eq_true (List.all_eq_true.mp small_checked_2 m (List.mem_range'_1.mpr (by omega)))
      exact of_decide_eq_true (List.all_eq_true.mp small_checked_3 m (List.mem_range'_1.mpr (by omega)))
    have he : computableStep = F := funext computableStep_eq
    rw [he] at hc
    exact bounded_of_prime_iterate hc
  by_cases hsmall : n ≤ 128
  · exact small n hn hsmall
  by_cases ho : Odd n
  · exact odd_cases n (by omega) ho
  by_cases he : ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)
  · have hnEven : Even n := Nat.not_odd_iff_even.mp ho
    obtain ⟨m, hs | hs⟩ := square_part hn hnEven he
    · subst n
      exact even_square m (by omega) hnEven
    · subst n
      exact twice_square m (by omega)
  · push Not at he
    obtain ⟨p,hp,hp2,he⟩ := he
    exact bounded_preimage (odd_cases (F n) (lt_of_lt_of_le (by omega) (step_ge hn))
      (odd_next hn (Nat.prime_of_mem_primeFactors hp) hp hp2 (Nat.not_even_iff_odd.mp he)))

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1

