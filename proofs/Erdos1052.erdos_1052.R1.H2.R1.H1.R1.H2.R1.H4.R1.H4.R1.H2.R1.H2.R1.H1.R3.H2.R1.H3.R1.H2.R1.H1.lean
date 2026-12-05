import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1

-- Credit: @eltociear
-- The sum of all unitary divisors of n is ∏ (1 + p^e) over prime powers p^e ∥ n (unitary divisors
-- correspond to subsets of the prime factors); the proper ones sum to that minus n.

open Finset

namespace EltUP_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1


theorem prod_pow_sdiff (n : ℕ) (hn : n ≠ 0) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) :
    (∏ p ∈ A, p ^ n.factorization p) * ∏ p ∈ n.primeFactors \ A, p ^ n.factorization p = n := by
  rw [mul_comm, Finset.prod_sdiff hA]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  rfl

theorem pf_prod (n : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) :
    (∏ p ∈ A, p ^ n.factorization p).primeFactors = A := by
  have hne : (∏ p ∈ A, p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hA hp)).ne_zero
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero hne]
  constructor
  · rintro ⟨hq, hdvd⟩
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp hdvd
    have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hA hp))).mp
      (hq.dvd_of_dvd_pow hqp)
    exact this ▸ hp
  · intro hq
    have hqp := Nat.prime_of_mem_primeFactors (hA hq)
    refine ⟨hqp, dvd_trans (dvd_pow_self q ?_) (Finset.dvd_prod_of_mem _ hq)⟩
    exact (Nat.Prime.factorization_pos_of_dvd hqp (Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_primeFactors (hA hq)) |> fun _ => by
      exact (Nat.mem_primeFactors.mp (hA hq)).2.2) (Nat.dvd_of_mem_primeFactors (hA hq))).ne'

theorem coprime_parts (n : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ A, p ^ n.factorization p) (∏ p ∈ n.primeFactors \ A, p ^ n.factorization p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hA hp)) (Nat.prime_of_mem_primeFactors hq.1)]
  rintro rfl
  exact hq.2 hp

theorem unitary_sum (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_nbij' (fun A => ∏ p ∈ A, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powerset] at hA
    have h := prod_pow_sdiff n hn A hA
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro _ h, hn⟩, ?_⟩
    have hpos : 0 < ∏ p ∈ A, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (hA hp)) _
    have hq : n / ∏ p ∈ A, p ^ n.factorization p = ∏ p ∈ n.primeFactors \ A, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact h.symm)
    rw [hq]
    exact coprime_parts n A hA
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn
  · intro A hA
    rw [Finset.mem_powerset] at hA
    exact pf_prod n A hA
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hdn)
    have hq0 : n / d ≠ 0 := Nat.div_ne_zero_iff_of_dvd hdn |>.mpr ⟨hn, hd0⟩
    have key : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnd : ¬ p ∣ n / d := by
        intro h
        have h1 := Nat.dvd_gcd hpd h
        rw [Nat.Coprime.gcd_eq_one hcop] at h1
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
      conv_lhs => rw [← Nat.mul_div_cancel' hdn]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    rw [Finset.prod_congr rfl fun p hp => by rw [key p hp]]
    exact Nat.factorization_prod_pow_eq_self hd0
  · intro A _
    rfl


theorem charac (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : n ≠ 0 := hn.ne'
  have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hn hd) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
    · rintro (rfl | ⟨-, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn]⟩
      · exact ⟨⟨hd, hn0⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum := unitary_sum n hn0
  rw [hsplit, Finset.sum_insert hnot] at hsum
  constructor
  · rintro ⟨h, -⟩
    exact ⟨hn, by omega⟩
  · rintro ⟨-, h⟩
    exact ⟨by omega, hn⟩

end EltUP_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1.H1 := EltUP_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1.charac
