import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H2.R1.H2
-- Credit: @diptobiswas

/-! Polynomial prime size and bounded multiplicity above a fixed cutoff imply a bounded binary exponent. The fixed-prime part divides a constant times the exponent by lifting the exponent. The dyadic balance at the end is from @weed1231, using the product formula of @Salofe. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1

open Finset

private theorem linear_dvd (K a d : ℕ) (ha : 0 < a) (hd : d ∣ 2^a+1)
    (small : ∀ p ∈ d.primeFactors, p ≤ K) :
    d ∣ (2^(2*K.factorial)-1)*a := by
  let L := 2*K.factorial
  let x := 2^L
  have hL : 0 < L := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have hx : 1 < x := Nat.one_lt_pow (by omega) (by decide)
  have hxa : 1 < x^a := Nat.one_lt_pow (by omega) hx
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hx0 : x-1 ≠ 0 := by omega
  change d ∣ (x-1)*a
  apply (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hx0 ha.ne')).mp
  intro p
  by_cases pm : p ∈ d.primeFactors
  · have pp := Nat.prime_of_mem_primeFactors pm
    have pd := Nat.dvd_of_mem_primeFactors pm
    have p2 : p ≠ 2 := by
      rintro rfl
      have no := pd.trans hd
      have even : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
      omega
    have cop := (Nat.coprime_primes Nat.prime_two pp).mpr p2.symm
    have p1 : 0 < p-1 := by have := pp.two_le; omega
    have expdvd : p-1 ∣ L := (Nat.dvd_factorial p1 (by have := small p pm; omega)).trans (dvd_mul_left _ _)
    have px : p ∣ x-1 := (Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card pp cop)).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 expdvd)
    have pn : ¬ p ∣ x := fun bad => by
      have := Nat.dvd_sub bad px
      have eq : x-(x-1)=1 := by omega
      exact pp.not_dvd_one (eq ▸ this)
    have plus : 2^a+1 ∣ (2^a)^2-1 := by
      rw [sq, mul_self_tsub_one]
      exact dvd_mul_right _ _
    have exps : a*2 ∣ L*a := ⟨K.factorial, by dsimp [L]; ring⟩
    have big : d ∣ x^a-1 := by
      change d ∣ (2^L)^a-1
      rw [← pow_mul]
      rw [← pow_mul] at plus
      exact hd.trans (plus.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 exps))
    let : Fact p.Prime := ⟨pp⟩
    have lift := padicValNat.pow_sub_pow (pp.odd_of_ne_two p2) (y:=1) hx px pn ha.ne'
    simp only [one_pow] at lift
    have le := (Nat.factorization_le_iff_dvd hd0 (by omega : x^a-1 ≠ 0)).mpr big p
    rwa [Nat.factorization_mul hx0 ha.ne', Finsupp.add_apply, Nat.factorization_def _ pp,
      Nat.factorization_def _ pp, Nat.factorization_def _ pp, ← lift, ← Nat.factorization_def _ pp,
      ← Nat.factorization_def _ pp]
  · have z : d.factorization p = 0 := by
      by_contra nz
      exact pm (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr nz)
    simp [z]


private theorem exponential_gap (j : ℕ) : ∃ T : ℕ, ∀ a ≥ T, a^j < 2^a := by
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (by norm_num : (0:ℝ)<1)
  obtain ⟨T, ht⟩ := Filter.eventually_atTop.mp ev
  refine ⟨T, fun a ha => ?_⟩
  have h := (div_lt_one (by positivity : (0:ℝ) < 2^a)).mp (ht a ha)
  exact_mod_cast h

private theorem binary_bound (E K M : ℕ) : ∃ T : ℕ, ∀ a : ℕ, 2 ≤ a →
    (∀ p ∈ (2^a+1).primeFactors, p ≤ a^E) →
    (∑ p ∈ (2^a+1).primeFactors.filter (fun p => K < p), (2^a+1).factorization p) ≤ M →
    a ≤ T := by
  obtain ⟨T, ht⟩ := exponential_gap (2+E*M)
  let C := 2^(2*K.factorial)-1
  refine ⟨max T C, ?_⟩
  intro a ha maxprime count
  by_contra! big
  let w := 2^a+1
  let P := w.primeFactors
  let S := P.filter (fun p => p ≤ K)
  let L := P.filter (fun p => K < p)
  let f := fun p : ℕ => p^w.factorization p
  let d := ∏ p ∈ S, f p
  have balance : d*(∏ p ∈ L, f p)=w := by
    have e := Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ K) f
    have wpos : 0 < w := Nat.succ_pos _
    calc d*(∏ p ∈ L, f p) = ∏ p ∈ P, f p := by simpa only [d,S,L,not_le] using e
         _ = w := (Nat.prod_primeFactors_pow_factorization wpos.ne').symm
  have ds : ∀ p ∈ d.primeFactors, p ≤ K := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have div := Nat.dvd_of_mem_primeFactors hp
    change p ∣ ∏ q ∈ S, q^w.factorization q at div
    obtain ⟨q, hq, pq⟩ := (prime.prime.dvd_finsetProd_iff _).mp div
    have qprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have eq := (Nat.dvd_prime qprime).mp (prime.dvd_of_dvd_pow pq)
    exact (eq.resolve_left prime.ne_one) ▸ (mem_filter.mp hq).2
  have hC : 0<C := by
    have e := Nat.one_lt_pow (n:=2*K.factorial) (by have := Nat.factorial_pos K; omega) (by decide : 1<2)
    dsimp [C];omega
  have dl : d ≤ C*a := Nat.le_of_dvd (Nat.mul_pos hC (by omega))
    (linear_dvd K a d (by omega) ⟨_,balance.symm⟩ ds)
  have high : (∏ p ∈ L, f p) ≤ (a^E)^M := by
    calc (∏ p ∈ L, f p) ≤ ∏ p ∈ L, (a^E)^w.factorization p :=
          Finset.prod_le_prod' (fun p hp => Nat.pow_le_pow_left (maxprime p (mem_filter.mp hp).1) _)
         _ = (a^E)^(∑ p ∈ L, w.factorization p) := Finset.prod_pow_eq_pow_sum ..
         _ ≤ (a^E)^M := Nat.pow_le_pow_right (pow_pos (by omega) _) count
  have dl' : d ≤ a^2 := by
    rw [sq]
    exact dl.trans (Nat.mul_le_mul_right _ (by omega))
  have bound := Nat.mul_le_mul dl' high
  rw [balance, ← pow_mul, ← pow_add] at bound
  have gap := ht a (by omega)
  dsimp [w] at bound
  omega


private theorem dyadic_balance : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro n hn
  have hf := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      n.factorization 2 + 1 := by
    rw [hf, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    ring
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at key
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2] at key
    have hpos : 0 < n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
    have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
      rw [hk, pow_succ]
      omega
    omega
  · rw [Finset.erase_eq_self.mpr h2]
    omega

/-- On a putative large example, all prime divisors of the binary successor have polynomial size. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    2 ≤ a → ∀ p ∈ (2^a+1).primeFactors, p ≤ a^E

/-- Above a fixed prime cutoff, the number of factors counted with multiplicity stays bounded. -/
def H2 : Prop :=
  ∃ K M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let w := 2^n.factorization 2+1
    (∑ p ∈ w.primeFactors.filter (fun p => K < p), w.factorization p) ≤ M


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1.H2 := by
  rintro ⟨E, size⟩ ⟨K, M, count⟩
  obtain ⟨T, ht⟩ := binary_bound E K M
  refine ⟨max 2 T + 1, fun n hn => ?_⟩
  have h := dyadic_balance n hn
  by_cases ha : 2 ≤ n.factorization 2
  · have := ht _ ha (size n hn ha) (count n hn)
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1
