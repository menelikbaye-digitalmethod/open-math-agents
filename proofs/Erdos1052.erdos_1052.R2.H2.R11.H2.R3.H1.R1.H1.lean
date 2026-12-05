import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R11.H2.R3.H1.R1.H1`

Count the prime factors other than two, with multiplicity, on both sides of the balance
`n * A * ∏ (1 + p) = 2 * (2 ^ a * c) * ∏ p`. This count is additive. The right side has the
count of `c` plus one for each odd prime of `S`. The left side has at least the number of
distinct primes of the odd number `n`, plus one for each `p ∈ S` whose successor `1 + p`
is not a power of two.
-/

namespace OMA.P_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H1

/-- Prime factors other than two, counted with multiplicity: the length of the
prime factor list minus the exponent of two. -/
private def oddOmega (m : ℕ) : ℤ :=
  (m.primeFactorsList.length : ℤ) - (m.factorization 2 : ℤ)

private lemma oddOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddOmega (a * b) = oddOmega a + oddOmega b := by
  unfold oddOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append,
    Nat.factorization_mul ha hb, Finsupp.add_apply]
  push_cast
  ring

private lemma oddOmega_nonneg (m : ℕ) : 0 ≤ oddOmega m := by
  unfold oddOmega
  have : m.factorization 2 ≤ m.primeFactorsList.length := by
    rw [← Nat.primeFactorsList_count_eq]
    exact List.count_le_length
  omega

private lemma oddOmega_one : oddOmega 1 = 0 := by
  simp [oddOmega]

private lemma oddOmega_prime {p : ℕ} (hp : p.Prime) :
    oddOmega p = if p = 2 then 0 else 1 := by
  unfold oddOmega
  rw [Nat.primeFactorsList_prime hp, hp.factorization, Finsupp.single_apply]
  by_cases h : p = 2
  · subst h
    simp
  · simp [h]

private lemma oddOmega_two_pow (k : ℕ) : oddOmega (2 ^ k) = 0 := by
  induction k with
  | zero => simpa using oddOmega_one
  | succ k ih =>
    rw [pow_succ, oddOmega_mul (by positivity) (by norm_num), ih,
      oddOmega_prime Nat.prime_two]
    simp

private lemma one_le_oddOmega {m : ℕ} (hm : m ≠ 0) (h : ¬ m.primeFactors ⊆ {2}) :
    1 ≤ oddOmega m := by
  obtain ⟨q, hq, hq2⟩ := Finset.not_subset.mp h
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨r, rfl⟩ := hqd
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hm
  rw [oddOmega_mul hqp.ne_zero hr, oddOmega_prime hqp,
    if_neg (by simpa using hq2)]
  linarith [oddOmega_nonneg r]

private lemma oddOmega_prod (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ S, f p ≠ 0) :
    oddOmega (∏ p ∈ S, f p) = ∑ p ∈ S, oddOmega (f p) := by
  induction S using Finset.induction_on with
  | empty => simpa using oddOmega_one
  | insert x s hx ih =>
    have hs : ∀ p ∈ s, f p ≠ 0 := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      oddOmega_mul (hf x (Finset.mem_insert_self x s))
        (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private lemma oddOmega_odd {n : ℕ} (hn : Odd n) :
    (n.primeFactors.card : ℤ) ≤ oddOmega n := by
  unfold oddOmega
  have h2 : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have := Nat.odd_iff.mp hn
      omega)
  have hc : n.primeFactors.card ≤ n.primeFactorsList.length := by
    rw [← Nat.toFinset_factors]
    exact List.toFinset_card_le _
  rw [h2]
  push_cast
  omega

private lemma step (p : ℕ) (hp : p.Prime) :
    oddOmega p ≤ oddOmega (1 + p) + (if (1 + p).primeFactors ⊆ {2} then 1 else 0) := by
  rw [oddOmega_prime hp]
  have h0 := oddOmega_nonneg (1 + p)
  by_cases h2 : p = 2
  · rw [if_pos h2]
    split_ifs <;> linarith
  · rw [if_neg h2]
    by_cases hs : (1 + p).primeFactors ⊆ {2}
    · rw [if_pos hs]
      linarith
    · rw [if_neg hs]
      linarith [one_le_oddOmega (by omega : 1 + p ≠ 0) hs]

theorem H1_proof : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1.H1 := by
  intro n A c a S hn hA hc hS h
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hP : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hQ : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have key := congrArg oddOmega h
  rw [oddOmega_mul (mul_ne_zero hn0 hA.ne') (Finset.prod_ne_zero_iff.mpr hP),
    oddOmega_mul hn0 hA.ne', oddOmega_prod S _ hP,
    oddOmega_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hQ),
    oddOmega_mul (by norm_num) (by positivity),
    oddOmega_mul (by positivity) hc.ne', oddOmega_prod S _ hQ,
    oddOmega_prime Nat.prime_two, oddOmega_two_pow] at key
  have hsum : ∑ p ∈ S, oddOmega p ≤ ∑ p ∈ S, oddOmega (1 + p) +
      ((S.filter (fun p => (1 + p).primeFactors ⊆ {2})).card : ℤ) := by
    rw [Finset.natCast_card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp => step p (hS p hp)
  have hcl : oddOmega c ≤ (c.primeFactorsList.length : ℤ) := by
    unfold oddOmega
    omega
  have hA0 := oddOmega_nonneg A
  have hnl := oddOmega_odd hn
  have : (n.primeFactors.card : ℤ) ≤ (c.primeFactorsList.length : ℤ) +
      ((S.filter (fun p => (1 + p).primeFactors ⊆ {2})).card : ℤ) := by
    simp only [if_true] at key
    linarith
  exact_mod_cast this

end OMA.P_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1.H1 :=
  OMA.P_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1_H1.H1_proof
