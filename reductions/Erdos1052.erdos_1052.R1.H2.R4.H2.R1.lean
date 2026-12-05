import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

/-!
For each counted prime power, consider the odd primes dividing one plus that power.
A cover by at most K such primes, each dividing at most M shifted powers, gives
the bound K * M. Conversely, one can construct a cover by taking the least prime
factor of the odd half of each shifted power.

Credit: @bennybuoy
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1

open scoped BigOperators

/-- A bounded set of odd prime divisors of n meets every shifted even power. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ T : Finset ℕ, T ⊆ n.primeFactors.erase 2 ∧ T.card ≤ K ∧
      ∀ q ∈ n.primeFactors.filter
        (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q)),
        ∃ r ∈ T, r ∣ 1 + q ^ n.factorization q

/-- Each odd prime divides a bounded number of the shifted even powers. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2,
      ((n.primeFactors.filter
        (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
        (fun q => r ∣ 1 + q ^ n.factorization q)).card ≤ M

/-- The odd half of a shifted even power is greater than one. Its least
prime factor also divides n by the unitary divisor-sum product identity. -/
lemma least_factor_of_half {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hne : q ≠ 2) (he : 2 ≤ n.factorization q)
    (hev : Even (n.factorization q)) :
    let r := ((1 + q ^ n.factorization q) / 2).minFac
    r ∈ n.primeFactors.erase 2 ∧ r ∣ 1 + q ^ n.factorization q := by
  obtain ⟨k, hk⟩ := hev
  have hp := Nat.prime_of_mem_primeFactors hq
  have hlarge : 1 < q ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hodd : Odd (q ^ k) := (hp.odd_of_ne_two hne).pow
  obtain ⟨a, ha⟩ := hodd
  let d := 2 * (a * a + a) + 1
  have hshift : 1 + q ^ n.factorization q = 2 * d := by
    rw [hk, pow_add, ha]
    dsimp [d]
    ring
  have hd : d ≠ 1 := by
    dsimp [d]
    omega
  have hprime := Nat.minFac_prime hd
  have hr : d.minFac ≠ 2 := by
    intro heq
    have := Nat.minFac_dvd d
    rw [heq] at this
    dsimp [d] at this
    omega
  have hdiv : d.minFac ∣ 1 + q ^ n.factorization q := by
    rw [hshift]
    exact (Nat.minFac_dvd d).trans (dvd_mul_left _ _)
  have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  have hrn := (hprime.dvd_mul.mp (hdiv.trans hprod)).resolve_left
    (fun h => hr ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h))
  have hhalf : (1 + q ^ n.factorization q) / 2 = d := by omega
  dsimp only
  rw [hhalf]
  exact ⟨Finset.mem_erase.mpr ⟨hr, Nat.mem_primeFactors.mpr ⟨hprime, hrn, hn.2.ne'⟩⟩, hdiv⟩

/-- Both proposed bounds are necessary. Choosing one prime per shifted
power gives a cover, and each individual prime counts a subset. -/
theorem bounds_of_solution (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H2) : H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := h
  constructor
  · refine ⟨A, fun n hn hs => ?_⟩
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let f := fun q : ℕ => ((1 + q ^ n.factorization q) / 2).minFac
    have hf (q) (hq : q ∈ S) : f q ∈ n.primeFactors.erase 2 ∧ f q ∣ 1 + q ^ n.factorization q := by
      obtain ⟨hp, hne, he, hev⟩ := Finset.mem_filter.mp hq
      exact least_factor_of_half hn hp hne he hev
    refine ⟨S.image f, ?_, Finset.card_image_le.trans (hA n hn hs), ?_⟩
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact (hf q hq).1
    · intro q hq
      exact ⟨f q, Finset.mem_image_of_mem f hq, (hf q hq).2⟩
  · exact ⟨A, fun n hn hs _ _ => (Finset.card_filter_le _ _).trans (hA n hn hs)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H2 := by
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨K * M, fun n hn hs => ?_⟩
  obtain ⟨T, hT, hcard, hcover⟩ := hK n hn hs
  let S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  let F := fun r : ℕ => S.filter (fun q => r ∣ 1 + q ^ n.factorization q)
  have hsub : S ⊆ T.biUnion F := by
    intro q hq
    obtain ⟨r, hr, hd⟩ := hcover q hq
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hq, hd⟩⟩
  calc
    S.card ≤ (T.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ T, (F r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, M := Finset.sum_le_sum fun r hr => hM n hn hs r (hT hr)
    _ = T.card * M := by simp
    _ ≤ K * M := Nat.mul_le_mul_right M hcard

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1
