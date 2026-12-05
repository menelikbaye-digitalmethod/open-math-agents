import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2

/-!
# Repeated primes from unitary divisor-sum factors

Write F(X) = ∏ (X + q^v_q(n)) over primes dividing n. At X = 1 the
unitary-perfect equation gives F(1) = 2n. Among primes dividing F(1),
the common divisors with F'(1) detect collisions between distinct
factors. A repeated prime outside that gcd must occur to order at least
two in a single factor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1

open Finset

/-- Bound the prime support common to n and the derivative at one. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    (n.gcd d).primeFactors.card ≤ K

/-- Bound the union of the square-prime supports of the individual factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    (n.primeFactors.biUnion (fun q => (f q).primeFactors.filter
      (fun p => p^2 ∣ f q))).card ≤ K

/-- The repeated-prime test for a product and its first derivative. -/
theorem square_test (T : Finset ℕ) (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ T, f q) :
    p^2 ∣ ∏ q ∈ T, f q ↔
      (p ∣ ∑ q ∈ T, ∏ t ∈ T.erase q, f t) ∨ ∃ q ∈ T, p^2 ∣ f q := by
  let g := fun q => ∏ t ∈ T.erase q, f t
  constructor
  · intro hs
    by_cases h : p ∣ ∑ q ∈ T, g q
    · exact Or.inl h
    · right
      have hex : ∃ q ∈ T, ¬ p ∣ g q := by
        by_contra! hall
        exact h (Finset.dvd_sum hall)
      obtain ⟨q,hq,hfree⟩ := hex
      have hc := (hp.coprime_iff_not_dvd.mpr hfree).pow_left 2
      refine ⟨q,hq,hc.dvd_of_dvd_mul_right ?_⟩
      simpa [g, mul_prod_erase T f hq] using hs
  · rintro (h | ⟨q,hq,h⟩)
    · obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff f).mp hd
      have hrest : p ∣ ∑ t ∈ T.erase q, g t := by
        apply Finset.dvd_sum
        intro t ht
        exact hdiv.trans (dvd_prod_of_mem f (mem_erase.mpr
          ⟨(mem_erase.mp ht).1.symm,hq⟩))
      have hsum : p ∣ (∑ t ∈ T.erase q, g t) + g q := by
        rw [sum_erase_add _ _ hq]
        exact h
      have hg := (Nat.dvd_add_right hrest).mp hsum
      simpa [pow_two,g,mul_prod_erase T f hq] using mul_dvd_mul hdiv hg
    · exact h.trans (dvd_prod_of_mem f hq)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A+B,?_⟩
  intro n hn hsq S hS hfail
  let T := n.primeFactors
  let f := fun q : ℕ => 1+q^n.factorization q
  let d := ∑ q ∈ T, ∏ t ∈ T.erase q, f t
  let U := (n.gcd d).primeFactors
  let V := T.biUnion (fun q => (f q).primeFactors.filter (fun p => p^2 ∣ f q))
  have prodEq : ∏ q ∈ T, f q = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have sub : S ⊆ U ∪ V := by
    intro p hp
    obtain ⟨prime,_,sqdiv⟩ := (hS p).mp hp
    have pd : p ∣ p^2 := by simp [pow_two]
    have big : p^2 ∣ ∏ q ∈ T, f q := prodEq ▸ sqdiv.trans (dvd_mul_left n 2)
    rcases (square_test T f prime (pd.trans big)).mp big with h | ⟨q,hq,h⟩
    · apply mem_union_left
      exact Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_gcd (pd.trans sqdiv) h,
        (Nat.gcd_pos_of_pos_left d hn.2).ne'⟩
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime,pd.trans h,by dsimp [f]; omega⟩,h⟩⟩
  exact (card_le_card sub).trans ((card_union_le U V).trans (Nat.add_le_add
    (hA n hn hsq S hS hfail) (hB n hn hsq S hS hfail)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1
