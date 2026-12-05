import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2
-- Credit: @tsik2011-dev

/-!
# Three-source decomposition of square prime factors of shifts (1 + q^e_q)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2` (bounding the odd square-factor
support across all unitary prime-power shifts `1 + q ^ n.factorization q`) modulo the single
prime `p = 2` into three structurally distinct shift regimes:

- `H1`: Odd primes dividing `1 + 2 ^ n.factorization 2` to square order (`p ^ 2 ∣ 1 + 2 ^ e_2`).
- `H2`: Odd primes dividing simple linear shifts `1 + q` to square order (`q ∈ n.primeFactors`,
  `q ≠ 2`, `q ∉ S`, `n.factorization q = 1`).
- `H3`: Odd primes dividing repeated-core shifts `1 + z ^ n.factorization z` (`z ∈ S`) to
  square order.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1

open Finset

private theorem factorization_eq_one_of_odd_not_mem_S {n q : ℕ} {S : Finset ℕ}
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hqmem : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqS : q ∉ S) :
    n.factorization q = 1 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hnot_sq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hq_prime, hq2, hsq⟩)
  have hlt2 : n.factorization q < 2 := by
    by_contra! hge2
    have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
    have hsqpow : q ^ 2 ∣ q ^ n.factorization q := Nat.pow_dvd_pow q hge2
    exact hnot_sq (hsqpow.trans hdvd)
  have hpos : 0 < n.factorization q := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hqmem
    omega
  omega

/-- Odd square prime factors of the 2-power shift `1 + 2 ^ e_2`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ((1 + 2 ^ n.factorization 2).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + 2 ^ n.factorization 2)).card ≤ K

/-- Odd square prime factors of simple linear odd shifts `1 + q`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ((n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ n.factorization q = 1)).biUnion
      (fun q => (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + q))).card ≤ K

/-- Odd square prime factors of repeated-core shifts `1 + z ^ e_z` for `z ∈ S`. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + z ^ n.factorization z))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ ⟨K₃, hK₃⟩
  refine ⟨K₁ + K₂ + K₃ + 1, ?_⟩
  intro n hn hnsq S hS hfail
  let f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  let V := n.primeFactors.biUnion (fun q => (f q).primeFactors.filter (fun p => p ^ 2 ∣ f q))
  let V₁ := (1 + 2 ^ n.factorization 2).primeFactors.filter
    (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + 2 ^ n.factorization 2)
  let V₂ := (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ n.factorization q = 1)).biUnion
    (fun q => (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + q))
  let V₃ := S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
    (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + z ^ n.factorization z))
  have hsub : V ⊆ V₁ ∪ V₂ ∪ V₃ ∪ {2} := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨q, hqmem, hpf⟩
    obtain ⟨hp_mem, hp_sq⟩ := mem_filter.mp hpf
    by_cases hp2 : p = 2
    · exact mem_union_right _ (by simp [hp2])
    · apply mem_union_left
      by_cases hq2 : q = 2
      · apply mem_union_left
        apply mem_union_left
        subst hq2
        exact mem_filter.mpr ⟨hp_mem, hp2, hp_sq⟩
      · by_cases hqS : q ∈ S
        · apply mem_union_right
          exact mem_biUnion.mpr ⟨q, hqS, mem_filter.mpr ⟨hp_mem, hp2, hp_sq⟩⟩
        · apply mem_union_left
          apply mem_union_right
          have hfac1 : n.factorization q = 1 :=
            factorization_eq_one_of_odd_not_mem_S hS hqmem hq2 hqS
          have hfq : f q = 1 + q := by dsimp [f]; rw [hfac1, pow_one]
          refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqmem, hq2, hqS, hfac1⟩, ?_⟩
          rw [← hfq]
          exact mem_filter.mpr ⟨hp_mem, hp2, hp_sq⟩
  have hcard_le : V.card ≤ V₁.card + V₂.card + V₃.card + 1 := by
    calc
      V.card ≤ (V₁ ∪ V₂ ∪ V₃ ∪ {2}).card := card_le_card hsub
      _ ≤ (V₁ ∪ V₂ ∪ V₃).card + ({2} : Finset ℕ).card := card_union_le _ _
      _ ≤ (V₁ ∪ V₂).card + V₃.card + 1 := by
        have h1 := card_union_le (V₁ ∪ V₂) V₃
        simp only [card_singleton]
        omega
      _ ≤ V₁.card + V₂.card + V₃.card + 1 := by
        have h2 := card_union_le V₁ V₂
        omega
  have h1 : V₁.card ≤ K₁ := hK₁ n hn hnsq S hS hfail
  have h2 : V₂.card ≤ K₂ := hK₂ n hn hnsq S hS hfail
  have h3 : V₃.card ≤ K₃ := hK₃ n hn hnsq S hS hfail
  change V.card ≤ K₁ + K₂ + K₃ + 1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1
