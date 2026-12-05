import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

/-!
# Split the 3-free base product by prime type and multiplicity

For a unitary perfect number `n`, the 3-free base product is
`base = ∏ q ∈ n.primeFactors, (q ^ (ordCompl[3] (n.factorization q)) + 1)`.
A prime `p ≡ 1 (mod 3)` dividing `base` must divide some factor
`q ^ (ordCompl[3] (n.factorization q)) + 1` for a prime `q ∣ n`.

We partition the contributing prime factors `q` of `n` into three structurally
distinct regimes, eliminating small trivial cases along the way:
- **Simple primes `q ≠ 2, 3` (`H1`)**: When `n.factorization q = 1`, we have
  `ordCompl[3] 1 = 1`, so the factor simplifies to `q + 1` (removing `ordCompl[3]`
  completely). The simple primes `q = 2` (`2 + 1 = 3`) and `q = 3` (`3 + 1 = 4`)
  cannot supply any prime `p ≡ 1 (mod 3)`, so only simple primes `q ≠ 2, 3`
  contribute.
- **The repeated 2-component (`H2`)**: When `q = 2` and `2 ≤ n.factorization 2`,
  the single binary factor `2 ^ (ordCompl[3] (n.factorization 2)) + 1` supplies
  boundedly many simple primes `p ≡ 1 (mod 3)`.
- **Odd repeated primes (`H3`)**: The remaining factors come from odd prime-power
  components `q ≠ 2` with `2 ≤ n.factorization q`.

Combining the three uniform bounds `B₁, B₂, B₃` via union cardinality yields
the bound `B₁ + B₂ + B₃` for the full base product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H1_R1

/-- Simple primes `q ≠ 2, 3` of `n` supply boundedly many simple primes
`p ≡ 1 (mod 3)` through their shifted values `q + 1`. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let simple := ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 3 ∧ n.factorization q = 1),
      (q + 1)
    (simple.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)).card ≤ B

/-- When `4 ∣ n`, the single 3-free binary factor `2 ^ (ordCompl[3] (n.factorization 2)) + 1`
supplies boundedly many simple primes `p ≡ 1 (mod 3)`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 2 →
    let twoBase := 2 ^ (ordCompl[3] (n.factorization 2)) + 1
    (twoBase.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)).card ≤ B

/-- Odd repeated prime components `q ≠ 2` with `2 ≤ n.factorization q` supply
boundedly many simple primes `p ≡ 1 (mod 3)` through their 3-free base factors. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let oddRep := ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      (q ^ (ordCompl[3] (n.factorization q)) + 1)
    (oddRep.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)).card ≤ B

lemma ordCompl_three_one : ordCompl[3] 1 = 1 := by
  simp

lemma no_prime_mod3_eq1_dvd_three {p : ℕ} (hp : p.Prime) (h3 : p ∣ 3) (hmod : p % 3 = 1) :
    False := by
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3
  have hge : 2 ≤ p := hp.two_le
  omega

lemma no_prime_mod3_eq1_dvd_four {p : ℕ} (hp : p.Prime) (h4 : p ∣ 4) (hmod : p % 3 = 1) :
    False := by
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
  have hge : 2 ≤ p := hp.two_le
  omega

lemma prod_succ_ne_zero {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ x ∈ s, (f x + 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _

lemma prime_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (h : p ∣ ∏ x ∈ s, f x) :
    ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact False.elim (hp.ne_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨x, hxs, hfx⟩ := ih hprod
      exact ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨B1 + B2 + B3, fun n hn => ?_⟩
  let base := ∏ q ∈ n.primeFactors, (q ^ (ordCompl[3] (n.factorization q)) + 1)
  let simple := ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 3 ∧ n.factorization q = 1),
    (q + 1)
  let twoBase := 2 ^ (ordCompl[3] (n.factorization 2)) + 1
  let oddRep := ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
    (q ^ (ordCompl[3] (n.factorization q)) + 1)
  let S := base.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  let S1 := simple.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  let S2 := twoBase.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  let S3 := oddRep.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  have h1 : S1.card ≤ B1 := hB1 n hn
  have h3 : S3.card ≤ B3 := hB3 n hn
  have hmem : ∀ p ∈ S, p ∈ S1 ∨ (2 ≤ n.factorization 2 ∧ p ∈ S2) ∨ p ∈ S3 := by
    intro p hp
    obtain ⟨hpbase, hfp, hmod⟩ := Finset.mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpbase
    have hdvd : p ∣ base := Nat.dvd_of_mem_primeFactors hpbase
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hprime n.primeFactors _ hdvd
    have hfq_ne : n.factorization q ≠ 0 := by
      rw [Nat.mem_primeFactors] at hq
      exact hq.1.factorization_pos_of_dvd hq.2.2 hq.2.1 |>.ne'
    by_cases hq2 : q = 2
    · subst hq2
      by_cases h2le : 2 ≤ n.factorization 2
      · refine Or.inr (Or.inl ⟨h2le, Finset.mem_filter.mpr ⟨?_, hfp, hmod⟩⟩)
        exact Nat.mem_primeFactors.mpr ⟨hprime, hpq, Nat.succ_ne_zero _⟩
      · have h2eq : n.factorization 2 = 1 := by omega
        rw [h2eq, ordCompl_three_one, pow_one] at hpq
        exact False.elim (no_prime_mod3_eq1_dvd_three hprime hpq hmod)
    · by_cases hfq1 : n.factorization q = 1
      · by_cases hq3 : q = 3
        · subst hq3
          rw [hfq1, ordCompl_three_one, pow_one] at hpq
          exact False.elim (no_prime_mod3_eq1_dvd_four hprime hpq hmod)
        · left
          rw [hfq1, ordCompl_three_one, pow_one] at hpq
          have hq_mem : q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 3 ∧ n.factorization q = 1) :=
            Finset.mem_filter.mpr ⟨hq, hq2, hq3, hfq1⟩
          have hdvd_s : p ∣ simple := dvd_trans hpq (Finset.dvd_prod_of_mem _ hq_mem)
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd_s, prod_succ_ne_zero _ _⟩, hfp, hmod⟩
      · right
        right
        have hfq2 : 2 ≤ n.factorization q := by omega
        have hq_mem : q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q) :=
          Finset.mem_filter.mpr ⟨hq, hq2, hfq2⟩
        have hdvd_r : p ∣ oddRep := dvd_trans hpq (Finset.dvd_prod_of_mem _ hq_mem)
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd_r, prod_succ_ne_zero _ _⟩, hfp, hmod⟩
  by_cases h2le : 2 ≤ n.factorization 2
  · have h2 : S2.card ≤ B2 := hB2 n hn h2le
    have hsub : S ⊆ S1 ∪ S2 ∪ S3 := by
      intro p hp
      rcases hmem p hp with h | ⟨_, h⟩ | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    calc
      S.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B1 + B2 + B3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  · have hsub : S ⊆ S1 ∪ S3 := by
      intro p hp
      rcases hmem p hp with h | ⟨h2, _⟩ | h
      · exact Finset.mem_union_left _ h
      · exact False.elim (h2le h2)
      · exact Finset.mem_union_right _ h
    calc
      S.card ≤ (S1 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ S1.card + S3.card := Finset.card_union_le _ _
      _ ≤ B1 + B3 := Nat.add_le_add h1 h3
      _ ≤ B1 + B2 + B3 := by omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H1_R1
