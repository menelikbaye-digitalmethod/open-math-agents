import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1

/-!
# Split nonseed primes by whether a binary seed supplies them

This isolates the injection-controlled binary-seed supplier class from the
remaining nonseed supplier forest.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2.H1.R1.H1
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1_H1_R1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd e → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ≠ z →
      (Even (n.factorization q) → padicValNat 2 (q ^ n.factorization q + 1) = 1) ∧
      (Odd (n.factorization q) → padicValNat 2 (q ^ n.factorization q + 1) = padicValNat 2 (q + 1))) →
    (((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)).filter
      (fun q => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ p ∣ 2 ^ a + 1 ∧ q ∣ p + 1)).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd e → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ≠ z →
      (Even (n.factorization q) → padicValNat 2 (q ^ n.factorization q + 1) = 1) ∧
      (Odd (n.factorization q) → padicValNat 2 (q ^ n.factorization q + 1) = padicValNat 2 (q + 1))) →
    (((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)).filter
      (fun q => ¬ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ p ∣ 2 ^ a + 1 ∧ q ∣ p + 1)).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨K1 + K2, ?_⟩
  intro n hn z hz a e hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven hCharge
  let Q := (n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)
  let SeedSupplied : ℕ → Prop := fun q =>
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ p ∣ 2 ^ a + 1 ∧ q ∣ p + 1
  have hsub : Q ⊆ (Q.filter SeedSupplied) ∪ (Q.filter (fun q => ¬ SeedSupplied q)) := by
    intro q hq
    have hqQ : q ∈ Q := hq
    simp only [Finset.mem_filter, Finset.mem_union] at hq ⊢
    by_cases hs : SeedSupplied q
    · exact Or.inl ⟨hqQ, hs⟩
    · exact Or.inr ⟨hqQ, hs⟩
  have hb1 := h1 n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven hCharge
  have hb2 := h2 n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven hCharge
  change (Q.filter SeedSupplied).card ≤ K1 at hb1
  change (Q.filter (fun q => ¬ SeedSupplied q)).card ≤ K2 at hb2
  calc
    Q.card ≤ (Q.filter SeedSupplied).card + (Q.filter (fun q => ¬ SeedSupplied q)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ K1 + K2 := Nat.add_le_add hb1 hb2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1_H1_R1
