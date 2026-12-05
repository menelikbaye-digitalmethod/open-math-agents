import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1

/-!
# Split the branch exponent bound into support width and fixed-support height

H1 bounds the prime support uniformly in this branch. H2 bounds the 2-adic
exponent once that support width is fixed.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H3.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H3.R1.H4
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n % 8 = 0 →
    n.primeFactors.card ≤ K

def H2 : Prop := ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
    (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    padicValNat 2 n % 8 = 0 →
    n.primeFactors.card ≤ K → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1.H4 := by
  rintro ⟨K, hK⟩ hA
  obtain ⟨A, hA⟩ := hA K
  refine ⟨A, ?_⟩
  intro n hn S hS hS2 h3 h5 h8 h27 h9 hd5 hd7 ha
  exact hA n hn S hS hS2 h3 h5 h8 h27 h9 hd5 hd7 ha
    (hK n hn S hS hS2 h3 h5 h8 h27 h9 hd5 hd7 ha)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R1
