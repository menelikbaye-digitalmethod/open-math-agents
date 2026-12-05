import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1

/-!
# The terminal eleven exponent on the 27 supplier triples

For the multiplicative weight that fixes 2 and 11 and sends every other
prime p to the weight of p+1, the binary seed's weight is divisible by
11^1338 whenever the binary exponent is at least 20. The original bound
on the binary exponent is therefore equivalent to its restriction to
this upper phase. The finite supplier classification is due to @CodeWhale44,
building on @Dolcruz and @AlfredMelson.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    ∀ p q r : ℕ, (p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1) → (q.Prime ∧ q∣n ∧ n.factorization q=1 ∧ 241∣q+1) → (r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 967∣r+1) →
    (1783∣n ∧ 5503∣n ∧ 5323∣n ∧ 8191∣n ∧ ¬58321∣n ∧ ¬15841393∣n) → (([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247]:List ℕ).idxOf p,([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]:List ℕ).idxOf q,([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727]:List ℕ).idxOf r)∈([(1,3,0),(1,3,7),(1,4,0),(1,4,7),(1,6,0),(1,6,7),(1,10,3),(3,5,0),(3,5,7),(4,3,0),(4,3,7),(4,4,0),(4,4,7),(4,6,0),(4,6,7),(4,10,3),(5,3,0),(5,4,0),(5,6,0),(5,10,3),(6,3,0),(6,3,7),(6,4,0),(6,4,7),(6,6,0),(6,6,7),(6,10,3)] : List (ℕ × ℕ × ℕ)) → 20 ≤ padicValNat 2 n →
    ∀ F : ℕ →* ℕ, F 2=2 → F 11=11 →
      (∀ s : ℕ,s.Prime → s≠2 → s≠11 → F s=F (s+1)) →
      1338 ≤ (F (2^(padicValNat 2 n)+1)).factorization 11

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    ∀ p q r : ℕ, (p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1) → (q.Prime ∧ q∣n ∧ n.factorization q=1 ∧ 241∣q+1) → (r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 967∣r+1) →
    (1783∣n ∧ 5503∣n ∧ 5323∣n ∧ 8191∣n ∧ ¬58321∣n ∧ ¬15841393∣n) → (([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247]:List ℕ).idxOf p,([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]:List ℕ).idxOf q,([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727]:List ℕ).idxOf r)∈([(1,3,0),(1,3,7),(1,4,0),(1,4,7),(1,6,0),(1,6,7),(1,10,3),(3,5,0),(3,5,7),(4,3,0),(4,3,7),(4,4,0),(4,4,7),(4,6,0),(4,6,7),(4,10,3),(5,3,0),(5,4,0),(5,6,0),(5,10,3),(6,3,0),(6,3,7),(6,4,0),(6,4,7),(6,6,0),(6,6,7),(6,10,3)] : List (ℕ × ℕ × ℕ)) →
    (∀ F : ℕ →* ℕ, F 2=2 → F 11=11 →
      (∀ s : ℕ,s.Prime → s≠2 → s≠11 → F s=F (s+1)) →
      1338 ≤ (F (2^(padicValNat 2 n)+1)).factorization 11) → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1.H2 := by
  rintro phase ⟨A,bound⟩
  refine ⟨max 20 A,?_⟩
  intro n hn hu b6 hb ha aMod20 aMod28 d7 no13 a14 d127 d223 d241 d967 p q r sp sq sr force table
  by_cases a20 : 20 ≤ padicValNat 2 n
  · exact (bound n hn hu b6 hb ha aMod20 aMod28 d7 no13 a14 d127 d223 d241 d967 p q r sp sq sr force table (phase n hn hu b6 hb ha aMod20 aMod28 d7 no13 a14 d127 d223 d241 d967 p q r sp sq sr force table a20)).trans (le_max_right _ _)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge a20)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1
