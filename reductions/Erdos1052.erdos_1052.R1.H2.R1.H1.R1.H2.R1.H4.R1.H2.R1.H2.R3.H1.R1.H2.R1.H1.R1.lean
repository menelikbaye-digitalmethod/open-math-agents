import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @CodeWhale44. Builds on the prime-factor graph and tail bounds of
-- @AlfredMelson and @Dolcruz. The finite classification uses four forced
-- simple prime factors and two excluded suppliers, together with the uniqueness of each odd prime supplier.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    ∀ p q r : ℕ, (p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1) → (q.Prime ∧ q∣n ∧ n.factorization q=1 ∧ 241∣q+1) → (r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 967∣r+1) →
    p∈([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247] : List ℕ) → q∈([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767] : List ℕ) → r∈([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ) → (1783∣n ∧ 5503∣n ∧ 5323∣n ∧ 8191∣n ∧ ¬58321∣n ∧ ¬15841393∣n) ∧ (([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247]:List ℕ).idxOf p,([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]:List ℕ).idxOf q,([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727]:List ℕ).idxOf r)∈([(1,3,0),(1,3,7),(1,4,0),(1,4,7),(1,6,0),(1,6,7),(1,10,3),(3,5,0),(3,5,7),(4,3,0),(4,3,7),(4,4,0),(4,4,7),(4,6,0),(4,6,7),(4,10,3),(5,3,0),(5,4,0),(5,6,0),(5,10,3),(6,3,0),(6,3,7),(6,4,0),(6,4,7),(6,6,0),(6,6,7),(6,10,3)] : List (ℕ × ℕ × ℕ))

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    ∀ p q r : ℕ, (p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1) → (q.Prime ∧ q∣n ∧ n.factorization q=1 ∧ 241∣q+1) → (r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 967∣r+1) →
    (1783∣n ∧ 5503∣n ∧ 5323∣n ∧ 8191∣n ∧ ¬58321∣n ∧ ¬15841393∣n) → (([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247]:List ℕ).idxOf p,([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]:List ℕ).idxOf q,([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727]:List ℕ).idxOf r)∈([(1,3,0),(1,3,7),(1,4,0),(1,4,7),(1,6,0),(1,6,7),(1,10,3),(3,5,0),(3,5,7),(4,3,0),(4,3,7),(4,4,0),(4,4,7),(4,6,0),(4,6,7),(4,10,3),(5,3,0),(5,4,0),(5,6,0),(5,10,3),(6,3,0),(6,3,7),(6,4,0),(6,4,7),(6,6,0),(6,6,7),(6,10,3)] : List (ℕ × ℕ × ℕ)) → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1.H1 := by
  rintro classification ⟨A, bound⟩
  refine ⟨A,?_⟩
  intro n hn rep e6 er ar a20 a28 d7 d13 a14 d127 d223 d241 d967 s127 s241 s967
  obtain ⟨p,xp,dx,ex,rx,mx⟩ := s127
  obtain ⟨q,yp,dy,ey,ry,my⟩ := s241
  obtain ⟨r,zp,dz,ez,rz,mz⟩ := s967
  obtain ⟨force,table⟩ := classification n hn rep e6 er ar a20 a28 d7 d13 a14 d127 d223 d241 d967 p q r
    ⟨xp,dx,ex,rx⟩ ⟨yp,dy,ey,ry⟩ ⟨zp,dz,ez,rz⟩ mx my mz
  exact bound n hn rep e6 er ar a20 a28 d7 d13 a14 d127 d223 d241 d967 p q r
    ⟨xp,dx,ex,rx⟩ ⟨yp,dy,ey,ry⟩ ⟨zp,dz,ez,rz⟩ force table
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1
