import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1

/-!
# Small prime support near the 128-bit gap threshold

The ordinary predecessor labels outside the forest are 11, 13, 19 and 31.
H1 classifies small prime support at or above the threshold into nineteen
explicit alternatives. Each alternative requires four or five members from
37 through 127. H2 asks for the 128-bit gap on those alternatives.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1
open Finset

def H1 : Prop := ∀ X : Finset ℕ,
    (∀ p ∈ X, p.Prime ∧ 31 < p) →
    (∑ p ∈ X, (p+1).factorization 3) ≤ 2 →
    (∀ r, 3 < r → (∑ p ∈ X, (p+1).factorization r) ≤
      if r ∈ X ∨ r ∈ ({11,13,19,31} : Finset ℕ) then 1 else 0) →
    (37 ∈ X ∨ 43 ∈ X) →
    let S := 2097152 * ∏ p ∈ X, (p+1)
    let K := 2274129 * ∏ p ∈ X, p
    S < K → 2^128*K ≤ (2^128+1)*S →
    (∃ row ∈ ([[71,61,43,37],[73,61,43,37],[73,61,47,37],[73,71,43,37],[103,47,43,37],[103,61,43,37],[103,61,47,37],[103,61,47,43],[103,73,43,37],[103,73,47,37],[103,73,61,37],[127,47,43,37],[127,61,43,37],[127,61,47,37],[127,61,47,43],[127,73,43,37],[127,73,47,37],[127,73,71,61,37],[127,103,71,61,43]] : List (List ℕ)), ∀ p ∈ row, p ∈ X)

def H2 : Prop := ∀ X : Finset ℕ,
    (∀ p ∈ X, p.Prime ∧ 31 < p) →
    (∑ p ∈ X, (p+1).factorization 3) ≤ 2 →
    (∀ r, 3 < r → (∑ p ∈ X, (p+1).factorization r) ≤
      if r ∈ X ∨ r ∈ ({11,13,19,31} : Finset ℕ) then 1 else 0) →
    (37 ∈ X ∨ 43 ∈ X) →
    (∃ row ∈ ([[71,61,43,37],[73,61,43,37],[73,61,47,37],[73,71,43,37],[103,47,43,37],[103,61,43,37],[103,61,47,37],[103,61,47,43],[103,73,43,37],[103,73,47,37],[103,73,61,37],[127,47,43,37],[127,61,43,37],[127,61,47,37],[127,61,47,43],[127,73,43,37],[127,73,47,37],[127,73,71,61,37],[127,103,71,61,43]] : List (List ℕ)), ∀ p ∈ row, p ∈ X) →
    let S := 2097152 * ∏ p ∈ X, (p+1)
    let K := 2274129 * ∏ p ∈ X, p
    S < K → (2^128+1)*S < 2^128*K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro classify resolve X prime ternary ordinary mark
  dsimp only
  intro below
  by_contra! near
  have support := classify X prime ternary ordinary mark below near
  exact (Nat.not_lt_of_ge near) (resolve X prime ternary ordinary mark support below)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1
