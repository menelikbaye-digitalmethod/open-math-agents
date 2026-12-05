import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H1.R1.H2.R1.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H3_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → 3 ≤ n.factorization q →
    Odd (n.factorization q) → q^3 ∣ n → p ∣ q^n.factorization q+1 →
    let f := n.factorization p
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let e := n.factorization q
    let X := p^f
    let Y := q^e
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    let b := (F 2).factorization q
    let V := q^b
    let L := p
    (f=1+(Y+1).factorization p ∧
      e=(X+1).factorization q+b ∧ (2*p^(f-2) < V ∧ (q%4=1 → 3*p^(f-2)<V)) ∧
      ((0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
       4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
       q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧ 4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
       (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
         ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K)) ∧
      p*V ∣ F 2 ∧ 2*p^(f-1) < F 2 ∧
      b=(2^(q-1)-1).factorization q+(n.factorization 2).factorization q ∧
      (q%4=3 → Y ∣ F 2) ∧
      (∀ r ∈ T, ¬p ∣ F r ∧ ¬q ∣ F r) ∧
      (q ∣ X+1 → q%4=1 ∧
        (p%4=3 → (q-1).factorization 2=f.factorization 2+1) ∧
        (p%4=1 → f.factorization 2+2 ≤ (q-1).factorization 2))) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H3_R1
