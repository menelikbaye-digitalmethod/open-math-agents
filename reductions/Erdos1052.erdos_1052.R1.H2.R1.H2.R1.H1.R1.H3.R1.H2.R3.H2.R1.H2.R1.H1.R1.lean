import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ p : ℕ, supplied t p ∧ (p%4=3 ∨ 2100≤L p) →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) = 1
        then 1 else 0)) → f p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H1_R1
