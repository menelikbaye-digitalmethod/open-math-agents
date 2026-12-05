import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

/-! Split each chain at the primes congruent to two modulo three. -/
-- Reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2

def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (∀ p ∈ l, p % 3 ≠ 2) → l.length ≤ D

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (l.filter (fun p => p % 3 = 2)).length ≤ D


/-- Cutting at marked entries yields at most one more unmarked run than marks. -/
def H3 : Prop :=
  ∀ (r : ℕ → ℕ → Prop) (mark : ℕ → Bool) (S : Finset ℕ) (A : ℕ),
    (∀ t : List ℕ, (∀ p ∈ t, p ∈ S) → t.IsChain r →
      (∀ p ∈ t, mark p = false) → t.length ≤ A) →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) → l.IsChain r →
      l.length ≤ ((l.filter mark).length + 1) * (A + 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ cut
  refine ⟨(B + 1) * (A + 1), ?_⟩
  intro n S hn hp hsum hm l hs hc
  refine (cut _ (fun p => decide (p % 3 = 2)) S A ?_ l hs hc).trans ?_
  · intro t ht hchain hfree
    exact hA n hn hp hsum hm t ht hchain (by simpa using hfree)
  · exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hB n hn hp hsum hm l hs hc)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2
