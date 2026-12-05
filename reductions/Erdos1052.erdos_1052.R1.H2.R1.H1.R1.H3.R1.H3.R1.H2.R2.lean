import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Draw a descending edge to each smaller odd simple prime dividing the
unitary sum of a component. No two vertices can share such a child:
otherwise its square would divide twice the unitary perfect number.
A bound on the number of sinks and an independent bound on the depth then
bound the whole prime support, even when outgoing edges branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (two_src le_fact_of_sq)

/-- Width: a bounded set contains every terminal component. -/
def H1 : Prop := ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∃ T : Finset ℕ, T.card ≤ W ∧ ∀ p ∈ n.primeFactors, p ∉ T →
      ∃ r ∈ n.primeFactors, r < p ∧ r ≠ 2 ∧ n.factorization r = 1 ∧ r ∣ 1 + p ^ n.factorization p

/-- Height: a bounded integer rank decreases along every edge. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∃ rank : ℕ → ℕ, (∀ p ∈ n.primeFactors, rank p ≤ D) ∧
      ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, (r < p ∧ r ≠ 2 ∧ n.factorization r = 1 ∧ r ∣ 1 + p ^ n.factorization p) → rank r < rank p

/-- Layer bound for finite networks with unique predecessors. -/
def H3 : Prop := ∀ (P T : Finset ℕ) (R : ℕ → ℕ → Prop) (rank : ℕ → ℕ) (D : ℕ),
    (∀ p ∈ P, rank p ≤ D) →
    (∀ p ∈ P, p ∉ T → ∃ r ∈ P, R p r) →
    (∀ p ∈ P, ∀ r ∈ P, R p r → rank r < rank p) →
    (∀ p ∈ P, ∀ s ∈ P, ∀ r ∈ P, R p r → R s r → p = s) →
    P.card ≤ (D+1)*T.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨W, hW⟩ ⟨D, hD⟩ hnet
  let F := ⋃ k ∈ Set.Iic ((D+1)*W), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hf : F.Finite := (Set.finite_Iic _).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn S hS hc hbad h3 ha hq hs
  obtain ⟨T,hT,hsucc⟩ := hW n hn S hS hc hbad h3 ha hq hs
  obtain ⟨rank,hr,hdesc⟩ := hD n hn S hS hc hbad h3 ha hq hs
  let R := fun p r : ℕ => r < p ∧ r ≠ 2 ∧ n.factorization r = 1 ∧ r ∣ 1 + p ^ n.factorization p
  have huniq : ∀ p ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      R p r → R s r → p = s := by
    intro p hp s hsp r hrp h1 h2
    by_contra hne
    obtain ⟨_,hr2,he,hd⟩ := h1
    have hsq := two_src hn hp hsp hne hd h2.2.2.2
    have := le_fact_of_sq hn.2.ne' (Nat.prime_of_mem_primeFactors hrp) hr2 hsq
    omega
  have hsize := (hnet n.primeFactors T R rank D hr hsucc hdesc huniq).trans
    (Nat.mul_le_mul_left (D+1) hT)
  apply hA
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_iUnion.mpr ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨hsize, hn, rfl⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2
