import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4

/-!
# Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4

The target is a uniform bound, for each fixed size of the repeated-odd-prime
set S, on the number of simple odd primes of a 3-free unitary perfect number.

H1 is the target with one substantive extra premise, 7 <= the number of
distinct prime factors of n; deleting that premise recovers the target
verbatim.  H2 is the proved complementary bridge: for support below 7 the
Subbarao-Warren theorem finite_card_primeFactors makes each fixed-support
class finite, so a finite supremum bounds the simple-prime count uniformly.
main composes the two branches with pointwise max.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.H2
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R4
def H1 : Prop := ∃ f : ℕ → ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    7 ≤ n.primeFactors.card →
    ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ f S.card

def H2 : Prop := ∃ f : ℕ → ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    ¬ 7 ≤ n.primeFactors.card →
    ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ f S.card

set_option maxRecDepth 100000 in
lemma small_support_bound : H2 := by
  classical
  have hk : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card = k → ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ B := by
    intro k
    let s : Finset ℕ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).toFinset
    refine ⟨s.sup (fun n => ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card), ?_⟩
    intro n hn hcard
    have hmem : n ∈ s := by
      simp [s, hn, hcard]
    exact Finset.le_sup (f := fun n => ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card) hmem
  let B : ℕ → ℕ := fun k => Classical.choose (hk k)
  have hB : ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = k →
      ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ B k := by
    intro k
    exact Classical.choose_spec (hk k)
  refine ⟨fun _ => (Finset.range 7).sup B, ?_⟩
  intro n S hn h3 hS hScard hInad hmany hval hsize hsmall
  have hlt : n.primeFactors.card < 7 := Nat.lt_of_not_ge hsmall
  have hmem : n.primeFactors.card ∈ Finset.range 7 := by
    simpa only [Finset.mem_range] using hlt
  exact (hB (n.primeFactors.card) n hn rfl).trans (Finset.le_sup (f := B) hmem)

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.H2 := by
  intro h1 h2
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  refine ⟨fun k => max (f1 k) (f2 k), ?_⟩
  intro n S hn h3 hS hScard hInad hmany hval hsize
  by_cases hbig : 7 ≤ n.primeFactors.card
  · exact (hf1 n S hn h3 hS hScard hInad hmany hval hsize hbig).trans
      (Nat.le_max_left (f1 S.card) (f2 S.card))
  · exact (hf2 n S hn h3 hS hScard hInad hmany hval hsize hbig).trans
      (Nat.le_max_right (f1 S.card) (f2 S.card))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R4

