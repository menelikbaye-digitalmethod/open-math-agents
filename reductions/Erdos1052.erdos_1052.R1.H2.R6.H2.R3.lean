import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3

/-- Bound the number of distinct prime factors of the unitary divisor sum
of the two-power component. This count depends only on the exponent a. -/
def H1 : Prop :=
  ∃ S : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors.card ≤ S

/-- Bound the number of odd primes that must be supplied entirely by
the unitary divisor sums of the odd prime-power components. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ((n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H2 := by
  rintro ⟨S, hS⟩ ⟨T, hT⟩
  have hf := (Set.finite_Iic (S + T + 1)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n hn hs hc => ?_⟩
  let P := (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors
  let Q := n.primeFactors.erase 2 \ P
  have hP : P.card ≤ S := hS n hn hs hc
  have hQ : Q.card ≤ T := hT n hn hs hc
  have sub : n.primeFactors ⊆ insert 2 (P ∪ Q) := by
    intro p hp
    by_cases he : p = 2
    · simp [he]
    by_cases h : p ∈ P
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨he, hp⟩, h⟩))
  have hcard := Finset.card_le_card sub
  have hi := Finset.card_insert_le 2 (P ∪ Q)
  have hu := Finset.card_union_le P Q
  apply hA
  refine ⟨n, Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, ?_, hn, rfl⟩, rfl⟩
  change n.primeFactors.card ≤ S + T + 1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3
