import OMAReductions.R_Erdos1052_erdos_1052_R11

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R3

-- Bounded prime-factor count gives finiteness by the unitary divisor product formula.
def H1 : Prop :=
  ∀ K : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}.Finite

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n → n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 5 ∣ n →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 4 ≠ 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R11.H2 := by
  rintro hf ⟨a, ha⟩ ⟨b, hb⟩
  refine (hf (max a b)).subset ?_
  rintro n ⟨hn, h⟩
  refine ⟨hn, ?_⟩
  by_cases h5 : 5 ∣ n
  · exact (ha n hn h5).trans (le_max_left _ _)
  · obtain ⟨he, hr, hp⟩ := h.resolve_left h5
    exact (hb n hn h5 he hr hp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R11_H2_R3
