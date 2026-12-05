import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1

open Finset Real

/-- Quantitative Szemerédi theorem at reciprocal integer densities. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ q M : ℕ, 0 < q →
    exp ((1 + log (q + 1 : ℝ)) ^ C) ≤ M →
    ∀ A : Finset ℕ, A ⊆ Icc 1 M → M ≤ q * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Some fiber of a finite coloring has at least the average size. -/
def H2 : Prop :=
  ∀ q M : ℕ, ∀ f : ℕ → Fin q, ∃ c : Fin q,
    M ≤ q * ((Icc 1 M).filter fun n => f n = c).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1.H1 := by
  intro dense fiber k hk
  obtain ⟨C, bound⟩ := dense k hk
  refine ⟨C, ?_⟩
  intro q M hM f
  obtain ⟨c, hc⟩ := fiber q M f
  obtain ⟨a, d, hd, h⟩ := bound q M (Nat.zero_lt_of_lt c.isLt) hM
    _ (filter_subset _ _) hc
  have ha := (mem_filter.mp (h 0 (by omega))).2
  simp only [Nat.zero_mul, Nat.add_zero] at ha
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  obtain ⟨hmem, hcolor⟩ := mem_filter.mp (h i hi)
  exact ⟨hmem, hcolor.trans ha.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1
