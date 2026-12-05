import OMAReductions.R_Erdos13_erdos_13_variants_general_R3

-- Reduction Erdos13.erdos_13.variants.general.R3.H2.R1
-- Credit: @sntntHb

namespace OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1

open Finset

def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ x ∈ A, ∀ y ∈ A, a < x → a < y → ¬ (a ∣ x + y)) →
    (A.card : ℝ) ≤ (N : ℝ) / 3 + C

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R3.H2 := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    obtain ⟨C, hC⟩ := h1
    refine ⟨C, fun N A sub free => ?_⟩
    have h := hC N A sub fun a ha x hx y hy hax hay =>
      free a ha ![x, y] (Fin.forall_fin_two.2 ⟨hx, hy⟩) (Fin.forall_fin_two.2 ⟨hax, hay⟩)
    norm_num; exact h
  · exact h2 r (by omega)

end OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1
