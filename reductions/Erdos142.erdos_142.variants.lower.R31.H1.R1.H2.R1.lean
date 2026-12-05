import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R1

open Filter

/-- Finite pigeonhole principle in cardinal form. -/
def H1 : Prop :=
  ∀ (N r : ℕ), 0 < r → ∀ c : ℕ → Fin r, ∃ t : Fin r,
    N ≤ ((Finset.Icc 1 N).filter fun x => c x = t).card * r

/-- Inverse logarithmic density at dyadic scales suffices for each fixed length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ j) → 2 ^ j ≤ A.card * j ^ 4 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1.H2 := by
  intro hp hd k hk _
  filter_upwards [hd k hk, eventually_gt_atTop (0 : ℕ)] with j dense hj
  intro c
  obtain ⟨t, ht⟩ := hp (2 ^ j) (j ^ 4) (pow_pos hj _) c
  obtain ⟨a, d, hpos, h⟩ := dense _ (Finset.filter_subset _ _) ht
  have ha := (Finset.mem_filter.mp (h 0 (by omega))).2
  simp only [Nat.zero_mul, Nat.add_zero] at ha
  refine ⟨a, d, hpos, fun i hi => ?_⟩
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp (h i hi)
  exact ⟨hx, hc.trans ha.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R1
