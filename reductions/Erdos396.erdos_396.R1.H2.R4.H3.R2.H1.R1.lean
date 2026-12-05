import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H1_R1

open scoped Classical

/-- A valuation this large forces some window entry to be divisible by
the fourth multiple of t in the exponent of a bounded prime. -/
def H1 : Prop :=
  ∀ L d : ℕ, 6 ≤ L → 2 ≤ d → ∃ T : ℕ, ∀ t ≥ T,
    ((Finset.range (2 ^ (d * t))).filter fun m =>
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
        4 * L * t ≤ ((m + L).descFactorial L).factorization p).card ≤
      2 ^ ((d - 1) * t - 1)

/-- With enough digits relative to the threshold, numbers having few
carries when doubled form an exponentially small fraction. -/
def H2 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∃ d : ℕ, 2 ≤ d ∧ ∃ T : ℕ, ∀ t ≥ T,
    ((Finset.range (2 ^ (d * t))).filter fun m =>
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
        (m + L).centralBinom.factorization p < 4 * L * t).card ≤
      2 ^ ((d - 1) * t - 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2.H1 := by
  classical
  intro hwindow hcarry L hL
  obtain ⟨d, hd, U, hu⟩ := hcarry L hL
  obtain ⟨V, hv⟩ := hwindow L d hL hd
  refine ⟨d, hd, max 1 (max U V), ?_⟩
  intro t ht
  have ha := hv t (by omega)
  have hb := hu t (by omega)
  have hpos : 0 < (d - 1) * t := Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ _ := Finset.card_le_card (t := _ ∪ _) (by
      intro m hm
      obtain ⟨hm, p, hp, hpl, hbad⟩ := Finset.mem_filter.mp hm
      apply Finset.mem_union.mpr
      by_cases h : 4 * L * t ≤ ((m + L).descFactorial L).factorization p
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm, p, hp, hpl, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hm, p, hp, hpl, by omega⟩))
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add ha hb
    _ = _ := by
      rw [← Nat.mul_two, ← pow_succ]
      congr 1
      omega

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H1_R1
