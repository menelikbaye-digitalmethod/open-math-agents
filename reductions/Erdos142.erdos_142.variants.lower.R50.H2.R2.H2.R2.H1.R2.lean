import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2

open Filter Real Finset

/-- Quantitative supersaturation, counting constant progressions as well. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A p : ℝ, 0 < A ∧ 0 < p ∧
    ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Icc 1 N → S.Nonempty →
      exp (-A * (1 + log ((N : ℝ) / S.card)) ^ p) * (N : ℝ) ^ 2 ≤
        (((S ×ˢ Icc 0 N).filter (fun z => ∀ j < k, z.1 + j * z.2 ∈ S)).card : ℝ)

/-- Above a stretched exponential density cutoff the count exceeds the diagonal. -/
def H2 : Prop :=
  ∀ A p : ℝ, 0 < A → 0 < p → ∃ e : ℝ, 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, s ≤ N →
      exp (-(log N) ^ e) * N < s →
      (N : ℝ) < exp (-A * (1 + log ((N : ℝ) / s)) ^ p) * (N : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2.H1 := by
  classical
  intro count cutoff k hk
  obtain ⟨A, p, hA, hp, hcount⟩ := count k hk
  obtain ⟨e, he, hcut⟩ := cutoff A p hA hp
  refine ⟨1, 1, e, one_pos, one_pos, he, ?_⟩
  filter_upwards [hcut, eventually_ge_atTop (1 : ℕ)] with N hn hN
  intro S hS hsize
  have hs : S.card ≤ N := by simpa [Nat.card_Icc] using card_le_card hS
  have h' : exp (-(log N) ^ e) * N < S.card := by simpa using hsize
  have hpos : 0 < (S.card : ℝ) := lt_of_le_of_lt (by positivity) h'
  have hc := (hn S.card hs h').trans_le
    (hcount N (by omega) S hS (card_pos.mp (by exact_mod_cast hpos)))
  by_contra! h
  have hsub : ((S ×ˢ Icc 0 N).filter (fun z => ∀ j < k, z.1 + j * z.2 ∈ S))
      ⊆ S ×ˢ ({0} : Finset ℕ) := by
    intro z hz
    obtain ⟨hm, hall⟩ := mem_filter.mp hz
    have hz0 : z.2 = 0 := by
      by_contra! hnz
      obtain ⟨j, hj, hmiss⟩ := h z.1 z.2 (by omega)
      exact hmiss (hall j hj)
    exact mem_product.mpr ⟨(mem_product.mp hm).1, by simp [hz0]⟩
  have hb := card_le_card hsub
  simp only [card_product, card_singleton, mul_one] at hb
  exact (not_lt_of_ge (by exact_mod_cast hb.trans hs)) hc

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2
