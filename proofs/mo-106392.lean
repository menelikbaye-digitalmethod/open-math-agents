import OMAStatements.S_mo_106392
import Mathlib
open Finset
open OMA.S_mo_106392
theorem OMA.solution : type_of% @OMA.S_mo_106392.main := by
  classical
  intro n p hp hp1 w hw hind
  have valid (s : Finset (Fin n)) : s.powersetCard 2 ⊆ (univ : Finset (Fin n)).powersetCard 2 := by
    intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
  have mean : (∑ g : Config n, w g * triangles g) = (n.choose 3 : ℝ) * p^3 := by
    have count (g : Config n) : (triangles g : ℝ) = ∑ t ∈ (univ : Finset (Fin n)).powersetCard 3, if t.powersetCard 2 ⊆ g then (1 : ℝ) else 0 := by
      simp [triangles]
    simp_rw [count, mul_sum]
    rw [sum_comm]
    have term (t : Finset (Fin n)) (ht : t ∈ (univ : Finset (Fin n)).powersetCard 3) :
        (∑ g : Config n, w g * (if t.powersetCard 2 ⊆ g then (1:ℝ) else 0)) = p^3 := by
      have h := hind (t.powersetCard 2) (valid t)
      simpa [prob, mul_ite, card_powersetCard, (mem_powersetCard.mp ht).2, Nat.choose] using h
    rw [sum_congr rfl term]
    simp
  refine ⟨mean, ?_, ?_⟩
  · intro hpos
    let m : ℝ := (n.choose 3 : ℝ) * p^3
    have bound : (3/2 : ℝ) * m * prob w (fun g => (3/2 : ℝ) * m < triangles g) ≤ m := by
      rw [prob, mul_sum]
      calc
        _ ≤ ∑ g : Config n, w g * triangles g := by
          apply sum_le_sum
          intro g hg
          split_ifs with h
          · rw [mul_comm (w g)]
            exact mul_le_mul_of_nonneg_right h.le (hw g)
          · simpa using mul_nonneg (hw g) (Nat.cast_nonneg (triangles g) : (0:ℝ) ≤ _)
        _ = m := mean
    change 0 < m at hpos
    change prob w (fun g => (3/2 : ℝ) * m < triangles g) ≤ 2/3
    apply le_of_not_gt
    intro hn
    nlinarith [mul_pos hpos (sub_pos.mpr hn)]
  · intro s hs
    have inclusion (g : Config n) (hg : s.powersetCard 2 ⊆ g) :
        (s.card.choose 3 : ℝ) ≤ triangles g := by
      have sub : s.powersetCard 3 ⊆ ((univ : Finset (Fin n)).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ g) := by
        intro t ht
        obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
        apply mem_filter.mpr
        refine ⟨mem_powersetCard.mpr ⟨subset_univ _, htc⟩, ?_⟩
        intro e he
        apply hg
        obtain ⟨het, hec⟩ := mem_powersetCard.mp he
        exact mem_powersetCard.mpr ⟨het.trans hts, hec⟩
      have h := card_le_card sub
      rw [card_powersetCard] at h
      exact_mod_cast h
    have lower := hind (s.powersetCard 2) (valid s)
    rw [card_powersetCard] at lower
    rw [← lower]
    unfold prob
    apply sum_le_sum
    intro g hg
    by_cases h : s.powersetCard 2 ⊆ g
    · have ht := lt_of_lt_of_le hs (inclusion g h)
      simp [h, ht]
    · simp only [h, ↓reduceIte]
      split_ifs <;> simp_all
