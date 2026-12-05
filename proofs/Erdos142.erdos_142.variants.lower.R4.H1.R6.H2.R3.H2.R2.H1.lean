import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R2
-- Credit: @perturbedmuffin
-- The affine bijection z -> (z - x) / (y - x) of ZMod p, for two distinct members x, y of E, sends x to 0
-- and y to 1; its inverse maps progressions with nonzero difference to progressions with nonzero difference.

namespace AffineNormalize

/-- An affine bijection of ZMod p moves two chosen points of E to 0 and 1 and preserves progressions. -/
theorem normalize (k p : ℕ) (hp : p.Prime) (E : Finset (ZMod p)) (hE : 2 ≤ E.card)
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    ∃ E' : Finset (ZMod p), E'.card = E.card ∧ (0 : ZMod p) ∈ E' ∧ (1 : ZMod p) ∈ E' ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E' := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hE
  have hc : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  refine ⟨E.image (fun z => (z - x) * (y - x)⁻¹), ?_, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injective
    intro z w hzw
    have h2 : z - x = w - x := mul_right_cancel₀ (inv_ne_zero hc) hzw
    linear_combination h2
  · exact Finset.mem_image.mpr ⟨x, hx, by simp⟩
  · exact Finset.mem_image.mpr ⟨y, hy, mul_inv_cancel₀ hc⟩
  · rintro ⟨a, d, hd, hall⟩
    apply hfree
    refine ⟨x + (y - x) * a, (y - x) * d, mul_ne_zero hc hd, fun i hi => ?_⟩
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (hall i hi)
    have h1 : z - x = (a + (i : ZMod p) * d) * (y - x) := by
      rw [← hzeq, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    have h3 : z = x + (y - x) * a + (i : ZMod p) * ((y - x) * d) := by
      linear_combination h1
    rw [← h3]
    exact hz

end AffineNormalize

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R2.H1 := by
  intro k p hp E hE hfree
  exact AffineNormalize.normalize k p hp E hE hfree
