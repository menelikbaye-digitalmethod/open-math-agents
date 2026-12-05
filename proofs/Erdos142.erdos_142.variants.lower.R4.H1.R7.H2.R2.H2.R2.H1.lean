import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R2.H1`

For a prime `p` and a `k`-AP-free subset `E : Finset (ZMod p)` with `2 ≤ E.card`, choose two
distinct elements `u, v ∈ E`. In the finite field `ZMod p`, the invertible affine map
`x ↦ (x - u) * (v - u)⁻¹` sends `u ↦ 0`, `v ↦ 1`, preserves cardinality, and preserves
`k`-AP-freeness.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2.H1 := by
  intro k p hp E hcard hfree
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let f : ZMod p → ZMod p := fun x => (x - u) * (v - u)⁻¹
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hmul : (x - u) * (v - u)⁻¹ * (v - u) = (y - u) * (v - u)⁻¹ * (v - u) :=
      congrArg (· * (v - u)) hxy
    rw [inv_mul_cancel_right₀ hvu, inv_mul_cancel_right₀ hvu] at hmul
    exact sub_left_inj.mp hmul
  let E' : Finset (ZMod p) := E.image f
  refine ⟨E', Finset.card_image_of_injective E hf_inj, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨u, hu, by simp [f]⟩
  · exact Finset.mem_image.mpr ⟨v, hv, by simp [f, mul_inv_cancel₀ hvu]⟩
  · rintro ⟨a, d, hd, hAP⟩
    apply hfree
    refine ⟨u + a * (v - u), d * (v - u), mul_ne_zero hd hvu, fun i hi => ?_⟩
    obtain ⟨x, hxE, hfx⟩ := Finset.mem_image.mp (hAP i hi)
    have hxe : x = u + (a + (i : ZMod p) * d) * (v - u) := by
      have h1 : (x - u) * (v - u)⁻¹ * (v - u) = (a + (i : ZMod p) * d) * (v - u) :=
        congrArg (· * (v - u)) hfx
      rw [inv_mul_cancel_right₀ hvu] at h1
      calc x = u + (x - u) := by ring
        _ = u + (a + (i : ZMod p) * d) * (v - u) := by rw [h1]
    have hxeq : u + a * (v - u) + (i : ZMod p) * (d * (v - u)) = x := by
      rw [hxe]; ring
    rwa [hxeq]
