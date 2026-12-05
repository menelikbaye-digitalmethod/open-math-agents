import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H1`

For a prime `p` and a subset `A : Finset (ZMod p)` with `2 ≤ A.card`, pick distinct `a₀, a₁ ∈ A`.
In the field `ZMod p`, the invertible affine map `f x = (x - a₀) * (a₁ - a₀)⁻¹` maps `A` onto
`A' = A.image f` with `A'.card = A.card`, `0 ∈ A'`, `1 ∈ A'`, and induces a bijection
`(a, d) ↦ (f a, d * (a₁ - a₀)⁻¹)` between ordered `k`-APs in `A` and ordered `k`-APs in `A'`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4.H1 := by
  classical
  intro k p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  intro A hcard
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let inv : ZMod p := (v - u)⁻¹
  let f : ZMod p → ZMod p := fun x => (x - u) * inv
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hmul : (x - u) * inv * (v - u) = (y - u) * inv * (v - u) := congrArg (· * (v - u)) hxy
    dsimp only [inv] at hmul
    rw [inv_mul_cancel_right₀ hvu, inv_mul_cancel_right₀ hvu] at hmul
    exact sub_left_inj.mp hmul
  let A' : Finset (ZMod p) := A.image f
  refine ⟨A', Finset.card_image_of_injective A hf_inj,
    Finset.mem_image.mpr ⟨u, hu, by simp [f]⟩,
    Finset.mem_image.mpr ⟨v, hv, by simp [f, inv, mul_inv_cancel₀ hvu]⟩, ?_⟩
  refine Finset.card_bij (fun (w : ZMod p × ZMod p) _ => (u + w.1 * (v - u), w.2 * (v - u)))
    ?_ ?_ ?_
  · intro w hw
    have hall := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    obtain ⟨x, hxA, hfx⟩ := Finset.mem_image.mp (hall i)
    have hxe : x = u + (w.1 + (i.val : ZMod p) * w.2) * (v - u) := by
      have h1 : (x - u) * inv * (v - u) = (w.1 + (i.val : ZMod p) * w.2) * (v - u) :=
        congrArg (· * (v - u)) hfx
      dsimp only [inv] at h1
      rw [inv_mul_cancel_right₀ hvu] at h1
      calc x = u + (x - u) := by ring
        _ = u + (w.1 + (i.val : ZMod p) * w.2) * (v - u) := by rw [h1]
    have hxeq : u + w.1 * (v - u) + (i.val : ZMod p) * (w.2 * (v - u)) = x := by
      rw [hxe]; ring
    rwa [hxeq]
  · rintro ⟨a1, d1⟩ _ ⟨a2, d2⟩ _ heq
    rcases Prod.mk.inj heq with ⟨ha, hd⟩
    have ha' : a1 = a2 := mul_right_cancel₀ hvu (add_left_cancel ha)
    have hd' : d1 = d2 := mul_right_cancel₀ hvu hd
    exact Prod.ext ha' hd'
  · rintro ⟨a, d⟩ hw
    have hall := (Finset.mem_filter.mp hw).2
    refine ⟨(f a, d * inv), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
    · refine Finset.mem_image.mpr ⟨a + (i.val : ZMod p) * d, hall i, ?_⟩
      dsimp only [f]
      ring
    · apply Prod.ext
      · dsimp only [f, inv]
        rw [inv_mul_cancel_right₀ hvu]
        ring
      · dsimp only [inv]
        exact inv_mul_cancel_right₀ hvu d
