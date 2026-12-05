import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H2

The coordinate regrouping `((x₁, x₂), (y₁, y₂)) ↦ ((x₁, y₁), (x₂, y₂))` is injective and maps
`Q_{z₀}` into `S(z₀) × S(z₀)`, yielding `(Q_{z₀}).card ≤ S(z₀).card ^ 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H2R3H2

open EuclideanGeometry
open scoped Classical

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H2 := by
  intro U V W z₀ _
  dsimp only
  let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let fib := Q.filter (fun q =>
    z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
    z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])
  let S0 := (U ×ˢ V).filter (fun xy => z₀ ≠ xy.1 ∧ z₀ ≠ xy.2 ∧ z₀ ∈ line[ℝ, xy.1, xy.2])
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
    fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hinj : Set.InjOn f (fib : Set ((ℝ² × ℝ²) × (ℝ² × ℝ²))) := by
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ _ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  have hsub : fib.image f ⊆ S0 ×ˢ S0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqQ, hz1, hz2, hz3, hz4, hzL1, hzL2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqprod, _⟩ := Finset.mem_filter.mp hqQ
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hq1
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hq2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy1⟩, hz1, hz2, hzL1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx2, hy2⟩, hz3, hz4, hzL2⟩
  calc fib.card = (fib.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S0 ×ˢ S0).card := Finset.card_le_card hsub
    _ = S0.card * S0.card := Finset.card_product S0 S0
    _ = S0.card ^ 2 := (sq _).symm

end ProofR1H2R1H2R3H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H2 :=
  ProofR1H2R1H2R3H2R3H2.h2
