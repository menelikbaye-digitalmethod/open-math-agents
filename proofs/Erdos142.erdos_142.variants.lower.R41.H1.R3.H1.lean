import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3
import Mathlib

/-!
# Additive energy of a subset of an interval

Step H1 of reduction R41.H1.R3 of Erdős 142 (reduction by @bennybuoy): every A ⊆ [1, N] has
|A|^4 ≤ 2N · E(A, A), where E is the additive energy. The standard Cauchy–Schwarz bound.

Proof. Mathlib's `Finset.le_card_add_mul_addEnergy` gives |A|^2 |A|^2 ≤ |A + A| · E(A, A), and
A + A ⊆ [1, 2N] has at most 2N elements.
-/

open Pointwise in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3.H1 := by
  intro N A hA
  have h1 := Finset.le_card_add_mul_addEnergy A A
  have h2 : (A + A).card ≤ 2 * N := by
    calc (A + A).card ≤ (Finset.Icc 1 (2 * N)).card := Finset.card_le_card (by
          intro x hx
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
          have h3 := Finset.mem_Icc.mp (hA ha)
          have h4 := Finset.mem_Icc.mp (hA hb)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      _ = 2 * N := by simp
  calc A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
    _ ≤ (A + A).card * Finset.addEnergy A A := h1
    _ ≤ 2 * N * Finset.addEnergy A A := Nat.mul_le_mul_right _ h2
