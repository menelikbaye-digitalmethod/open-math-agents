import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Finset

namespace A9E142R

/-- Three points in the lower halves of cells of width `2W`, in progression with a difference
larger than `W`, have cell indices in a nonconstant progression. -/
theorem cells (W y0 y1 y2 d : ℕ) (hdW : W < d) (h1 : y1 = y0 + d) (h2 : y2 = y0 + 2 * d)
    (o0 : y0 % (2 * W) < W) (o1 : y1 % (2 * W) < W) (o2 : y2 % (2 * W) < W) :
    ∃ D, 0 < D ∧ y1 / (2 * W) = y0 / (2 * W) + D ∧ y2 / (2 * W) = y0 / (2 * W) + 2 * D := by
  have hW : 0 < W := by omega
  have e0 := Nat.div_add_mod y0 (2 * W)
  have e1 := Nat.div_add_mod y1 (2 * W)
  have e2 := Nat.div_add_mod y2 (2 * W)
  set k0 := y0 / (2 * W)
  set k1 := y1 / (2 * W)
  set k2 := y2 / (2 * W)
  set r0 := y0 % (2 * W)
  set r1 := y1 % (2 * W)
  set r2 := y2 % (2 * W)
  have z1 : (2 * W : ℤ) * ((k1 : ℤ) - k0) = (d : ℤ) - r1 + r0 := by
    have : ((2 * W * k1 + r1 : ℕ) : ℤ) = ((2 * W * k0 + r0 : ℕ) : ℤ) + d := by
      rw [e1, e0, h1]; push_cast; ring
    push_cast at this
    linarith
  have z2 : (2 * W : ℤ) * ((k2 : ℤ) - k1) = (d : ℤ) - r2 + r1 := by
    have : ((2 * W * k2 + r2 : ℕ) : ℤ) = ((2 * W * k1 + r1 : ℕ) : ℤ) + d := by
      rw [e2, e1, h2, h1]; push_cast; ring
    push_cast at this
    linarith
  have hWz : (0 : ℤ) < W := by exact_mod_cast hW
  have hdz : (W : ℤ) < d := by exact_mod_cast hdW
  have r0z : (r0 : ℤ) < W := by exact_mod_cast o0
  have r1z : (r1 : ℤ) < W := by exact_mod_cast o1
  have r2z : (r2 : ℤ) < W := by exact_mod_cast o2
  have r0n : (0 : ℤ) ≤ r0 := by positivity
  have r1n : (0 : ℤ) ≤ r1 := by positivity
  have r2n : (0 : ℤ) ≤ r2 := by positivity
  have hpos : (0 : ℤ) < (k1 : ℤ) - k0 := by
    by_contra hle
    push Not at hle
    have : (2 * W : ℤ) * ((k1 : ℤ) - k0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have heq : (k2 : ℤ) - k1 = (k1 : ℤ) - k0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 * W : ℤ) * ((k2 : ℤ) - k1) + 2 * W ≤ (2 * W : ℤ) * ((k1 : ℤ) - k0) := by
        have h' : (k2 : ℤ) - k1 + 1 ≤ (k1 : ℤ) - k0 := by omega
        nlinarith
      linarith
    · have : (2 * W : ℤ) * ((k1 : ℤ) - k0) + 2 * W ≤ (2 * W : ℤ) * ((k2 : ℤ) - k1) := by
        have h' : (k1 : ℤ) - k0 + 1 ≤ (k2 : ℤ) - k1 := by omega
        nlinarith
      linarith
  refine ⟨k1 - k0, by omega, by omega, by omega⟩

theorem solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  intro N A m hS
  obtain ⟨w, h, Z, C, hCA, hwN, hZ, hC, h12⟩ := hS
  refine ⟨A \ C, Finset.sdiff_subset, h12, ?_⟩
  intro a d hNd hdvd hsub
  by_contra hnone
  push Not at hnone
  have hin : ∀ x ∈ ({a, a+d, a+2*d} : Finset ℕ), x ∈ C := by
    intro x hx
    have hxA := hsub hx
    by_contra hxC
    exact hnone x hx (Finset.mem_sdiff.mpr ⟨hxA, hxC⟩)
  have ha := hC a (hin a (by simp))
  have hb := hC (a + d) (hin (a + d) (by simp))
  have hc := hC (a + 2 * d) (hin (a + 2 * d) (by simp))
  obtain ⟨q, rfl⟩ := hdvd
  have rb : (a + 4 ^ m * q) % 4 ^ m = a % 4 ^ m := by
    rw [Nat.add_mul_mod_self_left]
  have rc : (a + 2 * (4 ^ m * q)) % 4 ^ m = a % 4 ^ m := by
    rw [show 2 * (4 ^ m * q) = 4 ^ m * (2 * q) by ring, Nat.add_mul_mod_self_left]
  simp only [rb, rc] at ha hb hc
  set r := a % 4 ^ m
  set W := w r
  set H := h r
  have hdW : W < 4 ^ m * q := by
    by_contra hle
    push Not at hle
    have h4 : (4 ^ m * q) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hle 2
    have h5 : W ^ 2 ≤ N := hwN r
    omega
  obtain ⟨D, hD, e1, e2⟩ := cells W (a + H) (a + 4 ^ m * q + H) (a + 2 * (4 ^ m * q) + H)
    (4 ^ m * q) hdW (by ring) (by ring) ha.1 hb.1 hc.1
  have m0 := ha.2
  have m1 := hb.2
  have m2 := hc.2
  rw [e1] at m1
  rw [e2] at m2
  exact hZ r _ D hD m0 m1 m2

end A9E142R

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := A9E142R.solution
