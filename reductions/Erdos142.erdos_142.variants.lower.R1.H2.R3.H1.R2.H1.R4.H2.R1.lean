import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H2
-- Credit: @TheBarLab

/-!
# Monochromatic Step-Coherent Fiber Extraction and Square-Root Palette Recovery (`R2.H1.R4.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4.H2` (small-palette multicolor
van der Waerden bound equipped with a popular `(k - 1)`-AP-free step-coherent locus `L(d₀)`) to the
uncolored `k`-AP-free AND step-`d₀`-`(k - 1)`-AP-free density bound (`H2`) by:

1. Applying color-class pigeonhole (`H1`) directly to the step-coherent locus `L(d₀)` to extract a
   monochromatic subfiber `F = L(d₀).filter (fun x => f x = col)` satisfying `N ≤ 4 * q ^ 2 * |F|`;
2. Proving unconditionally that `F` is simultaneously `k`-AP-free (as a monochromatic subset of `f`)
   and contains no `(k - 1)`-term progression of step `d₀` (inherited from `L(d₀)`);
3. Cancelling `N > 0` and taking square roots to recover `exp((c₁ / 2) * (log N) ^ ε) ≤ (2 * √C₁) * q`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1

open Finset Real
open scoped Classical

/-- Color-class pigeonhole on any finite set `L` colored by `f : ℕ → ℕ` with `q ≥ 1` colors:
some color `col < q` satisfies `L.card ≤ q * (L.filter (fun x => f x = col)).card`. -/
def H1 : Prop :=
  ∀ (L : Finset ℕ) (q : ℕ) (f : ℕ → ℕ), 1 ≤ q →
    (∀ x ∈ L, f x < q) →
    ∃ col < q, L.card ≤ q * (L.filter (fun x => f x = col)).card

/-- Core: stretched-exponential density bound (`0 < ε ≤ 1`) for subsets `F ⊆ Icc 1 N` (`k ≤ N`)
that are simultaneously `k`-AP-free and contain no `(k - 1)`-AP of common difference `d₀ ∈ Icc 1 N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₁ c₁ ε : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (N d₀ : ℕ) (F : Finset ℕ), k ≤ N → d₀ ∈ Finset.Icc 1 N → F ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ F) →
      (∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₀ ∈ F) →
      (F.card : ℝ) ≤ C₁ * (N : ℝ) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4.H2 := by
  intro hpig hcore k hk
  obtain ⟨C₁, c₁, ε, hC₁, hc₁, hε, hε1, hbound⟩ := hcore k hk
  refine ⟨2 * Real.sqrt C₁, c₁ / 2, ε, by positivity, by positivity, hε, hε1, ?_⟩
  intro N q hNk hq2 _ f hf hno_mono _ hstep
  obtain ⟨d₀, hd₀_mem, hd₀_card, hd₀_noap⟩ := hstep
  let L := (Finset.Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)
  have hL_col : ∀ x ∈ L, f x < q := fun x hx => hf x (Finset.filter_subset _ _ hx)
  obtain ⟨col, _, hcol_card⟩ := hpig L q f (by omega) hL_col
  let F := L.filter (fun x => f x = col)
  have hF_sub_L : F ⊆ L := Finset.filter_subset _ _
  have hF_sub_Icc : F ⊆ Finset.Icc 1 N := hF_sub_L.trans (Finset.filter_subset _ _)
  have hF_no_kap : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ F := by
    rintro ⟨a, d, hd_pos, hall⟩
    apply hno_mono
    refine ⟨a, d, hd_pos, fun i hi => ?_⟩
    have hmem_i : a + i * d ∈ F := hall i hi
    have hmem_0 : a ∈ F := by simpa using hall 0 (by omega)
    have hfi : f (a + i * d) = col := (Finset.mem_filter.mp hmem_i).2
    have hf0 : f a = col := (Finset.mem_filter.mp hmem_0).2
    exact ⟨hF_sub_Icc hmem_i, hfi.trans hf0.symm⟩
  have hF_no_d0 : ∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₀ ∈ F := fun a hall =>
    hd₀_noap a fun i hi => hF_sub_L (hall i hi)
  have hF_bound := hbound N d₀ F hNk hd₀_mem hF_sub_Icc hF_no_kap hF_no_d0
  have hN_le_nat : N ≤ 4 * q ^ 2 * F.card := by
    have h1 : 4 * q * L.card ≤ 4 * q * (q * F.card) := Nat.mul_le_mul_left (4 * q) hcol_card
    have h2 : 4 * q * (q * F.card) = 4 * q ^ 2 * F.card := by ring
    exact hd₀_card.trans (h1.trans h2.le)
  have hN_le_r : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 * (F.card : ℝ) := by exact_mod_cast hN_le_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb : (N : ℝ) ≤ (N : ℝ) * (4 * C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)) := by
    calc (N : ℝ)
        ≤ 4 * (q : ℝ) ^ 2 * (F.card : ℝ) := hN_le_r
      _ ≤ 4 * (q : ℝ) ^ 2 * (C₁ * (N : ℝ) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hF_bound (by positivity)
      _ = (N : ℝ) * (4 * C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)) := by ring
  have h1_le : (1 : ℝ) ≤ 4 * C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) := by
    have h := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hN_pos).le
    rw [inv_mul_cancel₀ hN_pos.ne', ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at h
    exact h
  have hexp_sq : (Real.exp (c₁ / 2 * Real.log (N : ℝ) ^ ε)) ^ 2 ≤
      (2 * Real.sqrt C₁ * (q : ℝ)) ^ 2 := by
    have hlhs : (Real.exp (c₁ / 2 * Real.log (N : ℝ) ^ ε)) ^ 2 =
        Real.exp (c₁ * Real.log (N : ℝ) ^ ε) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrhs : (2 * Real.sqrt C₁ * (q : ℝ)) ^ 2 = 4 * C₁ * (q : ℝ) ^ 2 := by
      have hsqC : (Real.sqrt C₁) ^ 2 = C₁ := Real.sq_sqrt hC₁.le
      ring_nf; rw [hsqC]; ring
    rw [hlhs, hrhs]
    have hmul := mul_le_mul_of_nonneg_right h1_le (Real.exp_pos (c₁ * Real.log (N : ℝ) ^ ε)).le
    have hcancel : Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) * Real.exp (c₁ * Real.log (N : ℝ) ^ ε) = 1 := by
      rw [← Real.exp_add]
      have : -c₁ * Real.log (N : ℝ) ^ ε + c₁ * Real.log (N : ℝ) ^ ε = 0 := by ring
      rw [this, Real.exp_zero]
    have hre : 4 * C₁ * (q : ℝ) ^ 2 * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) *
        Real.exp (c₁ * Real.log (N : ℝ) ^ ε) = 4 * C₁ * (q : ℝ) ^ 2 := by
      rw [mul_assoc (4 * C₁ * (q : ℝ) ^ 2), hcancel, mul_one]
    linarith
  have hnn2 : 0 ≤ 2 * Real.sqrt C₁ * (q : ℝ) := by positivity
  by_contra hgt
  push Not at hgt
  have hsq : (2 * Real.sqrt C₁ * (q : ℝ)) ^ 2 < (Real.exp (c₁ / 2 * Real.log (N : ℝ) ^ ε)) ^ 2 :=
    pow_lt_pow_left₀ hgt hnn2 (by decide)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1
