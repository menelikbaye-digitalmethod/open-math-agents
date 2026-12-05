import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4
import Mathlib

/-!
# Remove small intervals and densities close to one

H1 is the elementary bound 4 * card S <= 3 * (N + 3) for a 4-AP-free
subset of the interval from 1 to N. Every complete block of four consecutive
integers omits a point of S. H2 is the density-increment problem restricted
to N >= 16 and density at most nine tenths.

Increasing the loss coefficient to at least four excludes smaller N. The
bound in H1 then gives the density restriction required by H2. The approach
of enlarging the loss coefficient follows scott-cmd11 in the sibling R2.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → 4 * S.card ≤ 3 * (N + 3)

def H2 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.H1 := by
  intro density core
  obtain ⟨A, B, c0, hA, hB, hc0, hcore⟩ := core
  refine ⟨max A 4, B, c0, hA.trans (le_max_left _ _), hB, hc0, ?_⟩
  intro N S hN hsub hfree hpos hscale
  let x := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  change Real.exp (max A 4 * x ^ B) ≤ (N : ℝ) at hscale
  have hSN : S.card ≤ N := by simpa using Finset.card_le_card hsub
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hsn : (S.card : ℝ) ≤ N := by exact_mod_cast hSN
  have hratio : (4 : ℝ) ≤ 4 * (N : ℝ) / S.card := by
    apply (le_div_iff₀ hs).mpr
    linarith
  have hx : 1 ≤ x := (Real.le_log_iff_exp_le (by positivity)).mpr
    ((by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ 4).trans hratio)
  have hp : 1 ≤ x ^ B := Real.one_le_rpow hx (by linarith)
  have harg : (4 : ℝ) ≤ max A 4 * x ^ B := by
    nlinarith [le_max_right A (4 : ℝ)]
  have heq : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num,
      Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : (16 : ℝ) < Real.exp 4 := by
    rw [heq]
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := by gcongr
  have hN16 : 16 ≤ N := by
    have h : (16 : ℝ) ≤ N := hexp.le.trans
      ((Real.exp_le_exp.mpr harg).trans hscale)
    exact_mod_cast h
  have hdensity : 10 * S.card ≤ 9 * N := by
    have := density N S hsub hfree
    omega
  have hcost : Real.exp (A * x ^ B) ≤ Real.exp (max A 4 * x ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith : 0 ≤ x) B))
  obtain ⟨a, d, M, hd, hM, hj, hlen, hinc⟩ :=
    hcore N S hN16 hsub hfree hpos hdensity (hcost.trans hscale)
  refine ⟨a, d, M, hd, hM, hj, ?_, hinc⟩
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hcost).trans hlen

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3
