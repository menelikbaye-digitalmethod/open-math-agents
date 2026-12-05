import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1
import Mathlib

/-!
# General block density bound and large-scale restriction for balanced k >= 6 sets

H1 is the elementary block-avoidance density bound k * card S <= (k - 1) * (N + k - 1) for any
k-AP-free subset S of the interval from 1 to N with 2 <= k, since every complete block of k
consecutive integers omits at least one element of S.

H2 restricts the balanced density-increment step for k >= 6 to intervals with 2 * k ^ 2 <= N
and subsets of density at most (2 * k - 1) / (2 * k). Enlarging A to max A (Real.log (2 * k ^ 2))
forces 2 * k ^ 2 <= N from the scale condition because Real.log (4 * N / card S) >= Real.log 4 > 1,
and H1 then yields 2 * k * card S <= (2 * k - 1) * N.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → k * S.card ≤ (k - 1) * (N + k - 1)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1.H2 := by
  intro hblock hcore k hk6
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hcore k hk6
  let L : ℝ := Real.log (2 * (k : ℝ) ^ 2)
  let A' : ℝ := max A L
  refine ⟨A', B, c0, le_trans hA (le_max_left A L), hB, hc0, ?_⟩
  intro N S hN16 hsub hfree hpos hscale' hb1 hb2 hb3 hb4
  let x : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hScard_le : S.card ≤ N := by
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have hfour_le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSposR]
    linarith
  have hexp1_lt4 : Real.exp 1 < 4 := by
    linarith [Real.exp_one_lt_d9]
  have hx1 : (1 : ℝ) ≤ x := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp1_lt4) hfour_le)
    simpa [x] using h1
  have hxB1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx1 (by linarith)
  have hA'_pos : (0 : ℝ) ≤ A' := by
    have : (3 : ℝ) ≤ A' := le_trans hA (le_max_left A L)
    linarith
  have hL_le : L ≤ A' * x ^ B := by
    calc L ≤ A' := le_max_right A L
      _ = A' * 1 := (mul_one A').symm
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 hA'_pos
  have h2k2_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h2k2_le_NR : 2 * (k : ℝ) ^ 2 ≤ (N : ℝ) := by
    calc 2 * (k : ℝ) ^ 2 = Real.exp L := (Real.exp_log h2k2_pos).symm
      _ ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr hL_le
      _ ≤ (N : ℝ) := hscale'
  have hN_big : 2 * k ^ 2 ≤ N := by exact_mod_cast h2k2_le_NR
  have hdens : 2 * k * S.card ≤ (2 * k - 1) * N := by
    have hb := hblock k N S (by omega) hsub hfree
    have h1 : 2 * (k - 1) * (k - 1) ≤ N := by
      have hkm1 : k - 1 ≤ k := Nat.sub_le k 1
      calc 2 * (k - 1) * (k - 1) ≤ 2 * k * k := by nlinarith
        _ = 2 * k ^ 2 := by ring
        _ ≤ N := hN_big
    have h2 : 2 * k * S.card ≤ 2 * (k - 1) * (N + k - 1) := by
      calc 2 * k * S.card = 2 * (k * S.card) := by ring
        _ ≤ 2 * ((k - 1) * (N + k - 1)) := Nat.mul_le_mul_left 2 hb
        _ = 2 * (k - 1) * (N + k - 1) := by ring
    have hNadd : N + k - 1 = N + (k - 1) := by omega
    rw [hNadd, mul_add] at h2
    have hsubN : 2 * (k - 1) * N + N = (2 * k - 1) * N := by
      have hk1 : 1 ≤ k := by omega
      zify [hk1, show 1 ≤ 2 * k by omega]
      ring
    omega
  have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A L) (by linarith))
  have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
  obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
    hstep N S hN_big hsub hfree hpos hdens hscale hb1 hb2 hb3 hb4
  refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
  exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R1
