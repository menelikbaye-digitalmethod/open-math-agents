import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1
import Mathlib

/-!
# Dyadic Potential Bound on Harmonic Mass (`Erdos142...R31.H1.R2.H1.R1.H2`)

For a finite set `A : Finset ℕ` with `∀ a ∈ A, 2 ^ m ≤ a` and a nonnegative potential `u : ℕ → ℝ`
whose drops `u j - u (j + 1)` dominate the normalized dyadic block counts
`|(A ∩ [2^j, 2^(j+1)))| / 2^j` for all `j ≥ m`:
1. Partition `A` across the finitely many disjoint dyadic blocks `B (m + i)` for `i < d`.
2. On each block `B j`, every `a ∈ B j` satisfies `2^j ≤ a`, so `(a : ℝ)⁻¹ ≤ ((2 : ℝ)^j)⁻¹` and
   `∑ a ∈ B j, (a : ℝ)⁻¹ ≤ u j - u (j + 1)`.
3. Telescoping over `0 ≤ i < d` gives `∑ a ∈ A, (a : ℝ)⁻¹ ≤ u m - u (m + d) ≤ u m`.
-/

open scoped BigOperators

namespace Erdos142R31DyadicPotential

lemma lt_two_pow_self_aux (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

lemma sum_range_sub_eq (u : ℕ → ℝ) (m d : ℕ) :
    ∑ i ∈ Finset.range d, (u (m + i) - u (m + i + 1)) = u m - u (m + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_assoc]
    ring

end Erdos142R31DyadicPotential

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1.H2 := by
  intro A u m hu_nonneg hA_lo hdrop
  by_cases hA : A.Nonempty
  · let K : ℕ := A.max' hA + 1
    let d : ℕ := K - m
    let B : ℕ → Finset ℕ := fun j => A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))
    have hdisj : ((Finset.range d : Set ℕ)).PairwiseDisjoint (fun i => B (m + i)) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr ?_
      intro a hai haj
      have hai' := Finset.mem_Ico.mp (Finset.mem_inter.mp hai).2
      have haj' := Finset.mem_Ico.mp (Finset.mem_inter.mp haj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpow : 2 ^ (m + i + 1) ≤ 2 ^ (m + j) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      · have hpow : 2 ^ (m + j + 1) ≤ 2 ^ (m + i) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
    have hsub : A ⊆ (Finset.range d).biUnion (fun i => B (m + i)) := by
      intro a ha
      have h2m_le : 2 ^ m ≤ a := hA_lo a ha
      have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
      have ha_ne : a ≠ 0 := by omega
      let j : ℕ := Nat.log 2 a
      have hj_lo : 2 ^ j ≤ a := Nat.pow_log_le_self 2 ha_ne
      have hj_hi : a < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
      have hm_le_j : m ≤ j := by
        by_contra hlt
        have hpow : 2 ^ (j + 1) ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hj_lt_K : j < K := by
        have hj_lt_2j : j < 2 ^ j := Erdos142R31DyadicPotential.lt_two_pow_self_aux j
        have ha_le_max : a ≤ A.max' hA := Finset.le_max' A a ha
        dsimp [K]
        omega
      refine Finset.mem_biUnion.mpr ⟨j - m, Finset.mem_range.mpr (by dsimp [d]; omega), ?_⟩
      have hmj : m + (j - m) = j := by omega
      rw [hmj]
      exact Finset.mem_inter.mpr ⟨ha, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩⟩
    have hblock : ∀ i ∈ Finset.range d,
        ∑ a ∈ B (m + i), (a : ℝ)⁻¹ ≤ u (m + i) - u (m + i + 1) := by
      intro i _
      let j := m + i
      have hj_ge : j ≥ m := Nat.le_add_right m i
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hterm : ∀ a ∈ B j, (a : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        intro a haB
        have ha_ge : 2 ^ j ≤ a := (Finset.mem_Ico.mp (Finset.mem_inter.mp haB).2).1
        have ha_ge_r : (2 : ℝ) ^ j ≤ (a : ℝ) := by exact_mod_cast ha_ge
        exact inv_anti₀ h2j_pos ha_ge_r
      calc ∑ a ∈ B j, (a : ℝ)⁻¹
          ≤ ∑ _a ∈ B j, ((2 : ℝ) ^ j)⁻¹ := Finset.sum_le_sum hterm
        _ = ((B j).card : ℝ) / (2 : ℝ) ^ j := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ u j - u (j + 1) := hdrop j hj_ge
    calc ∑ a ∈ A, (a : ℝ)⁻¹
        ≤ ∑ a ∈ (Finset.range d).biUnion (fun i => B (m + i)), (a : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => inv_nonneg.mpr (Nat.cast_nonneg x))
      _ = ∑ i ∈ Finset.range d, ∑ a ∈ B (m + i), (a : ℝ)⁻¹ :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ i ∈ Finset.range d, (u (m + i) - u (m + i + 1)) :=
          Finset.sum_le_sum hblock
      _ = u m - u (m + d) := Erdos142R31DyadicPotential.sum_range_sub_eq u m d
      _ ≤ u m := by linarith [hu_nonneg (m + d)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    exact hu_nonneg m
