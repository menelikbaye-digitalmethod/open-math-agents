import OMAStatements.S_mo_92873
import Mathlib

open OMA.S_mo_92873
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_92873.main := by
  constructor
  · intro n m anchor u v k B
    constructor
    · rintro ⟨x, hanchor, hlt, hsum⟩
      refine ⟨fun e => Nat.find (k.covers (x (v e) - x (u e))), ?_,
        fun i => (x i : ℝ), by simp [hanchor], fun e => ⟨?_, ?_⟩⟩
      · simpa [cost] using hsum
      · dsimp only
        have h1 : x (u e) + 1 ≤ x (v e) := Int.add_one_le_of_lt (hlt e)
        exact_mod_cast h1
      · intro r hr
        have hspec : (((x (v e) - x (u e) : ℤ) : ℝ) : WithTop ℝ) < k.cutoff (Nat.find (k.covers (x (v e) - x (u e)))) :=
          Nat.find_spec (k.covers (x (v e) - x (u e)))
        rw [hr, WithTop.coe_lt_coe] at hspec
        have hceil : x (v e) - x (u e) ≤ ⌈r⌉ - 1 := by
          have h1 : x (v e) - x (u e) < ⌈r⌉ := by
            rw [Int.lt_ceil]
            exact hspec
          omega
        have h2 : (x (v e) : ℝ) ≤ (x (u e) : ℝ) + ((⌈r⌉ - 1 : ℤ) : ℝ) := by
          have : x (v e) ≤ x (u e) + (⌈r⌉ - 1) := by omega
          exact_mod_cast this
        exact h2
    · rintro ⟨j, hjB, y, hanchor, hy⟩
      refine ⟨fun i => ⌊y i⌋, ?_, fun e => ?_, ?_⟩
      · dsimp only; rw [hanchor]; norm_num
      · dsimp only
        have h1 : y (u e) + 1 ≤ y (v e) := (hy e).1
        have h2 : ⌊y (u e)⌋ + 1 ≤ ⌊y (v e)⌋ := by
          rw [← Int.floor_add_one]
          exact Int.floor_mono h1
        omega
      · refine le_trans (Finset.sum_le_sum fun e _ => ?_) hjB
        unfold cost
        have hspec : (((⌊y (v e)⌋ - ⌊y (u e)⌋ : ℤ) : ℝ) : WithTop ℝ) < k.cutoff (j e) := by
          cases hcut : k.cutoff (j e) with
          | top => exact WithTop.coe_lt_top _
          | coe r =>
            rw [WithTop.coe_lt_coe]
            have hle : y (v e) ≤ y (u e) + ((⌈r⌉ - 1 : ℤ) : ℝ) := (hy e).2 r hcut
            have hfl : ⌊y (v e)⌋ ≤ ⌊y (u e)⌋ + (⌈r⌉ - 1) := by
              have h3 : ⌊y (v e)⌋ ≤ ⌊y (u e) + ((⌈r⌉ - 1 : ℤ) : ℝ)⌋ := Int.floor_mono hle
              rwa [Int.floor_add_intCast] at h3
            have hdiff : (⌊y (v e)⌋ - ⌊y (u e)⌋ : ℤ) ≤ ⌈r⌉ - 1 := by omega
            have hlt_r : ((⌈r⌉ - 1 : ℤ) : ℝ) < r := by
              have := Int.ceil_lt_add_one r
              push_cast
              linarith
            have hcast : ((⌊y (v e)⌋ - ⌊y (u e)⌋ : ℤ) : ℝ) ≤ ((⌈r⌉ - 1 : ℤ) : ℝ) := by
              exact_mod_cast hdiff
            linarith
        exact Nat.add_le_add_right (Nat.find_min' (k.covers _) hspec) 1
  · let x0 : Fin 7 → ℝ := ![1, 1, 5 / 2, 4, 4, 11 / 2, 11 / 2]
    refine ⟨x0, by simp [x0], ?_, by simp [x0], ?_, ?_⟩
    · intro g hg
      simp only [exampleGaps, x0, List.mem_cons, List.not_mem_nil, or_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro hall
      obtain ⟨z, hz⟩ := hall 2
      have h2 : (z : ℝ) = 5 / 2 := by
        simpa [x0] using hz.symm
      have hlt1 : (2 : ℤ) < z := by
        have : (2 : ℝ) < (z : ℝ) := by linarith
        exact_mod_cast this
      have hlt2 : z < (3 : ℤ) := by
        have : (z : ℝ) < (3 : ℝ) := by linarith
        exact_mod_cast this
      omega
    · intro y _ _
      have hlhs : ((exampleGaps x0).map (fun g => if g < 10 then (1 : ℕ) else 2)).sum = 6 := by
        simp [exampleGaps, x0]
        norm_num
      rw [hlhs]
      simp only [exampleGaps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      split_ifs <;> omega
