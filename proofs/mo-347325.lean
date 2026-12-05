import OMAStatements.S_mo_347325

namespace MO347325

open OMA.S_mo_347325
open scoped ENNReal

private noncomputable def swapKernel (x y : Fin 2) : ℝ := if x = y then 0 else 1
private noncomputable def stayKernel (x y : Fin 2) : ℝ := if x = y then 1 else 0

private theorem swap_valid : IsKernel swapKernel := by
  constructor
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [swapKernel]
  · intro x
    fin_cases x <;> norm_num [Fin.sum_univ_two, swapKernel]

private theorem stay_valid : IsKernel stayKernel := by
  constructor
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [stayKernel]
  · intro x
    fin_cases x <;> norm_num [Fin.sum_univ_two, stayKernel]

private theorem swap_energy (g : Fin 2 → ℝ) :
    energy swapKernel g = (g 0 - g 1) ^ 2 := by
  norm_num [energy, weight, Fin.sum_univ_two, swapKernel]
  ring

private theorem stay_energy (g : Fin 2 → ℝ) : energy stayKernel g = 0 := by
  norm_num [energy, weight, Fin.sum_univ_two, stayKernel]

private theorem swap_sup : eta swapKernel = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro a
  let g : Fin 2 → ℝ := fun x => if x = 0 then (a : ℝ) + 2 else 0
  have h : (a : ℝ) ≤ ((a : ℝ) + 2) ^ 2 := by
    nlinarith [a.coe_nonneg, sq_nonneg (a : ℝ)]
  refine le_iSup_of_le g ?_
  rw [swap_energy, show g 0 = (a : ℝ) + 2 by simp [g], show g 1 = 0 by simp [g], sub_zero]
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h

private theorem supremum_dichotomy {V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V → ℝ≥0∞)
    (hscale : ∀ (c : ℝ) (g : V), E (c • g) = ENNReal.ofReal (c ^ 2) * E g) :
    ((⨆ g, E g) = 0 ↔ ∀ g, E g = 0) ∧
    ((⨆ g, E g) = ∞ ↔ ∃ g, E g ≠ 0) := by
  have hzero : (⨆ g, E g) = 0 ↔ ∀ g, E g = 0 := by
    constructor
    · intro h g
      exact le_antisymm (h ▸ le_iSup E g) bot_le
    · intro h
      simp [h]
  refine ⟨hzero, ?_⟩
  constructor
  · intro h
    by_contra! hz
    exact ENNReal.top_ne_zero (h.symm.trans (hzero.mpr hz))
  · rintro ⟨g, hg⟩
    apply top_unique
    calc
      ∞ = (⨆ n : ℕ, (n : ℝ≥0∞)) * E g := by
        rw [ENNReal.iSup_natCast, ENNReal.top_mul hg]
      _ = ⨆ n : ℕ, n * E g := ENNReal.iSup_mul _ _
      _ ≤ ⨆ v, E v := by
        apply iSup_le
        intro n
        have hn : n ≤ n ^ 2 := by
          cases n with
          | zero => simp
          | succ m =>
            rw [pow_two]
            exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        refine le_iSup_of_le ((n : ℝ) • g) ?_
        rw [hscale, ← Nat.cast_pow, ENNReal.ofReal_natCast]
        gcongr

private theorem example_pair :
    ∃ r s : Fin 2 → Fin 2 → ℝ,
      IsKernel r ∧ IsKernel s ∧ total r = 1 ∧ total s = 1 ∧ eta r = ∞ ∧ eta s = 0 := by
  refine ⟨swapKernel, stayKernel, swap_valid, stay_valid, ?_, ?_, swap_sup, ?_⟩
  · norm_num [total, weight, Fin.sum_univ_two, swapKernel]
  · norm_num [total, weight, Fin.sum_univ_two, stayKernel]
  · simp [eta, stay_energy]

theorem solution : type_of% @OMA.S_mo_347325.main :=
  ⟨fun _ _ _ E hscale => supremum_dichotomy E hscale, example_pair⟩

end MO347325

theorem OMA.solution : type_of% @OMA.S_mo_347325.main := MO347325.solution

