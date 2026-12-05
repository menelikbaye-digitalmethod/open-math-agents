import OMAStatements.S_mo_110240

open OMA.S_mo_110240 Set MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_110240.main := by
  classical
  intro p hp hsum
  have step (n : ℕ) : prefixMass p (n+1) = prefixMass p n + p n :=
    Finset.sum_range_succ p n
  have mono : Monotone (prefixMass p) :=
    monotone_nat_of_le_succ (fun n => by rw [step]; linarith [hp n])
  constructor
  · intro u hu
    have he : ∃ n, u < prefixMass p (n+1) := by
      obtain ⟨k, hk⟩ := (hsum.tendsto_sum_nat.eventually (lt_mem_nhds hu.2)).exists
      exact ⟨k, lt_of_lt_of_le hk (mono (Nat.le_succ k))⟩
    let n := Nat.find he
    have upper : u < prefixMass p (n+1) := Nat.find_spec he
    have lower : prefixMass p n ≤ u := by
      cases hn : n with
      | zero => simpa [prefixMass] using hu.1
      | succ m =>
        apply le_of_not_gt
        exact Nat.find_min he (show m < n by omega)
    refine ⟨n, ⟨lower, upper⟩, ?_⟩
    intro m hm
    change prefixMass p m ≤ u ∧ u < prefixMass p (m+1) at hm
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim ((Nat.find_min he h) hm.2)
    · exact h
    · exact False.elim ((not_lt_of_ge (le_trans (mono h) hm.1)) upper)
  · intro n
    constructor
    · rintro u ⟨hl, hr⟩
      refine ⟨le_trans (Finset.sum_nonneg (fun k _ => hp k)) hl, lt_of_lt_of_le hr ?_⟩
      exact ge_of_tendsto hsum.tendsto_sum_nat ((eventually_ge_atTop (n+1)).mono (fun k hk => mono hk))
    · rw [bin, Real.volume_Ico, step, add_sub_cancel_left]
