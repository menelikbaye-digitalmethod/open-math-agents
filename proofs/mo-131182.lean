import OMAStatements.S_mo_131182

open OMA.S_mo_131182

namespace SphereReduction

private theorem threshold_pos (k : ℕ) : 0 < threshold k := by
  unfold threshold
  positivity

private theorem all_nonedge_constraints {V : Type*} [Fintype V]
    (adj : V → V → Prop) (k : ℕ) (z : Option V → ℝ)
    (hs : k + (Fintype.card V + 1) * (nonedges adj).card ≤ score adj k z) :
    avoided adj k z = nonedges adj := by
  classical
  have hsubset : avoided adj k z ⊆ nonedges adj := by
    unfold avoided
    exact Finset.filter_subset _ _
  apply Finset.eq_of_subset_of_card_le hsubset
  by_contra! hc
  have hn : (selected k z).card ≤ Fintype.card V := Finset.card_le_univ _
  have hs' : score adj k z < (Fintype.card V + 1) * ((avoided adj k z).card + 1) := by
    unfold score
    rw [Nat.mul_succ]
    omega
  have hupper : (Fintype.card V + 1) * ((avoided adj k z).card + 1) ≤
      (Fintype.card V + 1) * (nonedges adj).card :=
    Nat.mul_le_mul_left (Fintype.card V + 1) (Nat.succ_le_of_lt hc)
  omega

private theorem lower_inequality {V : Type*} [Fintype V]
    (adj : V → V → Prop) (k : ℕ) (z : Option V → ℝ)
    (hs : k + (Fintype.card V + 1) * (nonedges adj).card ≤ score adj k z) :
    ∃ s : Finset V, s.card = k ∧ Clique adj s := by
  classical
  have hall := all_nonedge_constraints adj k z hs
  have hk : k ≤ (selected k z).card := by
    unfold score at hs
    rw [hall] at hs
    omega
  obtain ⟨s, hsel, hsize⟩ := Finset.exists_subset_card_eq hk
  refine ⟨s, hsize, ?_⟩
  intro i hi j hj hij
  by_contra habsent
  have he : (i, j) ∈ nonedges adj := by simp [nonedges, hij, habsent]
  have hev : (i, j) ∈ avoided adj k z := hall.symm ▸ he
  have hsum : z (some i) + z (some j) ≤ threshold k := (Finset.mem_filter.mp hev).2
  have hi' : threshold k ≤ z (some i) := (Finset.mem_filter.mp (hsel hi)).2
  have hj' : threshold k ≤ z (some j) := (Finset.mem_filter.mp (hsel hj)).2
  linarith only [hi', hj', hsum, threshold_pos k]

private theorem remaining_nonneg (k : ℕ) : 0 ≤ 1 - (k : ℝ) * (threshold k) ^ 2 := by
  have hden : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  have hb : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  apply sub_nonneg.mpr
  have hfrac : (k : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 :=
    (div_le_one hden).mpr hb
  simpa only [threshold, div_pow, one_pow, mul_one_div] using hfrac

private theorem upper_inequality {V : Type*} [Fintype V] (adj : V → V → Prop)
    (k : ℕ) (s : Finset V) (hsize : s.card = k) (hc : Clique adj s) :
    ∃ z : Option V → ℝ, (∑ i, (z i) ^ 2) = 1 ∧
      k + (Fintype.card V + 1) * (nonedges adj).card ≤ score adj k z := by
  classical
  let z : Option V → ℝ := fun
    | none => Real.sqrt (1 - (k : ℝ) * (threshold k) ^ 2)
    | some i => if i ∈ s then threshold k else 0
  have hsum : (∑ i : V, (z (some i)) ^ 2) = (k : ℝ) * (threshold k) ^ 2 := by
    calc
      _ = ∑ i : V, if i ∈ s then (threshold k) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [z, hi]
      _ = ∑ i ∈ s, (threshold k) ^ 2 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by simp [hsize, nsmul_eq_mul]
  have hselected : selected k z = s := by
    ext i
    by_cases hi : i ∈ s
    · simp [selected, z, hi]
    · simp [selected, z, hi, not_le.mpr (threshold_pos k)]
  have havoid : avoided adj k z = nonedges adj := by
    unfold avoided
    apply Finset.filter_eq_self.mpr
    rintro ⟨i, j⟩ he
    have hpair : i ≠ j ∧ ¬ adj i j := (Finset.mem_filter.mp he).2
    by_cases hi : i ∈ s
    · have hj : j ∉ s := fun h => hpair.2 (hc i hi j h hpair.1)
      simp [z, hi, hj]
    · by_cases hj : j ∈ s
      · simp [z, hi, hj]
      · simp [z, hi, hj, (threshold_pos k).le]
  refine ⟨z, ?_, ?_⟩
  · rw [Fintype.sum_option, hsum]
    change Real.sqrt (1 - (k : ℝ) * (threshold k) ^ 2) ^ 2 + (k : ℝ) * (threshold k) ^ 2 = 1
    rw [Real.sq_sqrt (remaining_nonneg k), sub_add_cancel]
  · rw [score, hselected, hsize, havoid]

theorem solution : type_of% @OMA.S_mo_131182.main := by
  intro V _ adj k
  refine ⟨?_, ?_⟩
  · unfold inequalityCount
    rw [← Fintype.card_prod]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) _
  · constructor
    · rintro ⟨z, _, hs⟩
      exact lower_inequality adj k z hs
    · rintro ⟨s, hsize, hc⟩
      exact upper_inequality adj k s hsize hc

end SphereReduction

theorem OMA.solution : type_of% @OMA.S_mo_131182.main := SphereReduction.solution

