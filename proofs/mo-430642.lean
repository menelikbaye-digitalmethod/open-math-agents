import OMAStatements.S_mo_430642

open Set Real

namespace OMA.S_mo_430642

/-- Recenter a ternary expansion and represent each signed digit by two Cantor digits. -/
private theorem cantor_sub_exists (t : ℝ) (ht : t ∈ Icc (-1) 1) :
    ∃ x ∈ cantorSet, ∃ y ∈ cantorSet, x - y = t := by
  have ht' : (t + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d, _, hd⟩ := ofDigits_SurjOn (b := 3) (by decide) ht'
  let a (n : ℕ) : Fin 3 := if (d n).val = 2 then 2 else 0
  let b (n : ℕ) : Fin 3 := if (d n).val = 0 then 2 else 0
  have ha : ofDigits a ∈ cantorSet := ofDigits_zero_two_sequence_mem_cantorSet (by
    intro n
    unfold a
    split <;> decide)
  have hb : ofDigits b ∈ cantorSet := ofDigits_zero_two_sequence_mem_cantorSet (by
    intro n
    unfold b
    split <;> decide)
  let last : ℕ → Fin 3 := fun _ ↦ 2
  have hlast : ofDigits last = 1 := ofDigits_const_last_eq_one 2
  have hterm (n : ℕ) :
      ofDigitsTerm a n - ofDigitsTerm b n = 2 * ofDigitsTerm d n - ofDigitsTerm last n := by
    simp only [ofDigitsTerm, a, b, last]
    generalize d n = k
    fin_cases k <;> norm_num
    ring
  have hsum : ofDigits a - ofDigits b = 2 * ofDigits d - ofDigits last := by
    simp only [ofDigits]
    rw [← Summable.tsum_mul_left 2 summable_ofDigitsTerm,
      ← Summable.tsum_sub summable_ofDigitsTerm summable_ofDigitsTerm,
      ← Summable.tsum_sub (summable_ofDigitsTerm.mul_left 2) summable_ofDigitsTerm]
    exact tsum_congr hterm
  exact ⟨ofDigits a, ha, ofDigits b, hb, by linarith only [hsum, hd, hlast]⟩

private theorem cantor_distances : unequalDistances cantorSet = Ioc 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    obtain ⟨hx0, hx1⟩ := cantorSet_subset_unitInterval hx
    obtain ⟨hy0, hy1⟩ := cantorSet_subset_unitInterval hy
    exact ⟨abs_pos.mpr (sub_ne_zero.mpr hne), abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro ht
    have ht0 : 0 < t := ht.1
    obtain ⟨x, hx, y, hy, hxy⟩ := cantor_sub_exists t ⟨by linarith, ht.2⟩
    have hne : x ≠ y := sub_ne_zero.mp (by rw [hxy]; exact ht0.ne')
    exact ⟨x, hx, y, hy, hne, by rw [hxy, abs_of_pos ht0]⟩

/-- The endpoint 1 can be present in the input, but every input point is positive. -/
private theorem interval_distances {S : Set ℝ} (hIn : Ioo 0 1 ⊆ S) (hOut : S ⊆ Ioc 0 1) :
    unequalDistances S = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    obtain ⟨hx0, hx1⟩ := hOut hx
    obtain ⟨hy0, hy1⟩ := hOut hy
    exact ⟨abs_pos.mpr (sub_ne_zero.mpr hne), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · intro ht
    obtain ⟨ht0, ht1⟩ := ht
    let x := (1 + t) / 2
    let y := (1 - t) / 2
    have hx : x ∈ Ioo 0 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hy : y ∈ Ioo 0 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have hxy : x - y = t := by dsimp [x, y]; ring
    have hne : x ≠ y := sub_ne_zero.mp (by rw [hxy]; exact ht0.ne')
    exact ⟨x, hIn hx, y, hIn hy, hne, by rw [hxy, abs_of_pos ht0]⟩

private theorem stage_from_three (n : ℕ) : stage (n + 3) = Ioo 0 1 := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  induction n with
  | zero =>
    change unequalDistances (unequalDistances cantorSet) = Ioo 0 1
    rw [cantor_distances]
    exact interval_distances hsub (Subset.rfl)
  | succ n ih =>
    change unequalDistances (stage (n + 3)) = Ioo 0 1
    rw [ih]
    exact interval_distances (Subset.rfl) hsub

private theorem limit_eq : limitSet = Ioo 0 1 := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, stage n = Ioo 0 1 :=
    Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm 3 k, stage_from_three]⟩
  exact (Filter.liminf_congr h).trans (Filter.liminf_const _)

end OMA.S_mo_430642

theorem OMA.solution : type_of% @OMA.S_mo_430642.main := by
  rw [OMA.S_mo_430642.limit_eq]
  constructor
  · rw [Real.volume_Ioo]
    simp
  · refine ⟨1 / 2, ?_⟩
    norm_num [Set.mem_Ioo]
