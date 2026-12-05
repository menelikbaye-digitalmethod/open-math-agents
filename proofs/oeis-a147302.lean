import OMAStatements.S_oeis_a147302

open OMA.S_oeis_a147302

private theorem bestScore (c : ℕ) (hc : 2 ≤ c) :
    (∃ a ∈ splits c, merit c (radAt c a) = sequenceScore c) ∧
    ∀ x ∈ splits c, merit c (radAt c x) ≤ sequenceScore c := by
  have hone : 1 ∈ splits c := ⟨by decide, by omega, Nat.coprime_one_left _⟩
  have hne := (Set.nonempty_of_mem hone).image (radAt c)
  obtain ⟨a, ha, heq⟩ := Nat.sInf_mem hne
  have harr : 1 < radAt c a := by
    apply Nat.one_lt_radical_iff.mpr
    obtain ⟨hap, hac, _⟩ := ha
    have hdiff : 0 < c - a := by omega
    have hprod : 0 < a * (c - a) := Nat.mul_pos hap hdiff
    nlinarith
  have hscore : merit c (radAt c a) = sequenceScore c := congrArg (merit c) heq
  refine ⟨⟨a, ha, hscore⟩, ?_⟩
  intro x hx
  rw [← hscore]
  have hrad : radAt c a ≤ radAt c x := heq ▸ Nat.sInf_le (Set.mem_image_of_mem _ hx)
  have hradpos : (1 : ℝ) < radAt c a := by exact_mod_cast harr
  exact div_le_div_of_nonneg_left
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
    (Real.log_pos hradpos)
    (Real.log_le_log (by linarith) (by exact_mod_cast hrad))

theorem OMA.solution : type_of% @OMA.S_oeis_a147302.main := by
  intro c hc
  obtain ⟨⟨a, ha, haeq⟩, hmax⟩ := bestScore c hc
  constructor
  · intro h
    refine ⟨a, ha, ?_, ?_⟩
    · simpa only [haeq] using hmax
    · intro t ht htc x hx
      rw [haeq]
      exact ((bestScore t ht).2 x hx).trans_lt (h t ht htc)
  · rintro ⟨b, hb, _, h⟩ t ht htc
    obtain ⟨x, hx, heq⟩ := (bestScore t ht).1
    rw [← heq]
    exact (h t ht htc x hx).trans_le (hmax b hb)
