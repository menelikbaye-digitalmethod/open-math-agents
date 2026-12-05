import OMAStatements.S_oeis_a322286

namespace OMA.A322286P
open OMA.S_oeis_a322286

lemma mem_set (k : ℕ) : a k ∈ {v : ℕ | 1 ≤ v ∧ ∀ s : ℕ, ∀ _h : 1 ≤ s ∧ 3 * s < k, ¬ ∃ d : ℕ,
      a (k - 2 * s) = a (k - 3 * s) + d ∧ a (k - s) = a (k - 3 * s) + 2 * d ∧
      v = a (k - 3 * s) + 3 * d} := by
  rw [a]
  apply Nat.sInf_mem
  refine ⟨3 * (∑ j ∈ Finset.range k, a j) + 1, by omega, ?_⟩
  rintro s ⟨hs1, hs2⟩ ⟨d, h1, h2, h3⟩
  have hle : a (k - 2 * s) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  omega

end OMA.A322286P

open OMA.S_oeis_a322286 in
theorem OMA.solution : type_of% @OMA.S_oeis_a322286.main := by
  intro hE r _hr
  by_contra hns
  set A : Set ℕ := {n | 1 ≤ n ∧ a n = r} with hA
  have hfun : A.indicator (fun n : ℕ => (1 : ℝ) / n) =
      (fun n : ℕ => if a n = r then (1 : ℝ) / n else 0) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · simp [Set.indicator, hA, Nat.one_le_iff_ne_zero.mpr hpos.ne']
  obtain ⟨m, d, hd, hap⟩ := hE A (by rw [hfun]; exact hns) 4
  have h0 := hap 0 (by norm_num)
  have h1 := hap 1 (by norm_num)
  have h2 := hap 2 (by norm_num)
  have h3 := hap 3 (by norm_num)
  simp only [hA, Set.mem_ofPred_eq] at h0 h1 h2 h3
  have hm := (OMA.A322286P.mem_set (m + 3 * d)).2 d ⟨hd, by omega⟩
  apply hm
  refine ⟨0, ?_, ?_, ?_⟩
  · rw [show m + 3 * d - 2 * d = m + 1 * d by omega, show m + 3 * d - 3 * d = m + 0 * d by omega,
      h1.2, h0.2]; rfl
  · rw [show m + 3 * d - d = m + 2 * d by omega, show m + 3 * d - 3 * d = m + 0 * d by omega,
      h2.2, h0.2]; rfl
  · rw [show m + 3 * d - 3 * d = m + 0 * d by omega, h3.2, h0.2]; rfl

-- The statement statements/oeis-a322286.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
