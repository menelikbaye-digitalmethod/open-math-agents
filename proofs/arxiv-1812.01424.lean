import OMAStatements.S_arxiv_1812_01424

namespace OMA.S_arxiv_1812_01424

private theorem step_le (b n r : ℕ) : marked b n r ≤ marked (b+1) n r := by
  change marked b n r ≤ ∑ d ∈ Finset.range (n/(b+1)+1), ∑ j ∈ Finset.range (r+1),
    (2*r).choose (2*j) * factor d j * marked b (n-(b+1)*d) (r-j)
  have h₁ := Finset.single_le_sum
    (f := fun j => (2*r).choose (2*j) * factor 0 j * marked b (n-(b+1)*0) (r-j))
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ r))
  have h₂ := Finset.single_le_sum
    (f := fun d => ∑ j ∈ Finset.range (r+1),
      (2*r).choose (2*j) * factor d j * marked b (n-(b+1)*d) (r-j))
    (fun d _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ (n/(b+1))))
  simpa [factor] using h₁.trans h₂

private theorem mono_bound (n r : ℕ) : Monotone (fun b => marked b n r) :=
  monotone_nat_of_le_succ (fun b => step_le b n r)

private theorem factor_pos (n r : ℕ) (hn : 0 < n) (hr : 0 < r) : 0 < factor n r := by
  unfold factor
  rw [if_neg (Nat.ne_of_gt hn)]
  apply Finset.sum_pos'
  · intro; intros; omega
  refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
  apply Finset.sum_pos'
  · intro; intros; omega
  refine ⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, ?_⟩
  simp

private theorem one_pos (n r : ℕ) (hn : 0 < n) (hr : 0 < r) : 0 < marked 1 n r := by
  change 0 < ∑ d ∈ Finset.range (n/1+1), ∑ j ∈ Finset.range (r+1),
    (2*r).choose (2*j) * factor d j * marked 0 (n-1*d) (r-j)
  apply Finset.sum_pos'
  · intro; intros; omega
  refine ⟨n, by simp, ?_⟩
  apply Finset.sum_pos'
  · intro; intros; omega
  refine ⟨r, by simp, ?_⟩
  simpa [marked] using factor_pos n r hn hr

end OMA.S_arxiv_1812_01424

open OMA.S_arxiv_1812_01424

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_01424.main := by
  intro N k n hN _ hk hn
  unfold rankMoment crankMoment
  apply Finset.sum_lt_sum
  · intro p _
    split_ifs
    · apply mono_bound
      simpa [durfee] using (Finset.card_filter_le Finset.univ (fun i : Fin N =>
        i.val+1 ≤ ∑ j : Fin N, if i ≤ j then (p j).val else 0))
    · exact le_rfl
  · let p : Multiplicities N n := fun _ => 0
    refine ⟨p, Finset.mem_univ _, ?_⟩
    have hw : weight p = 0 := by simp [weight, p]
    have hd : durfee p = 0 := by simp [durfee, p]
    simp only [hw, hd, Nat.zero_le, if_true, Nat.sub_zero]
    have hz : marked 0 n (k/2) = 0 := by simp [marked, Nat.ne_of_gt hn]
    rw [hz]
    exact (one_pos n (k/2) hn (by omega)).trans_le (mono_bound n (k/2) hN)
