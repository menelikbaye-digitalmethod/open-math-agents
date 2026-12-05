import OMAStatements.S_arxiv_2312_17054

/-!
Disproof of arxiv-2312.17054 as formalized. The statement does not bound the length of the
partitions. Take d = 3, k = 4, m = 17 and three copies of the partition 1^17: then a = 17 and
b = 0, so the interval [-b, k^(d-1) - a] = [0, -1] is empty, and UnimodalOn on an empty interval
is false. This does not touch the paper's Conjecture 1.2; adding the hypothesis
(parts i).length <= k^(d-1) would repair the formal statement.
-/

theorem OMA.rep17_ok : (List.replicate 17 1).sum = 17 ∧ (List.replicate 17 1).Pairwise (· ≥ ·) ∧
    ∀ r ∈ List.replicate 17 1, 0 < r ∧ r ≤ 4 :=
  ⟨by decide, by decide, by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_17054.main) := by
  intro h
  have H := h 3 4 17 (fun _ => List.replicate 17 1) le_rfl ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num)
    (fun _ => OMA.rep17_ok)
  simp only [OMA.S_arxiv_2312_17054.UnimodalOn] at H
  obtain ⟨t, h1, h2, -, -⟩ := H
  have key : ∀ A B : ℕ, 17 ≤ A → B = 0 → -(B : ℤ) ≤ t →
      t ≤ ((4 ^ (3 - 1) : ℕ) : ℤ) - (A : ℤ) → False := by
    intro A B hA hB hB1 hA2
    subst hB
    norm_num at hB1 hA2
    omega
  refine key _ _ ?_ ?_ h1 h2
  · exact Finset.le_sup_of_le (Finset.mem_univ (0 : Fin 3)) (by decide)
  · exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans (by decide))
