import OMAStatements.S_arxiv_2011_09593

open OMA.S_arxiv_2011_09593

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09593.main := by
  have hrow : ∀ n i, row (n + 1) i = row n i + row n (i - 1) := by
    intro n i; dsimp [row]; rw [Finset.sum_range_succ']
    have hsplit : (∑ k ∈ Finset.range (n + 1), if ((k + 1 : ℕ) : ZMod 5) = i then ((n + 1).choose (k + 1) : ℤ) else 0) =
        (∑ k ∈ Finset.range (n + 1), if ((k + 1 : ℕ) : ZMod 5) = i then (n.choose (k + 1) : ℤ) else 0) +
        (∑ k ∈ Finset.range (n + 1), if (k : ZMod 5) = i - 1 then (n.choose k : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [show (((k + 1 : ℕ) : ZMod 5) = i) ↔ ((k : ZMod 5) = i - 1) by rw [Nat.cast_add, Nat.cast_one, eq_sub_iff_add_eq]]
      rw [Nat.choose_succ_succ', Nat.cast_add]; split_ifs <;> ring
    have htail : (∑ k ∈ Finset.range (n + 1), if ((k + 1 : ℕ) : ZMod 5) = i then (n.choose (k + 1) : ℤ) else 0) =
        ∑ k ∈ Finset.range n, if ((k + 1 : ℕ) : ZMod 5) = i then (n.choose (k + 1) : ℤ) else 0 := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, ite_self, add_zero]
    have hhead : (∑ j ∈ Finset.range (n + 1), if (j : ZMod 5) = i then (n.choose j : ℤ) else 0) =
        (∑ k ∈ Finset.range n, if ((k + 1 : ℕ) : ZMod 5) = i then (n.choose (k + 1) : ℤ) else 0) +
        (if ((0 : ℕ) : ZMod 5) = i then (n.choose 0 : ℤ) else 0) := Finset.sum_range_succ' _ n
    rw [hsplit, htail, hhead, Nat.choose_zero_right, Nat.choose_zero_right]; ring
  have hcent : ∀ n i, centered (n + 1) i = centered n (i + 3) + centered n (i + 2) := fun n i => by
    dsimp [centered]; rw [hrow,
      show 3 * ((n + 1 : ℕ) : ZMod 5) + i = 3 * (n : ZMod 5) + (i + 3) by push_cast; ring,
      show 3 * (n : ZMod 5) + (i + 3) - 1 = 3 * (n : ZMod 5) + (i + 2) by ring]
  intro n; induction n with | zero => decide | succ n ih =>
    dsimp only at ih ⊢; rcases ih with ⟨h14, h23, h01, h12⟩
    have c0 : centered (n + 2) 0 = centered (n + 1) 3 + centered (n + 1) 2 := by rw [hcent, show (0 : ZMod 5) + 3 = 3 by decide, show (0 : ZMod 5) + 2 = 2 by decide]
    have c1 : centered (n + 2) 1 = centered (n + 1) 4 + centered (n + 1) 3 := by rw [hcent, show (1 : ZMod 5) + 3 = 4 by decide, show (1 : ZMod 5) + 2 = 3 by decide]
    have c2 : centered (n + 2) 2 = centered (n + 1) 0 + centered (n + 1) 4 := by rw [hcent, show (2 : ZMod 5) + 3 = 0 by decide, show (2 : ZMod 5) + 2 = 4 by decide]
    have c3 : centered (n + 2) 3 = centered (n + 1) 1 + centered (n + 1) 0 := by rw [hcent, show (3 : ZMod 5) + 3 = 1 by decide, show (3 : ZMod 5) + 2 = 0 by decide]
    have c4 : centered (n + 2) 4 = centered (n + 1) 2 + centered (n + 1) 1 := by rw [hcent, show (4 : ZMod 5) + 3 = 2 by decide, show (4 : ZMod 5) + 2 = 1 by decide]
    have hp : (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) := by rw [pow_succ]; ring
    have hfib : ((n + 2).fib : ℤ) = (n.fib : ℤ) + ((n + 1).fib : ℤ) := by rw [Nat.fib_add_two, Nat.cast_add]
    exact ⟨by linarith, by linarith, by rw [c0, c1, hp, neg_mul]; linarith, by rw [c1, c2, hfib, hp, neg_mul, mul_add]; linarith⟩
