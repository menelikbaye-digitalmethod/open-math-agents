import OMAStatements.S_mse_1737737

open OMA.S_mse_1737737

private theorem count (a m : ℕ) : (pairs a m).length = (m+1)/2 := by
  induction m using Nat.twoStepInduction generalizing a with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    simp only [pairs, List.length_cons]
    rw [ih]
    omega

private theorem value {K : Type} [Field K] (b : ℕ → K) (a m : ℕ) :
    eval b (pairs a m) = ∑ j ∈ Finset.range m,
      (weight (a + (m-1-j)) : K) * (b (a+j) * b (a+(m-1-j))) := by
  induction m using Nat.twoStepInduction generalizing a with
  | zero => simp [pairs, eval]
  | one => simp [pairs, eval]
  | more n ih _ =>
    change ((weight a + weight (a+n+1) : ℕ) : K) * (b a * b (a+n+1)) +
        eval b (pairs (a+1) n) = _
    rw [ih, Finset.sum_range_succ (n := n+1), Finset.sum_range_succ' (n := n)]
    have hmid :
        (∑ j ∈ Finset.range n, (weight (a+1+(n-1-j)):K) *
          (b (a+1+j) * b (a+1+(n-1-j)))) =
        ∑ j ∈ Finset.range n, (weight (a+(n+2-1-(j+1))):K) *
          (b (a+(j+1)) * b (a+(n+2-1-(j+1)))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [show a+1+(n-1-j) = a+(n+2-1-(j+1)) by omega,
        show a+1+j = a+(j+1) by omega]
    rw [hmid]
    rw [show n+2-1-(n+1) = 0 by omega, show n+2-1-0 = n+1 by omega]
    simp only [Nat.cast_add, Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, Nat.add_zero,
      Nat.add_assoc]
    ring

theorem OMA.solution : type_of% @OMA.S_mse_1737737.main := by
  intro K _ _ P _ b hb n hn
  have ve := value b 1 (n+1)
  rw [Finset.sum_range_succ] at ve
  have e : eval b (pairs 1 (n+1)) =
      ∑ j ∈ Finset.range n, (((n-j+1)*(n-j):ℕ):K) *
        (b (j+1) * b (n-j+1)) := by
    rw [ve]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero, weight]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm 1 (n-j), Nat.add_comm 1 j, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, hb n hn]
  · rw [count]; omega
  · rw [count]; omega
