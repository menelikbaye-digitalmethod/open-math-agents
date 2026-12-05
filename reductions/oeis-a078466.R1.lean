import OMAStatements.S_oeis_a078466

namespace OMA.R_oeis_a078466_R1

open OMA.S_oeis_a078466

/-- Boundedness of each orbit starting from the prescribed seed. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ i : ℕ, x n (i + 1) ≤ B

/-- A cycle with coprime coordinates visits one of the two entry pairs. -/
def H2 : Prop :=
  ∀ y : ℕ → ℕ,
    (∀ i, y (i + 2) = step (y i) (y (i + 1))) →
    Nat.Coprime (y 0) (y 1) →
    (∃ p : ℕ, 0 < p ∧ y p = y 0 ∧ y (p + 1) = y 1) →
    ∃ l : ℕ, y l = 1 ∧ (y (l + 1) = 1 ∨ y (l + 1) = 2)

lemma step_coprime {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime b (step a b) := by
  unfold step
  split_ifs with hpar
  · exact Nat.coprime_add_self_right.mpr h.symm
  · rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]
      apply Nat.Coprime.of_dvd_right (b₂ := b - a)
      · exact ⟨2, by omega⟩
      · exact (Nat.coprime_self_sub_right hab).mpr h.symm
    · rw [max_eq_left hba, min_eq_right hba]
      apply Nat.Coprime.of_dvd_right (b₂ := a - b)
      · exact ⟨2, by omega⟩
      · exact (Nat.coprime_sub_self_right hba).mpr h.symm

lemma x_coprime (n i : ℕ) : Nat.Coprime (x n (i + 1)) (x n (i + 2)) := by
  induction i with
  | zero => exact Nat.coprime_one_left n
  | succ i hi => exact step_coprime hi

lemma tail_of_recurrence {n K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℕ)
    (h0 : x n K = a 0) (h1 : x n (K+1) = a 1)
    (ha : ∀ j, step (a j) (a (j+1)) = a (j+2)) :
    ∀ j, x n (K+j) = a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more j h0' h1' =>
    rw [show k.succ + (j+2) = (k+j)+3 by omega, x]
    rw [show k+j+1 = k.succ+j by omega, show k+j+2 = k.succ+(j+1) by omega]
    exact (congrArg₂ step h0' h1').trans (ha j)

lemma tail_of_one_one {n K : ℕ} (hK : 1 ≤ K) (h0 : x n K = 1) (h1 : x n (K+1) = 1) :
    ∀ j, x n (K+j) = [1, 1, 0].getD (j%3) 0 := by
  apply tail_of_recurrence hK (fun j ↦ [1, 1, 0].getD (j%3) 0) h0 h1
  intro j
  rw [show (j+1)%3 = (j%3+1)%3 by omega, show (j+2)%3 = (j%3+2)%3 by omega]
  have h : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

lemma tail_of_one_two {n K : ℕ} (hK : 1 ≤ K) (h0 : x n K = 1) (h1 : x n (K+1) = 2) :
    ∀ j, x n (K+j) = [1, 2, 3, 5].getD (j%4) 0 := by
  apply tail_of_recurrence hK (fun j ↦ [1, 2, 3, 5].getD (j%4) 0) h0 h1
  intro j
  rw [show (j+1)%4 = (j%4+1)%4 by omega, show (j+2)%4 = (j%4+2)%4 by omega]
  have h : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078466.main := by
  intro bounded cycles n hn
  obtain ⟨B, hB⟩ := bounded n hn
  let f : ℕ → Fin (B + 1) × Fin (B + 1) := fun i =>
    (⟨x n (i + 1), Nat.lt_succ_of_le (hB i)⟩,
     ⟨x n (i + 2), Nat.lt_succ_of_le (hB (i + 1))⟩)
  obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := f) (fun _ => Set.mem_univ _)
  have ha : x n (i + 1) = x n (j + 1) := congrArg (fun q => (q.1 : ℕ)) heq
  have hb : x n (i + 2) = x n (j + 2) := congrArg (fun q => (q.2 : ℕ)) heq
  let y := fun t => x n (i + t + 1)
  have hy (t : ℕ) : y (t + 2) = step (y t) (y (t + 1)) := by
    simpa [y, Nat.add_assoc] using (show x n ((i+t)+3) = step (x n ((i+t)+1)) (x n ((i+t)+2)) by rfl)
  have hper : ∃ p : ℕ, 0 < p ∧ y p = y 0 ∧ y (p + 1) = y 1 := by
    refine ⟨j - i, by omega, ?_, ?_⟩
    · simpa [y, Nat.add_sub_of_le hij.le] using ha.symm
    · simpa [y, ← Nat.add_assoc, Nat.add_sub_of_le hij.le] using hb.symm
  obtain ⟨l, hfirst, hsecond⟩ := cycles y hy (x_coprime n i) hper
  refine ⟨i + l + 1, by omega, ?_⟩
  rcases hsecond with hone | htwo
  · exact Or.inl (tail_of_one_one (by omega) hfirst hone)
  · exact Or.inr (tail_of_one_two (by omega) hfirst htwo)

end OMA.R_oeis_a078466_R1
