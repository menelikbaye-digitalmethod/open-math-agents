import OMAStatements.S_oeis_a224342

open OMA.S_oeis_a224342
open scoped Classical

private def parts : Finset ℕ := {1,2,4,7,13,25}

private def tally : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1), if i.val+1 ∈ parts then tally (n-i.val) else 0
termination_by n => n
decreasing_by omega

private theorem count_step (s : Set ℕ) (h1 : 1 ∈ s) (n : ℕ) :
    count s n ≤ count s (n+1) := by
  rw [count]
  have h := Finset.single_le_sum
    (f := fun i : Fin (n+1) => if i.val+1 ∈ s then count s (n-i.val) else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n+1)))
  simpa only [Fin.val_zero, zero_add, Nat.sub_zero, if_pos h1] using h

private theorem count_agrees (s : Set ℕ) (hm : ∀ v ≤ 16, v ∈ s ↔ v ∈ parts)
    (n : ℕ) (hn : n ≤ 16) : count s n = tally n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [count,tally]
    | succ n =>
      rw [count,tally]
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      simp only [hm (i.val+1) (by omega)]
      split
      · exact ih _ (by omega) (by omega)
      · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224342.main) := by
  rintro ⟨a,b,ha,hb,hab,hba⟩
  have h1 : 1 ∈ Set.range b := ⟨0,hb 0⟩
  have hmono : Monotone a := by
    rw [← hba]
    apply monotone_nat_of_le_succ
    intro i
    exact count_step _ h1 (i+1)
  have ha5 : a 5 = 25 := ha 5
  have hparts (v : ℕ) (hv : v ≤ 16) : v ∈ Set.range a ↔ v ∈ parts := by
    constructor
    · rintro ⟨j,rfl⟩
      have hj : j < 6 := by
        by_contra h
        have hh := hmono (show 5 ≤ j by omega)
        omega
      have checked : ∀ i : Fin 6, tableA i ∈ parts := by decide +kernel
      rw [ha ⟨j,hj⟩]
      exact checked ⟨j,hj⟩
    · intro hh
      have checked : ∀ v : Fin 17, v.val ∈ parts → ∃ j : Fin 6, tableA j = v.val := by
        decide +kernel
      obtain ⟨j,hj⟩ := checked ⟨v,by omega⟩ hh
      exact ⟨j,(ha j).trans hj⟩
  have h15 := congrFun hab 15
  change count (Set.range a) 16 = b 15 at h15
  have hvalue : tally 16 = 5603 := by decide +kernel
  have hb15 : b 15 = 5604 := hb 15
  rw [count_agrees _ hparts 16 (by decide), hvalue, hb15] at h15
  contradiction