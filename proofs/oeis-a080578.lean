import OMAStatements.S_oeis_a080578

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open Nat OMA.S_oeis_a080578 in
theorem OMA.solution : type_of% @OMA.S_oeis_a080578.main := by
  classical
  set N := NotGen
  have e j : b (2*j+1+1) = b (j+1) + (2*j+1+1) ∧ b (2*j+1) = b j + (2*j+1) := by
    constructor <;> rw [b.eq_2] <;> congr 2 <;> omega
  have B : ∀ j, b (2*j) = b j + 2*j := fun | 0 => rfl | j+1 => (e j).1
  have S n : b n < b (n+1) := by
    induction n using Nat.strong_induction_on with | _ n i =>
    obtain ⟨j, rfl | rfl⟩ := n.even_or_odd' <;> have := e j <;> have := B j <;> have := i j <;> omega
  have F j : b (2*j) = b j + 2*j ∧ b (2*j+1) = b (2*j) + 1 ∧ b (2*j) + 3 ≤ b (2*j+1+1) := by
    have := e j; have := B j; have := S j; omega
  have M := strictMono_nat_of_lt_succ S
  have W m x (h : b m < x) (g : x < b (m+1)) : N x := fun n e => by
    have := M.lt_iff_lt (a := m) (b := n); have := M.lt_iff_lt (a := n) (b := m+1); omega
  have G m : ¬N (b m) := fun h => h m rfl
  have C m : count N (b m) + m = b m := by
    induction m with
    | zero => simp [b]
    | succ m ih =>
      have q : ∀ y, b m < y → y ≤ b (m+1) → count N y + (m+1) = y := by
        intro y; induction y with
        | zero => omega
        | succ y i =>
          intro h g; rw [count_succ]
          obtain h | h := Nat.lt_succ_iff_lt_or_eq.1 h
          · rw [if_pos (W m y h g)]; have := i h; omega
          · subst h; rw [if_neg (G m)]; omega
      exact q _ (S m) le_rfl
  have Q j : N (b (2*j)+1+1) := by have := F j; exact W (2*j+1) _ (by omega) (by omega)
  have I : (Set.ofPred N).Infinite :=
    Set.infinite_of_forall_exists_gt fun a => ⟨_, Q a, by have := F a; omega⟩
  have L j : nth N (b j) = b (2*j) + 2 := by
    have q := nth_count (Q j)
    have := F j; have := C (2*j)
    rwa [count_succ, count_succ, if_neg (G _), if_neg fun h : N (b (2*j)+1) => h _ (F j).2.1,
      show count N (b (2*j)) = b j by omega] at q
  have c0 : nth N 0 = 2 := by simpa [b] using L 0
  have R k : nth N (k+1) = nth N k + if N (k+1) then 1 else 3 := by
    have u := nth_mem_of_infinite I k
    have v := count_nth_of_infinite I k
    generalize nth N k = x at *
    have c : count N (x+1) = k+1 := by rw [count_succ, if_pos u, v]
    by_cases A : ∃ m, b m = x+1
    · obtain ⟨m, w⟩ := A
      obtain ⟨j, rfl | rfl⟩ := m.even_or_odd' <;> have := F j
      · have d := C (2*j); rw [w] at d
        rw [if_neg fun h : N (k+1) => h j (by omega), ← show b j = k+1 by omega, L j]; omega
      · cases u (2*j) (by omega)
    · have n : N (x+1) := fun m h => A ⟨m, h⟩
      have t : N (k+1) := fun j _ => A ⟨2*j, by
        have := F j; have := C (2*j); have := count_strict_mono n (n := b (2*j))
        have := fun h : b (2*j) ≤ x => count_monotone (p := N) h; omega⟩
      rw [if_pos t, ← c, nth_count n]
  have H i : i + 2 ≤ nth N i := by
    induction i with
    | zero => simp [c0]
    | succ i h => have := R i; split_ifs at this <;> omega
  have T k : terms (k+1) = 1 :: (List.range (k+1)).map (nth N · + 2) ∧
      (terms (k+1)).getLast?.getD 0 = nth N k + 2 := by
    induction k with
    | zero => rw [terms]; simp [terms, c0]
    | succ k i =>
      have m : k+1+2 ∈ terms (k+1) ↔ N (k+1) := by
        rw [i.1]; simp only [List.mem_cons, List.mem_map, List.mem_range]
        exact ⟨fun h => by
          obtain h | ⟨i, _, h⟩ := h
          · omega
          · exact (show nth N i = k+1 by omega) ▸ nth_mem_of_infinite I i,
          fun h => .inr ⟨count N (k+1), by
            have := nth_count h; have := H (count N (k+1)); omega, by rw [nth_count h]⟩⟩
      rw [terms, i.2]; simp only [m]
      exact ⟨by simp [i.1, List.range_succ, R k, add_right_comm], by simp [R k, add_right_comm]⟩
  intro n _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ‹_›
  exact (T k).2
