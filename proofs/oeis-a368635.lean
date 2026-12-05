import OMAStatements.S_oeis_a368635

open OMA.S_oeis_a368635

private lemma sq_mod (a : Nat → Int) : ∀ n s : Nat,
    squareCoeff a s n % 2 = if n % 2 = 0 then a (s + n / 2) % 2 else 0
  | 0, s => by
    have h : squareCoeff a s 0 = a s * a s := by simp [squareCoeff, List.range_succ]
    rw [h, Int.mul_emod]
    rcases (by omega : a s % 2 = 0 ∨ a s % 2 = 1) with h | h <;> simp [h]
  | 1, s => by
    have h : squareCoeff a s 1 = a s * a (s + 1) + a (s + 1) * a s := by
      simp [squareCoeff, List.range_succ]
    rw [h, Int.mul_comm (a (s + 1)) (a s)]; omega
  | n + 2, s => by
    have hpeel : squareCoeff a s (n + 2) =
        2 * (a s * a (s + (n + 2))) + squareCoeff a (s + 1) n := by
      unfold squareCoeff
      rw [List.range_succ, List.map_append, List.sum_append_int, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
        List.map_nil, List.sum_nil, Int.add_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_self]
      have hmid : ((List.range (n + 1)).map fun i =>
          a (s + (i + 1)) * a (s + (n + 2 - (i + 1)))).sum =
          ((List.range (n + 1)).map fun i =>
          a (s + 1 + i) * a (s + 1 + (n - i))).sum := by
        congr 1; apply List.map_congr_left; intro i hi
        have := List.mem_range.mp hi; congr 2 <;> omega
      rw [hmid, Int.mul_comm (a (s + (n + 2))) (a s)]; omega
    rw [hpeel, show (2 * (a s * a (s + (n + 2))) + squareCoeff a (s + 1) n) % 2 =
        squareCoeff a (s + 1) n % 2 by omega, sq_mod a n (s + 1),
      show (n + 2) % 2 = n % 2 by omega, show s + 1 + n / 2 = s + (n + 2) / 2 by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a368635.main := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by rw [coeff]; decide⟩
    | succ j =>
      have hmod : coeff (j + 1) % 2 =
          if j % 2 = 0 then coeff (j / 2) % 2 else 0 := by
        have h1 : coeff (j + 1) % 2 =
            squareCoeff (fun i => if _h : i ≤ j then coeff i else 0) 0 j % 2 := by
          rw [coeff, next]; omega
        rw [h1, sq_mod]
        split <;> simp [Nat.div_le_self]
      rw [hmod]
      split
      · rw [ih (j / 2) (by omega)]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
        · rintro ⟨_ | k, hk⟩
          · omega
          · exact ⟨k, by rw [Nat.pow_succ] at hk; omega⟩
      · constructor
        · intro h; omega
        · rintro ⟨_ | k, hk⟩
          · omega
          · rw [Nat.pow_succ] at hk; omega
