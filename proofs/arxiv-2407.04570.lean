import OMAStatements.S_arxiv_2407_04570

open OMA.S_arxiv_2407_04570

/- The exponent 86 is congruent to 5·42 modulo 124, and 42=(5³+1)/3.
Thus replacing equality in exception (ii) by congruence modulo q-1 would
include this example. It concerns the digit conjecture in characteristic 5. -/
private theorem outside : ¬ exception 5 3 86 := by
  rintro (hs | ⟨_, _, i, j, h⟩)
  · exact (by decide : digitSum 5 86 ≠ 2) hs
  · cases j with
    | zero =>
      have hpow : 5^i = 257 := by norm_num at h; omega
      have hi : i ≤ 3 := by
        by_contra! big
        have bound := Nat.pow_le_pow_right (n := 5) (by decide) (show 4 ≤ i by omega)
        omega
      interval_cases i <;> norm_num at hpow
    | succ j =>
      rw [pow_succ] at h
      have hm := congrArg (· % 5) h
      norm_num [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_mod] at hm

private theorem bounded : ∀ e : Fin 125,
    2 * digitSum 5 (star 125 e 86) ≤ 12 + 2 * digitSum 5 e := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_04570.main) := by
  intro claim
  obtain ⟨e, _, hle, h⟩ := claim 5 3 86 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) outside
  change e ≤ 124 at hle
  change 12 + 2 * digitSum 5 e < 2 * digitSum 5 (star 125 e 86) at h
  exact (Nat.not_lt_of_ge (bounded ⟨e, by omega⟩)) h
