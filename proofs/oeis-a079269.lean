import OMAStatements.S_oeis_a079269

open OMA.S_oeis_a079269

/-! Writing `iterate n = N / D` in lowest terms, `iterate (n + 1) = N (N + 2 D) / (D (N + D))`, again in
lowest terms; eliminating `D` between two consecutive steps gives the stated recurrence for the numerators. -/

lemma iterate_pos (n : ℕ) : 0 < iterate n := by
  induction n <;> simp only [iterate] <;> positivity

/-- With `q = N / D` in lowest terms, the next iterate is `N (N + 2 D) / (D (N + D))`, again in lowest terms. -/
lemma iterate_step (n : ℕ) :
    (iterate (n + 1)).num = (iterate n).num * ((iterate n).num + 2 * (iterate n).den) ∧
    ((iterate (n + 1)).den : ℤ) = (iterate n).den * ((iterate n).num + (iterate n).den) := by
  have hp := Rat.num_pos.2 (iterate_pos n)
  set q := iterate n with hq
  have hB : (0 : ℤ) < q.den * (q.num + q.den) := by positivity
  obtain ⟨u, v, h⟩ := Rat.isCoprime_num_den q
  have hco : IsCoprime (q.num * (q.num + 2 * q.den)) (q.den * (q.num + q.den)) :=
    .mul_left (.mul_right ⟨u, v, h⟩ ⟨u - v, v, by linear_combination h⟩)
      (.mul_right ⟨u, v - 2 * u, by linear_combination h⟩ ⟨v - u, 2 * u - v, by linear_combination h⟩)
  replace hco := Int.isCoprime_iff_gcd_eq_one.1 hco
  rw [iterate, ← hq, show q + 1 / (1 + 1 / q) = ((q.num * (q.num + 2 * q.den) : ℤ) : ℚ) / ((q.den * (q.num + q.den) : ℤ) : ℚ) by
    push_cast; conv_lhs => rw [← Rat.num_div_den q]
    field_simp; ring]
  exact ⟨Rat.num_div_eq_of_coprime hB hco, Rat.den_div_eq_of_coprime hB hco⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a079269.main := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  have hp : (0 : ℚ) < (iterate k).num := by exact_mod_cast Rat.num_pos.2 (iterate_pos k)
  simp only [a, Nat.add_sub_cancel, (iterate_step (k + 1)).1, (iterate_step k).1, (iterate_step k).2]
  push_cast
  field_simp
  ring
