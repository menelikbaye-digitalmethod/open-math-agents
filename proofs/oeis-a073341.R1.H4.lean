import OMAReductions.R_oeis_a073341_R1

open OMA.S_oeis_a073341 OMA.R_oeis_a073341_R1

lemma half_reaches_integer (b : ℕ) (hb : 0 < b) (a : ℕ) (ha : a % 2 = 1) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] (((2 * (a * b + 1) : ℕ) : ℚ) / 4) = (m : ℚ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases he : b % 2 = 0
    · let d := b / 2
      have hd : b = 2 * d := by dsimp [d]; omega
      have hdlt : d < b := by dsimp [d]; omega
      have hdpos : 0 < d := by omega
      let c := a * (2 * (a * d) + 3)
      have hc : c % 2 = 1 := by simp [c, Nat.mul_mod, Nat.add_mod, ha]
      obtain ⟨k, m, hm⟩ := ih d hdlt hdpos c hc
      have hN : 2 * (a * b + 1) = 4 * (a * d) + 2 := by rw [hd]; ring
      have hdiv : 2 * (a * b + 1) / 4 = a * d := by omega
      have hnext : 2 * (a * b + 1) * (a * d + 1) = 2 * (c * d + 1) := by
        rw [hd]; dsimp [c]; ring
      refine ⟨k + 1, m, ?_⟩
      rw [Function.iterate_succ_apply, step_quarter _ (by omega), hdiv, hnext]
      exact hm
    · have ho : b % 2 = 1 := by omega
      have hp : a * b % 2 = 1 := by rw [Nat.mul_mod, ha, ho]
      exact ⟨0, int_quarter _ (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a073341_R1.H4 := by
  intro n hn hr
  let N := 2 * n + 1
  let q := (N / 4 + 1) / 2
  have hq : N / 4 + 1 = 2 * q := by dsimp [N, q]; omega
  have hqpos : 1 ≤ q := by omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hh : 2 ≤ N * q := by simpa using Nat.mul_le_mul hN hqpos
  obtain ⟨k, m, hm⟩ := half_reaches_integer (N * q - 1) (by omega) 1 rfl
  have hnum : N * (N / 4 + 1) = 2 * (1 * (N * q - 1) + 1) := by
    rw [hq, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ N * q)]
    ring
  have hx : (2 * (n : ℚ) + 1) / 4 = (N : ℚ) / 4 := by simp [N]
  refine ⟨k + 1, m, ?_⟩
  rw [Function.iterate_succ_apply, hx, step_quarter _ (by dsimp [N]; omega), hnum]
  exact hm
