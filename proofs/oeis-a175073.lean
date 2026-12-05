import OMAStatements.S_oeis_a175073

open OMA.S_oeis_a175073

private lemma step_bounds (n : ℕ) (hn : 3 ≤ n) : 0 < step n ∧ step n < n := by
  have hn2 : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hhalf, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hn2
  have hple : p ≤ n := by omega
  have hplt : p < n := by
    by_contra h
    have he : p = n := by omega
    subst p
    have hn_even : Even n := by
      rw [Nat.even_iff]
      omega
    have : n = 2 := (Nat.Prime.even_iff hp).mp hn_even
    omega
  have hg : p ≤ prevPrime n := Nat.le_findGreatest (by omega) hp
  have hgl : prevPrime n < n := by
    have hgmax := Nat.findGreatest_le (P := Nat.Prime) (n - 1)
    change Nat.findGreatest Nat.Prime (n - 1) < n
    omega
  have hhigh : n < 2 * prevPrime n := by omega
  have hmod : n % prevPrime n = n - prevPrime n := by
    have e : n = (n - prevPrime n) + prevPrime n := by omega
    calc
      n % prevPrime n = ((n - prevPrime n) + prevPrime n) % prevPrime n := congrArg (fun x => x % prevPrime n) e
      _ = n - prevPrime n := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  simp only [step, if_pos hn, hmod]
  omega

private lemma reaches (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, step^[k] n = 1 ∨ step^[k] n = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> exact ⟨0, by simp⟩
    · have hb := step_bounds n (by omega)
      obtain ⟨k, hk⟩ := ih (step n) hb.2 hb.1
      refine ⟨k + 1, ?_⟩
      simpa only [Function.iterate_succ_apply] using hk

theorem OMA.solution : type_of% @OMA.S_oeis_a175073.main := by
  intro q hq
  exact reaches q hq.pos