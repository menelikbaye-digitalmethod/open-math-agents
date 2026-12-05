import OMAStatements.S_oeis_a387184

open OMA.S_oeis_a387184

private theorem factorialStep {n : ℕ} (h : 0 < n) :
    n.factorial = n * (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ n => simpa using Nat.factorial_succ n

private theorem containsMultiple (n m : ℕ) (hn : 1 < n) (hm : 1 < m) :
    contains (n ^ 2 * m) := by
  let d := n ^ 2 * m
  have hd : m + 1 < d := by
    have hn' : 4 ≤ n ^ 2 := by nlinarith
    unfold d
    nlinarith [Nat.mul_le_mul_right m hn']
  change contains d
  refine ⟨m - 1, m, d - 1, n * m * (m - 1).factorial * (d - 1).factorial,
    by omega, by omega, by omega, by omega, ?_⟩
  rw [factorialStep (by omega : 0 < m), factorialStep (by omega : 0 < d)]
  unfold d
  ring

private theorem containsPrimeSquare (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) :
    contains (p ^ 2) := by
  have hp' : 3 ≤ p := by
    obtain ⟨k, hk⟩ := ho
    have := hp.two_le
    omega
  have hsq : 5 < p ^ 2 := by nlinarith
  refine ⟨3, 4, p ^ 2 - 1, 12 * p * (p ^ 2 - 1).factorial,
    by decide, by decide, by omega, by omega, ?_⟩
  rw [factorialStep (by omega : 0 < p ^ 2)]
  change 6 * 24 * (p ^ 2 - 1).factorial *
    (p ^ 2 * (p ^ 2 - 1).factorial) = _
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a387184.main := by
  refine ⟨containsMultiple, containsPrimeSquare, ?_, ?_⟩
  · intro d hd hsf hne
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push_neg at hsf
    obtain ⟨p, hp, m, rfl⟩ := hsf
    by_cases hm : 1 < m
    · simpa only [pow_two] using containsMultiple p m hp.one_lt hm
    · have hmp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
      have he : m = 1 := by omega
      subst m
      simp only [mul_one] at hne ⊢
      have hp2 : p ≠ 2 := by rintro rfl; exact hne rfl
      simpa only [pow_two] using containsPrimeSquare p hp (hp.odd_of_ne_two hp2)
  · rintro ⟨a, b, c, z, ha, hab, hbc, hc, he⟩
    have e1 : a = 1 := by omega
    have e2 : b = 2 := by omega
    have e3 : c = 3 := by omega
    subst a b c
    change 288 = z ^ 2 at he
    have hz : z ≤ 16 ∨ 17 ≤ z := by omega
    rcases hz with hz | hz <;> nlinarith
