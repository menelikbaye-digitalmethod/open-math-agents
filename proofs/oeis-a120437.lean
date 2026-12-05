import OMAStatements.S_oeis_a120437
open OMA.S_oeis_a120437

theorem B (n) : b n = 9 * b (n / 3) + n % 3 := by
  cases n <;> simp [b, Nat.ofDigits, add_comm]

theorem A1 (n) (h : n % 3 ≠ 0) : a n = 1 := by
  rw [a, B n, B (n - 1), show (n - 1) / 3 = n / 3 by omega]; omega

theorem A0 (n) (h : n % 3 = 0) (p : 0 < n) : a n = 9 * a (n / 3) - 2 := by
  unfold a; rw [B n, B (n - 1), show (n - 1) / 3 = n / 3 - 1 by omega]; omega

theorem S (k) : ∀ n, 3 ^ k < n → n < 3 ^ (k + 1) → a n = a (n - 3 ^ k) := by
  induction k <;> intro n h1 h2 <;> by_cases h : n % 3 = 0 <;> try rw [A1, A1] <;> omega
  rename_i ih
  rw [A0 (n - _), A0 n h, ih]; congr 3; all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a120437.main :=
  ⟨A1 1 nofun, fun | 0, h => nomatch h | k + 1, _ => by rw [A0] <;> simp [pow_succ],
    fun | 0, _, h => nomatch h | k + 1, n, _ => S k n⟩
