import OMAStatements.S_oeis_a361460

/-!
# Reduction of A361460 (the step ratio, and prime `n + 1`)

For `n ≥ 1`, `x(n+1) = x(n) + lcm(x(n), n+1) = x(n) (1 + c)` with
`c = (n+1)/gcd(x(n), n+1)`, so `b(n) = c`, and `a(n) = 1` exactly when `c = 1`. Hence
`a(n) = 1` gives `b(n) = 1`, which is not prime. For the converse it suffices that `b(n)` is
`1` or a prime; when `n + 1` is prime the gcd is `1` or `n + 1`, so `c` is `n + 1` or `1`.
What is left is composite `n + 1`, split by the parity of `n`.
-/

namespace OMA.R_oeis_a361460_R1

open OMA.S_oeis_a361460

/-- Composite `n + 1` with `n` even: `b(n)` is `1` or prime. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ (n + 1).Prime → Even n → b n = 1 ∨ (b n).Prime

/-- Composite `n + 1` with `n` odd: `b(n)` is `1` or prime. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ (n + 1).Prime → Odd n → b n = 1 ∨ (b n).Prime

theorem y_pos (k : ℕ) : 0 < y k := by
  induction k with
  | zero => simp [y]
  | succ k ih => simp only [y]; omega

theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = x n * (1 + (n + 1) / Nat.gcd (x n) (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [x, Nat.add_sub_cancel]
  show y (m + 1) = _
  simp only [y]
  rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

theorem b_eq (n : ℕ) (hn : 1 ≤ n) : b n = (n + 1) / Nat.gcd (x n) (n + 1) := by
  unfold b
  have hx : 0 < x n := y_pos _
  rw [x_succ n hn, Nat.mul_div_cancel_left _ hx, Nat.add_sub_cancel_left]

theorem a_iff (n : ℕ) (hn : 1 ≤ n) : a n = 1 ↔ b n = 1 := by
  have hx : 0 < x n := y_pos _
  unfold a
  rw [b_eq n hn, x_succ n hn]
  constructor
  · intro h
    split_ifs at h with h1
    · have : x n * (1 + (n + 1) / Nat.gcd (x n) (n + 1)) = x n * 2 := by rw [h1]; ring
      have := Nat.eq_of_mul_eq_mul_left hx this
      omega
  · intro h
    rw [if_pos (by rw [h]; ring)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361460.main := by
  intro h1 h2 n hn
  rw [a_iff n hn]
  constructor
  · intro h; rw [h]; exact Nat.not_prime_one
  · intro hnp
    have hor : b n = 1 ∨ (b n).Prime := by
      by_cases hp : (n + 1).Prime
      · rw [b_eq n hn]
        rcases Nat.coprime_or_dvd_of_prime hp (x n) with hc | hd
        · right
          rw [Nat.gcd_comm, hc, Nat.div_one]
          exact hp
        · left
          rw [Nat.gcd_eq_right hd, Nat.div_self (by omega)]
      · rcases Nat.even_or_odd n with he | ho
        · exact h1 n hn hp he
        · exact h2 n hn hp ho
    rcases hor with h | h
    · exact h
    · exact absurd h hnp

end OMA.R_oeis_a361460_R1
