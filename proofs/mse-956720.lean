import OMAStatements.S_mse_956720
import Mathlib

-- Problem: mse-956720, the decimal digit sum of 2^m tends to infinity.
-- Credit: @ivillar
--
-- Elementary argument. Write g(N) for the decimal digit sum; g(N) = g(N mod 10^k) + g(N / 10^k).
-- If b ≤ m then 2^b divides 2^m mod 10^b, which is nonzero (5 does not divide 2^m), so
-- 2^m mod 10^b ≥ 2^b. With b = 4^(i+1) this gives 2^m mod 10^(4^(i+1)) ≥ 16^(4^i) ≥ 10^(4^i),
-- so the window of digit positions [4^i, 4^(i+1)) contains a nonzero digit. Hence
-- g(2^m) ≥ r + 1 as soon as m ≥ 4^r, and {m | g(2^m) ≤ n} ⊆ [0, 4^n).

namespace MSE956720

/-- Decimal digit sum. -/
def g (N : ℕ) : ℕ := (Nat.digits 10 N).sum

lemma g_step (N : ℕ) : g N = N % 10 + g (N / 10) := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp [g]
  · unfold g
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma g_split (k : ℕ) : ∀ N, g N = g (N % 10 ^ k) + g (N / 10 ^ k) := by
  induction k with
  | zero => intro N; simp [g, Nat.mod_one]
  | succ k ih =>
    intro N
    rw [g_step N, ih (N / 10), g_step (N % 10 ^ (k + 1))]
    have h1 : N % 10 ^ (k + 1) % 10 = N % 10 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have h2 : N % 10 ^ (k + 1) / 10 = N / 10 % 10 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : N / 10 / 10 ^ k = N / 10 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [h1, h2, h3]
    ring

lemma g_pos (x : ℕ) (hx : 0 < x) : 1 ≤ g x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [g_step]
    by_cases h : x % 10 = 0
    · have hx10 : 0 < x / 10 := by omega
      have := ih (x / 10) (by omega) hx10
      omega
    · omega

lemma window (N a b : ℕ) (hab : a ≤ b) (h : 10 ^ a ≤ N % 10 ^ b) :
    g (N % 10 ^ a) + 1 ≤ g (N % 10 ^ b) := by
  have hs := g_split a (N % 10 ^ b)
  have e : N % 10 ^ b % 10 ^ a = N % 10 ^ a := Nat.mod_mod_of_dvd N (pow_dvd_pow 10 hab)
  rw [e] at hs
  have : 1 ≤ g (N % 10 ^ b / 10 ^ a) := g_pos _ (Nat.div_pos h (by positivity))
  omega

lemma low (m b : ℕ) (hb : 1 ≤ b) (hmb : b ≤ m) : 2 ^ b ≤ 2 ^ m % 10 ^ b := by
  have hdvd : 2 ^ b ∣ 2 ^ m % 10 ^ b := by
    have h1 : 2 ^ b ∣ 2 ^ m := pow_dvd_pow 2 hmb
    have h2 : 2 ^ b ∣ 10 ^ b := pow_dvd_pow_of_dvd (by norm_num) b
    exact (Nat.dvd_mod_iff h2).mpr h1
  have hne : 2 ^ m % 10 ^ b ≠ 0 := by
    intro h0
    have h5 : 5 ∣ 2 ^ m := by
      have : 10 ^ b ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero h0
      exact dvd_trans (dvd_pow (by norm_num : 5 ∣ 10) (by omega)) this
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
    norm_num at this
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd

lemma chain (m : ℕ) : ∀ r, 4 ^ r ≤ m → r + 1 ≤ g (2 ^ m % 10 ^ (4 ^ r)) := by
  intro r
  induction r with
  | zero =>
    intro h
    have hm : 1 ≤ m := by simpa using h
    have := low m 1 le_rfl hm
    have := g_pos (2 ^ m % 10 ^ (4 ^ 0)) (by simp only [pow_zero, pow_one] at this ⊢; omega)
    omega
  | succ r ih =>
    intro h
    have hle : 4 ^ r ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
    have h4 : 4 ^ r ≤ m := le_trans hle h
    have hih := ih h4
    have hl := low m (4 ^ (r + 1)) (Nat.one_le_pow _ _ (by norm_num)) h
    have hw := window (2 ^ m) (4 ^ r) (4 ^ (r + 1)) hle (by
      calc 10 ^ (4 ^ r) ≤ 16 ^ (4 ^ r) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (4 ^ (r + 1)) := by rw [pow_succ', pow_mul]; norm_num
        _ ≤ 2 ^ m % 10 ^ (4 ^ (r + 1)) := hl)
    omega

end MSE956720

theorem OMA.solution : type_of% @OMA.S_mse_956720.main := by
  rintro ⟨n, hinf⟩
  apply hinf
  apply (Set.finite_lt_nat (4 ^ n)).subset
  rintro m ⟨_, hm⟩
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_lt] at hlt
  have h1 := MSE956720.chain m n hlt
  have h2 := MSE956720.g_split (4 ^ n) (2 ^ m)
  have h3 : MSE956720.g (2 ^ m) ≤ n := hm
  omega
