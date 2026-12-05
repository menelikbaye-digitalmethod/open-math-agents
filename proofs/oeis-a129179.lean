import OMAStatements.S_oeis_a129179

/-! Proof of Kurkov's conjecture for A129179.
The induction below distributes and exchanges the two finite sums directly, avoiding
separate termwise transport identities. The key identity is
R(n, q+2) = Sum_{m=0..n} z^(2m) R(m,q) R(n-m,0): the summation bound of R(n+1,q+2) is that of
R(n+1,q) plus two, the first two terms give R(n+1,0), and the rest shift by z^2 (induction on n).
With R(n,1) = R(n,2) this turns R(n+1,0) = R(n,0) + z R(n,1) into the g.f. recurrence
g(n+1) = g(n) + z Sum_i z^(2i) g(i) g(n-i). -/

namespace OMA.S_oeis_a129179

open Polynomial

open Finset

lemma key : ∀ n q : ℕ,
    R n (q + 2) = ∑ m ∈ range (n + 1), X ^ (2 * m) * R m q * R (n - m) 0 := by
  intro n
  induction n with
  | zero => intro q; simp [R]
  | succ n ih =>
    intro q
    have hL : q + 2 + (q + 2) % 2 + 2 = (q + q % 2 + 2) + 1 + 1 := by omega
    rw [R, hL, sum_range_succ', sum_range_succ']
    rw [sum_range_succ' (fun m => X ^ (2 * m) * R m q * R (n + 1 - m) 0)]
    simp only [Nat.mul_zero, pow_zero, R, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    simp_rw [ih, mul_sum]
    rw [sum_comm]
    simp only [sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero,
      Nat.zero_mod, pow_zero, pow_one, zero_add, one_mul]
    rw [add_assoc, add_comm (X * R n 1)]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    ring

lemma R_one_two (n : ℕ) : R n 1 = R n 2 := by
  cases n <;> rfl

theorem solution_main : ∀ n k : ℕ, T n k = (R n 0).coeff k := by
  have hg : ∀ n, R n 0 = g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [R, g]
      · rw [g, R]
        rw [show (0 + 0 % 2 + 2) = 2 from rfl, sum_range_succ, sum_range_succ, sum_range_zero]
        simp
        rw [R_one_two, key n 0, ih n (by omega), ← Fin.sum_univ_eq_sum_range]
        congr 2
        apply sum_congr rfl
        intro m hm
        rw [ih m (by omega), ih (n - m) (by omega)]
  intro n k
  rw [T, hg]

end OMA.S_oeis_a129179

theorem OMA.solution : type_of% @OMA.S_oeis_a129179.main := OMA.S_oeis_a129179.solution_main
