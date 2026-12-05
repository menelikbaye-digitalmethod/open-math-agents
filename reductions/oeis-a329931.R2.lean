import OMAStatements.S_oeis_a329931
import Mathlib

-- Reduction oeis-a329931.R2 of A329931: Reversal of base-n digits of largest prime < n^3.
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: if P n = n^3 - j with 1 < j ≤ n, its base-n digits are [n - j, n - 1, n - 1]
-- (least significant first), so the reversal is smaller than P n by (j - 1) * (n^2 - 1) > 0.
-- (j = 1 is impossible since n^3 - 1 = (n - 1)(n^2 + n + 1) is composite.)
-- So the conjecture follows from a short-interval prime statement for n ≥ 14 (H1, a
-- Cramér-type gap bound of size x^(1/3) below cubes; numerically it holds for 14 ≤ n < 200000
-- and fails only at n = 5 and n = 13 below that) plus the finitely many cases 4 ≤ n < 14 (H2).

namespace OMA.R_oeis_a329931_R2

open OMA.S_oeis_a329931

/-- There is a prime strictly between `n^3 - n` and `n^3`, for every `n ≥ 14`. -/
def H1 : Prop := ∀ n : ℕ, 14 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3

/-- The conjecture for the finitely many cases `4 ≤ n < 14`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n < 14 → a n < P n

/-- `n^3 - 1` is not prime for `n ≥ 3`. -/
lemma cube_sub_one_not_prime (n : ℕ) (hn : 3 ≤ n) : ¬ (n ^ 3 - 1).Prime := by
  have h : n ^ 3 - 1 = (n - 1) * (n ^ 2 + n + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [h]
  apply Nat.not_prime_mul <;> omega

/-- The digit computation: a number strictly between `n^3 - n` and `n^3 - 1` has a smaller
base-`n` reversal. -/
lemma rev_lt (n q : ℕ) (hn : 3 ≤ n) (h1 : n ^ 3 - n < q) (h2 : q < n ^ 3 - 1) :
    Nat.ofDigits n (Nat.digits n q).reverse < q := by
  have hc : n ^ 3 = n * (n * n) := by ring
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
  have hnnn : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
  set d := q - (n ^ 3 - n) with hd
  have hq : q = d + n * ((n - 1) + n * ((n - 1) + n * 0)) := by
    have : n * ((n - 1) + n * ((n - 1) + n * 0)) = n ^ 3 - n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, mul_zero, add_zero]
      rw [hc]
      ring_nf
      omega
    omega
  have hdpos : 0 < d := by omega
  have hdlt : d + 1 < n := by omega
  have hb : 1 < n := by omega
  have hdig : Nat.digits n q = [d, n - 1, n - 1] := by
    rw [hq, Nat.digits_add n hb d _ (by omega) (Or.inl (by omega)),
      Nat.digits_add n hb (n - 1) _ (by omega) (Or.inl (by omega)),
      Nat.digits_add n hb (n - 1) _ (by omega) (Or.inl (by omega))]
    simp
  rw [hdig]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.ofDigits_cons, Nat.ofDigits_nil]
  rw [hq]
  -- goal: (n-1) + n*((n-1) + n*(d + n*0)) < d + n*((n-1) + n*((n-1) + n*0))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, mul_zero, add_zero]
  have : d < m := by omega
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329931.main := by
  intro h1 h2 n hn
  by_cases hsmall : n < 14
  · exact h2 n hn hsmall
  push Not at hsmall
  obtain ⟨p, hp, hp1, hp2⟩ := h1 n hsmall
  have hle : p ≤ n ^ 3 - 1 := by omega
  have hPge : p ≤ P n := by
    unfold P
    exact Nat.le_findGreatest hle hp
  have hPle : P n ≤ n ^ 3 - 1 := by
    unfold P
    exact Nat.findGreatest_le _
  have hPprime : (P n).Prime := by
    unfold P
    exact Nat.findGreatest_spec (P := Nat.Prime) hle hp
  have hne : P n ≠ n ^ 3 - 1 := by
    intro h
    exact cube_sub_one_not_prime n (by omega) (h ▸ hPprime)
  unfold a
  exact rev_lt n (P n) (by omega) (by omega) (by omega)

end OMA.R_oeis_a329931_R2
