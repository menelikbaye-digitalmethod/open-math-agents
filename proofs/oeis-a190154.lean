import OMAStatements.S_oeis_a190154

namespace OMA.S_oeis_a190154

open Finset

def P (M N : ℕ) : ℤ := ∑ k ∈ range M, ((N - 4 * k).choose (2 * k) : ℤ)

def Q (M N : ℕ) : ℤ := ∑ k ∈ range M, ((N - 4 * k - 2).choose (2 * k + 1) : ℤ)

def E (N : ℕ) : ℤ := P (N / 6 + 1) N

def O (N : ℕ) : ℤ := Q ((N + 3) / 6) N

lemma ps {a c e d : ℕ} (h : a = c + 1 ∧ e = c ∨ a ≤ d ∧ c ≤ d ∧ e < d) :
    (a.choose (d + 1) : ℤ) = e.choose d + c.choose (d + 1) := by
  rcases h with ⟨rfl, rfl⟩ | h <;> simp [Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt, *]

lemma cs {a b c d : ℕ} (h : a = c ∧ a = b + d) : (a.choose b : ℤ) = c.choose d := by
  obtain ⟨rfl, rfl⟩ := h; rw [Nat.choose_symm_add]

lemma e1 {M N : ℕ} (h : N < 6 * M) : P M N = E N :=
  eventually_constant_sum (fun k _ => by simp [Nat.choose_eq_zero_iff]; omega) (by omega)

lemma e2 {M N : ℕ} (h : N < 6 * M + 3) : Q M N = O N :=
  eventually_constant_sum (fun k _ => by simp [Nat.choose_eq_zero_iff]; omega) (by omega)

lemma s1 (M N : ℕ) : P (M + 1) (N + 3) = Q M N + P (M + 1) (N + 2) := by
  simp only [P, Q, sum_range_succ', ← add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => ps (by omega)

lemma s2 (M N : ℕ) : Q M (N + 3) = P M N + Q M (N + 2) := by
  rw [Q, Q, P, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => ps (by omega)

lemma r1 (N : ℕ) : E (N + 3) = O N + E (N + 2) := by
  rw [E, s1, e1, e2] <;> omega

lemma r2 (N : ℕ) : O (N + 3) = E N + O (N + 2) := by
  rw [O, s2, e1, e2] <;> omega

lemma r6 (N : ℕ) : E N + 2 * E (N + 5) = E (N + 6) + E (N + 4) := by
  linarith [r1 (N + 3), r1 (N + 2), r2 N]

lemma ae (n : ℕ) : a n = E (3 * n) := by
  rw [E, show 3 * n / 6 = n / 2 by omega]
  exact sum_congr rfl fun k hk => cs (by simp at hk; omega)

end OMA.S_oeis_a190154

open OMA.S_oeis_a190154 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190154.main := by
  ring_nf
  rw [← map_ofNat C 2, ← map_ofNat C 3, ← map_ofNat C 6]
  ext n
  simp only [map_sub, map_add, coeff_mul_C]
  rcases n with _|_|_|_|_|_|n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X] <;> try decide
  simp [ae, mul_add, add_assoc]
  generalize 3 * n = N
  linear_combination r6 (N + 12) + 2 * r6 (N + 11) + 3 * r6 (N + 10) + 2 * r6 (N + 9) + r6 (N + 8) - 2 * r6 (N + 6) - 2 * r6 (N + 5) + r6 (N + 4) + r6 N
