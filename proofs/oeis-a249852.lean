import OMAStatements.S_oeis_a249852
import Mathlib

-- Problem: A249852: Barker's recurrence and generating function, and Spezia's e.g.f.
-- Upstream: formal-conjectures statements/oeis-a249852.lean:0 (declaration OMA.S_oeis_a249852.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `a` is the double partial sum of the 4-periodic increments `d`, and
`d(n+5) - d(n+4) + d(n+3) - d(n+2) = 0`, which gives the recurrence, and from it the g.f.
For the e.g.f., induction gives `4 a(n) = 5n^2 + 3n + 1 - eps(n)` with `eps(n) = (-1)^(n/2)`,
and `(-1)^(n/2) / n!` is the coefficient of `cos + sin`. -/

namespace OMA.A249852Aux

open OMA.S_oeis_a249852 PowerSeries

lemma a_succ (n : ℕ) : a (n + 1) = a n + b (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => rfl

lemma b_succ (n : ℕ) : b (n + 2) = b (n + 1) + d (n + 2) := rfl

lemma d_rec (n : ℕ) : d (n + 5) + d (n + 3) = d (n + 4) + d (n + 2) := by
  unfold d; split_ifs <;> omega

theorem rec (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) =
    3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
  have h1 : a (m + 5) = a (m + 4) + b (m + 5) := a_succ (m + 4)
  have h2 : a (m + 4) = a (m + 3) + b (m + 4) := a_succ (m + 3)
  have h3 : a (m + 3) = a (m + 2) + b (m + 3) := a_succ (m + 2)
  have h4 : a (m + 2) = a (m + 1) + b (m + 2) := a_succ (m + 1)
  have h5 : a (m + 1) = a m + b (m + 1) := a_succ m
  have g1 : b (m + 5) = b (m + 4) + d (m + 5) := b_succ (m + 3)
  have g2 : b (m + 4) = b (m + 3) + d (m + 4) := b_succ (m + 2)
  have g3 : b (m + 3) = b (m + 2) + d (m + 3) := b_succ (m + 1)
  have g4 : b (m + 2) = b (m + 1) + d (m + 2) := b_succ m
  have hd : d (m + 5) + d (m + 3) = d (m + 4) + d (m + 2) := d_rec m
  zify at h1 h2 h3 h4 h5 g1 g2 g3 g4 hd
  linarith

theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
    -(X * (X ^ 3 + X ^ 2 + X + 2)) := by
  let A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  change A * ((X - 1) ^ 3 * (X ^ 2 + 1)) = -(X * (X ^ 3 + X ^ 2 + X + 2))
  have den : A * ((X - 1) ^ 3 * (X ^ 2 + 1)) = A * X ^ 5 - C (3 : ℤ) * (A * X ^ 4) +
      C (4 : ℤ) * (A * X ^ 3) - C (4 : ℤ) * (A * X ^ 2) + C (3 : ℤ) * (A * X ^ 1) - A := by
    simp only [map_ofNat]; ring
  have num : -(X * (X ^ 3 + X ^ 2 + X + 2) : PowerSeries ℤ) =
      -(X ^ 4) - X ^ 3 - X ^ 2 - C (2 : ℤ) * X ^ 1 := by
    simp only [map_ofNat]; ring
  rw [den, num]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_C_mul]
  simp only [A, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num <;> decide +kernel
  · have hn := rec n (by omega)
    simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero, neg_zero]
    linarith

def eps (n : ℕ) : ℤ := if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1

lemma b_closed (n : ℕ) : 4 * (b (n + 1) : ℤ) = 10 * n + 8 + eps n - eps (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := b_succ n
    zify at h
    rw [h]
    simp only [eps, d] at ih ⊢
    push_cast at ih ⊢
    split_ifs at ih ⊢ <;> omega

lemma a_closed (n : ℕ) : 4 * (a n : ℤ) = 5 * (n : ℤ) ^ 2 + 3 * n + 1 - eps n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := a_succ n
    zify at h
    rw [h]
    have hb := b_closed n
    push_cast
    nlinarith [ih, hb]

lemma eps_pow (n : ℕ) : ((-1 : ℚ)) ^ (n / 2) = (eps n : ℚ) := by
  have h : n / 2 = 2 * (n / 4) + (n % 4) / 2 := by omega
  rw [h, pow_add, pow_mul]
  norm_num
  unfold eps
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h' | h' | h' | h' <;>
    simp [h']

lemma a_q (n : ℕ) : (a n : ℚ) = (5 * (n : ℚ) ^ 2 + 3 * n + 1 - eps n) / 4 := by
  have h := a_closed n
  have hq : 4 * (a n : ℚ) = 5 * (n : ℚ) ^ 2 + 3 * n + 1 - eps n := by exact_mod_cast h
  linarith

theorem egf : (4 : PowerSeries ℚ) * PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) =
    exp ℚ * (1 + 8 * X + 5 * X ^ 2) - cos ℚ - sin ℚ := by
  have e1 : (4 : PowerSeries ℚ) * PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) =
      C (4 : ℚ) * PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) := by
    simp only [map_ofNat]
  have e2 : exp ℚ * (1 + 8 * X + 5 * X ^ 2) =
      exp ℚ + C (8 : ℚ) * (exp ℚ * X ^ 1) + C (5 : ℚ) * (exp ℚ * X ^ 2) := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_exp, cos, sin,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [a_q n]
  rcases n with _ | _ | k
  · norm_num [eps]
  · norm_num [eps]
  · have hk : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
    simp only [show 1 ≤ k + 1 + 1 by omega, show 2 ≤ k + 1 + 1 by omega, if_true,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega]
    have hp : ((-1 : ℚ)) ^ ((k + 1 + 1) / 2) = (eps (k + 1 + 1) : ℚ) := eps_pow (k + 1 + 1)
    have hf1 : ((k + 1 + 1).factorial : ℚ) = (k + 2) * (k + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf2 : ((k + 1).factorial : ℚ) = (k + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
    by_cases he : Even (k + 1 + 1)
    · rw [if_pos he, if_pos he, hp, hf1, hf2]
      push_cast
      field_simp
      ring
    · rw [if_neg he, if_neg he, hp, hf1, hf2]
      push_cast
      field_simp
      ring

end OMA.A249852Aux

open OMA.S_oeis_a249852 PowerSeries OMA.A249852Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a249852.main :=
  ⟨rec, gf, egf⟩
