import OMAStatements.S_oeis_a304490
import Mathlib

-- Problem oeis-a304490 (Barker: recurrence and g.f. for Alkan's nested recurrence), shorter proof
-- Credit: @yongukpark
-- Proof: the nested recurrence forces a six-residue closed form from n = 8; the linear recurrence
-- and the generating function then follow by residue cases and coefficient comparison.

namespace A304490Proof

def f (n : ℕ) : ℕ :=
  if n < 8 then [0, 1, 1, 1, 5, 6, 4, 5][n]! else
  if n % 6 = 0 then 5 else if n % 6 = 1 then 6 else
  if n % 6 = 2 then n-2 else if n % 6 = 3 then n-3 else n-1

lemma f_pos (n : ℕ) (hn : 0 < n) : 0 < f n := by
  by_cases h : n < 8
  · interval_cases n <;> norm_num [f]
  · simp only [f, if_neg h]
    split_ifs <;> omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma f_rec (n : ℕ) (hn : 6 < n) :
    f n = f (n-f (n-2)) + f (n-f (n-4)) := by
  by_cases h : n < 18
  · interval_cases n <;> norm_num [f]
  · have hm : n % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases r : n % 6 <;>
      simp (disch := omega) only [f, if_pos, if_neg] <;>
      simp (disch := omega) only [Nat.sub_sub, Nat.sub_sub_self] <;>
      norm_num <;> omega

lemma eq_f (a : ℕ → ℕ) (a0 : a 0 = 0) (a1 : a 1 = 1) (a2 : a 2 = 1)
    (a3 : a 3 = 1) (a4 : a 4 = 5) (a5 : a 5 = 6) (a6 : a 6 = 4)
    (rec : ∀ n, 6 < n → a n = a (n-a (n-2)) + a (n-a (n-4))) :
    ∀ n, a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 6
    · interval_cases n <;> simp [f, a0, a1, a2, a3, a4, a5, a6]
    · have h2 : n-2 < n := by omega
      have h4 : n-4 < n := by omega
      rw [rec n (by omega), ih _ h2, ih _ h4]
      have p2 := f_pos (n-2) (by omega)
      have p4 := f_pos (n-4) (by omega)
      rw [ih _ (by omega), ih _ (by omega), ← f_rec n (by omega)]

set_option maxHeartbeats 1600000 in
lemma linear_rec (n : ℕ) (hn : 17 < n) :
    (f n : ℤ) = 2*f (n-1) - 3*f (n-2) + 4*f (n-3) - 5*f (n-4) + 6*f (n-5)
      - 5*f (n-6) + 4*f (n-7) - 3*f (n-8) + 2*f (n-9) - f (n-10) := by
  have hm : n % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases r : n % 6 <;>
    simp (disch := omega) only [f, if_pos, if_neg] <;> omega

open PowerSeries

set_option maxHeartbeats 2400000 in
lemma gf :
    (1-X)^2 * (1-X+X^2)^2 * (1+X+X^2)^2 * mk (fun n => (f n:ℤ)) =
      (X*(1-X+2*X^2+2*X^3+2*X^5-X^6+4*X^7-3*X^8+X^9-X^10-2*X^11
        +2*X^12-X^13+X^14+X^15-X^16) : PowerSeries ℤ) := by
  let A := mk (fun n => (f n : ℤ))
  have lhs : (1-X)^2 * (1-X+X^2)^2 * (1+X+X^2)^2 * A =
      A - C 2*(A*X^1) + C 3*(A*X^2) - C 4*(A*X^3) + C 5*(A*X^4)
      - C 6*(A*X^5) + C 5*(A*X^6) - C 4*(A*X^7) + C 3*(A*X^8)
      - C 2*(A*X^9) + A*X^10 := by
    norm_num [map_ofNat]
    ring
  have rhs : (X*(1-X+2*X^2+2*X^3+2*X^5-X^6+4*X^7-3*X^8+X^9-X^10-2*X^11
        +2*X^12-X^13+X^14+X^15-X^16) : PowerSeries ℤ) =
      X^1-X^2+C 2*X^3+C 2*X^4+C 2*X^6-X^7+C 4*X^8-C 3*X^9+X^10
        -X^11-C 2*X^12+C 2*X^13-X^14+X^15+X^16-X^17 := by
    norm_num [map_ofNat]
    ring
  change _ * A = _
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C, coeff_X_pow]
  by_cases h : 17 < n
  · simp (disch := omega) only [if_pos, if_neg]
    have hr := linear_rec n h
    linarith
  · interval_cases n <;> norm_num [f]

end A304490Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a304490.main := by
  intro a a0 a1 a2 a3 a4 a5 a6 hr
  have hf := A304490Proof.eq_f a a0 a1 a2 a3 a4 a5 a6 hr
  simp only [hf]
  exact ⟨A304490Proof.linear_rec, A304490Proof.gf⟩
