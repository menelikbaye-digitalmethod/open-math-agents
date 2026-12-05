import OMAStatements.S_mo_335539
import Mathlib

namespace OMA.P335539

open Polynomial

def op (j : ℕ) (f : ℕ → ℤ) : ℕ → ℤ := fun n => f n - if j ≤ n then f (n - j) else 0

def opIter (j : ℕ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | e + 1, f => op j (opIter j e f)

def cf : ℕ → ℕ → ℤ
  | 0 => fun n => if n = 0 then 1 else 0
  | N + 1 => opIter (N + 1) (N + 1) (cf N)

theorem L (p : ℤ[X]) (j n : ℕ) :
    (p * (1 - X ^ j)).coeff n = p.coeff n - if j ≤ n then p.coeff (n - j) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

theorem Liter (p : ℤ[X]) (j : ℕ) : ∀ e, (p * (1 - X ^ j) ^ e).coeff = opIter j e p.coeff := by
  intro e
  induction e with
  | zero => simp [opIter]
  | succ e ih =>
    funext n
    rw [pow_succ, ← mul_assoc, L, ih]
    rfl

theorem P_coeff : ∀ N, (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X]).coeff = cf N := by
  intro N
  induction N with
  | zero =>
    funext n
    by_cases h : n = 0
    · subst h
      simp [cf]
    · simp [cf, coeff_one, h, Ne.symm h]
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Liter, ih]
    rfl

theorem opIter_big (j : ℕ) (f : ℕ → ℤ) (k : ℕ) (h : k < j) : ∀ e, opIter j e f k = f k := by
  intro e
  induction e with
  | zero => rfl
  | succ e ih =>
    show op j (opIter j e f) k = f k
    unfold op
    rw [if_neg (by omega), sub_zero, ih]

theorem cf_stable : ∀ N ≥ 9, ∀ k ≤ 9, cf N k = cf 9 k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro k _; rfl
  | succ N hN ih =>
    intro k hk
    show opIter (N + 1) (N + 1) (cf N) k = _
    rw [opIter_big _ _ _ (by omega), ih k hk]

theorem vals : ∀ k ≤ 9, cf 9 k = OMA.S_mo_335539.claimed k := by
  decide +kernel

end OMA.P335539

theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  rw [OMA.P335539.P_coeff, OMA.P335539.cf_stable N hN k hk, OMA.P335539.vals k hk]
