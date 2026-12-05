import OMAReductions.R_oeis_a120123_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A positive fixed point has no zero digits and has fewer than 85 digits. -/
namespace OMA.R_oeis_a120123_R1_H2_R1
open OMA.S_oeis_a120123

private theorem digit_bounds (l : List ℕ) (hh : ∀ d ∈ l, d ≤ 9) :
    l.prod ≤ 9 ^ l.length ∧ l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hp, hs⟩ := ih fun d hd => hh d (List.mem_cons_of_mem a hd)
    have ha : a ≤ 9 := hh a List.mem_cons_self
    simp only [List.prod_cons, List.sum_cons, List.length_cons, pow_succ]
    constructor
    · calc
        a * l.prod ≤ 9 * 9 ^ l.length := Nat.mul_le_mul ha hp
        _ = 9 ^ l.length * 9 := Nat.mul_comm _ _
    · omega

private theorem exponential_bound (t : ℕ) :
    10 * (9 ^ (85 + t) * (9 * (85 + t))) < 10 ^ (85 + t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have hr : 9 * (9 * (85 + (t + 1))) ≤ 10 * (9 * (85 + t)) := by omega
    calc
      10 * (9 ^ (85 + (t + 1)) * (9 * (85 + (t + 1)))) =
          10 * (9 ^ (85 + t) * (9 * (9 * (85 + (t + 1))))) := by
        rw [show 85 + (t + 1) = 85 + t + 1 by omega, pow_succ]
        ring
      _ ≤ 10 * (9 ^ (85 + t) * (10 * (9 * (85 + t)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
      _ = 10 * (10 * (9 ^ (85 + t) * (9 * (85 + t)))) := by ring
      _ < 10 ^ (85 + t + 1) := by
        rw [pow_succ, Nat.mul_comm (10 ^ (85 + t))]
        exact Nat.mul_lt_mul_of_pos_left ih (by decide)

private theorem fixed_point_digits (m : ℕ) (hp : 0 < m)
    (hf : IsDigitProductTotientSumFixedPoint m) :
    (Nat.digits 10 m).length ≤ 84 ∧ 0 ∉ Nat.digits 10 m := by
  let l := Nat.digits 10 m
  have heq : m = l.prod * l.sum.totient := hf
  have ⟨hprod, hsum⟩ := digit_bounds l (fun d hd => by
    have h := Nat.digits_lt_base (by decide : 1 < 10) hd
    omega)
  have hm : m ≤ 9 ^ l.length * (9 * l.length) := by
    rw [heq]
    exact Nat.mul_le_mul hprod ((Nat.totient_le _).trans hsum)
  have hl : l.length ≤ 84 := by
    by_contra hh
    obtain ⟨t, ht⟩ : ∃ t, l.length = 85 + t := ⟨l.length - 85, by omega⟩
    have hlo : 10 ^ l.length ≤ 10 * m :=
      Nat.base_pow_length_digits_le 10 m (by decide) (by omega)
    have hhi := exponential_bound t
    rw [← ht] at hhi
    exact (not_lt_of_ge (hlo.trans (Nat.mul_le_mul_left 10 hm))) hhi
  refine ⟨hl, ?_⟩
  intro hz
  rw [List.prod_eq_zero_iff.mpr hz, zero_mul] at heq
  omega

/-- Positive digit lengths through six. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → IsDigitProductTotientSumFixedPoint m →
    (Nat.digits 10 m).length ≤ 6 → 0 ∉ Nat.digits 10 m → m ≤ 139968

/-- The only remaining larger digit lengths. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → IsDigitProductTotientSumFixedPoint m →
    6 < (Nat.digits 10 m).length → (Nat.digits 10 m).length ≤ 84 →
    0 ∉ Nat.digits 10 m → m ≤ 139968

theorem main : H1 → H2 → OMA.R_oeis_a120123_R1.H2 := by
  intro hlo hhi m hm
  obtain ⟨hp,hf⟩ := hm
  obtain ⟨hbound,hnz⟩ := fixed_point_digits m hp hf
  by_cases hs : (Nat.digits 10 m).length ≤ 6
  · exact hlo m hp hf hs hnz
  · exact hhi m hp hf (by omega) hbound hnz

end OMA.R_oeis_a120123_R1_H2_R1

