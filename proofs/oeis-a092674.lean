import OMAStatements.S_oeis_a092674
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
Successive differences turn the floor-L5 sums into ordinary
divisor sums. The deviation from the totient has divisor sum −1 at
one, +1 at two, and zero elsewhere. Möbius inversion gives the exact
constant L1, with at most two corrections of absolute value one.
-/

open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open OMA.S_oeis_a092674

namespace L0

noncomputable def L1 (n : ℕ) : ℤ := (polynomial n).eval 0

lemma L2 : L1 0 = 0 := by simp [L1, polynomial]
lemma L3 : L1 1 = 0 := by simp [L1, polynomial]

lemma L4 (k : ℕ) : L1 (k+2) = (((k+3).choose 2 : ℕ) : ℤ) -
    ∑ i ∈ range (k+2), L1 i * (((k+2)/i : ℕ) : ℤ) := by
  unfold L1
  rw [polynomial]
  simp only [eval_sub, eval_C, eval_finsetSum, eval_mul]
  congr 1
  let f := fun i : ℕ => eval 0 (polynomial i) * (((k+2)/i : ℕ):ℤ)
  change (∑ i : Fin (k+2), f i.val) = ∑ i ∈ range (k+2), f i
  exact Fin.sum_univ_eq_sum_range _ _

def L5 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), f i * ((n/i : ℕ) : ℤ)

lemma L6 (f : ℕ → ℤ) (n : ℕ) :
    L5 f (n+1) = L5 f n + ∑ i ∈ (n+1).divisors, f i := by
  have extend : ∑ i ∈ range (n+1+1), f i*((n/i : ℕ):ℤ) = L5 f n := by
    rw [Finset.sum_range_succ, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
    simp [L5]
  have step (i : ℕ) : f i * (((n+1)/i : ℕ) : ℤ) =
      f i * ((n/i : ℕ) : ℤ) + if i ∣ n+1 then f i else 0 := by
    by_cases h : i ∣ n+1
    · simp [h, Nat.succ_div_of_dvd, mul_add]
    · simp [h, Nat.succ_div_of_not_dvd]
  unfold L5
  simp_rw [step]
  rw [Finset.sum_add_distrib, extend, ← Finset.sum_filter, Nat.filter_dvd_eq_divisors (by omega)]
  rfl

lemma L7 (n : ℕ) : L5 L1 n = (((n+1).choose 2 : ℕ) : ℤ) -
    (if n=1 then 1 else 0) := by
  match n with
  | 0 => simp [L5, L2]
  | 1 => norm_num [L5, Finset.sum_range_succ, L2, L3]
  | k+2 =>
    unfold L5
    rw [Finset.sum_range_succ, Nat.div_self (by omega), L4]
    simp

def L8 (n : ℕ) : ℤ := (if n=2 then 1 else 0) - (if n=1 then 1 else 0)

lemma L9 (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, L1 d = (n:ℤ) + L8 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := L6 L1 k
  rw [L7, L7] at h
  have hchoose : (((k+2).choose 2 : ℕ) : ℤ) =
      (k+1:ℕ) + (((k+1).choose 2 : ℕ):ℤ) := by
    rw [Nat.choose_succ_succ]
    simp
  unfold L8
  rw [show k+1+1=k+2 by omega, hchoose] at h
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
  split_ifs at * <;> omega

lemma M1 (n : ℕ) (hn : 0 < n) :
    L1 n = (n.totient : ℤ) - μ n + (if 2 ∣ n then μ (n/2) else 0) := by
  have hsum : ∀ m > 0, ∑ i ∈ m.divisors, (L1 i - (i.totient:ℤ)) = L8 m := by
    intro m hm
    rw [Finset.sum_sub_distrib, L9 m hm]
    have hφ : ∑ i ∈ m.divisors, (i.totient : ℤ) = m := by exact_mod_cast Nat.sum_totient m
    rw [hφ]
    ring
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) n hn
  simp only [Int.cast_id] at h
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x:ℤ) * L8 y)] at h
  simp only [L8, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h
  simp [Nat.mem_divisors, hn.ne'] at h
  omega

end L0

open L0

theorem OMA.solution : type_of% @OMA.S_oeis_a092674.main := by
  intro n hn
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change 0 ≤ L1 n
  have h := M1 n hn
  by_cases hsmall : n ≤ 2
  · interval_cases n
    · simp [L3]
    · norm_num [L4, L2, L3, Finset.sum_range_succ]
  have hφ : 2 ≤ n.totient := by
    have hp := Nat.totient_pos.mpr hn
    have he := Nat.totient_even (show 2 < n by omega)
    obtain ⟨z, hz⟩ := he
    omega
  have hμ := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hμ' := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n/2))
  split_ifs at h <;> omega
