import OMAStatements.S_mo_417881
import Mathlib
open OMA.S_mo_417881
private theorem shiftSum {R : Type*} [Ring R] (a : R) (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), f i*a^(n+1-1-i)) = f n + (∑ i ∈ Finset.range n, f i*a^(n-1-i))*a := by
  rw [Finset.sum_range_succ, Finset.sum_mul, add_comm]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show n-i = (n-1-i)+1 by omega, pow_succ, mul_assoc]
private theorem calcPow {R : Type*} [Ring R] (a b c d : R) (n : ℕ) :
    power ⟨a,b,c,d⟩ n = ⟨a^n,oneIns a b n,oneIns a c n,oneIns a d n + twoIns a b c n + twoIns a c b n⟩ := by
  induction n with
  | zero => simp [power, oneIns, twoIns]
  | succ n ih =>
    rw [power, ih]
    simp only [mul, Slots.mk.injEq, pow_succ]
    unfold twoIns
    simp only [shiftSum]
    unfold oneIns
    simp only [shiftSum]
    refine ⟨True.intro, True.intro, True.intro, ?_⟩
    noncomm_ring
theorem OMA.solution : type_of% @OMA.S_mo_417881.main := by
  intro R _ _ _ a b c d
  apply tsum_congr
  intro n
  rw [calcPow]
