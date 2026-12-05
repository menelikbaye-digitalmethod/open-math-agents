import OMAStatements.S_oeis_a352650
import Mathlib

/-!
Proof of both A352650 conjectures (Werner Schulte, 2022).
Sources: https://oeis.org/A352650 and https://oeis.org/A326326.
The first identity is polynomial evaluation at -n, established by the defining
recurrences. The second follows from the triangle's second-order row recurrence:
its columns propagate the forcing terms of the shifted sequence T(n+k,k).
The proof covers all source ranges and all boundary cases.
-/
open Finset Polynomial

namespace A352650Proof
open OMA.S_oeis_a352650

lemma above (n k : ℕ) (h : n < k) : T n k = 0 := by
  cases n <;> simp [T] <;> omega

lemma diag (n : ℕ) : T n n = 1 := by
  cases n with
  | zero => simp [T]
  | succ n => simp [T, above n (n+1) (by omega)]

lemma step (n k : ℕ) (h : k ≤ n+1) :
    T (n+1) k = (n+1 : ℚ)*T n k + (-1)^(n+1-k) := by
  simp [T, h]

lemma subdiag (n : ℕ) : T (n+1) n = n := by
  rw [step _ _ (by omega), diag]
  norm_num

lemma second (n k : ℕ) (h : k ≤ n+1) :
    T (n+2) k = (n+1 : ℚ)*(T (n+1) k + T n k) := by
  by_cases hk : k ≤ n
  · rw [step (n+1) k (by omega), step n k (by omega)]
    rw [show n+1+1-k = (n+1-k)+1 by omega, pow_succ]
    push_cast
    ring
  · obtain rfl : k = n+1 := by omega
    rw [subdiag (n+1), diag, above n (n+1) (by omega)]
    push_cast
    ring

lemma R_step (m : ℕ) (x : ℚ) : (R (m+1)).eval x = 1+x*(R m).eval (x+1) := by
  simp only [R, sum_range_succ', eval_finsetSum, ascPochhammer_succ_left,
    eval_mul, eval_X, eval_comp, eval_add, eval_one, ascPochhammer_zero]
  rw [← mul_sum]
  ring

lemma R_degree (m : ℕ) : (R m).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [ascPochhammer_natDegree]
  simpa using mem_range.mp hj

lemma T_eval (n k : ℕ) (h : k ≤ n) :
    T n k = (-1)^(n-k) * (R (n-k)).eval (-(n:ℚ)) := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simp [T,R]
  | succ n ih =>
    by_cases hk : k = n+1
    · subst k; simp [diag,R]
    · have hkn : k ≤ n := by omega
      rw [step n k h, ih hkn, show n+1-k = (n-k)+1 by omega, R_step, pow_succ]
      push_cast
      rw [show -((n:ℚ)+1)+1 = -(n:ℚ) by ring]
      ring

lemma first (n k : ℕ) (h : k ≤ n) :
    T n k = ∑ i ∈ range (n-k+1), (-1 : ℚ)^(n+k+i) * B (n-k) i * (n:ℚ)^i := by
  rw [T_eval n k h, eval_eq_sum_range' (n := n-k+1) (by have := R_degree (n-k); omega), mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show n+k+i = (n-k)+2*k+i by omega]
  rw [neg_pow]
  simp only [pow_add, pow_mul, B]
  norm_num
  ring

def conv (b : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ range (n+1), T n i*b i

lemma conv_rec (b : ℕ → ℚ) (n : ℕ) :
    conv b (n+2) = (n+1 : ℚ)*(conv b (n+1)+conv b n)+b (n+2) := by
  have hz : ∑ i ∈ range (n+2), T n i*b i = conv b n := by
    rw [sum_range_succ]
    simp [above n (n+1) (by omega), conv]
  have hs : ∑ i ∈ range (n+2), T (n+2) i*b i =
      (n+1 : ℚ)*(conv b (n+1)+conv b n) := by
    rw [← hz]
    change _ = (n+1 : ℚ)*((∑ i ∈ range (n+2), T (n+1) i*b i)+_)
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [second n i (by have := mem_range.mp hi; omega)]
    ring
  rw [conv, sum_range_succ, diag, one_mul, hs]

def forcing (k i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then k else
  k * (T (i-1+k) k + T (i-2+k) k)

lemma conv_shift (k n : ℕ) : conv (forcing k) n = T (n+k) k := by
  induction n using Nat.twoStepInduction with
  | zero => simp [conv, forcing, diag]
  | one => norm_num [conv, sum_range_succ, forcing, T, subdiag, show 1+k = k+1 by omega]
  | more n ih0 ih1 =>
    rw [conv_rec, ih0, ih1]
    have hs := second (n+k) k (by omega)
    rw [show n+2+k = n+k+2 by omega, hs]
    simp (disch := omega) [forcing, Nat.add_comm, Nat.add_assoc]
    ring

lemma forcing_eq (k i : ℕ) (hk : 0 < k) (hi : 0 < i) :
    forcing k i = T (i+k) k * k / (i+k-1 : ℚ) := by
  by_cases h1 : i = 1
  · subst i
    have kne : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [forcing, show 1+k = k+1 by omega, subdiag, kne]
  · obtain ⟨m, rfl⟩ : ∃ m, i = m+2 := ⟨i-2, by omega⟩
    have den : ((m+2:ℕ):ℚ)+(k:ℚ)-1 ≠ 0 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) k]
    apply (eq_div_iff den).mpr
    have hs := second (m+k) k (by omega)
    rw [show m+2+k = m+k+2 by omega, hs]
    simp (disch := omega) [forcing, Nat.add_comm, Nat.add_assoc]
    ring

lemma convolution (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    T n k = T (n-k) 0 + ∑ i ∈ Icc 1 (n-k),
      T (n-k) i * T (i+k) k * k / (i+k-1 : ℚ) := by
  have h := (conv_shift k (n-k)).symm
  rw [Nat.sub_add_cancel hkn, conv, sum_range_succ'] at h
  simp only [show forcing k 0 = 1 by simp [forcing], mul_one] at h
  rw [h]
  rw [add_comm]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  apply sum_congr rfl
  intro i hi
  rw [forcing_eq k (i+1) hk (by omega)]
  ring

end A352650Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352650.main :=
  ⟨A352650Proof.first, A352650Proof.convolution⟩
