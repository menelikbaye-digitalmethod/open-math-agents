import OMAReductions.R_oeis_a220097_R1
import Mathlib

-- Step oeis-a220097.R1.H2: hypothesis H2 of reduction oeis-a220097.R1 (terminating 2F1 equals the alternating Catalan sum)

/-!
The identity holds term by term. With `poch (-n) k / k! = (-1)^k binomial(n,k)` and, by induction
on `k` using `(m+2) Catalan(m+1) = 2 (2m+1) Catalan(m)`,
`Catalan(2n) (-1-2n)_k / ((1/2-2n)_k 4^k) = Catalan(2n-k)`, the `k`-th summand of
`Catalan(2n) * hyp n` is `(-1)^k binomial(n,k) Catalan(2n-k)`; reflecting `k = n - j` gives the
alternating sum.
-/

namespace OMA.P_oeis_a220097_R1_H2

open OMA.S_oeis_a220097

lemma pochNeg (n k : ℕ) : poch (-(n : ℚ)) k = (-1) ^ k * (k.factorial : ℚ) * (n.choose k : ℚ) := by
  unfold poch
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

lemma cat_succ (m : ℕ) : ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = 2 * (2 * m + 1) * (catalan m : ℚ) := by
  have h1 : ((m + 1 + 1 : ℕ) : ℚ) * (catalan (m + 1) : ℚ) = ((m + 1).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 : ((m + 1 : ℕ) : ℚ) * (catalan m : ℚ) = (m.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom m
  have h3 : ((m + 1 : ℕ) : ℚ) * ((m + 1).centralBinom : ℚ) = 2 * (2 * (m : ℚ) + 1) * (m.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  push_cast at h1 h2 h3
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  rw [← h2] at h3
  linear_combination (m + 1 : ℚ) * h1 + h3

lemma half_ne (n k : ℕ) : poch (1 / 2 - 2 * n) k ≠ 0 := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    unfold poch at ih ⊢
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    intro h
    have h' : (2 : ℚ) * k + 1 = 4 * n := by linear_combination 2 * h
    have h'' : 2 * k + 1 = 4 * n := by exact_mod_cast h'
    omega

lemma termB (n : ℕ) : ∀ k, k ≤ 2 * n →
    (catalan (2 * n) : ℚ) * poch (-1 - 2 * n) k / (poch (1 / 2 - 2 * n) k * 4 ^ k) =
      (catalan (2 * n - k) : ℚ) := by
  intro k
  induction k with
  | zero => intro _; simp [poch]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hne := half_ne n k
    unfold poch at ih' hne ⊢
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    obtain ⟨m, hm⟩ : ∃ m, 2 * n - k = m + 1 := ⟨2 * n - k - 1, by omega⟩
    have hm' : 2 * n - (k + 1) = m := by omega
    rw [hm] at ih'
    rw [hm']
    have hc := cat_succ m
    have hmq : (m : ℚ) = 2 * n - k - 1 := by
      have : m + 1 + k = 2 * n := by omega
      have : (m : ℚ) + 1 + k = 2 * n := by exact_mod_cast this
      linarith
    have hd : (1 / 2 - 2 * (n : ℚ) + k) ≠ 0 := by
      intro h
      have h' : (2 : ℚ) * k + 1 = 4 * n := by linear_combination 2 * h
      have h'' : 2 * k + 1 = 4 * n := by exact_mod_cast h'
      omega
    have h2m : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    generalize (ascPochhammer ℚ k).eval (-1 - 2 * (n : ℚ)) = A at ih' ⊢
    generalize (ascPochhammer ℚ k).eval (1 / 2 - 2 * (n : ℚ)) = B at ih' hne ⊢
    have h4 : (4 : ℚ) ^ k ≠ 0 := by positivity
    have e : (catalan (2 * n) : ℚ) * (A * (-1 - 2 * n + k)) / (B * (1 / 2 - 2 * n + k) * 4 ^ (k + 1)) =
        ((catalan (2 * n) : ℚ) * A / (B * 4 ^ k)) * ((-1 - 2 * n + k) / ((1 / 2 - 2 * n + k) * 4)) := by
      field_simp
      ring
    rw [e, ih']
    have x1 : (-1 - 2 * (n : ℚ) + k) = -((m : ℚ) + 2) := by linarith
    have x2 : (1 / 2 - 2 * (n : ℚ) + k) = -(2 * (m : ℚ) + 1) / 2 := by linarith
    rw [x1, x2]
    field_simp
    linear_combination 2 * hc

lemma term (n k : ℕ) (hk : k ≤ n) :
    (catalan (2 * n) : ℚ) * (poch (-1 - 2 * n) k * poch (-(n : ℚ)) k /
      (poch (1 / 2 - 2 * n) k * k.factorial) * (1 / 4) ^ k) =
      (-1) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) := by
  rw [← termB n k (by omega), pochNeg, div_pow, one_pow]
  have hne := half_ne n k
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem solution_aux : ∀ n : ℕ, (catalan (2 * n) : ℚ) * hyp n =
    ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * (catalan (n + j) : ℚ) := by
  intro n
  unfold hyp
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => term n k (by have := Finset.mem_range.mp hk; omega))]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have e1 : n + 1 - 1 - j = n - j := by omega
  have e2 : 2 * n - (n - j) = n + j := by omega
  rw [e1, e2, Nat.choose_symm (by omega)]

end OMA.P_oeis_a220097_R1_H2

theorem OMA.solution : OMA.R_oeis_a220097_R1.H2 := OMA.P_oeis_a220097_R1_H2.solution_aux
