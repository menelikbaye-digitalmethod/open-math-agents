import OMAStatements.S_oeis_a277930

/-!
Proof of Schulte's August 2017 A277930 conjecture.
Sources: https://oeis.org/A277930, https://oeis.org/A234950,
and https://oeis.org/A009766.

The statement uses the source's established Catalan-sum formula for the
even coefficients and the defining binomial transform for Borel's triangle.
The classical Catalan-triangle recurrence and Borel binomial transform
are also described by Cai and Yan, arXiv:1804.01597, Section 2, and Barry,
arXiv:2001.08799. These standard ingredients are proved here from the
binomial definitions. Their Z5 row Z10 then telescopes to the
conjectured formula. No unproved Z10 or generating-function square
root is used as a hypothesis.
-/

open Finset Nat OMA.S_oeis_a277930

def Q (n : ℕ) (t : ℤ) := ∑ s ∈ range (n+1), C n s * t^s

lemma Z2 (n s : ℕ) : C (n+1) (s+1) = C (n+1) s + C n (s+1) := by
  have h₁ := choose_succ_succ' (n+s+1) n
  have h₂ := choose_succ_succ' (n+s+1) (n+1)
  zify at h₁ h₂
  simp only [C]
  rw [show n+1+(s+1) = n+s+2 by omega, show n+1+s = n+s+1 by omega,
    show n+(s+1) = n+s+1 by omega]
  linear_combination h₁ - h₂

lemma Z3 (n : ℕ) : C n (n+1) = 0 := by
  simp only [C, show n+(n+1) = 2*n+1 by omega, choose_symm_half, sub_self]

lemma Z4 (n : ℕ) : C n n = catalan n := by
  have h : (↑n+1)*(catalan n : ℤ) = choose (2*n) n := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h' : (choose (2*n) (n+1) : ℤ)*(↑n+1) =
      (choose (2*n) n : ℤ)*n := by
    exact_mod_cast (by simpa [show 2*n-n=n by omega] using choose_succ_right_eq (2*n) n)
  unfold C
  rw [show n+n=2*n by omega]
  nlinarith

lemma Z5 (n m : ℕ) (t : ℤ) :
    (∑ s ∈ range (m+1), C n s*t^s) +
      (t-1)*(∑ s ∈ range (m+1), C (n+1) s*t^s) = C (n+1) m*t^(m+1) := by
  induction m with
  | zero => simp [C]
  | succ m ih =>
    rw [sum_range_succ (fun s => C n s*t^s),
      sum_range_succ (fun s => C (n+1) s*t^s), Z2,
      pow_succ t (m+1)]
    linear_combination ih

lemma Z6 (n : ℕ) (t : ℤ) :
    Q n t + (t-1)*Q (n+1) t = ↑(catalan (n+1))*t^(n+2) := by
  have h := Z5 n (n+1) t
  rw [sum_range_succ (fun s => C n s*t^s), Z3, zero_mul, add_zero,
    Z4] at h
  exact h

lemma Z7 (m N : ℕ) (h : m ≤ N) (k : ℤ) :
    (∑ i ∈ range (N+1), (choose m i : ℤ)*k^i) = (k+1)^m := by
  have he : (∑ i ∈ range (m+1), (choose m i : ℤ)*k^i) = (k+1)^m := by
    simpa [mul_comm] using (add_pow k 1 m).symm
  rw [← he]
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hn
  simp [choose_eq_zero_of_lt (show m < i by simp at hn; omega)]

lemma Z8 (n : ℕ) (k : ℤ) :
    (∑ i ∈ range (n+1), B n i*k^i) = Q n (k+1) := by
  simp only [B, Q, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← Z7 s n (by simp at hs; omega), mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

lemma Z9 (k n : ℕ) :
    evenCoeff k n = 1+2*↑k+2*(-↑k)^(n+2)*Q n (↑k+1) := by
  induction n with
  | zero => simp [evenCoeff, Q, C]; ring
  | succ n ih =>
    have h := Z6 n (↑k+1)
    simp only [add_sub_cancel_right] at h
    have ha : evenCoeff k (n+1) = evenCoeff k n - 2*↑(catalan (n+1))*(-↑k*(↑k+1))^(n+2) := by
      simp only [evenCoeff, sum_range_succ]
      ring
    rw [ha, ih, mul_pow, pow_succ (-(k:ℤ)) (n+2)]
    linear_combination 2*(-(k:ℤ))^(n+2)*h

lemma Z10 (k n : ℕ) :
    evenCoeff k n = 1+2*↑k+2*(-↑k)^(n+2)*
      (∑ i ∈ range (n+1), B n i*↑k^i) := by
  rw [Z8, Z9]
theorem OMA.solution : type_of% @OMA.S_oeis_a277930.main :=
  Z10
