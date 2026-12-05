import OMAStatements.S_oeis_a375838

/-! Proof of Kurkov's conjecture for A375838. For k < n the array has the closed form
R(n,k) = (k+1) * Sum_{i=1..k+1} |Stirling1(k+1,i)| * a(n-k-1+i). The partial row sums telescope by
the Stirling recurrence |s(k+2,i+1)| = (k+1)|s(k+1,i+1)| + |s(k+1,i)|, and the full row sum of
row m is a(m+1) - 1 + R(m,m) = a(m+1) by Mohapatra's recurrence; k = 0 gives R(n,0) = a(n). -/

namespace OMA.S_oeis_a375838

open Finset

lemma a_succ (m : ℕ) : a (m + 1) = 1 + ∑ i ∈ range m, Nat.stirlingFirst (m + 1) (i + 1) * a (i + 1) := by
  rw [a, Fin.sum_univ_eq_sum_range (fun i => Nat.stirlingFirst (m + 1) (i + 1) * a (i + 1))]

def F (n k : ℕ) : ℕ := (k + 1) * ∑ i ∈ range (k + 1), Nat.stirlingFirst (k + 1) (i + 1) * a (n - k + i)

lemma I2 (m : ℕ) : ∀ k, k ≤ m →
    a (m + 1) + ∑ j ∈ range k, F m j = ∑ i ∈ range (k + 1), Nat.stirlingFirst (k + 1) (i + 1) * a (m - k + i + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.stirlingFirst_self]
  | succ k ih =>
    intro hk
    have e : ∀ i ∈ range (k + 1 + 1), Nat.stirlingFirst (k + 1 + 1) (i + 1) * a (m - (k + 1) + i + 1)
        = (k + 1) * (Nat.stirlingFirst (k + 1) (i + 1) * a (m - k + i)) + Nat.stirlingFirst (k + 1) i * a (m - k + i) := by
      intro i hi
      rw [Nat.stirlingFirst_succ_succ, show m - (k + 1) + i + 1 = m - k + i by omega]
      ring
    have rhs : ∑ i ∈ range (k + 1 + 1), Nat.stirlingFirst (k + 1 + 1) (i + 1) * a (m - (k + 1) + i + 1)
        = F m k + ∑ i ∈ range (k + 1), Nat.stirlingFirst (k + 1) (i + 1) * a (m - k + i + 1) := by
      rw [sum_congr rfl e, sum_add_distrib, ← mul_sum,
        sum_range_succ (fun i => Nat.stirlingFirst (k + 1) (i + 1) * a (m - k + i)) (k + 1),
        Nat.stirlingFirst_eq_zero_of_lt (by omega : k + 1 < k + 1 + 1), zero_mul, add_zero,
        sum_range_succ' (fun i => Nat.stirlingFirst (k + 1) i * a (m - k + i))]
      simp only [Nat.stirlingFirst_succ_zero, zero_mul, add_zero, F]
      rfl
    rw [sum_range_succ, ← add_assoc, ih (by omega), rhs]
    ring

lemma I1 (m : ℕ) : ∑ j ∈ range m, F m j + 1 = a (m + 1) := by
  have h := I2 m m le_rfl
  rw [sum_range_succ, Nat.stirlingFirst_self, one_mul] at h
  have e : ∀ i ∈ range m, Nat.stirlingFirst (m + 1) (i + 1) * a (m - m + i + 1) = Nat.stirlingFirst (m + 1) (i + 1) * a (i + 1) := by
    intro i _; rw [show m - m + i + 1 = i + 1 by omega]
  rw [sum_congr rfl e, show m - m + m + 1 = m + 1 by omega] at h
  have h2 := a_succ m
  omega

lemma R_self (m : ℕ) : R m m = 1 := by
  rcases m with _ | m
  · rfl
  · simp [R]

lemma RF : ∀ n k, k < n → R n k = F n k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    have hsum : ∑ i ∈ range (m + 1), R m i = ∑ j ∈ range m, F m j + 1 := by
      rw [sum_range_succ, R_self]
      congr 1
      exact sum_congr rfl fun j hj => ih j (mem_range.mp hj)
    have hpart : ∑ j ∈ range k, R m j = ∑ j ∈ range k, F m j :=
      sum_congr rfl fun j hj => ih j (by have := mem_range.mp hj; omega)
    rw [R, if_pos hk, hsum, hpart, I1, I2 m k (by omega), F]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show m + 1 - k + i = m - k + i + 1 by omega]

theorem solution_main : ∀ n : ℕ, R n 0 = a n := by
  intro n
  rcases n with _ | m
  · simp [R, a]
  · rw [RF _ _ (by omega), F]
    simp [Nat.stirlingFirst_self]

end OMA.S_oeis_a375838

theorem OMA.solution : type_of% @OMA.S_oeis_a375838.main := OMA.S_oeis_a375838.solution_main
