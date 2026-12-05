import OMAStatements.S_oeis_a183875

/-! Proof of Mathar's conjecture for A183875 (known-result formalization of an OEIS conjecture).
With m = n - 1, T(n,1) = 2^m s(m)/(m+1) where s(m) = Sum_i C(m+1,i+1) C(m+i,i), and A156017(m) = 2^m r(m)
where r(m) = Sum_k C(m+k,2k) Catalan(k). Both (m+1) r(m) and s(m) satisfy the same three-term recurrence
(Zeilberger certificates, telescoping sums) and agree for m = 0, 1. -/

namespace OMA.S_oeis_a183875

open Finset

lemma L1 (N j : ℕ) : (N.choose j : ℚ) = ((N + 1).choose j : ℚ) * ((N : ℚ) + 1 - j) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.choose_mul_succ_eq N j
  rcases le_or_gt j (N + 1) with hj | hj
  · have e : (((N + 1 - j : ℕ)) : ℚ) = (N : ℚ) + 1 - j := by push_cast [hj]; ring
    rw [← e]; exact_mod_cast h
  · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma L2 (n j : ℕ) : (n.choose (j + 1) : ℚ) = ((n : ℚ) - j) * (n.choose j : ℚ) / (j + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases le_or_gt j n with h | h
  · have := Nat.choose_succ_right_eq n j
    have h2 : ((n - j : ℕ) : ℚ) = (n : ℚ) - j := by push_cast [h]; ring
    rw [← h2, mul_comm _ ((n.choose j : ℕ) : ℚ)]; exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma L3 (n j : ℕ) : ((n + 1).choose (j + 1) : ℚ) = ((n : ℚ) + 1) * (n.choose j : ℚ) / (j + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.add_one_mul_choose_eq n j
  exact_mod_cast this.symm

/-- Catalan numbers in `ℚ`. -/
noncomputable def cb (k : ℕ) : ℚ := (k.centralBinom : ℚ) / (k + 1)

lemma cb_succ (k : ℕ) : cb (k + 1) = cb k * (2 * (2 * k + 1)) / (k + 2) := by
  unfold cb
  have h := Nat.succ_mul_centralBinom_succ k
  have h' : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) = 2 * (2 * k + 1) * (k.centralBinom : ℚ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  field_simp
  nlinarith [h']

lemma cb_cat (k : ℕ) : (catalan k : ℚ) = cb k := by
  unfold cb
  rw [eq_div_iff (by positivity)]
  have := succ_mul_catalan_eq_centralBinom k
  have h : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by exact_mod_cast this
  push_cast at h; linarith

noncomputable def F1 (m k : ℕ) : ℚ := ((m + k).choose (2 * k) : ℚ) * cb k

noncomputable def G1 (p k : ℕ) : ℚ :=
  -2 * (2 * (p : ℚ) + 3) * k * (k + 1) / (((p : ℚ) + 2 + k) * ((p : ℚ) + 1 + k)) * F1 (p + 2) k

lemma ptA (p k : ℕ) :
    ((p : ℚ) + 3) * F1 (p + 2) k - 3 * (2 * (p : ℚ) + 3) * F1 (p + 1) k + (p : ℚ) * F1 p k
      = G1 p (k + 1) - G1 p k := by
  unfold G1 F1
  have e1 : ((p + 1 + k).choose (2 * k) : ℚ) =
      ((p + 2 + k).choose (2 * k) : ℚ) * (((p + 1 + k : ℕ) : ℚ) + 1 - (2 * k : ℕ)) / (((p + 1 + k : ℕ) : ℚ) + 1) := by
    rw [L1 (p + 1 + k) (2 * k), show p + 1 + k + 1 = p + 2 + k by ring]
  have e2 : ((p + k).choose (2 * k) : ℚ) =
      ((p + 1 + k).choose (2 * k) : ℚ) * (((p + k : ℕ) : ℚ) + 1 - (2 * k : ℕ)) / (((p + k : ℕ) : ℚ) + 1) := by
    rw [L1 (p + k) (2 * k), show p + k + 1 = p + 1 + k by ring]
  have e3 : ((p + 2 + (k + 1)).choose (2 * (k + 1)) : ℚ) =
      (((p + 2 + k : ℕ) : ℚ) + 1) * ((((p + 2 + k : ℕ) : ℚ) - (2 * k : ℕ)) * ((p + 2 + k).choose (2 * k) : ℚ) / ((2 * k : ℕ) + 1)) / ((2 * k + 1 : ℕ) + 1) := by
    rw [show p + 2 + (k + 1) = (p + 2 + k) + 1 by ring, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, L3, L2]
  rw [e2, e1, e3, cb_succ]
  push_cast
  field_simp
  ring

noncomputable def F2 (m i : ℕ) : ℚ := ((m + 1).choose (i + 1) : ℚ) * ((m + i).choose i : ℚ)

noncomputable def G2 (p i : ℕ) : ℚ :=
  -2 * ((p : ℚ) + 2) * ((p : ℚ) + 1) * (2 * (p : ℚ) + 3) * i * (i + 1) /
    (((i : ℚ) + p + 2) * ((p : ℚ) + 3) * ((i : ℚ) + p + 1)) * F2 (p + 2) i

lemma ptB (p i : ℕ) :
    ((p : ℚ) + 2) * ((p : ℚ) + 1) * F2 (p + 2) i - 3 * (2 * (p : ℚ) + 3) * ((p : ℚ) + 1) * F2 (p + 1) i
      + ((p : ℚ) + 2) * (p : ℚ) * F2 p i = G2 p (i + 1) - G2 p i := by
  unfold G2 F2
  have a1 : ((p + 1 + 1).choose (i + 1) : ℚ) =
      ((p + 2 + 1).choose (i + 1) : ℚ) * (((p + 1 + 1 : ℕ) : ℚ) + 1 - (i + 1 : ℕ)) / (((p + 1 + 1 : ℕ) : ℚ) + 1) := by
    rw [L1 (p + 1 + 1) (i + 1)]
  have a2 : ((p + 1).choose (i + 1) : ℚ) =
      ((p + 1 + 1).choose (i + 1) : ℚ) * (((p + 1 : ℕ) : ℚ) + 1 - (i + 1 : ℕ)) / (((p + 1 : ℕ) : ℚ) + 1) := by
    rw [L1 (p + 1) (i + 1)]
  have b1 : ((p + 1 + i).choose i : ℚ) =
      ((p + 2 + i).choose i : ℚ) * (((p + 1 + i : ℕ) : ℚ) + 1 - (i : ℕ)) / (((p + 1 + i : ℕ) : ℚ) + 1) := by
    rw [L1 (p + 1 + i) i, show p + 1 + i + 1 = p + 2 + i by ring]
  have b2 : ((p + i).choose i : ℚ) =
      ((p + 1 + i).choose i : ℚ) * (((p + i : ℕ) : ℚ) + 1 - (i : ℕ)) / (((p + i : ℕ) : ℚ) + 1) := by
    rw [L1 (p + i) i, show p + i + 1 = p + 1 + i by ring]
  have c1 : ((p + 2 + 1).choose (i + 1 + 1) : ℚ) =
      (((p + 2 + 1 : ℕ) : ℚ) - (i + 1 : ℕ)) * ((p + 2 + 1).choose (i + 1) : ℚ) / ((i + 1 : ℕ) + 1) := by
    rw [L2]
  have c2 : ((p + 2 + (i + 1)).choose (i + 1) : ℚ) =
      (((p + 2 + i : ℕ) : ℚ) + 1) * ((p + 2 + i).choose i : ℚ) / ((i : ℕ) + 1) := by
    rw [show p + 2 + (i + 1) = (p + 2 + i) + 1 by ring, L3]
  rw [a2, a1, b2, b1, c1, c2]
  push_cast
  field_simp
  ring


noncomputable def r (m : ℕ) : ℚ := ∑ k ∈ range (m + 1), F1 m k
noncomputable def s (m : ℕ) : ℚ := ∑ i ∈ range (m + 1), F2 m i

lemma r_ext (m M : ℕ) (h : m + 1 ≤ M) : ∑ k ∈ range M, F1 m k = r m := by
  unfold r
  symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    unfold F1
    rw [Nat.choose_eq_zero_of_lt (by omega : m + x < 2 * x)]; simp

lemma s_ext (m M : ℕ) (h : m + 1 ≤ M) : ∑ i ∈ range M, F2 m i = s m := by
  unfold s
  symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    unfold F2
    rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < x + 1)]; simp

lemma recR (p : ℕ) : ((p : ℚ) + 3) * r (p + 2) - 3 * (2 * (p : ℚ) + 3) * r (p + 1) + (p : ℚ) * r p = 0 := by
  rw [← r_ext (p + 2) (p + 3) (by omega), ← r_ext (p + 1) (p + 3) (by omega), ← r_ext p (p + 3) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [ptA]
  rw [Finset.sum_range_sub (fun k => G1 p k)]
  unfold G1 F1
  rw [Nat.choose_eq_zero_of_lt (by omega : p + 2 + (p + 3) < 2 * (p + 3))]
  simp

lemma recS (p : ℕ) : ((p : ℚ) + 2) * ((p : ℚ) + 1) * s (p + 2) - 3 * (2 * (p : ℚ) + 3) * ((p : ℚ) + 1) * s (p + 1)
    + ((p : ℚ) + 2) * (p : ℚ) * s p = 0 := by
  rw [← s_ext (p + 2) (p + 3) (by omega), ← s_ext (p + 1) (p + 3) (by omega), ← s_ext p (p + 3) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [ptB]
  rw [Finset.sum_range_sub (fun i => G2 p i)]
  unfold G2 F2
  rw [Nat.choose_eq_zero_of_lt (by omega : p + 2 + 1 < p + 3 + 1)]
  simp

lemma rs : ∀ m : ℕ, ((m : ℚ) + 1) * r m = s m
  | 0 => by simp [r, s, F1, F2, cb]
  | 1 => by
      simp [r, s, F1, F2, cb, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
      norm_num
  | p + 2 => by
      have h0 := rs p
      have h1 := rs (p + 1)
      have hR := recR p
      have hS := recS p
      have hne : ((p : ℚ) + 2) * ((p : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      push_cast at h1 ⊢
      linear_combination ((p : ℚ) + 2) * ((p : ℚ) + 1) * hR - hS + 3 * (2 * (p : ℚ) + 3) * ((p : ℚ) + 1) * h1
        - ((p : ℚ) + 2) * (p : ℚ) * h0

theorem solution_main : ∀ n : ℕ, 1 ≤ n → T n 1 = (A156017 (n - 1) : ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.range (m + 1 - 1 + 1), (((m + 1).choose (m + 1 - 1 - i) * (i + (m + 1) - 1).choose (m + 1 - 1) : ℕ) : ℚ)
      = s m := by
    unfold s
    rw [show m + 1 - 1 + 1 = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    unfold F2
    rw [show m + 1 - 1 - i = m - i by omega, show i + (m + 1) - 1 = m + i by omega, show m + 1 - 1 = m by omega,
      Nat.choose_symm_of_eq_add (show m + 1 = (m - i) + (i + 1) by omega), Nat.choose_symm_add]
    push_cast; ring
  unfold T
  rw [hsum, ← rs m]
  unfold A156017 r
  push_cast
  have hc : ∑ k ∈ range (m + 1), F1 m k = ∑ x ∈ range (m + 1), ((m + x).choose (2 * x) : ℚ) * (catalan x : ℚ) := by
    apply Finset.sum_congr rfl; intro k _; unfold F1; rw [cb_cat]
  rw [hc]; field_simp

end OMA.S_oeis_a183875

theorem OMA.solution : type_of% @OMA.S_oeis_a183875.main := OMA.S_oeis_a183875.solution_main

