import OMAStatements.S_oeis_a246875

/-!
# Proof of OEIS A246875

We prove all four claims of Zhi-Wei Sun's conjecture for
`a(n) = (∑ k ∈ Finset.range n, C(n-1,k)^2 * C(n+k,k)^2 / C(k+2,2)) / n`:
1. Via an explicit Zeilberger creative telescoping certificate `G(n, k)`, we establish the
   exact order-2 linear recurrence
   `(n+2)(n+3)^2(2n+1) a(n+2) - 4(17n^4 + 68n^3 + 92n^2 + 48n + 9) a(n+1) + n(n-1)^2(2n+3) a(n) = 0`
   for all `n ≥ 1`, hence `ratio (n + 1) = A n - B n / ratio n`.
2. Setting `L = 17 + 12√2`, `u n = L * (2n - 3) / (2n + 6)`, and `v n = L * (2n - 1) / (2n + 8)`,
   we prove by induction that `u n < ratio n < v n` for all `n ≥ 3`. Every polynomial
   inequality reduces (after substituting `n = t + 3` and `(√2)^2 = 2`) to a polynomial in `t ≥ 0`
   with strictly positive coefficients.
3. This immediately gives `ratio n → L` (by squeeze) and `ratio n < ratio (n + 1)` for all
   `n ≥ 1` (since `f(x) = x^2 - A n * x + B n` is strictly negative at `1` and `v n`, hence on
   `(1, v n)`).
4. Finally, writing `S_log n = n * log (ratio n) - log (a n)`, we have
   `n(n+1)(n+2) (log (rootRatio n) - log (rootRatio (n+1))) = 2 S_log n - n(n+1) log(ratio(n+1)/ratio n)`.
   For `n ≥ 3`, `2 S_log n ≥ 2 S_log 3 = 2 log(134^3 / 13^4) > 8`, while
   `n(n+1) log(ratio(n+1)/ratio n) ≤ n(n+1) (A n / u n - B n / (u n)^2 - 1) < 8`, proving
   strict decrease of `rootRatio` for `n > 1`; and `0 ≤ log (rootRatio n) ≤ log L / (n + 1)`
   yields `rootRatio n → 1`.
-/

namespace OMA.S_oeis_a246875

open Filter Topology

/-! ### Part 1: Positivity and initial values -/

private noncomputable def F0 (n k : ℕ) : ℝ :=
  ((n - 1).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2 / ((k + 2).choose 2 : ℝ)

private lemma q23 (n : ℕ) : a n = (∑ k ∈ Finset.range n, F0 n k) / (n : ℝ) := rfl

private lemma q37 (n k : ℕ) : 0 ≤ F0 n k := by
  unfold F0
  positivity

private lemma q41 (n : ℕ) : F0 n 0 = 1 := by
  unfold F0
  norm_num

private lemma q8 {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) : F0 n k = 0 := by
  unfold F0
  have hlt : n - 1 < k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

private lemma q45 {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rw [q23]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hsum : 1 ≤ ∑ k ∈ Finset.range n, F0 n k := by
    calc (1 : ℝ) = F0 n 0 := (q41 n).symm
      _ ≤ ∑ k ∈ Finset.range n, F0 n k :=
        Finset.single_le_sum (fun k _ => q37 n k) h0mem
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact div_pos (by linarith) hn_pos

private lemma q44 : a 1 = 1 := by
  unfold a
  simp

private lemma q43 : a 2 = 2 := by
  unfold a
  simp [Finset.sum_range_succ]
  norm_num

private lemma q40 : a 3 = 13 := by
  unfold a
  simp [Finset.sum_range_succ]
  norm_num [Nat.choose]

private lemma q42 : a 4 = 134 := by
  unfold a
  simp [Finset.sum_range_succ]
  norm_num [Nat.choose]

private lemma q35 : ratio 1 = 2 := by
  unfold ratio; rw [q43, q44]; norm_num

private lemma q30 : ratio 2 = 13 / 2 := by
  unfold ratio; rw [q40, q43]

private lemma q26 : ratio 3 = 134 / 13 := by
  unfold ratio; rw [q42, q40]

private lemma q34 {n : ℕ} (hn : 1 ≤ n) : 0 < ratio n :=
  div_pos (q45 (by omega)) (q45 hn)

/-! ### Part 2: Exact order-2 recurrence via Zeilberger creative telescoping -/

private lemma q5 {n k : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - k) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
  by_cases hkn : k ≤ n
  · cases n with
    | zero => omega
    | succ m =>
      have hnat : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
        have hfac' : (m + 1).choose k * (k.factorial * (m + 1 - k).factorial) = (m + 1).factorial := by
          rw [← mul_assoc]
          exact Nat.choose_mul_factorial_mul_factorial hkn
        by_cases hkm : k ≤ m
        · have hfac2 : m.choose k * (k.factorial * (m - k).factorial) = m.factorial := by
            rw [← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hkm
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          have hstep : (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial) =
              (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by
            calc (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial)
                = (m + 1).choose k * (k.factorial * ((m - k + 1) * (m - k).factorial)) := by
                  rw [hsub]; ring
              _ = (m + 1).choose k * (k.factorial * (m + 1 - k).factorial) := by
                  rw [← hsub, hsub, ← Nat.factorial_succ]
              _ = (m + 1).factorial := hfac'
              _ = (m + 1) * m.factorial := Nat.factorial_succ m
              _ = (m + 1) * (m.choose k * (k.factorial * (m - k).factorial)) := by rw [← hfac2]
              _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
          have hpos : 0 < k.factorial * (m - k).factorial :=
            Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
          exact Nat.eq_of_mul_eq_mul_right hpos hstep
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          simp
      have hcast : (((m + 1 - k : ℕ) : ℝ)) * ((m + 1).choose k : ℝ) =
          (((m + 1 : ℕ) : ℝ)) * (m.choose k : ℝ) := by exact_mod_cast hnat
      have hsubcast : ((m + 1 - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkn]
      simpa [Nat.add_sub_cancel, hsubcast] using hcast
  · have hlt1 : n < k := by omega
    have hlt2 : n - 1 < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma q7 (m k : ℕ) :
    ((k : ℝ) + 1) * (m.choose (k + 1) : ℝ) = ((m : ℝ) - k) * (m.choose k : ℝ) := by
  by_cases hkm : k ≤ m
  · have hnat : (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
      have h := Nat.choose_succ_right_eq m k
      linarith
    have hcast : (((k + 1 : ℕ) : ℝ)) * (m.choose (k + 1) : ℝ) =
        (((m - k : ℕ) : ℝ)) * (m.choose k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hkm, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  · have hlt1 : m < k + 1 := by omega
    have hlt2 : m < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma q4 (m k : ℕ) :
    ((m : ℝ) + 1) * ((m + 1 + k).choose k : ℝ) = ((m : ℝ) + 1 + k) * ((m + k).choose k : ℝ) := by
  have h := q5 (n := m + 1 + k) (k := k) (by omega)
  have hsub : m + 1 + k - 1 = m + k := by omega
  rw [hsub] at h
  push_cast at h ⊢
  linarith

private lemma q3 (m k : ℕ) :
    ((k : ℝ) + 1) * ((m + 1 + k).choose (k + 1) : ℝ) =
      ((m : ℝ) + 1 + k) * ((m + k).choose k : ℝ) := by
  have hnat : (k + 1) * (m + 1 + k).choose (k + 1) = (m + 1 + k) * (m + k).choose k := by
    have h := Nat.add_one_mul_choose_eq (m + k) k
    have heq : m + k + 1 = m + 1 + k := by omega
    rw [heq] at h
    linarith
  have hcast : (((k + 1 : ℕ) : ℝ)) * ((m + 1 + k).choose (k + 1) : ℝ) =
      (((m + 1 + k : ℕ) : ℝ)) * ((m + k).choose k : ℝ) := by exact_mod_cast hnat
  push_cast at hcast ⊢
  exact hcast

private lemma q14 (k : ℕ) :
    ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
  have hnat : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    exact Nat.mul_div_cancel' heven
  have hcast : (2 : ℝ) * ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at this
    exact this
  linarith

private def qp (n k : ℝ) : ℝ :=
  k * ((24 + 160 * n + 48 * n ^ 2 - 1568 * n ^ 3 - 4360 * n ^ 4 - 5248 * n ^ 5 -
        3264 * n ^ 6 - 1024 * n ^ 7 - 128 * n ^ 8) +
    k * ((-36 - 192 * n - 592 * n ^ 2 - 1520 * n ^ 3 - 2684 * n ^ 4 - 2816 * n ^ 5 -
          1664 * n ^ 6 - 512 * n ^ 7 - 64 * n ^ 8) +
      k * ((-24 * n + 68 * n ^ 2 + 464 * n ^ 3 + 596 * n ^ 4 + 288 * n ^ 5 + 48 * n ^ 6) +
        k * (12 + 56 * n + 188 * n ^ 2 + 416 * n ^ 3 + 424 * n ^ 4 + 192 * n ^ 5 + 32 * n ^ 6))))

private noncomputable def gc (n k : ℕ) : ℝ :=
  qp n k * (k : ℝ) ^ 2 * F0 (n + 2) k /
    (((n : ℝ) + 2 + k) ^ 2 * ((n : ℝ) + 1 + k) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)

private lemma q28 (n : ℕ) : gc n 0 = 0 := by
  unfold gc
  simp

private lemma q32 (n : ℕ) : gc n (n + 2) = 0 := by
  unfold gc
  rw [q8 (by omega) le_rfl]
  simp

private lemma q13 (n k : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * ((n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * F0 (n + 2) k +
      (-4 * (17 * (n : ℝ) ^ 4 + 68 * (n : ℝ) ^ 3 + 92 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 9)) *
        F0 (n + 1) k +
      ((n : ℝ) + 1) * ((n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 3) * F0 n k =
    gc n (k + 1) - gc n k := by
  set x : ℝ := (n : ℝ)
  set y : ℝ := (k : ℝ)
  have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < n)
  have hx1 : 0 < x + 1 := by linarith
  have hx2 : 0 < x + 2 := by linarith
  have hy0 : 0 ≤ y := Nat.cast_nonneg k
  have hy1 : 0 < y + 1 := by linarith
  have hy2 : 0 < y + 2 := by linarith
  have hy3 : 0 < y + 3 := by linarith
  have hxy1 : 0 < x + 1 + y := by linarith
  have hxy2 : 0 < x + 2 + y := by linarith
  have hxy3 : 0 < x + 3 + y := by linarith
  set C1 : ℝ := ((n + 1).choose k : ℝ)
  set C2 : ℝ := ((n + 2 + k).choose k : ℝ)
  set M : ℝ := C1 ^ 2 * C2 ^ 2
  -- Express every binomial factor in terms of C1 and C2
  have hCn : (n.choose k : ℝ) = (x + 1 - y) / (x + 1) * C1 := by
    have h := q5 (n := n + 1) (k := k) (by omega)
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub] at h
    push_cast at h
    have hne : x + 1 ≠ 0 := ne_of_gt hx1
    field_simp [hne]
    linarith
  have hCn1 : ((n - 1).choose k : ℝ) = (x - y) * (x + 1 - y) / (x * (x + 1)) * C1 := by
    have h := q5 (n := n) (k := k) hn
    have hne : x ≠ 0 := ne_of_gt hx
    have hne1 : x + 1 ≠ 0 := ne_of_gt hx1
    rw [hCn] at h
    field_simp [hne, hne1] at h ⊢
    linarith
  have hC1_succ : ((n + 1).choose (k + 1) : ℝ) = (x + 1 - y) / (y + 1) * C1 := by
    have h := q7 (n + 1) k
    push_cast at h
    have hne : y + 1 ≠ 0 := ne_of_gt hy1
    field_simp [hne]
    linarith
  have hD1 : ((n + 1 + k).choose k : ℝ) = (x + 2) / (x + 2 + y) * C2 := by
    have h := q4 (n + 1) k
    have heq : n + 1 + 1 + k = n + 2 + k := by omega
    rw [heq] at h
    push_cast at h
    have hne : x + 2 + y ≠ 0 := ne_of_gt hxy2
    field_simp [hne]
    linarith
  have hD0 : ((n + k).choose k : ℝ) = (x + 1) * (x + 2) / ((x + 1 + y) * (x + 2 + y)) * C2 := by
    have h := q4 n k
    rw [hD1] at h
    have hne1 : x + 1 + y ≠ 0 := ne_of_gt hxy1
    have hne2 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    field_simp [hne1, hne2] at h ⊢
    linarith
  have hD2_succ : ((n + 2 + (k + 1)).choose (k + 1) : ℝ) = (x + 3 + y) / (y + 1) * C2 := by
    have h := q3 (n + 2) k
    have heq : n + 2 + 1 + k = n + 2 + (k + 1) := by omega
    rw [heq] at h
    push_cast at h
    have hne : y + 1 ≠ 0 := ne_of_gt hy1
    field_simp [hne]
    linarith
  -- Express F0(n+2, k), F0(n+1, k), F0(n, k), gc(n, k), gc(n, k+1) in terms of M
  have hF2 : F0 (n + 2) k = 2 / ((y + 1) * (y + 2)) * M := by
    unfold F0
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, q14]
    have h1 : y + 1 ≠ 0 := ne_of_gt hy1
    have h2 : y + 2 ≠ 0 := ne_of_gt hy2
    change C1 ^ 2 * C2 ^ 2 / ((y + 2) * (y + 1) / 2) = 2 / ((y + 1) * (y + 2)) * (C1 ^ 2 * C2 ^ 2)
    field_simp [h1, h2]
  have hF1 : F0 (n + 1) k =
      (x + 1 - y) ^ 2 * (x + 2) ^ 2 / ((x + 1) ^ 2 * (x + 2 + y) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M := by
    unfold F0
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, hCn, hD1, q14]
    have h1 : x + 1 ≠ 0 := ne_of_gt hx1
    have h2 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    have h3 : y + 1 ≠ 0 := ne_of_gt hy1
    have h4 : y + 2 ≠ 0 := ne_of_gt hy2
    change (((x + 1 - y) / (x + 1) * C1) ^ 2 * ((x + 2) / (x + 2 + y) * C2) ^ 2) /
        ((y + 2) * (y + 1) / 2) = _
    dsimp only [M]
    field_simp [h1, h2, h3, h4]
  have hF0 : F0 n k =
      (x - y) ^ 2 * (x + 1 - y) ^ 2 * (x + 2) ^ 2 /
        (x ^ 2 * (x + 1 + y) ^ 2 * (x + 2 + y) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M := by
    unfold F0
    rw [hCn1, hD0, q14]
    have h0 : x ≠ 0 := ne_of_gt hx
    have h1 : x + 1 ≠ 0 := ne_of_gt hx1
    have h2 : x + 1 + y ≠ 0 := ne_of_gt hxy1
    have h3 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    have h4 : y + 1 ≠ 0 := ne_of_gt hy1
    have h5 : y + 2 ≠ 0 := ne_of_gt hy2
    change (((x - y) * (x + 1 - y) / (x * (x + 1)) * C1) ^ 2 *
        ((x + 1) * (x + 2) / ((x + 1 + y) * (x + 2 + y)) * C2) ^ 2) /
        ((y + 2) * (y + 1) / 2) = _
    dsimp only [M]
    field_simp [h0, h1, h2, h3, h4, h5]
  have hGk : gc n k =
      qp x y * y ^ 2 /
        ((x + 2 + y) ^ 2 * (x + 1 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M := by
    unfold gc
    rw [hF2]
    change qp x y * y ^ 2 * (2 / ((y + 1) * (y + 2)) * M) /
        ((x + 2 + y) ^ 2 * (x + 1 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2) = _
    ring
  have hGk1 : gc n (k + 1) =
      qp x (y + 1) * (x + 1 - y) ^ 2 /
        ((x + 2 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2 * (y + 1) ^ 2) *
        (2 / ((y + 2) * (y + 3))) * M := by
    unfold gc F0
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, hC1_succ, hD2_succ, q14 (k + 1)]
    have h0 : x ≠ 0 := ne_of_gt hx
    have h1 : x + 1 ≠ 0 := ne_of_gt hx1
    have h2 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    have h3 : x + 3 + y ≠ 0 := ne_of_gt hxy3
    have h4 : y + 1 ≠ 0 := ne_of_gt hy1
    have h5 : y + 2 ≠ 0 := ne_of_gt hy2
    have h6 : y + 3 ≠ 0 := ne_of_gt hy3
    have hcast : ((k + 1 : ℕ) : ℝ) = y + 1 := by push_cast; rfl
    rw [hcast]
    have hring1 : x + 2 + (y + 1) = x + 3 + y := by ring
    have hring2 : x + 1 + (y + 1) = x + 2 + y := by ring
    have hring3 : y + 1 + 2 = y + 3 := by ring
    have hring4 : y + 1 + 1 = y + 2 := by ring
    change qp x (y + 1) * (y + 1) ^ 2 *
        (((x + 1 - y) / (y + 1) * C1) ^ 2 * ((x + 3 + y) / (y + 1) * C2) ^ 2 /
          ((y + 1 + 2) * (y + 1 + 1) / 2)) /
        ((x + 2 + (y + 1)) ^ 2 * (x + 1 + (y + 1)) ^ 2 * x ^ 2 * (x + 1) ^ 2) = _
    rw [hring1, hring2, hring3, hring4]
    dsimp only [M]
    field_simp [h0, h1, h2, h3, h4, h5, h6]
  rw [hF2, hF1, hF0, hGk, hGk1]
  change (x + 1) * (x + 3) ^ 2 * (2 * x + 1) * (2 / ((y + 1) * (y + 2)) * M) +
      (-4 * (17 * x ^ 4 + 68 * x ^ 3 + 92 * x ^ 2 + 48 * x + 9)) *
        ((x + 1 - y) ^ 2 * (x + 2) ^ 2 / ((x + 1) ^ 2 * (x + 2 + y) ^ 2) *
          (2 / ((y + 1) * (y + 2))) * M) +
      (x + 1) * (x - 1) ^ 2 * (2 * x + 3) *
        ((x - y) ^ 2 * (x + 1 - y) ^ 2 * (x + 2) ^ 2 /
          (x ^ 2 * (x + 1 + y) ^ 2 * (x + 2 + y) ^ 2) *
          (2 / ((y + 1) * (y + 2))) * M) =
    qp x (y + 1) * (x + 1 - y) ^ 2 /
        ((x + 2 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2 * (y + 1) ^ 2) *
        (2 / ((y + 2) * (y + 3))) * M -
      qp x y * y ^ 2 /
        ((x + 2 + y) ^ 2 * (x + 1 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M
  -- Factor out M and clear positive denominators
  have h0 : x ≠ 0 := ne_of_gt hx
  have h1 : x + 1 ≠ 0 := ne_of_gt hx1
  have h2 : x + 1 + y ≠ 0 := ne_of_gt hxy1
  have h3 : x + 2 + y ≠ 0 := ne_of_gt hxy2
  have h4 : y + 1 ≠ 0 := ne_of_gt hy1
  have h5 : y + 2 ≠ 0 := ne_of_gt hy2
  have h6 : y + 3 ≠ 0 := ne_of_gt hy3
  unfold qp
  field_simp [h0, h1, h2, h3, h4, h5, h6]
  ring

private lemma q22 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 2) * ((n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * a (n + 2) -
      4 * (17 * (n : ℝ) ^ 4 + 68 * (n : ℝ) ^ 3 + 92 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 9) * a (n + 1) +
      (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 3) * a n = 0 := by
  have htel :
      ∑ k ∈ Finset.range (n + 2),
        (((n : ℝ) + 1) * ((n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * F0 (n + 2) k +
          (-4 * (17 * (n : ℝ) ^ 4 + 68 * (n : ℝ) ^ 3 + 92 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 9)) *
            F0 (n + 1) k +
          ((n : ℝ) + 1) * ((n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 3) * F0 n k) = 0 := by
    calc _ = ∑ k ∈ Finset.range (n + 2), (gc n (k + 1) - gc n k) := by
          refine Finset.sum_congr rfl (fun k _ => q13 n k hn)
      _ = gc n (n + 2) - gc n 0 := Finset.sum_range_sub (gc n) (n + 2)
      _ = 0 := by rw [q32, q28, sub_self]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htel
  have hS2 : ∑ k ∈ Finset.range (n + 2), F0 (n + 2) k = ((n : ℝ) + 2) * a (n + 2) := by
    rw [q23]
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
  have hS1 : ∑ k ∈ Finset.range (n + 2), F0 (n + 1) k = ((n : ℝ) + 1) * a (n + 1) := by
    rw [Finset.sum_range_succ, q8 (by omega) le_rfl, add_zero, q23]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
  have hS0 : ∑ k ∈ Finset.range (n + 2), F0 n k = (n : ℝ) * a n := by
    rw [Finset.sum_range_succ, q8 hn (by omega), add_zero,
      Finset.sum_range_succ, q8 hn le_rfl, add_zero, q23]
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hne]
  rw [hS2, hS1, hS0] at htel
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn1
  linarith

/-! ### Part 3: Ratio recurrence and degree-1 sandwich bounds -/

private def dp (x : ℝ) : ℝ := (x + 2) * (x + 3) ^ 2 * (2 * x + 1)
private def ap (x : ℝ) : ℝ := 4 * (17 * x ^ 4 + 68 * x ^ 3 + 92 * x ^ 2 + 48 * x + 9)
private def bn (x : ℝ) : ℝ := x * (x - 1) ^ 2 * (2 * x + 3)

private noncomputable def af (n : ℕ) : ℝ := ap n / dp n
private noncomputable def bf (n : ℕ) : ℝ := bn n / dp n

private lemma q33 {x : ℝ} (hx : 0 ≤ x) : 0 < dp x := by
  unfold dp; positivity

private lemma q24 (n : ℕ) : 0 ≤ bf n := by
  unfold bf bn
  exact div_nonneg (by positivity) (le_of_lt (q33 (Nat.cast_nonneg n)))

private lemma q10 {n : ℕ} (hn : 1 ≤ n) :
    ratio (n + 1) = af n - bf n / ratio n := by
  have hrec := q22 n hn
  have hD : dp n ≠ 0 := ne_of_gt (q33 (Nat.cast_nonneg n))
  have ha0 : a n ≠ 0 := ne_of_gt (q45 hn)
  have ha1 : a (n + 1) ≠ 0 := ne_of_gt (q45 (by omega))
  unfold dp at hD
  unfold ratio af bf dp ap bn
  field_simp [hD, ha0, ha1]
  linarith

private noncomputable def lv : ℝ := 17 + 12 * Real.sqrt 2

private lemma q38 : 0 < lv := by
  unfold lv; positivity

private noncomputable def ub (n : ℕ) : ℝ :=
  lv * (2 * (n : ℝ) - 3) / (2 * (n : ℝ) + 6)

private noncomputable def vb (n : ℕ) : ℝ :=
  lv * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 8)

private lemma q29 {n : ℕ} (hn : 3 ≤ n) : 0 < ub n := by
  unfold ub
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < lv := q38
  have h2 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have h3 : 0 < 2 * (n : ℝ) + 6 := by linarith
  positivity

private lemma q15 : ub 3 < ratio 3 := by
  rw [q26]
  unfold ub lv
  have hsq : Real.sqrt 2 < (315 : ℝ) / 156 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma q1 : ratio 3 < vb 3 := by
  rw [q26]
  unfold vb lv
  have hsq : (771 : ℝ) / 780 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma q27 {n : ℕ} (hn : 3 ≤ n) :
    ub (n + 1) < af n - bf n / ub n := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < dp x := q33 (by linarith)
  have hL : 0 < lv := q38
  have hUN : 0 < 2 * x - 3 := by linarith
  have hUD : 0 < 2 * x + 6 := by linarith
  have hUD1 : 0 < 2 * (x + 1) + 6 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < ap x * lv * (2 * x - 3) * (2 * (x + 1) + 6) -
        bn x * (2 * x + 6) * (2 * (x + 1) + 6) -
        dp x * lv ^ 2 * (2 * x - 3) * (2 * (x + 1) - 3) := by
    have heq :
        ap x * lv * (2 * x - 3) * (2 * (x + 1) + 6) -
          bn x * (2 * x + 6) * (2 * (x + 1) + 6) -
          dp x * lv ^ 2 * (2 * x - 3) * (2 * (x + 1) - 3) =
        (1054620 + 743904 * Real.sqrt 2) +
          (1299240 + 915840 * Real.sqrt 2) * t +
          (497727 + 350568 * Real.sqrt 2) * t ^ 2 +
          (71541 + 50328 * Real.sqrt 2) * t ^ 3 +
          (3078 + 2160 * Real.sqrt 2) * t ^ 4 := by
      unfold ap bn dp lv
      rw [hx]
      linear_combination
        (-144 * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 3) * (2 * t + 5)) * hsq
    rw [heq]
    positivity
  unfold ub af bf
  push_cast
  change lv * (2 * (x + 1) - 3) / (2 * (x + 1) + 6) <
    ap x / dp x - bn x / dp x / (lv * (2 * x - 3) / (2 * x + 6))
  rw [← sub_pos]
  have hdenom : 0 < dp x * lv * (2 * x - 3) * (2 * (x + 1) + 6) := by positivity
  have hrew :
      ap x / dp x - bn x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) -
        lv * (2 * (x + 1) - 3) / (2 * (x + 1) + 6) =
      (ap x * lv * (2 * x - 3) * (2 * (x + 1) + 6) -
        bn x * (2 * x + 6) * (2 * (x + 1) + 6) -
        dp x * lv ^ 2 * (2 * x - 3) * (2 * (x + 1) - 3)) /
        (dp x * lv * (2 * x - 3) * (2 * (x + 1) + 6)) := by
    field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hUN, ne_of_gt hUD, ne_of_gt hUD1]
  rw [hrew]
  exact div_pos hpoly hdenom

private lemma q25 {n : ℕ} (hn : 3 ≤ n) :
    af n - bf n / vb n < vb (n + 1) := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < dp x := q33 (by linarith)
  have hL : 0 < lv := q38
  have hVN : 0 < 2 * x - 1 := by linarith
  have hVD : 0 < 2 * x + 8 := by linarith
  have hVD1 : 0 < 2 * (x + 1) + 8 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < dp x * lv ^ 2 * (2 * x - 1) * (2 * (x + 1) - 1) -
        ap x * lv * (2 * x - 1) * (2 * (x + 1) + 8) +
        bn x * (2 * x + 8) * (2 * (x + 1) + 8) := by
    have heq :
        dp x * lv ^ 2 * (2 * x - 1) * (2 * (x + 1) - 1) -
          ap x * lv * (2 * x - 1) * (2 * (x + 1) + 8) +
          bn x * (2 * x + 8) * (2 * (x + 1) + 8) =
        (2654532 + 1887840 * Real.sqrt 2) +
          (3116088 + 2215296 * Real.sqrt 2) * t +
          (1346373 + 956664 * Real.sqrt 2) * t ^ 2 +
          (254007 + 180360 * Real.sqrt 2) * t ^ 3 +
          (17658 + 12528 * Real.sqrt 2) * t ^ 4 := by
      unfold ap bn dp lv
      rw [hx]
      linear_combination
        (144 * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 5) * (2 * t + 7)) * hsq
    rw [heq]
    positivity
  unfold vb af bf
  push_cast
  change ap x / dp x - bn x / dp x / (lv * (2 * x - 1) / (2 * x + 8)) <
    lv * (2 * (x + 1) - 1) / (2 * (x + 1) + 8)
  rw [← sub_pos]
  have hdenom : 0 < dp x * lv * (2 * x - 1) * (2 * (x + 1) + 8) := by positivity
  have hrew :
      lv * (2 * (x + 1) - 1) / (2 * (x + 1) + 8) -
        (ap x / dp x - bn x / dp x / (lv * (2 * x - 1) / (2 * x + 8))) =
      (dp x * lv ^ 2 * (2 * x - 1) * (2 * (x + 1) - 1) -
        ap x * lv * (2 * x - 1) * (2 * (x + 1) + 8) +
        bn x * (2 * x + 8) * (2 * (x + 1) + 8)) /
        (dp x * lv * (2 * x - 1) * (2 * (x + 1) + 8)) := by
    field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hVN, ne_of_gt hVD, ne_of_gt hVD1]
    ring
  rw [hrew]
  exact div_pos hpoly hdenom

private lemma q16 {n : ℕ} (hn : 3 ≤ n) : ub n < ratio n ∧ ratio n < vb n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨q15, q1⟩
  | succ k hk ih =>
    have hrec := q10 (n := k) (by omega)
    have hu_pos : 0 < ub k := q29 hk
    have hr_pos : 0 < ratio k := lt_trans hu_pos ih.1
    have hv_pos : 0 < vb k := lt_trans hr_pos ih.2
    have hB : 0 ≤ bf k := q24 k
    have hlo : bf k / ratio k ≤ bf k / ub k :=
      div_le_div_of_nonneg_left hB hu_pos (le_of_lt ih.1)
    have hhi : bf k / vb k ≤ bf k / ratio k :=
      div_le_div_of_nonneg_left hB hr_pos (le_of_lt ih.2)
    refine ⟨?_, ?_⟩
    · calc ub (k + 1) < af k - bf k / ub k := q27 hk
        _ ≤ af k - bf k / ratio k := by linarith
        _ = ratio (k + 1) := hrec.symm
    · calc ratio (k + 1) = af k - bf k / ratio k := hrec
        _ ≤ af k - bf k / vb k := by linarith
        _ < vb (k + 1) := q25 hk

/-! ### Part 4: Claim 1 (strict increase of `ratio`) and Claim 2 (`ratio → 17 + 12√2`) -/

private lemma q12 {n : ℕ} (hn : 3 ≤ n) :
    vb n ^ 2 - af n * vb n + bf n < 0 := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < dp x := q33 (by linarith)
  have hVD : 0 < 2 * x + 8 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < ap x * lv * (2 * x - 1) * (2 * x + 8) -
        bn x * (2 * x + 8) ^ 2 -
        dp x * lv ^ 2 * (2 * x - 1) ^ 2 := by
    have heq :
        ap x * lv * (2 * x - 1) * (2 * x + 8) -
          bn x * (2 * x + 8) ^ 2 -
          dp x * lv ^ 2 * (2 * x - 1) ^ 2 =
        (1766772 + 1239840 * Real.sqrt 2) +
          (1706040 + 1195776 * Real.sqrt 2) * t +
          (568341 + 397656 * Real.sqrt 2) * t ^ 2 +
          (75231 + 52488 * Real.sqrt 2) * t ^ 3 +
          (3114 + 2160 * Real.sqrt 2) * t ^ 4 := by
      unfold ap bn dp lv
      rw [hx]
      linear_combination
        (-144 * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 5) ^ 2) * hsq
    rw [heq]
    positivity
  unfold vb af bf
  change (lv * (2 * x - 1) / (2 * x + 8)) ^ 2 -
      ap x / dp x * (lv * (2 * x - 1) / (2 * x + 8)) + bn x / dp x < 0
  have hdenom : 0 < dp x * (2 * x + 8) ^ 2 := by positivity
  have hrew :
      (lv * (2 * x - 1) / (2 * x + 8)) ^ 2 -
        ap x / dp x * (lv * (2 * x - 1) / (2 * x + 8)) + bn x / dp x =
      -(ap x * lv * (2 * x - 1) * (2 * x + 8) -
        bn x * (2 * x + 8) ^ 2 -
        dp x * lv ^ 2 * (2 * x - 1) ^ 2) / (dp x * (2 * x + 8) ^ 2) := by
    field_simp [ne_of_gt hD, ne_of_gt hVD]
    ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpoly) hdenom

private lemma q21 {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ^ 2 - af n * 1 + bf n < 0 := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < dp x := q33 (by linarith)
  unfold af bf
  change 1 ^ 2 - ap x / dp x * 1 + bn x / dp x < 0
  rw [show (1 : ℝ) ^ 2 - ap x / dp x * 1 + bn x / dp x =
      -(ap x - dp x - bn x) / dp x by field_simp [ne_of_gt hD]; ring]
  apply div_neg_of_neg_of_pos _ hD
  rw [neg_lt_zero]
  unfold ap dp bn
  rw [hx]
  have heq :
      4 * (17 * (t + 3) ^ 4 + 68 * (t + 3) ^ 3 + 92 * (t + 3) ^ 2 + 48 * (t + 3) + 9) -
        (t + 3 + 2) * (t + 3 + 3) ^ 2 * (2 * (t + 3) + 1) -
        (t + 3) * (t + 3 - 1) ^ 2 * (2 * (t + 3) + 3) =
      15408 + 15888 * t + 6082 * t ^ 2 + 1024 * t ^ 3 + 64 * t ^ 4 := by ring
  rw [heq]
  positivity

private lemma q20 {n : ℕ} (hn : 3 ≤ n) : 1 < ub n := by
  unfold ub lv
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) + 6 := by linarith
  rw [one_lt_div hden]
  have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
  nlinarith

private lemma ratio_strict_inc (n : ℕ) (hn : 0 < n) : ratio n < ratio (n + 1) := by
  match n with
  | 0 => omega
  | 1 => rw [q35, q30]; norm_num
  | 2 => rw [q30, q26]; norm_num
  | n + 3 =>
    have hm : 3 ≤ n + 3 := by omega
    have hsw := q16 hm
    have hr1 : 1 < ratio (n + 3) := lt_trans (q20 hm) hsw.1
    have hrv : ratio (n + 3) < vb (n + 3) := hsw.2
    have hf1 : (1 : ℝ) ^ 2 - af (n + 3) * 1 + bf (n + 3) < 0 := q21 hm
    have hfv : vb (n + 3) ^ 2 - af (n + 3) * vb (n + 3) + bf (n + 3) < 0 :=
      q12 hm
    set r := ratio (n + 3)
    set v := vb (n + 3)
    set A := af (n + 3)
    set B := bf (n + 3)
    have hconv : (v - 1) * (r ^ 2 - A * r + B) =
        (v - r) * (1 ^ 2 - A * 1 + B) + (r - 1) * (v ^ 2 - A * v + B) -
        (v - r) * (r - 1) * (v - 1) := by ring
    have hmul_neg : (v - 1) * (r ^ 2 - A * r + B) < 0 := by
      rw [hconv]
      have h1 : (v - r) * (1 ^ 2 - A * 1 + B) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hf1
      have h2 : (r - 1) * (v ^ 2 - A * v + B) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hfv
      have h3 : 0 < (v - r) * (r - 1) * (v - 1) := by
        have hv1 : 0 < v - 1 := by linarith
        have hvr : 0 < v - r := by linarith
        have hr1' : 0 < r - 1 := by linarith
        positivity
      linarith
    have hfr : r ^ 2 - A * r + B < 0 := by
      have hv1 : 0 < v - 1 := by linarith
      nlinarith
    have hrpos : 0 < r := by linarith
    have hrec := q10 (n := n + 3) (by omega)
    rw [hrec]
    change r < A - B / r
    rw [lt_sub_iff_add_lt, ← sub_pos]
    have hrew : A - (r + B / r) = -(r ^ 2 - A * r + B) / r := by
      field_simp [ne_of_gt hrpos]; ring
    rw [hrew]
    exact div_pos (by linarith) hrpos

private lemma q17 : Tendsto ub atTop (nhds lv) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 6)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + 6) atTop atTop :=
      Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hlim : Tendsto (fun n : ℕ => lv * (1 - 9 * (1 / (2 * (n : ℝ) + 6)))) atTop
      (nhds (lv * (1 - 9 * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  simp only [mul_zero, sub_zero, mul_one] at hlim
  refine hlim.congr (fun n => ?_)
  unfold ub
  have hden : (2 : ℝ) * (n : ℝ) + 6 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma q18 : Tendsto vb atTop (nhds lv) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 8)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + 8) atTop atTop :=
      Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hlim : Tendsto (fun n : ℕ => lv * (1 - 9 * (1 / (2 * (n : ℝ) + 8)))) atTop
      (nhds (lv * (1 - 9 * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  simp only [mul_zero, sub_zero, mul_one] at hlim
  refine hlim.congr (fun n => ?_)
  unfold vb
  have hden : (2 : ℝ) * (n : ℝ) + 8 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma ratio_tendsto : Tendsto ratio atTop (nhds (17 + 12 * Real.sqrt 2)) := by
  change Tendsto ratio atTop (nhds lv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' q17 q18 ?_ ?_
  · rw [eventually_atTop]
    exact ⟨3, fun n hn => le_of_lt (q16 hn).1⟩
  · rw [eventually_atTop]
    exact ⟨3, fun n hn => le_of_lt (q16 hn).2⟩

/-! ### Part 5: Claim 3 (strict decrease of `rootRatio`) and Claim 4 (`rootRatio → 1`) -/

private lemma q19 {n : ℕ} (hn : 1 ≤ n) : 0 < rootRatio n := by
  unfold rootRatio
  exact div_pos (Real.rpow_pos_of_pos (q45 (by omega)) _) (Real.rpow_pos_of_pos (q45 hn) _)

private noncomputable def sg (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (ratio n) - Real.log (a n)

private lemma q11 {n : ℕ} (hn : 1 ≤ n) :
    Real.log (rootRatio n) = sg n / ((n : ℝ) * ((n : ℝ) + 1)) := by
  unfold rootRatio sg ratio
  have ha0 : 0 < a n := q45 hn
  have ha1 : 0 < a (n + 1) := q45 (by omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos ha1 _)) (ne_of_gt (Real.rpow_pos_of_pos ha0 _)),
    Real.log_rpow ha1, Real.log_rpow ha0, Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
  field_simp [hn0, hn1]
  ring

private lemma q36 {n : ℕ} (hn : 1 ≤ n) :
    sg (n + 1) - sg n = ((n : ℝ) + 1) * (Real.log (ratio (n + 1)) - Real.log (ratio n)) := by
  unfold sg
  have hlog : Real.log (a (n + 1)) = Real.log (a n) + Real.log (ratio n) := by
    have ha0 : 0 < a n := q45 hn
    have ha1 : 0 < a (n + 1) := q45 (by omega)
    unfold ratio
    rw [Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
    ring
  push_cast
  rw [hlog]
  ring

private lemma q31 {n : ℕ} (hn : 3 ≤ n) : sg 3 ≤ sg n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep := q36 (n := k) (by omega)
    have hlt : Real.log (ratio k) < Real.log (ratio (k + 1)) :=
      Real.log_lt_log (q34 (by omega)) (ratio_strict_inc k (by omega))
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos : 0 < sg (k + 1) - sg k := by
      rw [hstep]
      exact mul_pos hk1 (sub_pos.mpr hlt)
    linarith

private lemma q2 : 8 < 2 * sg 3 := by
  have hS3 : sg 3 = Real.log ((134 : ℝ) ^ 3 / (13 : ℝ) ^ 4) := by
    unfold sg
    rw [q26, q40]
    have h134 : (0 : ℝ) < 134 := by norm_num
    have h13 : (0 : ℝ) < 13 := by norm_num
    rw [Real.log_div (ne_of_gt h134) (ne_of_gt h13),
      Real.log_div (by positivity : (134 : ℝ) ^ 3 ≠ 0) (by positivity : (13 : ℝ) ^ 4 ≠ 0),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hS3]
  have hexp : Real.exp 4 < (134 : ℝ) ^ 3 / (13 : ℝ) ^ 4 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hpow : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
    have hnum : (2.7182818286 : ℝ) ^ 4 < (134 : ℝ) ^ 3 / (13 : ℝ) ^ 4 := by norm_num
    linarith
  have h4 : (4 : ℝ) < Real.log ((134 : ℝ) ^ 3 / (13 : ℝ) ^ 4) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp
  linarith

private lemma q6 {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * ((n : ℝ) + 1) * (af n / ub n - bf n / ub n ^ 2 - 1) < 8 := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < dp x := q33 (by linarith)
  have hL : 0 < lv := q38
  have hUN : 0 < 2 * x - 3 := by linarith
  have hUD : 0 < 2 * x + 6 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < 8 * dp x * lv ^ 2 * (2 * x - 3) ^ 2 -
        x * (x + 1) * (ap x * lv * (2 * x - 3) * (2 * x + 6) -
          bn x * (2 * x + 6) ^ 2 - dp x * lv ^ 2 * (2 * x - 3) ^ 2) := by
    have heq :
        8 * dp x * lv ^ 2 * (2 * x - 3) ^ 2 -
          x * (x + 1) * (ap x * lv * (2 * x - 3) * (2 * x + 6) -
            bn x * (2 * x + 6) ^ 2 - dp x * lv ^ 2 * (2 * x - 3) ^ 2) =
        (7847280 + 5567616 * Real.sqrt 2) +
          (27900180 + 19769184 * Real.sqrt 2) * t +
          (29709936 + 21041856 * Real.sqrt 2) * t ^ 2 +
          (13575525 + 9613368 * Real.sqrt 2) * t ^ 3 +
          (3014506 + 2134704 * Real.sqrt 2) * t ^ 4 +
          (320815 + 227208 * Real.sqrt 2) * t ^ 5 +
          (13078 + 9264 * Real.sqrt 2) * t ^ 6 := by
      unfold ap bn dp lv
      rw [hx]
      linear_combination
        (144 * (8 + (t + 3) * (t + 4)) * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 3) ^ 2) * hsq
    rw [heq]
    positivity
  unfold ub af bf
  change x * (x + 1) *
      (ap x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) -
        bn x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) ^ 2 - 1) < 8
  rw [← sub_pos]
  have hdenom : 0 < dp x * lv ^ 2 * (2 * x - 3) ^ 2 := by positivity
  have hrew :
      8 - x * (x + 1) *
        (ap x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) -
          bn x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) ^ 2 - 1) =
      (8 * dp x * lv ^ 2 * (2 * x - 3) ^ 2 -
        x * (x + 1) * (ap x * lv * (2 * x - 3) * (2 * x + 6) -
          bn x * (2 * x + 6) ^ 2 - dp x * lv ^ 2 * (2 * x - 3) ^ 2)) /
        (dp x * lv ^ 2 * (2 * x - 3) ^ 2) := by
    have h1 : ap x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) =
        ap x * (2 * x + 6) / (dp x * lv * (2 * x - 3)) := by
      field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hUN, ne_of_gt hUD]
    have h2 : bn x / dp x / (lv * (2 * x - 3) / (2 * x + 6)) ^ 2 =
        bn x * (2 * x + 6) ^ 2 / (dp x * lv ^ 2 * (2 * x - 3) ^ 2) := by
      rw [div_pow, mul_pow]
      field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hUN, ne_of_gt hUD]
    rw [h1, h2, eq_div_iff (ne_of_gt hdenom)]
    have hd : dp x ≠ 0 := ne_of_gt hD
    have hl : lv ≠ 0 := ne_of_gt hL
    have hu : 2 * x - 3 ≠ 0 := ne_of_gt hUN
    have hmul1 : ap x * (2 * x + 6) / (dp x * lv * (2 * x - 3)) *
        (dp x * lv ^ 2 * (2 * x - 3) ^ 2) =
        ap x * lv * (2 * x - 3) * (2 * x + 6) := by
      have : dp x * lv ^ 2 * (2 * x - 3) ^ 2 =
          (dp x * lv * (2 * x - 3)) * (lv * (2 * x - 3)) := by ring
      rw [this, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    have hmul2 : bn x * (2 * x + 6) ^ 2 / (dp x * lv ^ 2 * (2 * x - 3) ^ 2) *
        (dp x * lv ^ 2 * (2 * x - 3) ^ 2) = bn x * (2 * x + 6) ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    calc (8 - x * (x + 1) * (ap x * (2 * x + 6) / (dp x * lv * (2 * x - 3)) -
            bn x * (2 * x + 6) ^ 2 / (dp x * lv ^ 2 * (2 * x - 3) ^ 2) - 1)) *
          (dp x * lv ^ 2 * (2 * x - 3) ^ 2)
        = 8 * (dp x * lv ^ 2 * (2 * x - 3) ^ 2) -
          x * (x + 1) * (ap x * (2 * x + 6) / (dp x * lv * (2 * x - 3)) *
              (dp x * lv ^ 2 * (2 * x - 3) ^ 2) -
            bn x * (2 * x + 6) ^ 2 / (dp x * lv ^ 2 * (2 * x - 3) ^ 2) *
              (dp x * lv ^ 2 * (2 * x - 3) ^ 2) -
            dp x * lv ^ 2 * (2 * x - 3) ^ 2) := by ring
      _ = _ := by rw [hmul1, hmul2]; ring
  rw [hrew]
  exact div_pos hpoly hdenom

private lemma q9 {n : ℕ} (hn : 3 ≤ n) : 2 * bf n < af n := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < dp x := q33 (by linarith)
  unfold af bf
  change 2 * (bn x / dp x) < ap x / dp x
  rw [← sub_pos, show ap x / dp x - 2 * (bn x / dp x) =
      (ap x - 2 * bn x) / dp x by ring]
  apply div_pos _ hD
  unfold ap bn
  rw [hx]
  have heq :
      4 * (17 * (t + 3) ^ 4 + 68 * (t + 3) ^ 3 + 92 * (t + 3) ^ 2 + 48 * (t + 3) + 9) -
        2 * ((t + 3) * (t + 3 - 1) ^ 2 * (2 * (t + 3) + 3)) =
      16560 + 16752 * t + 6298 * t ^ 2 + 1042 * t ^ 3 + 64 * t ^ 4 := by ring
  rw [heq]
  positivity

private lemma q0 : rootRatio 3 < rootRatio 2 := by
  unfold rootRatio
  rw [q43, q40, q42]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h13 : (0 : ℝ) < 13 := by norm_num
  have h134 : (0 : ℝ) < 134 := by norm_num
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos h13 _) (Real.rpow_pos_of_pos h2 _)]
  have hpow12 :
      ((134 : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) + 1)) * (2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ))) ^ (12 : ℕ) <
      ((13 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + 1)) * (13 : ℝ) ^ ((1 : ℝ) / (3 : ℕ))) ^ (12 : ℕ) := by
    have hL :
        ((134 : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) + 1)) * (2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ))) ^ (12 : ℕ) =
        (134 : ℝ) ^ 3 * (2 : ℝ) ^ 6 := by
      rw [mul_pow, ← Real.rpow_natCast ((134 : ℝ) ^ _), ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul (le_of_lt h134), ← Real.rpow_mul (le_of_lt h2)]
      norm_num
    have hR :
        ((13 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + 1)) * (13 : ℝ) ^ ((1 : ℝ) / (3 : ℕ))) ^ (12 : ℕ) =
        (13 : ℝ) ^ 8 := by
      rw [mul_pow, ← Real.rpow_natCast ((13 : ℝ) ^ _), ← Real.rpow_natCast ((13 : ℝ) ^ _),
        ← Real.rpow_mul (le_of_lt h13), ← Real.rpow_mul (le_of_lt h13)]
      norm_num
    rw [hL, hR]
    norm_num
  by_contra hge
  push Not at hge
  have h1 : (0 : ℝ) ≤ (13 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + 1)) * (13 : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) := by
    positivity
  have := pow_le_pow_left₀ h1 hge 12
  linarith

private lemma rootRatio_strict_dec (n : ℕ) (hn : 1 < n) : rootRatio (n + 1) < rootRatio n := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => exact q0
  | n + 3 =>
    have hm : 3 ≤ n + 3 := by omega
    rw [← Real.log_lt_log_iff (q19 (by omega)) (q19 (by omega)), ← sub_pos]
    rw [q11 (by omega), q11 (by omega)]
    set m : ℕ := n + 3
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hident :
        sg m / ((m : ℝ) * ((m : ℝ) + 1)) - sg (m + 1) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) =
        (2 * sg m - (m : ℝ) * ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m))) /
          ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      have hstep := q36 (n := m) (by omega)
      have hS1 : sg (m + 1) = sg m + ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m)) := by
        linarith
      rw [hS1]
      push_cast
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos, ne_of_gt hm2_pos]
      ring
    rw [hident]
    apply div_pos _ (by positivity)
    have h2S : 8 < 2 * sg m := by
      have h1 := q2
      have h2 := q31 hm
      linarith
    have hlog_le :
        Real.log (ratio (m + 1)) - Real.log (ratio m) ≤ ratio (m + 1) / ratio m - 1 := by
      have hr0 : 0 < ratio m := q34 (by omega)
      have hr1 : 0 < ratio (m + 1) := q34 (by omega)
      rw [← Real.log_div (ne_of_gt hr1) (ne_of_gt hr0)]
      exact Real.log_le_sub_one_of_pos (div_pos hr1 hr0)
    have hstep_le :
        ratio (m + 1) / ratio m ≤ af m / ub m - bf m / ub m ^ 2 := by
      have hrec := q10 (n := m) (by omega)
      have hu : ub m < ratio m := (q16 hm).1
      have hu1 : 1 < ub m := q20 hm
      have hu_pos : 0 < ub m := by linarith
      have hr_pos : 0 < ratio m := by linarith
      have hAB : 2 * bf m < af m := q9 hm
      have hB0 : 0 ≤ bf m := q24 m
      rw [hrec]
      rw [← sub_nonneg]
      have hrew :
          af m / ub m - bf m / ub m ^ 2 - (af m - bf m / ratio m) / ratio m =
          (ratio m - ub m) * (af m * ratio m * ub m - bf m * (ratio m + ub m)) /
            (ratio m ^ 2 * ub m ^ 2) := by
        field_simp [ne_of_gt hr_pos, ne_of_gt hu_pos]
        ring
      rw [hrew]
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by linarith)
      have hsum_le : ratio m + ub m ≤ 2 * (ratio m * ub m) := by nlinarith
      nlinarith
    have hup : (m : ℝ) * ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m)) < 8 := by
      calc (m : ℝ) * ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m))
          ≤ (m : ℝ) * ((m : ℝ) + 1) * (ratio (m + 1) / ratio m - 1) := by
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ (m : ℝ) * ((m : ℝ) + 1) * (af m / ub m - bf m / ub m ^ 2 - 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < 8 := q6 hm
    linarith

private lemma q39 {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => rw [q44]
  | succ k hk ih =>
    have hr1 : 1 < ratio k := by
      match k with
      | 1 => rw [q35]; norm_num
      | 2 => rw [q30]; norm_num
      | k + 3 => exact lt_trans (q20 (by omega)) (q16 (by omega)).1
    unfold ratio at hr1
    have hpos : 0 < a k := by linarith
    have := (one_lt_div hpos).mp hr1
    linarith

private lemma rootRatio_tendsto : Tendsto rootRatio atTop (nhds 1) := by
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (rootRatio n)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log lv / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · rw [eventually_atTop]
      refine ⟨3, fun n hn => ?_⟩
      rw [q11 (by omega)]
      have hS : 0 < sg n := by
        have h1 := q2
        have h2 := q31 hn
        linarith
      exact div_nonneg (le_of_lt hS) (by positivity)
    · rw [eventually_atTop]
      refine ⟨3, fun n hn => ?_⟩
      rw [q11 (by omega)]
      have ha1 : 0 ≤ Real.log (a n) := Real.log_nonneg (q39 (by omega))
      have hvL : vb n < lv := by
        unfold vb
        have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hden : 0 < 2 * (n : ℝ) + 8 := by linarith
        rw [div_lt_iff₀ hden]
        have hL := q38
        nlinarith
      have hrL : ratio n < lv := lt_trans (q16 hn).2 hvL
      have hlogr : Real.log (ratio n) ≤ Real.log lv :=
        le_of_lt (Real.log_lt_log (q34 (by omega)) hrL)
      have hS_le : sg n ≤ (n : ℝ) * Real.log lv := by
        unfold sg
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left hlogr hn0
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      calc sg n / ((n : ℝ) * ((n : ℝ) + 1))
          ≤ ((n : ℝ) * Real.log lv) / ((n : ℝ) * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hS_le (by positivity)
        _ = Real.log lv / ((n : ℝ) + 1) := by field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (rootRatio n))) atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog_tendsto
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨1, fun n hn => Real.exp_log (q19 hn)⟩

end OMA.S_oeis_a246875

theorem OMA.solution : type_of% @OMA.S_oeis_a246875.main :=
  ⟨OMA.S_oeis_a246875.ratio_strict_inc,
   OMA.S_oeis_a246875.ratio_tendsto,
   OMA.S_oeis_a246875.rootRatio_strict_dec,
   OMA.S_oeis_a246875.rootRatio_tendsto⟩
