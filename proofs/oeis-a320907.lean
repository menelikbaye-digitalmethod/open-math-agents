import OMAStatements.S_oeis_a320907

namespace OMA.S_oeis_a320907

open PowerSeries BigOperators

private lemma T_zero (n : ℕ) : T n 0 = 0 := by
  unfold T
  refine Finset.sum_eq_zero fun j _ => ?_
  have hlt : 2 * n + 1 < 2 * n + 2 + j := by omega
  simp only [Nat.sub_zero, Nat.mul_zero, add_zero]
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.zero_mul]

private lemma T_succ_eq (n i : ℕ) (hi : i < n) :
    T n (i + 1) = ∑ j ∈ Finset.range (i + 1), (2 * n - i).choose (i - j) * (j + 2).choose 2 := by
  unfold T
  have heq1 : 2 * n + 2 - (i + 1) = 2 * n + 1 - i := by omega
  have heq2 : 2 * n + 1 - (i + 1) = 2 * n - i := by omega
  rw [heq1, heq2]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (2 * n + 1 - i) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hle : 2 * n + 2 - 2 * (i + 1) + j ≤ 2 * n - i := by omega
    have hsub_eq : 2 * n - i - (2 * n + 2 - 2 * (i + 1) + j) = i - j := by omega
    rw [← Nat.choose_symm hle, hsub_eq]
  · intro j hj hjn
    rw [Finset.mem_range] at hj hjn
    have hlt : 2 * n - i < 2 * n + 2 - 2 * (i + 1) + j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.zero_mul]

private def Fsum (N m : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (m + 1), (N - u).choose u

private def B (n j : ℕ) : ℕ :=
  if n ≤ j then 0 else Fsum (2 * n - j) (n - j - 1)

private lemma a_eq_sum_B (n : ℕ) :
    a n = ∑ j ∈ Finset.range n, (j + 2).choose 2 * B n j := by
  unfold a
  rw [Finset.sum_range_succ' (fun k => T n k) n, T_zero, add_zero]
  have step1 :
      ∑ i ∈ Finset.range n, T n (i + 1) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if j ≤ i then (2 * n - i).choose (i - j) * (j + 2).choose 2 else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [T_succ_eq n i hi]
    have hsub : Finset.range (i + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hji : j ≤ i := by omega
      simp [hji]
    · intro j hj hjn
      rw [Finset.mem_range] at hj hjn
      have hnot : ¬ j ≤ i := by omega
      simp [hnot]
  rw [step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hf :
      ∑ i ∈ Finset.range n, (if j ≤ i then (2 * n - i).choose (i - j) * (j + 2).choose 2 else 0) =
        (j + 2).choose 2 * ∑ i ∈ Finset.Ico j n, (2 * n - i).choose (i - j) := by
    have hfilt : (Finset.range n).filter (fun i => j ≤ i) = Finset.Ico j n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hf]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  have hnot : ¬ n ≤ j := by omega
  have heq : n - j = (n - j - 1) + 1 := by omega
  simp only [B, hnot, ↓reduceIte, Fsum]
  rw [heq]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hs1 : 2 * n - (j + u) = 2 * n - j - u := by omega
  have hs2 : j + u - j = u := by omega
  rw [hs1, hs2]

private lemma a_eq_sum_B_mono (n N : ℕ) (hN : n ≤ N) :
    a n = ∑ j ∈ Finset.range N, (j + 2).choose 2 * B n j := by
  rw [a_eq_sum_B]
  rw [Finset.sum_subset (Finset.range_mono hN)]
  intro j hj hjn
  rw [Finset.mem_range] at hj hjn
  have hle : n ≤ j := by omega
  simp [B, hle]

private lemma Fsum_step (A m : ℕ) (hm : m + 1 ≤ A) :
    Fsum (A + 1) (m + 1) = Fsum A (m + 1) + Fsum (A - 1) m := by
  unfold Fsum
  rw [Finset.sum_range_succ' (fun u => (A + 1 - u).choose u) (m + 1),
    Finset.sum_range_succ' (fun u => (A - u).choose u) (m + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right]
  have hsum :
      ∑ k ∈ Finset.range (m + 1), (A + 1 - (k + 1)).choose (k + 1) =
        ∑ k ∈ Finset.range (m + 1), ((A - (k + 1)).choose (k + 1) + ((A - 1) - k).choose k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : A + 1 - (k + 1) = (A - (k + 1)) + 1 := by omega
    have h2 : A - (k + 1) = A - 1 - k := by omega
    rw [h1, Nat.choose_succ_succ, h2]
    ring
  rw [hsum, Finset.sum_add_distrib]
  ring

private lemma B_rec (n j : ℕ) :
    B (n + 2) j + B n j = 3 * B (n + 1) j + (n + 1).choose j := by
  by_cases hj1 : n + 1 < j
  · have h1 : n + 2 ≤ j := by omega
    have h2 : n + 1 ≤ j := by omega
    have h3 : n ≤ j := by omega
    simp [B, h1, h2, h3, Nat.choose_eq_zero_of_lt hj1]
  · by_cases hj2 : j = n + 1
    · subst hj2
      have h1 : ¬ n + 2 ≤ n + 1 := by omega
      have h2 : n + 1 ≤ n + 1 := le_rfl
      have h3 : n ≤ n + 1 := by omega
      simp only [B, h1, h2, h3, ↓reduceIte, add_zero, mul_zero, zero_add, Nat.choose_self]
      have hs : n + 2 - (n + 1) - 1 = 0 := by omega
      rw [hs]
      simp [Fsum]
    · by_cases hj3 : j = n
      · rw [hj3]
        have h1 : ¬ n + 2 ≤ n := by omega
        have h2 : ¬ n + 1 ≤ n := by omega
        have h3 : n ≤ n := le_rfl
        simp only [B, h1, h2, h3, ↓reduceIte, add_zero]
        have hs1 : n + 2 - n - 1 = 1 := by omega
        have hs2 : n + 1 - n - 1 = 0 := by omega
        have hs3 : 2 * (n + 2) - n = n + 4 := by omega
        have hs4 : 2 * (n + 1) - n = n + 2 := by omega
        rw [hs1, hs2, hs3, hs4]
        simp only [Fsum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.choose_succ_self_right]
        omega
      · have hjn : j < n := by omega
        have h1 : ¬ n + 2 ≤ j := by omega
        have h2 : ¬ n + 1 ≤ j := by omega
        have h3 : ¬ n ≤ j := by omega
        simp only [B, h1, h2, h3, ↓reduceIte]
        set m := n - j - 1 with hm_def
        set N := 2 * n + 2 - j with hN_def
        have hm1 : n + 2 - j - 1 = m + 2 := by omega
        have hm2 : n + 1 - j - 1 = m + 1 := by omega
        have hA1 : 2 * (n + 2) - j = N + 2 := by omega
        have hA2 : 2 * (n + 1) - j = N := by omega
        have hA3 : 2 * n - j = N - 2 := by omega
        rw [hm1, hm2, hA1, hA2, hA3]
        have s1 : Fsum (N + 2) (m + 2) = Fsum (N + 1) (m + 2) + Fsum N (m + 1) := by
          have := Fsum_step (N + 1) (m + 1) (by omega)
          simpa [Nat.add_sub_cancel] using this
        have s2 : Fsum (N + 1) (m + 2) = Fsum N (m + 2) + Fsum (N - 1) (m + 1) := by
          exact Fsum_step N (m + 1) (by omega)
        have s3 : Fsum N (m + 2) = Fsum N (m + 1) + (n + 1).choose j := by
          have hs : Fsum N (m + 2) = Fsum N (m + 1) + (N - (m + 2)).choose (m + 2) := by
            unfold Fsum
            rw [Finset.sum_range_succ]
          rw [hs]
          have htop : N - (m + 2) = n + 1 := by omega
          rw [htop, ← Nat.choose_symm (by omega : m + 2 ≤ n + 1)]
          have hbot : n + 1 - (m + 2) = j := by omega
          rw [hbot]
        have s4 : Fsum N (m + 1) = Fsum (N - 1) (m + 1) + Fsum (N - 2) m := by
          have := Fsum_step (N - 1) m (by omega)
          have hNa : N - 1 + 1 = N := by omega
          have hNb : N - 1 - 1 = N - 2 := by omega
          rw [hNa, hNb] at this
          exact this
        linarith

private def c (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j * (j + 2).choose 2

private lemma a_rec_2 (n : ℕ) :
    a (n + 2) + a n = 3 * a (n + 1) + c (n + 1) := by
  rw [a_eq_sum_B_mono (n + 2) (n + 2) le_rfl,
    a_eq_sum_B_mono n (n + 2) (by omega),
    a_eq_sum_B_mono (n + 1) (n + 2) (by omega)]
  rw [← Finset.sum_add_distrib]
  have hlhs :
      ∑ j ∈ Finset.range (n + 2), ((j + 2).choose 2 * B (n + 2) j + (j + 2).choose 2 * B n j) =
        ∑ j ∈ Finset.range (n + 2),
          (3 * ((j + 2).choose 2 * B (n + 1) j) + (n + 1).choose j * (j + 2).choose 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb := B_rec n j
    calc
      (j + 2).choose 2 * B (n + 2) j + (j + 2).choose 2 * B n j
          = (j + 2).choose 2 * (B (n + 2) j + B n j) := by ring
      _ = (j + 2).choose 2 * (3 * B (n + 1) j + (n + 1).choose j) := by rw [hb]
      _ = 3 * ((j + 2).choose 2 * B (n + 1) j) + (n + 1).choose j * (j + 2).choose 2 := by ring
  rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private lemma choose_mul_succ (m k : ℕ) (hm : 1 ≤ m) :
    m.choose (k + 1) * (k + 1) = m * (m - 1).choose k := by
  have h := Nat.choose_succ_right_eq m k
  have h2 : (k + 1) * m.choose (k + 1) = m.choose k * (m - k) := by linarith
  -- Actually even simpler: induction on m!
  clear h h2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  induction r generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ r ih =>
      cases k with
      | zero => simp
      | succ k =>
          have hc1 : (r + 1 + 1).choose (k + 1 + 1) =
              (r + 1).choose (k + 1) + (r + 1).choose (k + 1 + 1) :=
            Nat.choose_succ_succ (r + 1) (k + 1)
          have hc2 : (r + 1).choose (k + 1) = r.choose k + r.choose (k + 1) :=
            Nat.choose_succ_succ r k
          have h1 : (r + 1).choose (k + 1) * (k + 1) = (r + 1) * r.choose k := ih k (by omega)
          have h2 : (r + 1).choose (k + 1 + 1) * (k + 1 + 1) = (r + 1) * r.choose (k + 1) :=
            ih (k + 1) (by omega)
          rw [hc1, Nat.add_mul, h2]
          calc
            (r + 1).choose (k + 1) * (k + 1 + 1) + (r + 1) * r.choose (k + 1)
                = (r + 1).choose (k + 1) * (k + 1) + (r + 1).choose (k + 1) +
                    (r + 1) * r.choose (k + 1) := by ring
            _ = (r + 1) * r.choose k + (r.choose k + r.choose (k + 1)) +
                    (r + 1) * r.choose (k + 1) := by rw [h1, hc2]
            _ = (r + 1 + 1) * (r.choose k + r.choose (k + 1)) := by ring
            _ = (r + 1 + 1) * (r + 1).choose (k + 1) := by rw [hc2]

private lemma c_closed (m : ℕ) :
    8 * c m = 2 ^ m * (m ^ 2 + 7 * m + 8) := by
  have h0 : ∑ j ∈ Finset.range (m + 1), m.choose j = 2 ^ m := Nat.sum_range_choose m
  have h1 : ∀ t : ℕ, ∑ j ∈ Finset.range (t + 1), t.choose j * j = t * 2 ^ (t - 1) := by
    intro t
    cases t with
    | zero => simp
    | succ r =>
        rw [Finset.sum_range_succ' (fun j => (r + 1).choose j * j) (r + 1)]
        simp only [Nat.mul_zero, add_zero]
        have hs : ∑ k ∈ Finset.range (r + 1), (r + 1).choose (k + 1) * (k + 1) =
            ∑ k ∈ Finset.range (r + 1), (r + 1) * r.choose k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simpa using choose_mul_succ (r + 1) k (by omega)
        rw [hs, ← Finset.mul_sum, Nat.sum_range_choose, Nat.add_sub_cancel]
  have h2 : ∀ t : ℕ, ∑ j ∈ Finset.range (t + 1), t.choose j * (j * (j - 1)) =
      t * (t - 1) * 2 ^ (t - 2) := by
    intro t
    by_cases ht : t ≤ 1
    · interval_cases t <;> simp [Finset.sum_range_succ]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ t)
      rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
      rw [Finset.sum_range_succ' (fun j => (r + 2).choose j * (j * (j - 1))) (r + 2),
        Finset.sum_range_succ' (fun j => (r + 2).choose (j + 1) * ((j + 1) * (j + 1 - 1))) (r + 1)]
      simp only [Nat.zero_sub, Nat.mul_zero, add_zero, Nat.add_sub_cancel]
      have hs : ∑ k ∈ Finset.range (r + 1), (r + 2).choose (k + 2) * ((k + 2) * (k + 1)) =
          ∑ k ∈ Finset.range (r + 1), (r + 2) * (r + 1) * r.choose k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have ha := choose_mul_succ (r + 2) (k + 1) (by omega)
        have hb := choose_mul_succ (r + 1) k (by omega)
        rw [show r + 2 - 1 = r + 1 by omega] at ha
        rw [show r + 1 - 1 = r by omega] at hb
        calc
          (r + 2).choose (k + 2) * ((k + 2) * (k + 1))
              = ((r + 2).choose (k + 1 + 1) * (k + 1 + 1)) * (k + 1) := by ring
          _ = ((r + 2) * (r + 1).choose (k + 1)) * (k + 1) := by rw [ha]
          _ = (r + 2) * ((r + 1).choose (k + 1) * (k + 1)) := by ring
          _ = (r + 2) * ((r + 1) * r.choose k) := by rw [hb]
          _ = (r + 2) * (r + 1) * r.choose k := by ring
      rw [hs, ← Finset.mul_sum, Nat.sum_range_choose]
  have hexp : ∀ j : ℕ, 8 * (j + 2).choose 2 = 4 * (j * (j - 1) + 4 * j + 2) := by
    intro j
    have hc : (j + 2).choose 2 * 2 = (j + 2) * (j + 1) := by
      have h := choose_mul_succ (j + 2) 1 (by omega)
      rw [show j + 2 - 1 = j + 1 by omega, Nat.choose_one_right] at h
      exact h
    cases j with
    | zero => decide
    | succ k =>
        have hk : (k + 1 + 2).choose 2 * 2 = (k + 3) * (k + 2) := by linarith [hc]
        rw [show k + 1 - 1 = k by omega]
        linarith [hk]
  unfold c
  rw [Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.range (m + 1), 8 * (m.choose j * (j + 2).choose 2) =
        4 * ((∑ j ∈ Finset.range (m + 1), m.choose j * (j * (j - 1))) +
          4 * (∑ j ∈ Finset.range (m + 1), m.choose j * j) +
          2 * (∑ j ∈ Finset.range (m + 1), m.choose j)) := by
    have hmul1 :
        ∑ j ∈ Finset.range (m + 1), 8 * (m.choose j * (j + 2).choose 2) =
          4 * ∑ j ∈ Finset.range (m + 1), (m.choose j * (j * (j - 1)) + 4 * (m.choose j * j) +
            2 * m.choose j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hexp j
      calc
        8 * (m.choose j * (j + 2).choose 2)
            = m.choose j * (8 * (j + 2).choose 2) := by ring
        _ = m.choose j * (4 * (j * (j - 1) + 4 * j + 2)) := by rw [hj]
        _ = 4 * (m.choose j * (j * (j - 1)) + 4 * (m.choose j * j) + 2 * m.choose j) := by ring
    rw [hmul1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, h0, h1 m, h2 m]
  by_cases hm2 : m ≤ 1
  · interval_cases m <;> decide
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
    rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
      show (2 : ℕ) ^ (r + 2) = 4 * 2 ^ r by ring, show (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r by ring]
    ring

private lemma c_rec_3 (n : ℕ) :
    (c (n + 3) : ℚ) - 6 * c (n + 2) + 12 * c (n + 1) - 8 * c n = 0 := by
  have h : (c (n + 3) : ℤ) + 12 * c (n + 1) = 6 * c (n + 2) + 8 * c n := by
    apply Int.eq_of_mul_eq_mul_left (by norm_num : (8 : ℤ) ≠ 0)
    have h3 : (8 * c (n + 3) : ℤ) = 2 ^ (n + 3) * ((n + 3 : ℤ) ^ 2 + 7 * (n + 3) + 8) := by
      exact_mod_cast c_closed (n + 3)
    have h2 : (8 * c (n + 2) : ℤ) = 2 ^ (n + 2) * ((n + 2 : ℤ) ^ 2 + 7 * (n + 2) + 8) := by
      exact_mod_cast c_closed (n + 2)
    have h1 : (8 * c (n + 1) : ℤ) = 2 ^ (n + 1) * ((n + 1 : ℤ) ^ 2 + 7 * (n + 1) + 8) := by
      exact_mod_cast c_closed (n + 1)
    have h0 : (8 * c n : ℤ) = 2 ^ n * ((n : ℤ) ^ 2 + 7 * n + 8) := by
      exact_mod_cast c_closed n
    have hp3 : (2 : ℤ) ^ (n + 3) = 8 * 2 ^ n := by ring
    have hp2 : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ n := by ring
    have hp1 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    nlinarith [h3, h2, h1, h0, hp3, hp2, hp1]
  have hq : (c (n + 3) : ℚ) + 12 * c (n + 1) = 6 * c (n + 2) + 8 * c n := by exact_mod_cast h
  linarith

private lemma a_0 : a 0 = 0 := by decide
private lemma a_1 : a 1 = 1 := by decide
private lemma c_0 : c 0 = 1 := by decide
private lemma c_1 : c 1 = 4 := by decide
private lemma c_2 : c 2 = 13 := by decide

private lemma gf_eq :
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - 2 * X) ^ 3 * (1 - 3 * X + X ^ 2)) =
      X * (1 - X) ^ 2 := by
  let A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)
  let C : PowerSeries ℚ := PowerSeries.mk fun n => (c n : ℚ)
  have hAC : A * (1 - 3 * X + X ^ 2) = X * C := by
    have hpow : 1 - 3 * (X : PowerSeries ℚ) + X ^ 2 =
        1 - PowerSeries.C (3 : ℚ) * X ^ 1 + X ^ 2 := by
      simp only [pow_one, map_ofNat]
    rw [hpow]
    ext d
    have hlhs :
        PowerSeries.coeff d (A * (1 - PowerSeries.C (3 : ℚ) * X ^ 1 + X ^ 2)) =
          PowerSeries.coeff d A - 3 * (if 1 ≤ d then PowerSeries.coeff (d - 1) A else 0) +
            (if 2 ≤ d then PowerSeries.coeff (d - 2) A else 0) := by
      rw [mul_add, mul_sub, mul_one]
      have hm1 : A * (PowerSeries.C (3 : ℚ) * X ^ 1) = PowerSeries.C (3 : ℚ) * (A * X ^ 1) := by
        ring
      rw [map_add, map_sub, hm1, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_mul_X_pow']
    have hrhs : PowerSeries.coeff d (X * C) = if 1 ≤ d then PowerSeries.coeff (d - 1) C else 0 := by
      rw [show (X : PowerSeries ℚ) * C = C * X ^ 1 by ring, PowerSeries.coeff_mul_X_pow']
    rw [hlhs, hrhs]
    rcases d with _ | _ | k
    · simp [A, a_0]
    · simp [A, C, a_0, a_1, c_0]
    · have hrec : (a (k + 2) : ℚ) + a k = 3 * a (k + 1) + c (k + 1) := by exact_mod_cast a_rec_2 k
      simp only [A, C, PowerSeries.coeff_mk]
      have h1 : 1 ≤ k + 1 + 1 := by omega
      have h2 : 2 ≤ k + 1 + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hk1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hk2 : k + 1 + 1 - 2 = k := by omega
      rw [hk1, hk2]
      linarith
  have hC : C * (1 - 2 * X) ^ 3 = (1 - X) ^ 2 := by
    have hpow : (1 - 2 * (X : PowerSeries ℚ)) ^ 3 =
        1 - PowerSeries.C (6 : ℚ) * X ^ 1 + PowerSeries.C (12 : ℚ) * X ^ 2 -
          PowerSeries.C (8 : ℚ) * X ^ 3 := by
      simp only [map_ofNat]
      ring
    have hrhs_pow : (1 - (X : PowerSeries ℚ)) ^ 2 =
        1 - PowerSeries.C (2 : ℚ) * X ^ 1 + X ^ 2 := by
      simp only [map_ofNat]
      ring
    rw [hpow, hrhs_pow]
    ext d
    have hlhs :
        PowerSeries.coeff d
            (C * (1 - PowerSeries.C (6 : ℚ) * X ^ 1 + PowerSeries.C (12 : ℚ) * X ^ 2 -
              PowerSeries.C (8 : ℚ) * X ^ 3)) =
          PowerSeries.coeff d C -
            6 * (if 1 ≤ d then PowerSeries.coeff (d - 1) C else 0) +
            12 * (if 2 ≤ d then PowerSeries.coeff (d - 2) C else 0) -
            8 * (if 3 ≤ d then PowerSeries.coeff (d - 3) C else 0) := by
      rw [mul_sub, mul_add, mul_sub, mul_one]
      have hm1 : C * (PowerSeries.C (6 : ℚ) * X ^ 1) = PowerSeries.C (6 : ℚ) * (C * X ^ 1) := by ring
      have hm2 : C * (PowerSeries.C (12 : ℚ) * X ^ 2) = PowerSeries.C (12 : ℚ) * (C * X ^ 2) := by ring
      have hm3 : C * (PowerSeries.C (8 : ℚ) * X ^ 3) = PowerSeries.C (8 : ℚ) * (C * X ^ 3) := by ring
      rw [map_sub, map_add, map_sub, hm1, hm2, hm3,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    have hrhs :
        PowerSeries.coeff d (1 - PowerSeries.C (2 : ℚ) * X ^ 1 + X ^ 2) =
          (if d = 0 then 1 else 0) - 2 * (if d = 1 then 1 else 0) + (if d = 2 then 1 else 0) := by
      rw [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    rw [hlhs, hrhs]
    rcases d with _ | _ | _ | k
    · simp [C, c_0]
    · simp [C, c_0, c_1]; norm_num
    · simp [C, c_0, c_1, c_2]; norm_num
    · have hc3 := c_rec_3 k
      simp only [C, PowerSeries.coeff_mk]
      have h1 : 1 ≤ k + 1 + 1 + 1 := by omega
      have h2 : 2 ≤ k + 1 + 1 + 1 := by omega
      have h3 : 3 ≤ k + 1 + 1 + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have hk1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
      have hk2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
      have hk3 : k + 1 + 1 + 1 - 3 = k := by omega
      have hne0 : k + 1 + 1 + 1 ≠ 0 := by omega
      have hne1 : k + 1 + 1 + 1 ≠ 1 := by omega
      have hne2 : k + 1 + 1 + 1 ≠ 2 := by omega
      rw [hk1, hk2, hk3]
      simp only [hne0, hne1, hne2, ↓reduceIte]
      have hkk : k + 1 + 1 + 1 = k + 3 := by omega
      rw [hkk]
      linarith
  calc
    A * ((1 - 2 * X) ^ 3 * (1 - 3 * X + X ^ 2))
        = (A * (1 - 3 * X + X ^ 2)) * (1 - 2 * X) ^ 3 := by ring
    _ = (X * C) * (1 - 2 * X) ^ 3 := by rw [hAC]
    _ = X * (C * (1 - 2 * X) ^ 3) := by ring
    _ = X * (1 - X) ^ 2 := by rw [hC]

private lemma a_rec_5 (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 9 * a (n - 1) - 31 * a (n - 2) + 50 * a (n - 3) - 36 * a (n - 4) +
      8 * a (n - 5) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ n)
  let A : PowerSeries ℚ := PowerSeries.mk fun m => (a m : ℚ)
  have hgf := congrArg (PowerSeries.coeff (k + 5)) gf_eq
  have hpoly :
      (1 - 2 * (X : PowerSeries ℚ)) ^ 3 * (1 - 3 * X + X ^ 2) =
        1 - PowerSeries.C (9 : ℚ) * X ^ 1 + PowerSeries.C (31 : ℚ) * X ^ 2 -
          PowerSeries.C (50 : ℚ) * X ^ 3 + PowerSeries.C (36 : ℚ) * X ^ 4 -
          PowerSeries.C (8 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hrhs_poly : (X : PowerSeries ℚ) * (1 - X) ^ 2 =
      X ^ 1 - PowerSeries.C (2 : ℚ) * X ^ 2 + X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hpoly, hrhs_poly] at hgf
  have hlhs :
      PowerSeries.coeff (k + 5)
          (A * (1 - PowerSeries.C (9 : ℚ) * X ^ 1 + PowerSeries.C (31 : ℚ) * X ^ 2 -
            PowerSeries.C (50 : ℚ) * X ^ 3 + PowerSeries.C (36 : ℚ) * X ^ 4 -
            PowerSeries.C (8 : ℚ) * X ^ 5)) =
        (a (k + 5) : ℚ) - 9 * a (k + 4) + 31 * a (k + 3) - 50 * a (k + 2) +
          36 * a (k + 1) - 8 * a k := by
    rw [mul_sub, mul_add, mul_sub, mul_add, mul_sub, mul_one]
    have hm1 : A * (PowerSeries.C (9 : ℚ) * X ^ 1) = PowerSeries.C (9 : ℚ) * (A * X ^ 1) := by ring
    have hm2 : A * (PowerSeries.C (31 : ℚ) * X ^ 2) = PowerSeries.C (31 : ℚ) * (A * X ^ 2) := by ring
    have hm3 : A * (PowerSeries.C (50 : ℚ) * X ^ 3) = PowerSeries.C (50 : ℚ) * (A * X ^ 3) := by ring
    have hm4 : A * (PowerSeries.C (36 : ℚ) * X ^ 4) = PowerSeries.C (36 : ℚ) * (A * X ^ 4) := by ring
    have hm5 : A * (PowerSeries.C (8 : ℚ) * X ^ 5) = PowerSeries.C (8 : ℚ) * (A * X ^ 5) := by ring
    rw [map_sub, map_add, map_sub, map_add, map_sub, hm1, hm2, hm3, hm4, hm5,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    simp only [A, PowerSeries.coeff_mk,
      show 1 ≤ k + 5 by omega, show 2 ≤ k + 5 by omega, show 3 ≤ k + 5 by omega,
      show 4 ≤ k + 5 by omega, show 5 ≤ k + 5 by omega, ↓reduceIte,
      show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
      show k + 5 - 5 = k by omega]
  have hrhs : PowerSeries.coeff (k + 5) (X ^ 1 - PowerSeries.C (2 : ℚ) * X ^ 2 + X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp [show k + 5 ≠ 1 by omega, show k + 5 ≠ 2 by omega, show k + 5 ≠ 3 by omega]
  rw [hlhs, hrhs] at hgf
  have hq : (a (k + 5) : ℚ) = 9 * a (k + 4) - 31 * a (k + 3) + 50 * a (k + 2) -
      36 * a (k + 1) + 8 * a k := by linarith
  have hz : (a (k + 5) : ℤ) = 9 * a (k + 4) - 31 * a (k + 3) + 50 * a (k + 2) -
      36 * a (k + 1) + 8 * a k := by exact_mod_cast hq
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega]
  exact hz

end OMA.S_oeis_a320907

/-- Generating function and order-5 recurrence for OEIS A320907. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a320907.main :=
  ⟨OMA.S_oeis_a320907.gf_eq, OMA.S_oeis_a320907.a_rec_5⟩
