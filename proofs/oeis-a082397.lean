import OMAStatements.S_oeis_a082397
import Mathlib

namespace OMA.S_oeis_a082397

/- Ratio lemmas for creative-telescoping term proofs (paste inside the helper namespace; needs `import Mathlib`).
   All in ℚ.  Atoms: x = C(N,k).  Typical use: express every binomial of the sum as (rational function)*x, then field_simp; ring. -/
lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :   -- C(N,k)*(N+1) = C(N+1,k)*(N+1-k)
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_mul_succ_eq N k)

lemma ch_up (N k : ℕ) :                      -- C(N+1,k+1)*(k+1) = (N+1)*C(N,k)
    ((Nat.choose (N + 1) (k + 1) : ℚ)) * ((k : ℚ) + 1) = ((N : ℚ) + 1) * Nat.choose N k := by
  exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm

lemma ch_right (N k : ℕ) (hk : k ≤ N) :      -- C(N,k+1)*(k+1) = (N-k)*C(N,k)
    (Nat.choose N (k + 1) : ℚ) * ((k : ℚ) + 1) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, mul_comm] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_succ_right_eq N k)

/-- C(N,k) = C(N+1,k)*(N+1-k)/(N+1), for all k (both sides vanish for k > N+1). -/
lemma ch_down (N k : ℕ) :
    (Nat.choose N k : ℚ) = (Nat.choose (N + 1) k : ℚ) * (((N : ℚ) + 1) - k) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  by_cases h : k ≤ N + 1
  · exact ch_succ N k h
  · simp [Nat.choose_eq_zero_of_lt (show N < k by omega),
      Nat.choose_eq_zero_of_lt (show N + 1 < k by omega)]

/-- C(N,k+1) = (N-k)*C(N,k)/(k+1), for all k. -/
lemma ch_next (N k : ℕ) :
    (Nat.choose N (k + 1) : ℚ) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  by_cases h : k ≤ N
  · exact ch_right N k h
  · simp [Nat.choose_eq_zero_of_lt (show N < k by omega),
      Nat.choose_eq_zero_of_lt (show N < k + 1 by omega)]


/-- support extension: sum over range N of a term that vanishes for k > n equals the sum over range (n+1). -/
lemma sum_ext {f : ℕ → ℚ} (n N : ℕ) (hN : n + 1 ≤ N) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro k _ hk
  exact hf k (by simpa using hk)

noncomputable def Fq (m k : ℕ) : ℚ :=
  (Nat.choose (m + 1) (2 * k + 1) : ℚ) * (Nat.choose (2 * k) k : ℚ) *
    (((m : ℚ) - 2 * k) * (2 * k + 1) - 2 * k * (k + 1)) / (2 * ((k : ℚ) + 1) ^ 2)

noncomputable def GG (m k : ℕ) : ℚ :=
  -2 * (k : ℚ) * (2 * k + 1) * (6 * k - 2 * (m : ℚ) - 7) / (((m : ℚ) + 2) * ((m : ℚ) + 4)) *
    ((Nat.choose (m + 4) (2 * k + 1) : ℚ) * (Nat.choose (2 * k) k : ℚ))

lemma cb_succ (k : ℕ) : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) / ((k : ℚ) + 1) := by
  have := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
  have h' : (((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℚ) = ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    rw [this]
  push_cast at h'
  rw [eq_div_iff (by positivity)]; linarith

set_option maxRecDepth 100000 in
lemma term (m k : ℕ) :
    (-3 * ((m : ℚ) + 3)) * Fq m k + (((m : ℚ) + 3)) * Fq (m + 1) k
    + (3 * (m : ℚ) + 11) * Fq (m + 2) k + (-((m : ℚ) + 5)) * Fq (m + 3) k
    = GG m (k + 1) - GG m k := by
  have d3 : (Nat.choose (m + 3) (2 * k + 1) : ℚ) = (Nat.choose (m + 4) (2 * k + 1) : ℚ) * (((m : ℚ) + 4) - (2 * k + 1 : ℕ)) / ((m : ℚ) + 4) := by
    have := ch_down (m + 3) (2 * k + 1)
    rw [show m + 3 + 1 = m + 4 by ring] at this
    push_cast at this ⊢
    rw [this]; ring
  have d2 : (Nat.choose (m + 2) (2 * k + 1) : ℚ) = (Nat.choose (m + 3) (2 * k + 1) : ℚ) * (((m : ℚ) + 3) - (2 * k + 1 : ℕ)) / ((m : ℚ) + 3) := by
    have := ch_down (m + 2) (2 * k + 1)
    rw [show m + 2 + 1 = m + 3 by ring] at this
    push_cast at this ⊢
    rw [this]; ring
  have d1 : (Nat.choose (m + 1) (2 * k + 1) : ℚ) = (Nat.choose (m + 2) (2 * k + 1) : ℚ) * (((m : ℚ) + 2) - (2 * k + 1 : ℕ)) / ((m : ℚ) + 2) := by
    have := ch_down (m + 1) (2 * k + 1)
    rw [show m + 1 + 1 = m + 2 by ring] at this
    push_cast at this ⊢
    rw [this]; ring
  have n1 := ch_next (m + 4) (2 * k + 1)
  have n2 := ch_next (m + 4) (2 * k + 1 + 1)
  have cb := cb_succ k
  have e1 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
  have e2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hm3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have hm4 : ((m : ℚ) + 4) ≠ 0 := by positivity
  have h2k1 : (2 * (k : ℚ) + 1 + 1) ≠ 0 := by positivity
  have h2k2 : (2 * (k : ℚ) + 1 + 1 + 1) ≠ 0 := by positivity
  unfold GG Fq
  rw [e1, cb, n2, n1]
  rw [show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl, show m + 3 + 1 = m + 4 from rfl]
  rw [d1, d2, d3]
  push_cast
  generalize (Nat.choose (m + 4) (2 * k + 1) : ℚ) = x
  generalize (Nat.choose (2 * k) k : ℚ) = c
  field_simp
  ring

noncomputable def Aq (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), Fq m k

lemma Fq_zero (m k : ℕ) (hk : m < 2 * k) : Fq m k = 0 := by
  unfold Fq; rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * k + 1)]
  simp

lemma ext4 (m i : ℕ) (hi : i ≤ 3) :
    Aq (m + i) = ∑ k ∈ Finset.range (m + 4), Fq (m + i) k := by
  unfold Aq; symm
  apply sum_ext (f := fun k => Fq (m + i) k) (m + i) (m + 4) (by omega)
  intro k hk; exact Fq_zero _ _ (by omega)

lemma rec_A (m : ℕ) :
    (-3 * ((m : ℚ) + 3)) * Aq m + (((m : ℚ) + 3)) * Aq (m + 1)
    + (3 * (m : ℚ) + 11) * Aq (m + 2) + (-((m : ℚ) + 5)) * Aq (m + 3) = 0 := by
  have s0 := ext4 m 0 (by omega)
  simp only [Nat.add_zero] at s0
  rw [s0, ext4 m 1 (by omega), ext4 m 2 (by omega), ext4 m 3 (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => term m k)]
  rw [Finset.sum_range_sub (fun k => GG m k)]
  have h0 : GG m 0 = 0 := by simp [GG]
  have h1 : GG m (m + 4) = 0 := by
    rw [GG, Nat.choose_eq_zero_of_lt (show m + 4 < 2 * (m + 4) + 1 by omega)]; simp
  rw [h0, h1]; ring

lemma cu (j : ℕ) : (Nat.choose (2 * j + 1) j : ℚ) = (Nat.choose (2 * j) j : ℚ) * (2 * (j : ℚ) + 1) / ((j : ℚ) + 1) := by
  have h := ch_up (2 * j) j
  rw [Nat.choose_symm_half] at h
  push_cast at h
  rw [eq_div_iff (by positivity)]; linarith

lemma a_cast (n : ℕ) : (a n : ℚ) = Aq n := by
  unfold a Aq
  push_cast
  set g : ℕ → ℚ := fun k => if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℚ) * (Nat.choose k ((k - 1) / 2) : ℚ) with hg
  have h1 : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℚ) * (Nat.choose k ((k - 1) / 2) : ℚ)
      = ∑ k ∈ Finset.range (2 * (n + 1)), g k := by
    have : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℚ) * (Nat.choose k ((k - 1) / 2) : ℚ)
        = ∑ k ∈ Finset.Icc 1 n, g k := by
      apply Finset.sum_congr rfl
      intro k hk
      have : k ≠ 0 := by simp at hk; omega
      simp only [hg, if_neg this]
    rw [this]
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k hk hk'
      simp at hk hk'
      by_cases h0 : k = 0
      · simp [hg, h0]
      · simp only [hg, if_neg h0]
        rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]; simp
  have h2 : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), g k = ∑ j ∈ Finset.range N, (g (2 * j) + g (2 * j + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  rw [h1, h2]
  have h3 : ∀ j ∈ Finset.range (n + 1), g (2 * j) + g (2 * j + 1) = Fq n j := by
    intro j _
    rcases j with _ | i
    · simp only [hg, Fq]
      have := ch_next (n + 1) 1
      simp at this ⊢
      rw [this]
      push_cast
      ring
    · have c1 := ch_next (n + 1) (2 * (i + 1) + 1)
      have c2 := cu (i + 1)
      have c3 := ch_right (2 * (i + 1)) i (by omega)
      have e1 : (2 * (i + 1) - 1) / 2 = i := by omega
      have e2 : (2 * (i + 1) + 1 - 1) / 2 = i + 1 := by omega
      have p1 : (-1 : ℚ) ^ (2 * (i + 1) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have p2 : (-1 : ℚ) ^ (2 * (i + 1) + 1 + 1) = 1 := by rw [pow_succ, pow_succ, pow_mul]; norm_num
      simp only [hg, Fq, if_neg (show 2 * (i + 1) ≠ 0 by omega), if_neg (show 2 * (i + 1) + 1 ≠ 0 by omega), e1, e2, p1, p2]
      have hy : (Nat.choose (2 * (i + 1)) i : ℚ) = (Nat.choose (2 * (i + 1)) (i + 1) : ℚ) * ((i : ℚ) + 1) / ((i : ℚ) + 2) := by
        rw [eq_div_iff (by positivity)]
        push_cast at c3
        linarith
      have hi1 : ((i : ℚ) + 1 + 1) ≠ 0 := by positivity
      have hi2 : ((i : ℚ) + 1) ≠ 0 := by positivity
      have hi3 : (2 * ((i : ℚ) + 1) + 1 + 1) ≠ 0 := by positivity
      have hi4 : (2 * ((i : ℚ) + 1) - i) ≠ 0 := by
        have : (0:ℚ) ≤ i := by positivity
        linarith
      have hi5 : ((i : ℚ) + 2) ≠ 0 := by positivity
      have hi6 : (2 + (i : ℚ)) ≠ 0 := by positivity
      rw [c1, c2, hy]
      push_cast
      generalize (Nat.choose (n + 1) (2 * (i + 1) + 1) : ℚ) = x
      generalize (Nat.choose (2 * (i + 1)) (i + 1) : ℚ) = y
      field_simp
      ring
  rw [Finset.sum_congr rfl h3]

end OMA.S_oeis_a082397

theorem OMA.solution : type_of% @OMA.S_oeis_a082397.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := OMA.S_oeis_a082397.rec_A m
  rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl]
  have c3 := OMA.S_oeis_a082397.a_cast (m + 3)
  have c2 := OMA.S_oeis_a082397.a_cast (m + 2)
  have c1 := OMA.S_oeis_a082397.a_cast (m + 1)
  have c0 := OMA.S_oeis_a082397.a_cast m
  have : (((((m + 3 : ℕ) : ℤ) + 2) * OMA.S_oeis_a082397.a (m + 3) + (-3 * ((m + 3 : ℕ) : ℤ) - 2) * OMA.S_oeis_a082397.a (m + 2)
      - ((m + 3 : ℕ) : ℤ) * OMA.S_oeis_a082397.a (m + 1) + 3 * ((m + 3 : ℕ) : ℤ) * OMA.S_oeis_a082397.a m : ℤ) : ℚ) = 0 := by
    push_cast
    rw [c3, c2, c1, c0]
    linear_combination (-1 : ℚ) * h
  exact_mod_cast this
