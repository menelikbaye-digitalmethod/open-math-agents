import OMAStatements.S_oeis_a202856
import Mathlib

namespace OMA.S_oeis_a202856

/- Ratio lemmas for creative-telescoping term proofs (paste inside the helper namespace; needs `import Mathlib`).
   All in ℚ.  Atoms: x = C(N,k).  Typical use: express every binomial of the sum as (rational function)*x, then field_simp; ring. -/
lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :   -- C(N,k)*(N+1) = C(N+1,k)*(N+1-k)
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_mul_succ_eq N k)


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
  (Nat.choose m (2 * k) : ℚ) * ((2 : ℚ) ^ m / 4 ^ k) * ((Nat.choose (2 * k) k : ℚ) ^ 2 / ((k : ℚ) + 1) ^ 2)

noncomputable def GG (m k : ℕ) : ℚ :=
  -8 * (k : ℚ) * ((k : ℚ) + 1) ^ 2 / ((m : ℚ) + 3) * Fq (m + 3) k

lemma cb_succ (k : ℕ) : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) / ((k : ℚ) + 1) := by
  have := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
  have h' : (((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℚ) = ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    rw [this]
  push_cast at h'
  rw [eq_div_iff (by positivity)]; linarith

set_option maxRecDepth 100000 in
lemma term (m k : ℕ) :
    (24 * ((m : ℚ) + 1) * ((m : ℚ) + 2)) * Fq m k + (-4 * ((m : ℚ) - 2) * ((m : ℚ) + 2)) * Fq (m + 1) k
    + (-2 * (3 * (m : ℚ) ^ 2 + 23 * m + 43)) * Fq (m + 2) k + (((m : ℚ) + 5) ^ 2) * Fq (m + 3) k
    = GG m (k + 1) - GG m k := by
  have r2 : (Nat.choose (m + 2) (2 * k) : ℚ) = (Nat.choose (m + 3) (2 * k) : ℚ) * (((m : ℚ) + 3) - (2 * k : ℕ)) / ((m : ℚ) + 3) := by
    have := ch_down (m + 2) (2 * k)
    rw [show m + 2 + 1 = m + 3 by ring] at this
    push_cast at this ⊢
    rw [this]; ring
  have r1 : (Nat.choose (m + 1) (2 * k) : ℚ) = (Nat.choose (m + 2) (2 * k) : ℚ) * (((m : ℚ) + 2) - (2 * k : ℕ)) / ((m : ℚ) + 2) := by
    have := ch_down (m + 1) (2 * k)
    rw [show m + 1 + 1 = m + 2 by ring] at this
    push_cast at this ⊢
    rw [this]; ring
  have r0 : (Nat.choose m (2 * k) : ℚ) = (Nat.choose (m + 1) (2 * k) : ℚ) * (((m : ℚ) + 1) - (2 * k : ℕ)) / ((m : ℚ) + 1) := ch_down m (2 * k)
  have n1 := ch_next (m + 3) (2 * k)
  have n2 := ch_next (m + 3) (2 * k + 1)
  have cb := cb_succ k
  have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have p1 : (2 : ℚ) ^ (m + 1) = 2 ^ m * 2 := by ring
  have p2 : (2 : ℚ) ^ (m + 2) = 2 ^ m * 4 := by ring
  have p3 : (2 : ℚ) ^ (m + 3) = 2 ^ m * 8 := by ring
  have p4 : (4 : ℚ) ^ (k + 1) = 4 ^ k * 4 := by ring
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hm3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have h2k1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have h2k2 : (2 * (k : ℚ) + 1 + 1) ≠ 0 := by positivity
  have hv : (4 : ℚ) ^ k ≠ 0 := by positivity
  unfold GG Fq
  rw [cb, e1, n2, n1, r0, r1, r2, p1, p2, p3, p4]
  push_cast
  generalize (Nat.choose (m + 3) (2 * k) : ℚ) = x
  generalize (Nat.choose (2 * k) k : ℚ) = c
  generalize ((2 : ℚ) ^ m) = u
  generalize hvv : ((4 : ℚ) ^ k) = v at hv ⊢
  field_simp
  ring

noncomputable def Aq (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), Fq m k

lemma Fq_zero (m k : ℕ) (hk : m < 2 * k) : Fq m k = 0 := by
  unfold Fq; rw [Nat.choose_eq_zero_of_lt hk]; simp

lemma ext4 (m i : ℕ) (hi : i ≤ 3) :
    Aq (m + i) = ∑ k ∈ Finset.range (m + 4), Fq (m + i) k := by
  unfold Aq; symm
  apply sum_ext (f := fun k => Fq (m + i) k) (m + i) (m + 4) (by omega)
  intro k hk; exact Fq_zero _ _ (by omega)

lemma rec_A (m : ℕ) :
    (24 * ((m : ℚ) + 1) * ((m : ℚ) + 2)) * Aq m + (-4 * ((m : ℚ) - 2) * ((m : ℚ) + 2)) * Aq (m + 1)
    + (-2 * (3 * (m : ℚ) ^ 2 + 23 * m + 43)) * Aq (m + 2) + (((m : ℚ) + 5) ^ 2) * Aq (m + 3) = 0 := by
  have s0 := ext4 m 0 (by omega)
  simp only [Nat.add_zero] at s0
  rw [s0, ext4 m 1 (by omega), ext4 m 2 (by omega), ext4 m 3 (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => term m k)]
  rw [Finset.sum_range_sub (fun k => GG m k)]
  have h0 : GG m 0 = 0 := by simp [GG]
  have h1 : GG m (m + 4) = 0 := by
    rw [GG, Fq, Nat.choose_eq_zero_of_lt (show m + 3 < 2 * (m + 4) by omega)]; simp
  rw [h0, h1]; ring

lemma cat_cast (j : ℕ) : (catalan j : ℚ) = (Nat.choose (2 * j) j : ℚ) / ((j : ℚ) + 1) := by
  have h := succ_mul_catalan_eq_centralBinom j
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : (((j + 1) * catalan j : ℕ) : ℚ) = ((Nat.choose (2 * j) j : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  rw [eq_div_iff (by positivity)]; linarith

lemma a_cast (n : ℕ) : (a n : ℚ) = Aq n := by
  unfold a Aq
  push_cast
  set g : ℕ → ℚ := fun k => (n.choose k : ℚ) * 2 ^ (n - k) * ((c k : ℚ)) ^ 2 with hg
  have hg0 : ∀ k, n < k → g k = 0 := by
    intro k hk; simp only [hg]; rw [Nat.choose_eq_zero_of_lt hk]; simp
  have hgodd : ∀ k, k % 2 = 1 → g k = 0 := by
    intro k hk; simp only [hg, c]; rw [if_neg (by omega)]; simp
  have h1 : ∑ k ∈ Finset.range (n + 1), g k = ∑ k ∈ Finset.range (2 * n + 1), g k := by
    symm
    apply sum_ext (f := g) n (2 * n + 1) (by omega) hg0
  have h2 : ∑ j ∈ Finset.range (n + 1), g (2 * j) = ∑ k ∈ Finset.range (2 * n + 1), g k := by
    rw [← Finset.sum_image (f := g) (s := Finset.range (n + 1)) (g := fun j => 2 * j) (by intro x _ y _ h; simpa using h)]
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
      obtain ⟨j, hj, rfl⟩ := hk; omega
    · intro k hk hk'
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk hk'
      by_cases hp : k % 2 = 0
      · exact absurd (by omega : 2 * (k / 2) = k) (hk' (k / 2) (by omega))
      · exact hgodd k (by omega)
  rw [h1, ← h2]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hjn : 2 * j ≤ n
  · obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
    simp only [hg, Fq, c]
    rw [if_pos (by omega), show 2 * j / 2 = j by omega, cat_cast, hd, Nat.add_sub_cancel_left, pow_add]
    have : (4 : ℚ) ^ j = (2 : ℚ) ^ (2 * j) := by rw [pow_mul]; norm_num
    rw [this]
    have h2k : (2 : ℚ) ^ (2 * j) ≠ 0 := by positivity
    have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  · have hlt : n < 2 * j := by omega
    rw [hg0 (2 * j) hlt, Fq_zero n j hlt]

end OMA.S_oeis_a202856

theorem OMA.solution : type_of% @OMA.S_oeis_a202856.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := OMA.S_oeis_a202856.rec_A m
  rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl]
  have c3 := OMA.S_oeis_a202856.a_cast (m + 3)
  have c2 := OMA.S_oeis_a202856.a_cast (m + 2)
  have c1 := OMA.S_oeis_a202856.a_cast (m + 1)
  have c0 := OMA.S_oeis_a202856.a_cast m
  have : ((((((m + 3 : ℕ) : ℤ)) + 2) ^ 2 * (OMA.S_oeis_a202856.a (m + 3) : ℤ) + 2 * (-3 * ((m + 3 : ℕ) : ℤ) ^ 2 - 5 * ((m + 3 : ℕ) : ℤ) - 1) * (OMA.S_oeis_a202856.a (m + 2) : ℤ)
      - 4 * (((m + 3 : ℕ) : ℤ) - 1) * (((m + 3 : ℕ) : ℤ) - 5) * (OMA.S_oeis_a202856.a (m + 1) : ℤ)
      + 24 * (((m + 3 : ℕ) : ℤ) - 1) * (((m + 3 : ℕ) : ℤ) - 2) * (OMA.S_oeis_a202856.a m : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    rw [c3, c2, c1, c0]
    linear_combination h
  exact_mod_cast this
