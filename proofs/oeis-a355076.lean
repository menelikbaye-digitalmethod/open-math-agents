import OMAStatements.S_oeis_a355076

/-! Stern diatomic ratios: mirror symmetry of `fusc` on each dyadic row gives closed forms for the sums of `fusc k / fusc (k+1)` over `k < 2^m`, which are integers at the required indices. -/

open OMA.S_oeis_a355076 Finset

theorem fe (m : ℕ) : fusc (2 * m) = fusc m := by
  rcases m with _ | m
  · simp
  · rw [mul_add_one, fusc]; simp

theorem fo (m : ℕ) : fusc (2 * m + 1) = fusc m + fusc (m + 1) := by
  rcases m with _ | m
  · simp [fusc]
  · rw [mul_add_one, add_right_comm, fusc]; grind

theorem fp : ∀ n, 0 < fusc (n + 1)
  | 0 => by simp [fusc]
  | n + 1 => by have := fp (n / 2); rw [fusc]; grind

theorem fw (m : ℕ) : fusc (2 ^ m) = 1 := by
  induction m <;> simp_all [pow_succ', fe, fusc]

theorem mi (m : ℕ) : ∀ i j, i + j = 2 ^ m → fusc (2 ^ m + i) = fusc (2 ^ m + j) := by
  induction m with
  | zero => intro i j h; obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
            all_goals simp [fusc]
  | succ m ih =>
    intro i j h
    rw [pow_succ'] at h ⊢
    obtain ⟨c, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨d, rfl | rfl⟩ := j.even_or_odd' <;>
      have := ih c (d + 1) <;> have := ih (c + 1) d <;> simp only [← add_assoc, ← mul_add, fe, fo] <;> grind

def r (n : ℕ) : ℚ := fusc n / fusc (n + 1)

def q (n : ℕ) : ℚ := fusc n / (fusc n + fusc (n + 1))

theorem pr (m : ℕ) : 2 * ∑ i ∈ range (2 ^ m), q (2 ^ m + i) = (2 : ℚ) ^ m := by
  have h : ∀ i ∈ range (2 ^ m), q (2 ^ m + i) + q (2 ^ m + (2 ^ m - 1 - i)) = 1 := fun i hi => by
    have hl := mem_range.1 hi
    have := fp (2 ^ m + i)
    rw [q, q, mi m (2 ^ m - 1 - i) (i + 1) (by omega),
      show 2 ^ m + (2 ^ m - 1 - i) + 1 = 2 ^ m + (2 ^ m - i) by omega, mi m (2 ^ m - i) i (by omega),
      ← add_assoc, add_comm (fusc (2 ^ m + i + 1) : ℚ), ← add_div, div_self (by positivity)]
  simpa [sum_add_distrib, sum_range_reflect (fun i => q (2 ^ m + i)), ← two_mul] using sum_congr rfl h

theorem pp (m : ℕ) : 2 * ∑ i ∈ range (2 ^ m), q i = (2 : ℚ) ^ m - 1 := by
  induction m with
  | zero => norm_num [q, fusc]
  | succ m ih =>
    rw [pow_succ, mul_two, sum_range_add, mul_add, ih, pr]
    ring

theorem rc (n : ℕ) : ∑ i ∈ range (2 * n), r i = ∑ i ∈ range n, (q i + r i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := fp n
    rw [mul_add_one, sum_range_succ, sum_range_succ, sum_range_succ, ih, r, r, r, q, fe, fo, show 2 * n + 1 + 1 = 2 * (n + 1) from rfl, fe]
    push_cast
    field_simp
    ring

theorem rp (m : ℕ) : 2 * ∑ k ∈ range (2 ^ m), r k = 3 * (2 : ℚ) ^ m - 3 - m := by
  induction m with
  | zero => norm_num [r, fusc]
  | succ m ih =>
    rw [pow_succ', rc]
    simp only [sum_add_distrib, mul_add, pp, ih]
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a355076.main := by
  intro k
  have h := rp (2 * k + 1)
  have e : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ', pow_mul]; rfl
  obtain ⟨N, hN⟩ : ∃ N, 2 * 4 ^ k = N + 2 := ⟨2 * 4 ^ k - 2, by have := Nat.one_le_pow k 4 (by simp); omega⟩
  have hc : ∑ i ∈ range (N + 2), r i = ((3 * 4 ^ k - k - 2 : ℤ) : ℚ) := by
    have : (2 : ℚ) ^ (2 * k + 1) = 2 * 4 ^ k := mod_cast e
    rw [e, hN, this] at h
    push_cast at h ⊢
    linarith
  have hs := sum_range_succ r (N + 1)
  rw [hc, r, ← hN, ← e, fw, Nat.cast_one, div_one] at hs
  rw [hN]
  constructor
  · show (∑ i ∈ range (N + 2), r i).den = 1
    rw [hc]; rfl
  · show (∑ i ∈ range (N + 1), r i).den = 1
    rw [eq_sub_of_add_eq hs.symm]
    norm_cast
