import FormalConjectures.OEIS.«1157»

/-! Reduce to inputs of equal parity: an even input and an odd input never collide. -/

-- Reduction OeisA1157.conjecture.R3 of Sum of squares of divisors of $n$
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA1157_conjecture_R3

open ArithmeticFunction Finset

-- Both inputs odd.
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 0 < n → 0 < m → n ≠ m → Odd n → Odd m →
    Int.fract ((sigma k n : ℚ) / (n : ℚ) ^ k) ≠
      Int.fract ((sigma k m : ℚ) / (m : ℚ) ^ k)

-- Both inputs even.
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 0 < n → 0 < m → n ≠ m → Even n → Even m →
    Int.fract ((sigma k n : ℚ) / (n : ℚ) ^ k) ≠
      Int.fract ((sigma k m : ℚ) / (m : ℚ) ^ k)

-- ratio_eq_sum is copied from reduction R1 by JamesSlash.
theorem ratio_eq_sum (k n : ℕ) (hn : 0 < n) :
    (sigma k n : ℚ) / (n : ℚ) ^ k = ∑ d ∈ n.divisors, 1 / (d : ℚ) ^ k := by
  rw [sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hpos : 0 < (d : ℚ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  rw [Nat.cast_pow, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hpos.ne', div_pow]
  field_simp

theorem telescope (N : ℕ) :
    (∑ i ∈ range N, (1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2))) =
      1 - 1 / ((N : ℚ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    rw [show (N : ℚ) + 1 + 1 = (N : ℚ) + 2 by ring]
    ring

theorem odd_term (k i : ℕ) (hk : 2 ≤ k) :
    1 / ((2 * i + 3 : ℕ) : ℚ) ^ k ≤
      1 / (2 : ℚ) ^ k * (1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hx : (3 : ℚ) ≤ ((2 * i + 3 : ℕ) : ℚ) := by push_cast; linarith [(i.cast_nonneg : (0 : ℚ) ≤ i)]
  set x : ℚ := ((2 * i + 3 : ℕ) : ℚ) with hxdef
  have hxi : x = 2 * (i : ℚ) + 3 := by rw [hxdef]; push_cast; ring
  have hi : (0 : ℚ) ≤ i := i.cast_nonneg
  have h2j : (2 : ℚ) ^ j ≤ x ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
  have h2jpos : (0 : ℚ) < 2 ^ j := by positivity
  rw [show 1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2) = 1 / (((i : ℚ) + 1) * ((i : ℚ) + 2)) by
    field_simp; ring]
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_add, pow_add]
  have hq : (2 : ℚ) ^ 2 * (((i : ℚ) + 1) * ((i : ℚ) + 2)) ≤ x ^ 2 := by
    rw [hxi]; nlinarith
  calc (2 : ℚ) ^ j * 2 ^ 2 * (((i : ℚ) + 1) * ((i : ℚ) + 2))
      = 2 ^ j * (2 ^ 2 * (((i : ℚ) + 1) * ((i : ℚ) + 2))) := by ring
    _ ≤ x ^ j * x ^ 2 := mul_le_mul h2j hq (by positivity) (by positivity)

theorem odd_tail (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) (hodd : Odd m) :
    ∑ d ∈ m.divisors.erase 1, 1 / (d : ℚ) ^ k < 1 / (2 : ℚ) ^ k := by
  have hsub : m.divisors.erase 1 ⊆ (range m).image (fun i : ℕ ↦ (2 * i + 3 : ℕ)) := by
    intro d hd
    have hdm := mem_of_mem_erase hd
    have hne := ne_of_mem_erase hd
    have hdvd := Nat.dvd_of_mem_divisors hdm
    have hle := Nat.divisor_le hdm
    have hdodd : Odd d := hodd.of_dvd_nat hdvd
    obtain ⟨t, ht⟩ := hdodd
    have hdpos := Nat.pos_of_mem_divisors hdm
    refine mem_image.mpr ⟨t - 1, mem_range.mpr (by omega), by omega⟩
  have hinj : Set.InjOn (fun i : ℕ ↦ 2 * i + 3) (range m : Set ℕ) := by
    intro a _ b _ h; simp only at h; omega
  calc ∑ d ∈ m.divisors.erase 1, 1 / (d : ℚ) ^ k
      ≤ ∑ d ∈ (range m).image (fun i : ℕ ↦ (2 * i + 3 : ℕ)), 1 / (d : ℚ) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ by positivity)
    _ = ∑ i ∈ range m, 1 / (((2 * i + 3 : ℕ) : ℚ)) ^ k := sum_image hinj
    _ ≤ ∑ i ∈ range m, 1 / (2 : ℚ) ^ k * (1 / ((i : ℚ) + 1) - 1 / ((i : ℚ) + 2)) :=
        sum_le_sum fun i _ ↦ odd_term k i hk
    _ = 1 / (2 : ℚ) ^ k * (1 - 1 / ((m : ℚ) + 1)) := by rw [← mul_sum, telescope]
    _ < 1 / (2 : ℚ) ^ k := by
        have h1 : (0 : ℚ) < 1 / ((m : ℚ) + 1) := by positivity
        have h2 : (0 : ℚ) < 1 / (2 : ℚ) ^ k := by positivity
        nlinarith

theorem odd_ratio_lt (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) (hodd : Odd m) :
    (sigma k m : ℚ) / (m : ℚ) ^ k < 1 + 1 / (2 : ℚ) ^ k := by
  rw [ratio_eq_sum k m hm]
  have hsplit := Finset.sum_erase_add m.divisors (fun d ↦ (1 : ℚ) / (d : ℚ) ^ k)
    (Nat.one_mem_divisors.mpr hm.ne')
  simp only [Nat.cast_one, one_pow, div_one] at hsplit
  rw [← hsplit]
  linarith [odd_tail k m hk hm hodd]

theorem even_ratio_ge (k n : ℕ) (hn : 0 < n) (heven : Even n) :
    1 + 1 / (2 : ℚ) ^ k ≤ (sigma k n : ℚ) / (n : ℚ) ^ k := by
  rw [ratio_eq_sum k n hn]
  have h2 : 2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp heven, hn.ne'⟩
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have hsub : ({1, 2} : Finset ℕ) ⊆ n.divisors := by
    intro d hd; simp only [mem_insert, mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
  have := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ ↦ (1 : ℚ) / (d : ℚ) ^ k) hsub
    (fun d _ _ ↦ by positivity)
  simpa using this

-- ratio_bounds is copied from reduction R1 by JamesSlash.
theorem ratio_bounds (k n : ℕ) (hk : 2 ≤ k) (hn : 0 < n) :
    1 ≤ (sigma k n : ℚ) / (n : ℚ) ^ k ∧ (sigma k n : ℚ) / (n : ℚ) ^ k < 2 := by
  rw [ratio_eq_sum k n hn]
  have hsplit := Finset.sum_erase_add n.divisors (fun d ↦ (1 : ℚ) / (d : ℚ) ^ k)
    (Nat.one_mem_divisors.mpr hn.ne')
  simp only [Nat.cast_one, one_pow, div_one] at hsplit
  rw [← hsplit]
  have hnonneg : 0 ≤ ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k := by
    exact Finset.sum_nonneg fun d _ ↦ by positivity
  refine ⟨by linarith, ?_⟩
  have hsubset : n.divisors.erase 1 ⊆ Ico 2 (n + 1) := by
    intro d hd
    have hm := mem_of_mem_erase hd
    have hpos := Nat.pos_of_mem_divisors hm
    have hle := Nat.divisor_le hm
    have hne := ne_of_mem_erase hd
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hle : (∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k) ≤
      ∑ d ∈ Ico 2 (n + 1), (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
    calc
      _ ≤ ∑ d ∈ Ico 2 (n + 1), (1 : ℚ) / (d : ℚ) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _ ↦ by positivity)
      _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
        have hdpos : 0 < (d : ℚ) := by linarith
        have hdsub : 0 < (d : ℚ) - 1 := by linarith
        rw [show 1 / ((d : ℚ) - 1) - 1 / (d : ℚ) =
          1 / ((d : ℚ) * ((d : ℚ) - 1)) by field_simp; ring]
        apply one_div_le_one_div_of_le (mul_pos hdpos hdsub)
        calc
          _ ≤ (d : ℚ) ^ 2 := by nlinarith
          _ ≤ _ := pow_le_pow_right₀ (by linarith) hk
  have htel : (∑ d ∈ Ico 2 (n + 1), (1 / ((d : ℚ) - 1) - 1 / (d : ℚ))) =
      1 - 1 / ((n - 1 : ℕ) + 1 : ℚ) := by
    rw [sum_Ico_eq_sum_range]
    rw [show n + 1 - 2 = n - 1 by omega, ← telescope (n - 1)]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [show 2 + (i : ℚ) - 1 = (i : ℚ) + 1 by ring, add_comm (2 : ℚ)]
  rw [htel] at hle
  have hpos : (0 : ℚ) < 1 / ((n - 1 : ℕ) + 1 : ℚ) := by positivity
  linarith

theorem fract_eq_self_sub_one {x : ℚ} (h1 : 1 ≤ x) (h2 : x < 2) : Int.fract x = x - 1 := by
  have : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨h1, h2⟩)
  simp [Int.fract, this]

theorem mixed_parity (k n m : ℕ) (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (heven : Even n) (hodd : Odd m) :
    Int.fract ((sigma k n : ℚ) / (n : ℚ) ^ k) ≠
      Int.fract ((sigma k m : ℚ) / (m : ℚ) ^ k) := by
  have hlt := odd_ratio_lt k m hk hm hodd
  have hge := even_ratio_ge k n hn heven
  obtain ⟨hnlo, hnhi⟩ := ratio_bounds k n hk hn
  obtain ⟨hmlo, hmhi⟩ := ratio_bounds k m hk hm
  rw [fract_eq_self_sub_one hnlo hnhi, fract_eq_self_sub_one hmlo hmhi]
  intro h
  linarith

theorem main : H1 → H2 → type_of% @OeisA1157.conjecture := by
  intro h1 h2 k hk n m hn hm hne heq
  rcases Nat.even_or_odd n with hn2 | hn2 <;> rcases Nat.even_or_odd m with hm2 | hm2
  · exact h2 k hk n m hn hm hne hn2 hm2 heq
  · exact mixed_parity k n m hk hn hm hn2 hm2 heq
  · exact mixed_parity k m n hk hm hn hm2 hn2 heq.symm
  · exact h1 k hk n m hn hm hne hn2 hm2 heq

end OMA.R_OeisA1157_conjecture_R3
