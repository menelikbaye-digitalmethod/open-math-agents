import OMAStatements.S_oeis_a351928

/-!
Reduction oeis-a351928.R1 of A351928 (Erdős: the only powers of two whose ternary digits are all
0 or 1 are 1, 4 and 256).

The exponents k <= 12 are checked by a kernel computation. For k > 12 we have `2^k > 3^8`, so the
last eight ternary digits of `2^k` are genuine digits, and since `2` has order `4374 = 2 * 3^7`
mod `3^8` they depend only on `k mod 4374`. A kernel computation shows that for all but 128
of the 4374 classes one of these eight digits is a `2`, which settles those classes. The
128 remaining classes (the residues mod `3^8` with ternary digits in {0, 1} and last digit 1)
are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a351928_R1

/-- The first 32 of the 128 classes mod 4374 not settled by the last eight ternary digits. -/
def H1 : Prop := ∀ k : ℕ, 12 < k → k % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188, 218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728, 774, 864, 872, 882, 992, 1028} : Finset ℕ) →
  ¬ OMA.S_oeis_a351928.powTwoTernaryLE1 k

/-- The second 32 of the 128 classes mod 4374 not settled by the last eight ternary digits. -/
def H2 : Prop := ∀ k : ℕ, 12 < k → k % 4374 ∈ ({1044, 1046, 1134, 1160, 1188, 1190, 1230, 1260, 1374, 1392, 1458, 1460, 1466, 1478, 1482, 1514, 1584, 1644, 1646, 1674, 1676, 1698, 1700, 1844, 1854, 1856, 1878, 1932, 1944, 1946, 1952, 2006} : Finset ℕ) →
  ¬ OMA.S_oeis_a351928.powTwoTernaryLE1 k

/-- The third 32 of the 128 classes mod 4374 not settled by the last eight ternary digits. -/
def H3 : Prop := ∀ k : ℕ, 12 < k → k % 4374 ∈ ({2018, 2070, 2094, 2130, 2184, 2186, 2202, 2288, 2322, 2330, 2342, 2346, 2450, 2454, 2456, 2486, 2492, 2502, 2504, 2580, 2592, 2718, 2762, 2774, 2904, 2936, 2942, 2972, 2988, 2996, 3080, 3132} : Finset ℕ) →
  ¬ OMA.S_oeis_a351928.powTwoTernaryLE1 k

/-- The fourth 32 of the 128 classes mod 4374 not settled by the last eight ternary digits. -/
def H4 : Prop := ∀ k : ℕ, 12 < k → k % 4374 ∈ ({3248, 3294, 3312, 3314, 3336, 3402, 3464, 3482, 3528, 3564, 3566, 3588, 3642, 3660, 3690, 3746, 3798, 3800, 3804, 3912, 3914, 3950, 4038, 4076, 4104, 4106, 4146, 4220, 4232, 4290, 4308, 4362} : Finset ℕ) →
  ¬ OMA.S_oeis_a351928.powTwoTernaryLE1 k

lemma digit_mem (i : ℕ) : ∀ x : ℕ, 3 ^ (i + 1) ≤ x → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp
  | succ i ih =>
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    have h := ih (x / 3) (by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 3 ^ (i + 1) * 3 = 3 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h

lemma digit_mod (x i : ℕ) (hi : i < 8) : x / 3 ^ i % 3 = x % 6561 / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 6561 := by
    rw [← pow_succ, show (6561 : ℕ) = 3 ^ 8 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 6561),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ 4374 % 6561 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 2 ^ n % 6561 = 2 ^ (n % 4374) % 6561 := by
  conv_lhs => rw [← Nat.div_add_mod n 4374, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

lemma small : ∀ k : ℕ, k < 13 → (∀ d ∈ Nat.digits 3 (2 ^ k), d ≤ 1) →
    2 ^ k = 1 ∨ 2 ^ k = 4 ∨ 2 ^ k = 256 := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma chk : (List.range 4374).all (fun c =>
    (List.range 8).any (fun i => 2 ^ c % 6561 / 3 ^ i % 3 == 2) ||
    decide (c ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188, 218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728, 774, 864, 872, 882, 992, 1028} : Finset ℕ)) ||
    decide (c ∈ ({1044, 1046, 1134, 1160, 1188, 1190, 1230, 1260, 1374, 1392, 1458, 1460, 1466, 1478, 1482, 1514, 1584, 1644, 1646, 1674, 1676, 1698, 1700, 1844, 1854, 1856, 1878, 1932, 1944, 1946, 1952, 2006} : Finset ℕ)) ||
    decide (c ∈ ({2018, 2070, 2094, 2130, 2184, 2186, 2202, 2288, 2322, 2330, 2342, 2346, 2450, 2454, 2456, 2486, 2492, 2502, 2504, 2580, 2592, 2718, 2762, 2774, 2904, 2936, 2942, 2972, 2988, 2996, 3080, 3132} : Finset ℕ)) ||
    decide (c ∈ ({3248, 3294, 3312, 3314, 3336, 3402, 3464, 3482, 3528, 3564, 3566, 3588, 3642, 3660, 3690, 3746, 3798, 3800, 3804, 3912, 3914, 3950, 4038, 4076, 4104, 4106, 4146, 4220, 4232, 4290, 4308, 4362} : Finset ℕ))) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a351928.main := by
  intro h1 h2 h3 h4 k hk2
  by_cases hk : k < 13
  · exact small k hk hk2
  have hk : 12 < k := by omega
  by_cases c1 : k % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188, 218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728, 774, 864, 872, 882, 992, 1028} : Finset ℕ)
  · exact absurd hk2 (h1 k hk c1)
  by_cases c2 : k % 4374 ∈ ({1044, 1046, 1134, 1160, 1188, 1190, 1230, 1260, 1374, 1392, 1458, 1460, 1466, 1478, 1482, 1514, 1584, 1644, 1646, 1674, 1676, 1698, 1700, 1844, 1854, 1856, 1878, 1932, 1944, 1946, 1952, 2006} : Finset ℕ)
  · exact absurd hk2 (h2 k hk c2)
  by_cases c3 : k % 4374 ∈ ({2018, 2070, 2094, 2130, 2184, 2186, 2202, 2288, 2322, 2330, 2342, 2346, 2450, 2454, 2456, 2486, 2492, 2502, 2504, 2580, 2592, 2718, 2762, 2774, 2904, 2936, 2942, 2972, 2988, 2996, 3080, 3132} : Finset ℕ)
  · exact absurd hk2 (h3 k hk c3)
  by_cases c4 : k % 4374 ∈ ({3248, 3294, 3312, 3314, 3336, 3402, 3464, 3482, 3528, 3564, 3566, 3588, 3642, 3660, 3690, 3746, 3798, 3800, 3804, 3912, 3914, 3950, 4038, 4076, 4104, 4106, 4146, 4220, 4232, 4290, 4308, 4362} : Finset ℕ)
  · exact absurd hk2 (h4 k hk c4)
  exfalso
  have hc := chk
  rw [List.all_eq_true] at hc
  have h := hc (k % 4374) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [decide_eq_false c1, decide_eq_false c2, decide_eq_false c3, decide_eq_false c4,
    Bool.or_false, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, hi, hz⟩ := h
  have hmem := digit_mem i (2 ^ k) (by
    calc 3 ^ (i + 1) ≤ 3 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 13 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [digit_mod _ i hi, pow_mod_red, hz] at hmem
  have := hk2 2 hmem
  omega

end OMA.R_oeis_a351928_R1
