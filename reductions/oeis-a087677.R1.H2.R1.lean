import OMAReductions.R_oeis_a087677_R1

/-!
# Reduction oeis-a087677.R1.H2.R1

The step covers 32 classes mod 729 with n = 2 mod 3. The parent shows the orbit is n * e(m) / 3 with
e(0) = 1 and e(m+1) = floor(n * e(m) / 3), and that e(m) mod 3 depends only on n mod 3^(m+1). So for
m < 9 whether 3 divides e(m) depends only on n mod 3^9, and when it does the m-th iterate is an
integer. This settles 608 of the 864 lifted classes mod 3^9. Left are the classes where none of
e(0), ..., e(8) is divisible by 3 (256 classes mod 3^9), split by n mod 9.
-/

namespace OMA.R_oeis_a087677_R1_H2_R1

/-- The classes of the step with `n ≡ 5 (mod 9)` on which none of `e_1, ..., e_8` at `n mod 3^9`
is divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ [5, 17, 23, 167, 179, 197, 248, 251, 260, 275, 293, 314, 356, 359, 374, 413, 422,
    428, 440, 476, 494, 509, 518, 536, 557, 599, 602, 617, 653, 656, 671, 719] → n % 9 = 5 →
  (∀ m < 9, ((fun x : ℕ => (n % 19683) * x / 3)^[m] 1) % 3 ≠ 0) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1

/-- The classes of the step with `n ≡ 8 (mod 9)` on which none of `e_1, ..., e_8` at `n mod 3^9`
is divisible by 3. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ [5, 17, 23, 167, 179, 197, 248, 251, 260, 275, 293, 314, 356, 359, 374, 413, 422,
    428, 440, 476, 494, 509, 518, 536, 557, 599, 602, 617, 653, 656, 671, 719] → n % 9 = 8 →
  (∀ m < 9, ((fun x : ℕ => (n % 19683) * x / 3)^[m] 1) % 3 ≠ 0) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1

theorem reach9 (n m : ℕ) (hm : m < 9)
    (h : ((fun x : ℕ => (n % 19683) * x / 3)^[m] 1) % 3 = 0) :
    ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1 := by
  refine ⟨m, ?_⟩
  rw [OMA.R_oeis_a087677_R1.orbit_eq]
  apply OMA.R_oeis_a087677_R1.den_one
  have hmod : n ≡ n % 19683 [MOD 3 ^ (1 + m)] := by
    have hd : 3 ^ (1 + m) ∣ 19683 := by
      rw [show (19683 : ℕ) = 3 ^ 9 by norm_num]; exact pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.of_dvd hd (Nat.mod_modEq n 19683).symm
  have he := OMA.R_oeis_a087677_R1.e_modEq m 1 n (n % 19683) hmod
  unfold Nat.ModEq at he
  rw [pow_one] at he
  apply Dvd.dvd.mul_left
  omega

theorem main : H1 → H2 → OMA.R_oeis_a087677_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a087677_R1.H2
  intro n hn hmem
  by_cases hall : ∀ m < 9, ((fun x : ℕ => (n % 19683) * x / 3)^[m] 1) % 3 ≠ 0
  · have h9 : n % 9 = 5 ∨ n % 9 = 8 := by
      have hm : n % 729 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by norm_num)
      rw [← hm]
      generalize n % 729 = s at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    rcases h9 with h | h
    · exact h1 n hn hmem h hall
    · exact h2 n hn hmem h hall
  · push Not at hall
    obtain ⟨m, hm, hdiv⟩ := hall
    exact reach9 n m hm hdiv

end OMA.R_oeis_a087677_R1_H2_R1
