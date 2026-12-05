import OMAStatements.S_oeis_a072208

-- Reduction oeis-a072208.R1 of A072208: a(n)-th factorial is the smallest factorial containing exactly n 8's, or 0 if no such number exists.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a072208_R1

/-- The initial finite range, part of the computation reported in OEIS A072208. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 400 → (Nat.digits 10 (Nat.factorial k)).count 8 ≠ 54

/-- Between the two cutoffs, a single block of 1024 decimal digits already contains over 54 eights. -/
def H2 : Prop :=
  ∀ k : ℕ, 400 ≤ k → k < 10000 →
    54 < (Nat.digits 10 ((Nat.factorial k / 10 ^ (k / 4)) % 10 ^ 1024)).count 8

/-- Only large factorials whose sampled block has at most 54 eights can still be candidates. -/
def H3 : Prop :=
  ∀ k : ℕ, 10000 ≤ k →
    (Nat.digits 10 ((Nat.factorial k / 10 ^ (k / 4)) % 10 ^ 1024)).count 8 ≤ 54 →
    (Nat.digits 10 (Nat.factorial k)).count 8 ≠ 54

/-- Splitting at a power of ten adds the counts from the two parts. -/
theorem count_eights_split (n m : ℕ) :
    (Nat.digits 10 n).count 8 =
      (Nat.digits 10 (n % 10 ^ m)).count 8 + (Nat.digits 10 (n / 10 ^ m)).count 8 := by
  have hmod : n % 10 ^ m < 10 ^ m := Nat.mod_lt _ (by positivity)
  rcases Nat.eq_zero_or_pos (n / 10 ^ m) with h | h
  · rw [h, Nat.digits_zero, List.count_nil, add_zero]
    have he := Nat.mod_add_div n (10 ^ m)
    rw [h, mul_zero, add_zero] at he
    rw [he]
  · have hlen : (Nat.digits 10 (n % 10 ^ m)).length ≤ m :=
      (Nat.digits_length_le_iff (by norm_num : 1 < (10 : ℕ)) _).mpr hmod
    have hsplit := Nat.digits_append_zeroes_append_digits
      (k := m - (Nat.digits 10 (n % 10 ^ m)).length) (n := n % 10 ^ m)
      (by norm_num : 1 < (10 : ℕ)) h
    rw [Nat.add_sub_cancel' hlen, Nat.mod_add_div] at hsplit
    simp [← hsplit, List.count_append, List.count_replicate]

theorem count_eights_block_le (n offset width : ℕ) :
    (Nat.digits 10 ((n / 10 ^ offset) % 10 ^ width)).count 8 ≤ (Nat.digits 10 n).count 8 := by
  have hlow := count_eights_split n offset
  have hhigh := count_eights_split (n / 10 ^ offset) width
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a072208.main := by
  intro hsmall hblock htail k heq
  by_cases hk : k < 400
  · exact hsmall k hk heq
  have hwindow := count_eights_block_le (Nat.factorial k) (k / 4) 1024
  rw [heq] at hwindow
  by_cases hK : k < 10000
  · exact (Nat.not_lt_of_ge hwindow) (hblock k (Nat.le_of_not_gt hk) hK)
  · exact htail k (Nat.le_of_not_gt hK) hwindow heq

end OMA.R_oeis_a072208_R1
