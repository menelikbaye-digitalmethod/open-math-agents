import OMAStatements.S_oeis_a277028

namespace OMA.R_oeis_a277028_R1

open OMA.S_oeis_a277028

-- The odd-exponent part of the ternary missing-zero problem, allowing a base-six witness.
def H1 : Prop := {k : ℕ | Odd k ∧ 0 ∉ Nat.digits 3 (2 ^ k) ∧
    ¬ IsPandigital 6 (2 ^ k - 1)}.Finite

-- A ternary 2 above the units place also suffices, with the same base-six fallback.
def H2 : Prop := {k : ℕ | 2 ∉ Nat.digits 3 (2 ^ k / 3) ∧
    ¬ IsPandigital 6 (2 ^ k - 1)}.Finite

lemma binary_ones (k : ℕ) : Nat.ofDigits 2 (List.replicate k 1) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    omega

lemma binary_classification {n : ℕ} (h : ¬ IsPandigital 2 n) : ∃ k : ℕ, n = 2 ^ k - 1 := by
  unfold IsPandigital at h
  push Not at h
  obtain ⟨d, hd, hmiss⟩ := h
  have reconstruct := Nat.ofDigits_digits 2 n
  interval_cases d
  · have allOne : Nat.digits 2 n = List.replicate (Nat.digits 2 n).length 1 := by
      apply List.eq_replicate_length.mpr
      intro x hx
      have hlt := Nat.digits_lt_base (by decide : 1 < 2) hx
      have hne : x ≠ 0 := fun he => hmiss (he ▸ hx)
      omega
    refine ⟨(Nat.digits 2 n).length, ?_⟩
    rw [allOne] at reconstruct
    have := binary_ones (Nat.digits 2 n).length
    omega
  · have allZero : Nat.digits 2 n = List.replicate (Nat.digits 2 n).length 0 := by
      apply List.eq_replicate_length.mpr
      intro x hx
      have hlt := Nat.digits_lt_base (by decide : 1 < 2) hx
      have hne : x ≠ 1 := fun he => hmiss (he ▸ hx)
      omega
    rw [allZero, Nat.ofDigits_replicate_zero] at reconstruct
    exact ⟨0, by simpa using reconstruct.symm⟩

lemma one_mem_ternary_digits_of_odd (n : ℕ) (hn : Odd n) : 1 ∈ Nat.digits 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hm⟩ := hn
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) (by omega)]
    by_cases hr : n % 3 = 1
    · exact List.mem_cons.mpr (Or.inl hr.symm)
    · apply List.mem_cons_of_mem
      apply ih (n / 3) (by omega)
      exact ⟨(n / 3) / 2, by omega⟩

lemma ternary_pow_two_residue (k : ℕ) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> rename_i h
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h']

lemma ternary_mersenne_digits {k : ℕ} (hk : 0 < k) :
    Nat.digits 3 (2 ^ k - 1) = (2 ^ k - 1) % 3 :: Nat.digits 3 (2 ^ k / 3) := by
  have hpow : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hr := ternary_pow_two_residue k
  have hdiv : (2 ^ k - 1) / 3 = 2 ^ k / 3 := by
    split at hr <;> omega
  rw [Nat.digits_def' (by decide : 1 < 3) (by omega), hdiv]

lemma ternary_two_from_tail {k : ℕ} (hk : 0 < k) (h : 2 ∈ Nat.digits 3 (2 ^ k / 3)) :
    2 ∈ Nat.digits 3 (2 ^ k - 1) := by
  rw [ternary_mersenne_digits hk]
  exact List.mem_cons_of_mem _ h

lemma ternary_zero_of_even {k : ℕ} (hk : 0 < k) (he : Even k) :
    0 ∈ Nat.digits 3 (2 ^ k - 1) := by
  have hr := ternary_pow_two_residue k
  rw [if_pos (Nat.even_iff.mp he)] at hr
  rw [ternary_mersenne_digits hk]
  exact List.mem_cons.mpr (Or.inl (by omega))

lemma ternary_zero_transfer {k : ℕ} (hk : 0 < k) (h : 0 ∈ Nat.digits 3 (2 ^ k)) :
    0 ∈ Nat.digits 3 (2 ^ k - 1) := by
  have hr := ternary_pow_two_residue k
  have hunit : 0 ≠ 2 ^ k % 3 := by split at hr <;> omega
  rw [Nat.digits_def' (by decide : 1 < 3) (by positivity)] at h
  rw [ternary_mersenne_digits hk]
  exact List.mem_cons_of_mem _ ((List.mem_cons.mp h).resolve_left hunit)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277028.main := by
  intro missingZero missingTwo
  apply (((missingZero.union missingTwo).insert 0).image (fun k : ℕ => 2 ^ k - 1)).subset
  intro n hn
  obtain ⟨k, rfl⟩ := binary_classification (hn 2 (by decide))
  refine ⟨k, ?_, rfl⟩
  by_cases hk : k = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hk)
  apply Set.mem_insert_of_mem
  have hpos : 0 < k := by omega
  have hSix := hn 6 (by decide)
  by_cases htwo : 2 ∈ Nat.digits 3 (2 ^ k / 3)
  · apply Or.inl
    have hOne : 1 ∈ Nat.digits 3 (2 ^ k - 1) := by
      apply one_mem_ternary_digits_of_odd
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ j := by positivity
      exact ⟨2 ^ j - 1, by omega⟩
    have hNoZero : 0 ∉ Nat.digits 3 (2 ^ k - 1) := by
      intro hzero
      apply hn 3 (by decide)
      intro d hd
      interval_cases d
      · exact hzero
      · exact hOne
      · exact ternary_two_from_tail hpos htwo
    refine ⟨?_, fun hz => hNoZero (ternary_zero_transfer hpos hz), hSix⟩
    exact Nat.not_even_iff_odd.mp fun he => hNoZero (ternary_zero_of_even hpos he)
  · exact Or.inr ⟨htwo, hSix⟩

end OMA.R_oeis_a277028_R1
