import OMAStatements.S_oeis_a389862

/-!
Put `β = b + 1` and `x = β t + s`.  With `s³ - sopfr b = β c`,
`x³ = β (β² t³ + 3 s β t² + 3 s² t + c) + sopfr b`, so whenever the cubic takes a prime value `p`
at `t` we get `b p + sopfr (b p) = β p + sopfr b = x³` (the prime factors of `b p` are those of `b`
and `p`).  A rational root `t₀` of the cubic would give a rational, hence integral, cube root
`β t₀ + s` of `sopfr b`, which is excluded; so the Bunyakovsky hypothesis applies and gives prime
values at arbitrarily large `t`, and `x³ ≥ x` makes `p` as large as wanted.
-/

open OMA.S_oeis_a389862

theorem OMA.solution : type_of% @OMA.S_oeis_a389862.main := by
  intro hB b s c hb hcube hsc hfix M
  have hroot : ∀ x : ℚ, cubic ((((b : ℤ) + 1) ^ 2 : ℤ) : ℚ) ((3 * s * ((b : ℤ) + 1) : ℤ) : ℚ)
      ((3 * s ^ 2 : ℤ) : ℚ) (c : ℚ) x ≠ 0 := by
    intro x hx
    have h2 : ((s ^ 3 - (sopfr b : ℤ) : ℤ) : ℚ) = ((((b : ℤ) + 1) * c : ℤ) : ℚ) := by rw [hsc]
    push_cast at h2
    simp only [cubic] at hx
    push_cast at hx
    have h1 : (((b : ℚ) + 1) * x + s) ^ 3 = ((sopfr b : ℤ) : ℚ) := by
      push_cast
      linear_combination ((b : ℚ) + 1) * hx + h2
    have h3 : IsIntegral ℤ (((b : ℚ) + 1) * x + s) :=
      IsIntegral.of_pow (n := 3) (by norm_num) (by rw [h1]; exact isIntegral_algebraMap)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
    apply hcube z
    have h4 : ((z ^ 3 : ℤ) : ℚ) = ((sopfr b : ℤ) : ℚ) := by
      rw [← h1, ← hz]
      simp
    exact_mod_cast h4
  obtain ⟨t, p, ht, hp, hval⟩ :=
    hB _ _ _ _ (by positivity) hroot hfix (s.natAbs + M + sopfr b + 1)
  simp only [cubic] at hval
  have hs : sopfr (b * p) = sopfr b + p := by
    unfold sopfr
    rw [(Nat.perm_primeFactorsList_mul hb.ne' hp.ne_zero).sum_eq, List.sum_append,
      Nat.primeFactorsList_prime hp]
    simp
  have hx3 : ((b : ℤ) + 1) * p + sopfr b = (((b : ℤ) + 1) * t + s) ^ 3 := by
    linear_combination (-((b : ℤ) + 1)) * hval - hsc
  refine ⟨p, ?_, hp, ((b : ℤ) + 1) * t + s, ?_⟩
  · have h5 : (s.natAbs : ℤ) = |s| := Int.natCast_natAbs s
    have h6 : -|s| ≤ s := neg_abs_le s
    have h7 : |s| + M + sopfr b + 1 ≤ (t : ℤ) := by
      rw [← h5]
      exact_mod_cast ht
    have hb0 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have h8 : ((b : ℤ) + 1) * (M + sopfr b + 1) ≤ ((b : ℤ) + 1) * t + s := by
      nlinarith [mul_le_mul_of_nonneg_left h7 (by omega : (0 : ℤ) ≤ (b : ℤ) + 1), abs_nonneg s,
        mul_nonneg (by omega : (0 : ℤ) ≤ (b : ℤ)) (abs_nonneg s)]
    have h9 : (1 : ℤ) ≤ ((b : ℤ) + 1) * t + s := by
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (b : ℤ)) (by positivity : (0 : ℤ) ≤ (M : ℤ) + sopfr b + 1),
        Int.natCast_nonneg M, Int.natCast_nonneg (sopfr b)]
    have h10 : ((b : ℤ) + 1) * t + s ≤ (((b : ℤ) + 1) * t + s) ^ 3 := le_self_pow₀ h9 (by norm_num)
    have h11 : (M : ℤ) ≤ p := by
      by_contra hlt
      have h12 : (p : ℤ) + 1 ≤ M := by omega
      nlinarith [mul_le_mul_of_nonneg_left h12 (by omega : (0 : ℤ) ≤ (b : ℤ) + 1),
        mul_nonneg (by omega : (0 : ℤ) ≤ (b : ℤ)) (Int.natCast_nonneg (sopfr b)),
        Int.natCast_nonneg (sopfr b)]
    exact_mod_cast h11
  · rw [hs]
    push_cast
    linear_combination hx3
