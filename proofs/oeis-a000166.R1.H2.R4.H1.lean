import OMAReductions.R_oeis_a000166_R1_H2_R4

/-!
# Step `R1.H2.R4.H1`: the rivet battery

For an even `n` with `D n = a^2` and an odd `r`, the signed period of the derangement
numbers gives `D n = -D r` modulo `n - r`.  Hence `-D r` is a square modulo every divisor
`d` of `n - r`, so the Jacobi symbol `(-D r | d)` is `0` or `1`, never `-1`.  The cases
`r = 3, 5, 7` are the three residue tests of the structural step: `-D 3 = -2`,
`-D 5 = -44 = -4 * 11` and `-D 7 = -1854 = -2 * 3^2 * 103`.

Only the definition of the derangement numbers and the signed period from reduction
`R1` are used.
-/

namespace Rivet

open NumberTheorySymbols

/-- The Jacobi symbol of a square is `0` or `1`, never `-1`. -/
theorem jacobi_sq_ne_neg_one (x : ℤ) (d : ℕ) : jacobiSym (x ^ 2) d ≠ -1 := by
  rw [sq, jacobiSym.mul_left]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rcases eq_or_ne (x.gcd (d : ℤ)) 1 with hg | hg
    · rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> rw [h] <;> decide
    · have hz : jacobiSym x d = 0 := jacobiSym.eq_zero_iff.mpr ⟨hd0, hg⟩
      rw [hz]
      decide

/-- `-D r` is a square modulo every divisor of `n - r`. -/
theorem rivet {n a r d : ℕ} (hn : 10000 < n) (he : Even n) (hr : Odd r) (hrn : 2 * r < n)
    (heq : numDerangements n = a ^ 2) (hd : d ∣ n - r) :
    jacobiSym (-(numDerangements r : ℤ)) d ≠ -1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  have hper : ((numDerangements n : ℤ)) ≡ (-(numDerangements r : ℤ)) [ZMOD ((n - r : ℕ) : ℤ)] := by
    have h := A000166.signed_mod_reduce (n - r) n
    have hm : n % (n - r) = r := by
      have hn' : n = r + (n - r) * 1 := by omega
      nth_rewrite 1 [hn']
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm] at h
    rwa [he.neg_one_pow, hr.neg_one_pow, one_mul, neg_one_mul] at h
  have hcast : ((numDerangements n : ℤ)) = (a : ℤ) ^ 2 := by
    rw [heq]
    push_cast
    ring
  rw [hcast] at hper
  obtain ⟨k, hk⟩ := hd
  have hdvd : (d : ℤ) ∣ ((n - r : ℕ) : ℤ) := by
    refine ⟨(k : ℤ), ?_⟩
    rw [hk]
    push_cast
    ring
  have hmod : (a : ℤ) ^ 2 % (d : ℤ) = (-(numDerangements r : ℤ)) % (d : ℤ) :=
    Int.ModEq.of_dvd hdvd hper
  have hjd : jacobiSym ((a : ℤ) ^ 2) d = jacobiSym (-(numDerangements r : ℤ)) d := by
    apply jacobiSym.mod_left'
    simpa using hmod
  rw [← hjd]
  exact jacobi_sq_ne_neg_one (a : ℤ) d

end Rivet

theorem OMA.solution : OMA.R_oeis_a000166_R1_H2_R4.H1 := by
  intro n a hn he heq r hr hrn d hd
  exact Rivet.rivet hn he hr hrn heq hd
