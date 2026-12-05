import OMAReductions.R_oeis_a293660_R1

-- Step oeis-a293660.R1.H1: hypothesis H1 of reduction oeis-a293660.R1

/-! Base-7 digits of 13143449029 are not all equal; each of the 12 rotations (13143449029, 9786942547, 9307441621, 5284288003, 2732225029, 4344971347, 6552690421, 8845405603, 13127589829, 9784676947, 7329791221, 8956420003) is prime by a kernel-checked trial division below sqrt. -/

/-- No divisor of n in the interval from a to a + 2 ^ k (exclusive); binary splitting keeps recursion shallow. -/
def OMA.noDivIn (n : ℕ) : ℕ → ℕ → Bool
  | a, 0 => !Nat.beq (n % a) 0
  | a, k + 1 => OMA.noDivIn n a k && OMA.noDivIn n (a + 2 ^ k) k

theorem OMA.noDivIn_spec (n k : ℕ) : ∀ a, OMA.noDivIn n a k = true →
    ∀ d, a ≤ d → d < a + 2 ^ k → ¬ d ∣ n := by
  induction k with
  | zero =>
    intro a h d h1 h2 hd
    have hda : d = a := by simp at h2; omega
    subst hda
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    simp only [OMA.noDivIn, hd] at h
    exact absurd h (by decide)
  | succ k ih =>
    intro a h d h1 h2
    simp only [OMA.noDivIn, Bool.and_eq_true] at h
    have e2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    rcases Nat.lt_or_ge d (a + 2 ^ k) with h3 | h3
    · exact ih a h.1 d h1 h3
    · exact ih (a + 2 ^ k) h.2 d h3 (by omega)

theorem OMA.prime_of_noDivIn (n k : ℕ) (h2 : 2 ≤ n) (hk : n < (2 + 2 ^ k) ^ 2)
    (h : OMA.noDivIn n 2 k = true) : n.Prime := by
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega) hn
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hlt : n.minFac < 2 + 2 ^ k := by
    by_contra hc
    have h4 := Nat.pow_le_pow_left (not_lt.mp hc) 2
    exact (lt_irrefl n) (lt_of_lt_of_le hk (h4.trans hm))
  exact OMA.noDivIn_spec n k 2 h n.minFac hp.two_le hlt (Nat.minFac_dvd n)

set_option maxHeartbeats 4000000 in

theorem OMA.solution : OMA.R_oeis_a293660_R1.H1 := by
  have hd : Nat.digits 7 13143449029 = [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] := by
    have e : (13143449029 : ℕ) = Nat.ofDigits 7 [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] := by norm_num [Nat.ofDigits]
    rw [e, Nat.digits_ofDigits 7 (by norm_num)]
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    · intro _
      simp
  show OMA.S_oeis_a293660.IsCircularPrime 13143449029 ∧ ¬ OMA.S_oeis_a293660.HasEqualDigits 13143449029
  unfold OMA.S_oeis_a293660.IsCircularPrime OMA.S_oeis_a293660.HasEqualDigits
  rw [hd]
  refine ⟨fun k => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, hk⟩ : ∃ r, r < 12 ∧ [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6].rotate k = [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6].rotate r :=
      ⟨k % 12, Nat.mod_lt _ (by norm_num), (List.rotate_mod _ _).symm⟩
    rw [hk]
    interval_cases r
    · show (Nat.ofDigits 7 [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6]).Prime
      rw [show Nat.ofDigits 7 [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] = 13143449029 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6, 4]).Prime
      rw [show Nat.ofDigits 7 [4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6, 4] = 9786942547 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [2, 1, 2, 3, 4, 6, 4, 3, 4, 6, 4, 4]).Prime
      rw [show Nat.ofDigits 7 [2, 1, 2, 3, 4, 6, 4, 3, 4, 6, 4, 4] = 9307441621 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [1, 2, 3, 4, 6, 4, 3, 4, 6, 4, 4, 2]).Prime
      rw [show Nat.ofDigits 7 [1, 2, 3, 4, 6, 4, 3, 4, 6, 4, 4, 2] = 5284288003 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [2, 3, 4, 6, 4, 3, 4, 6, 4, 4, 2, 1]).Prime
      rw [show Nat.ofDigits 7 [2, 3, 4, 6, 4, 3, 4, 6, 4, 4, 2, 1] = 2732225029 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [3, 4, 6, 4, 3, 4, 6, 4, 4, 2, 1, 2]).Prime
      rw [show Nat.ofDigits 7 [3, 4, 6, 4, 3, 4, 6, 4, 4, 2, 1, 2] = 4344971347 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [4, 6, 4, 3, 4, 6, 4, 4, 2, 1, 2, 3]).Prime
      rw [show Nat.ofDigits 7 [4, 6, 4, 3, 4, 6, 4, 4, 2, 1, 2, 3] = 6552690421 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [6, 4, 3, 4, 6, 4, 4, 2, 1, 2, 3, 4]).Prime
      rw [show Nat.ofDigits 7 [6, 4, 3, 4, 6, 4, 4, 2, 1, 2, 3, 4] = 8845405603 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [4, 3, 4, 6, 4, 4, 2, 1, 2, 3, 4, 6]).Prime
      rw [show Nat.ofDigits 7 [4, 3, 4, 6, 4, 4, 2, 1, 2, 3, 4, 6] = 13127589829 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [3, 4, 6, 4, 4, 2, 1, 2, 3, 4, 6, 4]).Prime
      rw [show Nat.ofDigits 7 [3, 4, 6, 4, 4, 2, 1, 2, 3, 4, 6, 4] = 9784676947 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [4, 6, 4, 4, 2, 1, 2, 3, 4, 6, 4, 3]).Prime
      rw [show Nat.ofDigits 7 [4, 6, 4, 4, 2, 1, 2, 3, 4, 6, 4, 3] = 7329791221 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
    · show (Nat.ofDigits 7 [6, 4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4]).Prime
      rw [show Nat.ofDigits 7 [6, 4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4] = 8956420003 by norm_num [Nat.ofDigits]]
      exact OMA.prime_of_noDivIn _ 17 (by norm_num) (by norm_num) (by decide +kernel)
  · exact absurd (h 4 (by simp) 2 (by simp)) (by norm_num)
