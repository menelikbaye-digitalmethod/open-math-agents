import OMAStatements.S_oeis_a128760

-- Reduction oeis-a128760.R1 of A128760: Number of ways to write n as the absolute difference of a power of 2 and a power of 3.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Two representations n = |2^i - 3^j| = |2^k - 3^l| give either the same-sign equation
-- 2^i + 3^l = 2^k + 3^j or the mixed-sign equation 2^i + 2^k = 3^j + 3^l. Proved here:
-- * i = 0 (n even, so the whole even family): parity forces k = 0, then j = l.
-- * i = k: then j = l, using 3^j + 3^l mod 8 for i at least 3 and size for i at most 2.
-- * mixed sign with both 2-exponents at least 3: 8 divides the left side but 3^j + 3^l is
--   2, 4 or 6 mod 8. So the smaller 2-exponent is 1 or 2; mod 8 then fixes the parities of
--   j and l (both even for 2 + 2^k, opposite for 4 + 2^k).
-- Left open: the three S-unit equations below have only finitely many solutions.

namespace OMA.R_oeis_a128760_R1

/-- Mixed sign, smaller 2-exponent 1: `2 + 2^k = 3^j + 3^l` (`j`, `l` even) has bounded solutions. -/
def H1 : Prop := ∃ C : ℕ, ∀ k j l : ℕ, 3 ≤ k → j % 2 = 0 → l % 2 = 0 →
    2 + 2 ^ k = 3 ^ j + 3 ^ l → 3 ^ j + 3 ^ l ≤ C

/-- Mixed sign, smaller 2-exponent 2: `4 + 2^k = 3^j + 3^l` (`j` even, `l` odd) has bounded
solutions. -/
def H2 : Prop := ∃ C : ℕ, ∀ k j l : ℕ, 3 ≤ k → j % 2 = 0 → l % 2 = 1 →
    4 + 2 ^ k = 3 ^ j + 3 ^ l → 3 ^ j + 3 ^ l ≤ C

/-- Same sign: `2^k + 3^j = 2^i + 3^l` with `1 ≤ i < k` has bounded solutions. -/
def H3 : Prop := ∃ C : ℕ, ∀ i j k l : ℕ, 1 ≤ i → i < k →
    2 ^ k + 3 ^ j = 2 ^ i + 3 ^ l → 2 ^ k + 3 ^ j ≤ C

lemma pow3_odd (j : ℕ) : 3 ^ j % 2 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma pow3_mod8 (j : ℕ) : (j % 2 = 0 ∧ 3 ^ j % 8 = 1) ∨ (j % 2 = 1 ∧ 3 ^ j % 8 = 3) := by
  induction j with
  | zero => left; norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

lemma pow2_even {i : ℕ} (h : 1 ≤ i) : 2 ^ i % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_one]
  omega

lemma pow2_mod8 {i : ℕ} (h : 3 ≤ i) : 2 ^ i % 8 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
  omega

lemma rep_cases {i j n : ℕ} (h : Int.natAbs ((2 : ℤ) ^ i - 3 ^ j) = n) :
    2 ^ i = 3 ^ j + n ∨ 3 ^ j = 2 ^ i + n := by
  rcases Int.natAbs_eq ((2 : ℤ) ^ i - 3 ^ j) with h1 | h1 <;> rw [h] at h1
  · left
    exact_mod_cast (by linarith : (2 : ℤ) ^ i = 3 ^ j + n)
  · right
    exact_mod_cast (by linarith : (3 : ℤ) ^ j = 2 ^ i + n)

/-- Equal 2-exponents force equal 3-exponents. -/
lemma eq_case {n i j l : ℕ} (hn : 23 < n) (ha : 2 ^ i = 3 ^ j + n ∨ 3 ^ j = 2 ^ i + n)
    (hb : 2 ^ i = 3 ^ l + n ∨ 3 ^ l = 2 ^ i + n) : j = l := by
  have z1 : 0 < 3 ^ j := by positivity
  have z2 : 0 < 3 ^ l := by positivity
  have hjl : 3 ^ j = 3 ^ l := by
    by_cases hi3 : 3 ≤ i
    · have m1 := pow3_mod8 j
      have m2 := pow3_mod8 l
      have := pow2_mod8 hi3
      omega
    · have : 2 ^ i ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at this
      omega
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) hjl

/-- Two representations with different 2-exponents cannot both give a large `n`. -/
lemma lt_case {C1 C2 C3 : ℕ}
    (h1 : ∀ k j l : ℕ, 3 ≤ k → j % 2 = 0 → l % 2 = 0 →
      2 + 2 ^ k = 3 ^ j + 3 ^ l → 3 ^ j + 3 ^ l ≤ C1)
    (h2 : ∀ k j l : ℕ, 3 ≤ k → j % 2 = 0 → l % 2 = 1 →
      4 + 2 ^ k = 3 ^ j + 3 ^ l → 3 ^ j + 3 ^ l ≤ C2)
    (h3 : ∀ i j k l : ℕ, 1 ≤ i → i < k →
      2 ^ k + 3 ^ j = 2 ^ i + 3 ^ l → 2 ^ k + 3 ^ j ≤ C3)
    {n i j k l : ℕ} (hn : 23 < n) (hn1 : C1 < n) (hn2 : C2 < n) (hn3 : C3 < n) (hik : i < k)
    (ha : 2 ^ i = 3 ^ j + n ∨ 3 ^ j = 2 ^ i + n)
    (hb : 2 ^ k = 3 ^ l + n ∨ 3 ^ l = 2 ^ k + n) : False := by
  have z1 : 0 < 3 ^ j := by positivity
  have z2 : 0 < 3 ^ l := by positivity
  have z3 : 0 < 2 ^ i := by positivity
  have hPR : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hik
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have q1 := pow3_odd j
    have q2 := pow3_odd l
    have hR := pow2_even (show 1 ≤ k by omega)
    rw [pow_zero] at ha
    clear hPR h1 h2 h3
    omega
  · by_cases hs : 2 ^ k + 3 ^ j = 2 ^ i + 3 ^ l
    · have := h3 i j k l hi hik hs
      omega
    · by_cases hm : 2 ^ i + 2 ^ k = 3 ^ j + 3 ^ l
      · by_cases hi3 : 3 ≤ i
        · have pj := pow3_mod8 j
          have pl := pow3_mod8 l
          have := pow2_mod8 hi3
          have := pow2_mod8 (show 3 ≤ k by omega)
          omega
        · by_cases hk3 : 3 ≤ k
          · have hk8 := pow2_mod8 hk3
            have pj := pow3_mod8 j
            have pl := pow3_mod8 l
            rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
            · simp only [pow_one] at ha hm
              have := h1 k j l hk3 (by omega) (by omega) hm
              clear pj pl hk8 hPR hb hs
              omega
            · simp only [show (2 : ℕ) ^ 2 = 4 by norm_num] at ha hm
              rcases pj with ⟨pj1, pj2⟩ | ⟨pj1, pj2⟩
              · have := h2 k j l hk3 pj1 (by omega) hm
                clear pj1 pj2 pl hk8 hPR hb hs
                omega
              · have := h2 k l j hk3 (by omega) pj1 (by omega)
                clear pj1 pj2 pl hk8 hPR hb hs
                omega
          · have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at this
            omega
      · omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a128760.main := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩ ⟨C3, h3⟩
  refine ⟨C1 + C2 + C3 + 23, by omega, fun n hn => ?_⟩
  unfold OMA.S_oeis_a128760.a
  by_cases hfin : {t : ℕ × ℕ | Int.natAbs ((2 : ℤ) ^ t.1 - 3 ^ t.2) = n}.Finite
  · have hle : {t : ℕ × ℕ | Int.natAbs ((2 : ℤ) ^ t.1 - 3 ^ t.2) = n}.ncard ≤ 1 := by
      rw [Set.ncard_le_one hfin]
      rintro ⟨i, j⟩ ha ⟨k, l⟩ hb
      have ha' := rep_cases (i := i) (j := j) (n := n) ha
      have hb' := rep_cases (i := k) (j := l) (n := n) hb
      rcases lt_trichotomy i k with hik | rfl | hik
      · exact (lt_case h1 h2 h3 (by omega) (by omega) (by omega) (by omega) hik ha' hb').elim
      · rw [eq_case (by omega) ha' hb']
      · exact (lt_case h1 h2 h3 (by omega) (by omega) (by omega) (by omega) hik hb' ha').elim
    omega
  · rw [Set.Infinite.ncard hfin]
    omega

end OMA.R_oeis_a128760_R1
