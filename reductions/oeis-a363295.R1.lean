import OMAStatements.S_oeis_a363295

-- Reduction oeis-a363295.R1 of A363295: Numbers k such that k and k+20 are consecutive unitary weird numbers (A064114).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Target: every unitary weird number n satisfies n % 20 = 10, i.e. n % 4 = 2 and 5 divides n.
-- Proved here:
-- * n = 0 is not unitary weird (its unitary divisor sum is 0).
-- * Lifting lemma: if u is a unitary divisor of n (u divides n, gcd(u, n/u) = 1) and u is a sum
--   of distinct proper unitary divisors of u, then multiplying that sum by n/u writes n as a sum
--   of distinct proper unitary divisors of n, so n is not unitary weird.
-- * Applied to twelve such u (each with an explicit subset checked by decide), all of them
--   primitive unitary pseudoperfect numbers outside the class 10 mod 20:
--   u = 6 = 1 + 2 + 3 (so 2 and 3 each dividing n exactly once rules n out), 60 (unitary
--   perfect), 840, 924, 1092, 1428, 1596 (multiples of 4), and 1386, 1638, 2002, 2142, 2394
--   (2 mod 4, prime to 5). Each u rules out the infinite family of all n having u as a
--   unitary divisor.
-- Left open: odd n (H1; no odd unitary weird number is known), n divisible by 4 with none of
-- the listed u as a unitary divisor (H2), and n = 2 mod 4 with 5 not dividing n and none of the
-- listed u as a unitary divisor (H3).

namespace OMA.R_oeis_a363295_R1

/-- No odd number is unitary weird. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ¬ OMA.S_oeis_a363295.IsUnitaryWeird n

/-- No multiple of 4 is unitary weird, when none of 60, 840, 924, 1092, 1428, 1596 is a
unitary divisor (the other case is proved). -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 0 →
    ¬ (∃ u ∈ ({60, 840, 924, 1092, 1428, 1596} : Finset ℕ), u ∣ n ∧ Nat.Coprime u (n / u)) →
    ¬ OMA.S_oeis_a363295.IsUnitaryWeird n

/-- No n = 2 mod 4 with 5 not dividing n is unitary weird, when none of 6, 1386, 1638, 2002,
2142, 2394 is a unitary divisor (the other case is proved). -/
def H3 : Prop :=
  ∀ n : ℕ, n % 4 = 2 → ¬ 5 ∣ n →
    ¬ (∃ u ∈ ({6, 1386, 1638, 2002, 2142, 2394} : Finset ℕ), u ∣ n ∧ Nat.Coprime u (n / u)) →
    ¬ OMA.S_oeis_a363295.IsUnitaryWeird n

lemma lift (n u : ℕ) (hn : 0 < n) (hu : u ∣ n) (hc : Nat.Coprime u (n / u))
    (T : Finset ℕ) (hT : ∀ d ∈ T, d ∣ u ∧ Nat.Coprime d (u / d) ∧ d < u)
    (hs : ∑ d ∈ T, d = u) :
    ∃ s ⊆ (OMA.S_oeis_a363295.unitaryDivisors n).filter (· < n), ∑ d ∈ s, d = n := by
  obtain ⟨m, rfl⟩ := hu
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hnu : u * m / u = m := Nat.mul_div_cancel_left m hu0
  rw [hnu] at hc
  refine ⟨T.image (fun d => d * m), ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdu, hcop, hlt⟩ := hT d hd
    obtain ⟨e, he⟩ := hdu
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    have hq : d * e * m / (d * m) = e := by
      rw [show d * e * m = d * m * e by ring]
      exact Nat.mul_div_cancel_left e (Nat.mul_pos hd0 hm0)
    have hue : d * e / d = e := Nat.mul_div_cancel_left e hd0
    subst he
    rw [hue] at hcop
    have hem : Nat.Coprime e m := Nat.Coprime.coprime_dvd_left ⟨d, by ring⟩ hc
    unfold OMA.S_oeis_a363295.unitaryDivisors
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨e, by ring⟩, (Nat.mul_pos hu0 hm0).ne'⟩, ?_⟩, ?_⟩
    · rw [hq]
      exact Nat.Coprime.mul_left hcop hem.symm
    · show d * m < d * e * m
      nlinarith
  · rw [Finset.sum_image]
    · rw [← Finset.sum_mul, hs]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right hm0 h

lemma notweird (n u : ℕ) (hn : 0 < n) (hu : u ∣ n) (hc : Nat.Coprime u (n / u))
    (T : Finset ℕ) (hT : ∀ d ∈ T, d ∣ u ∧ Nat.Coprime d (u / d) ∧ d < u)
    (hs : ∑ d ∈ T, d = u) : ¬ OMA.S_oeis_a363295.IsUnitaryWeird n :=
  fun h => h.2 (lift n u hn hu hc T hT hs)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a363295.main := by
  intro h1 h2 h3 n hw
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      subst h
      have h0 := hw.1
      simp [OMA.S_oeis_a363295.unitaryDivisors] at h0
    · exact h
  rcases (by omega : n % 2 = 1 ∨ n % 4 = 0 ∨ n % 4 = 2) with h | h | h
  · exact absurd hw (h1 n h)
  · by_cases hx : ∃ u ∈ ({60, 840, 924, 1092, 1428, 1596} : Finset ℕ),
        u ∣ n ∧ Nat.Coprime u (n / u)
    · obtain ⟨u, hu, hd, hc⟩ := hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hw (notweird n _ hn hd hc {1, 3, 4, 5, 12, 15, 20}
          (by decide) (by decide))
      · exact absurd hw (notweird n _ hn hd hc {15, 21, 35, 40, 56, 105, 120, 168, 280}
          (by decide) (by decide))
      · exact absurd hw (notweird n _ hn hd hc {4, 11, 33, 44, 77, 84, 132, 231, 308}
          (by decide) (by decide))
      · exact absurd hw (notweird n _ hn hd hc {12, 21, 39, 52, 84, 91, 156, 273, 364}
          (by decide) (by decide))
      · exact absurd hw (notweird n _ hn hd hc
          {3, 17, 21, 28, 51, 68, 84, 119, 204, 357, 476} (by decide) (by decide))
      · exact absurd hw (notweird n _ hn hd hc
          {7, 12, 19, 21, 28, 57, 76, 84, 133, 228, 399, 532} (by decide) (by decide))
    · exact absurd hw (h2 n h hx)
  · by_cases h5 : 5 ∣ n
    · omega
    · by_cases hx : ∃ u ∈ ({6, 1386, 1638, 2002, 2142, 2394} : Finset ℕ),
          u ∣ n ∧ Nat.Coprime u (n / u)
      · obtain ⟨u, hu, hd, hc⟩ := hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw (notweird n _ hn hd hc {1, 2, 3} (by decide) (by decide))
        · exact absurd hw (notweird n _ hn hd hc {7, 14, 18, 77, 99, 126, 154, 198, 693}
            (by decide) (by decide))
        · exact absurd hw (notweird n _ hn hd hc
            {7, 9, 13, 14, 26, 91, 117, 126, 182, 234, 819} (by decide) (by decide))
        · exact absurd hw (notweird n _ hn hd hc
            {7, 13, 22, 26, 77, 91, 143, 154, 182, 286, 1001} (by decide) (by decide))
        · exact absurd hw (notweird n _ hn hd hc
            {14, 18, 34, 63, 119, 126, 153, 238, 306, 1071} (by decide) (by decide))
        · exact absurd hw (notweird n _ hn hd hc
            {7, 14, 18, 19, 38, 63, 126, 133, 171, 266, 342, 1197} (by decide) (by decide))
      · exact absurd hw (h3 n h h5 hx)

end OMA.R_oeis_a363295_R1
