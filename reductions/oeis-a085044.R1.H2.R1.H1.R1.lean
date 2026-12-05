import OMAReductions.R_oeis_a085044_R1_H2_R1

/-!
# Multiplicative witnesses for OEIS A085044

Credit: @PIPA12344

For numbers congruent to 4 modulo 8, a single factor of 3 allows four
witnesses from n = 12m. They rule out every counterexample missing one of
19, 23, 241, 509. Independently, when 5 and 29 both occur to exponent one,
n = 580m supplies another witness if 131 does not divide n.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H1_R1

private lemma tauFactor (p e r : ℕ) (hp : p.Prime) (hc : (p ^ e).Coprime r) :
    (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
  rw [hc.card_divisors_mul, OMA.R_oeis_a085044_R1_H2_R1.tpp p e hp]

/-- A common power of r contains each of the three seed numbers as a divisor. -/
private lemma scale {d b r m : ℕ} (hr : r.Coprime m) (hm : 0 < m) (hb : 0 < b)
    (hd : d ∣ r ^ 12) (hk : b ∣ r ^ 12) (hs : d + b ∣ r ^ 12)
    (counts : d.divisors.card + b.divisors.card = (d + b).divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (d * m).divisors.card + k.divisors.card = (d * m + k).divisors.card := by
  have h := hr.pow_left 12
  exact ⟨b * m, Nat.mul_pos hb hm, OMA.R_oeis_a085044_R1.lift d b m
    (Nat.Coprime.of_dvd_left hd h) (Nat.Coprime.of_dvd_left hk h)
    (Nat.Coprime.of_dvd_left hs h) counts⟩

private lemma witness23 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h23 : Nat.Coprime 23 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hr : Nat.Coprime (2 * 3 * 23) m :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h3) h23
  apply scale (b := 276) hr hm (by decide) (by decide) (by decide) (by decide)
  have counts : ((2 ^ 2 * (3 ^ 1) : ℕ).divisors.card + (2 ^ 2 * (3 ^ 1 * (23 ^ 1)) : ℕ).divisors.card) =
      (2 ^ 5 * (3 ^ 2) : ℕ).divisors.card := by
    simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using counts

private lemma witness241 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h241 : Nat.Coprime 241 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hr : Nat.Coprime (2 * 3 * 241) m :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h3) h241
  apply scale (b := 1446) hr hm (by decide) (by decide) (by decide) (by decide)
  have counts : ((2 ^ 2 * (3 ^ 1) : ℕ).divisors.card + (2 ^ 1 * (3 ^ 1 * (241 ^ 1)) : ℕ).divisors.card) =
      (2 ^ 1 * (3 ^ 6) : ℕ).divisors.card := by
    simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using counts

private lemma witness509 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h509 : Nat.Coprime 509 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hr : Nat.Coprime (2 * 3 * 509) m :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h3) h509
  apply scale (b := 2036) hr hm (by decide) (by decide) (by decide) (by decide)
  have counts : ((2 ^ 2 * (3 ^ 1) : ℕ).divisors.card + (2 ^ 2 * (509 ^ 1) : ℕ).divisors.card) =
      (2 ^ 11 : ℕ).divisors.card := by
    simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using counts

private lemma witness19 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h19 : Nat.Coprime 19 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hr : Nat.Coprime (2 * 3 * 19) m :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h3) h19
  apply scale (b := 6144) hr hm (by decide) (by decide) (by decide) (by decide)
  have counts : ((2 ^ 2 * (3 ^ 1) : ℕ).divisors.card + (2 ^ 11 * (3 ^ 1) : ℕ).divisors.card) =
      (2 ^ 2 * (3 ^ 4 * (19 ^ 1)) : ℕ).divisors.card := by
    simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using counts

private lemma witness131 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h5 : Nat.Coprime 5 m) (h29 : Nat.Coprime 29 m) (h131 : Nat.Coprime 131 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (580 * m).divisors.card + k.divisors.card = (580 * m + k).divisors.card := by
  have hr : Nat.Coprime (2 * 5 * 29 * 131) m :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h5) h29) h131
  apply scale (b := 2620) hr hm (by decide) (by decide) (by decide) (by decide)
  have counts : ((2 ^ 2 * (5 ^ 1 * (29 ^ 1)) : ℕ).divisors.card + (2 ^ 2 * (5 ^ 1 * (131 ^ 1)) : ℕ).divisors.card) =
      (2 ^ 7 * (5 ^ 2) : ℕ).divisors.card := by
    simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using counts

/-- The branch where 9 divides n, after using the witness for n = 580m. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → 5 ∣ n → 29 ∣ n →
    (25 ∣ n ∨ 841 ∣ n ∨ 131 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- At exponent one for 3 the four additional primes must all divide n. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → ¬9 ∣ n → 5 ∣ n → 29 ∣ n →
    19 ∣ n → 23 ∣ n → 241 ∣ n → 509 ∣ n → (25 ∣ n ∨ 841 ∣ n ∨ 131 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1_H2_R1.H1 := by
  intro large sparse n h8 h3 h5 h29
  have h4 : 4 ∣ n := by omega
  by_cases exceptional : 25 ∣ n ∨ 841 ∣ n ∨ 131 ∣ n
  · by_cases h9 : 9 ∣ n
    · exact large n h8 h9 h5 h29 exceptional
    have h12 : 12 ∣ n := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4 h3
    obtain ⟨m, rfl⟩ := h12
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h8)
    have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      have e : 12 * (2 * a) = 8 * (3 * a) := by ring
      simp [e] at h8)
    have c3 : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      exact h9 ⟨4 * a, by ring⟩)
    have cop {p : ℕ} (hp : p.Prime) (hh : ¬p ∣ 12 * m) : p.Coprime m :=
      hp.coprime_iff_not_dvd.mpr fun e => hh (e.trans (dvd_mul_left m 12))
    by_cases h19 : 19 ∣ 12 * m
    · by_cases h23 : 23 ∣ 12 * m
      · by_cases h241 : 241 ∣ 12 * m
        · by_cases h509 : 509 ∣ 12 * m
          · exact sparse _ h8 h3 h9 h5 h29 h19 h23 h241 h509 exceptional
          · exact witness509 m hm c2 c3 (cop (by norm_num) h509)
        · exact witness241 m hm c2 c3 (cop (by norm_num) h241)
      · exact witness23 m hm c2 c3 (cop (by norm_num) h23)
    · exact witness19 m hm c2 c3 (cop (by norm_num) h19)
  · have h20 : 20 ∣ n := (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd h4 h5
    have h580 : 580 ∣ n := (show Nat.Coprime 20 29 by decide).mul_dvd_of_dvd_of_dvd h20 h29
    obtain ⟨m, rfl⟩ := h580
    have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      have e : 580 * (2 * a) = 8 * (145 * a) := by ring
      simp [e] at h8)
    have c5 : Nat.Coprime 5 m := Nat.prime_five.coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      exact exceptional (Or.inl ⟨116 * a, by ring⟩))
    have c29 : Nat.Coprime 29 m := (show Nat.Prime 29 by norm_num).coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      exact exceptional (Or.inr (Or.inl ⟨20 * a, by ring⟩)))
    have c131 : Nat.Coprime 131 m := (show Nat.Prime 131 by norm_num).coprime_iff_not_dvd.mpr
      fun h => exceptional (Or.inr (Or.inr (h.trans (dvd_mul_left m 580))))
    exact witness131 m (Nat.pos_of_ne_zero (by rintro rfl; norm_num at h8)) c2 c5 c29 c131

end OMA.R_oeis_a085044_R1_H2_R1_H1_R1
