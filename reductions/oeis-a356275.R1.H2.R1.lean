import OMAReductions.R_oeis_a356275_R1

/-!
# A seventh-power bound for the large-denominator case of OEIS A356275

If the valuation inequalities hold, let d be the smallest exponent for which b divides
(3a + 1)^d. Cross-divisibility forces a^(d - 1) to divide 3b + 1. The complementary
factor (3a + 1)^d / b rules out every d from two through seven. Consequently any
remaining pair is determined by a and the positive cofactor (3b + 1) / a^7.
-/

namespace OMA.R_oeis_a356275_R1_H2_R1

private theorem linearTerm (a n : ℕ) :
    ∃ u : ℕ, (3 * a + 1)^n = 1 + 3 * n * a + a^2 * u := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨9 * n + (3 * a + 1) * u, ?_⟩
    rw [pow_succ, hu]
    ring

/-- The second power already forces a bounded cofactor. -/
private theorem excludeSquare {a b : ℕ} (ha : 10000 < a) (hab : a < b)
    (haD : a ∣ 3 * b + 1) (hbA : b ∣ (3 * a + 1)^2) : False := by
  obtain ⟨c, hc⟩ := hbA
  have hcD : a ∣ (c + 3) + a * (27 * a + 18) := by
    have e : (c + 3) + a * (27 * a + 18) = (3 * b + 1) * c := by
      nlinarith only [hc]
    rw [e]
    exact dvd_mul_of_dvd_left haD c
  obtain ⟨t, ht⟩ := (Nat.dvd_add_iff_left (dvd_mul_right a _)).mpr hcD
  have hsize : a * c ≤ (3 * a + 1)^2 := hc ▸ Nat.mul_le_mul_right c hab.le
  have hsmall : c + 3 < 10 * a := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left a hn, Nat.mul_le_mul_left a (show 10 ≤ a by omega)]
  have ht₉ : t ≤ 9 := by
    by_contra! hn
    have := Nat.mul_le_mul_left a hn
    omega
  have ht₁ : 0 < t := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ht
  have hid : t * (3 * a + 1) = (t + 9) + 3 * c := by nlinarith only [ht]
  have hd : c ∣ (t * (3 * a + 1))^2 := by
    rw [mul_pow, hc]
    exact dvd_mul_of_dvd_right (dvd_mul_left c b) _
  have hex : (t * (3 * a + 1))^2 = (t + 9)^2 + c * (9 * c + 6 * (t + 9)) := by
    rw [hid]
    ring
  rw [hex] at hd
  have hbound := Nat.le_of_dvd (show 0 < (t + 9)^2 by positivity)
    ((Nat.dvd_add_iff_left (dvd_mul_right c _)).mpr hd)
  have h324 : (t + 9)^2 ≤ 18^2 := Nat.pow_le_pow_left (by omega) _
  have := Nat.mul_le_mul_left a ht₁
  omega

/-- If the first successful power is at most seven, its complementary factor is small. -/
private theorem cofactorSmall {a b c j : ℕ} (ha : 10000 < a) (hj : 2 ≤ j) (hj' : j ≤ 6)
    (hD : a^j ≤ 3 * b + 1) (hc : (3 * a + 1)^(j+1) = b * c) : c < 9200 * a := by
  by_contra! hlarge
  have hkey : 9200 * a * a^j ≤ 3 * (3 * a + 1)^(j+1) + 9200 * a := by
    nlinarith only [Nat.mul_le_mul_left (9200 * a) hD, Nat.mul_le_mul_left b hlarge, hc]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 10001 ≤ a by omega)
  rw [hu] at hkey
  interval_cases j <;> ring_nf at hkey <;> omega

private theorem excludeMiddle {a b j : ℕ} (ha : 10000 < a) (hj : 2 ≤ j) (hj' : j ≤ 6)
    (haD : a^j ∣ 3 * b + 1) (hbA : b ∣ (3 * a + 1)^(j+1)) : False := by
  obtain ⟨c, hc⟩ := hbA
  have hsmall := cofactorSmall ha hj hj' (Nat.le_of_dvd (by positivity) haD) hc
  have h₂ : a^2 ∣ 3 * b + 1 := (pow_dvd_pow a hj).trans haD
  obtain ⟨u, hu⟩ := linearTerm a (j+1)
  have e : c + 3 + 9 * (j+1) * a + a^2 * (3 * u) = (3 * b + 1) * c := by
    nlinarith only [hc, hu]
  have hd : a^2 ∣ c + 3 + 9 * (j+1) * a :=
    (Nat.dvd_add_iff_left (dvd_mul_right (a^2) (3*u))).mpr (e ▸ dvd_mul_of_dvd_left h₂ c)
  have hge := Nat.le_of_dvd (by positivity) hd
  have hja := Nat.mul_le_mul_right a (show 9 * (j+1) ≤ 63 by omega)
  nlinarith [Nat.mul_le_mul_left a (show 10000 ≤ a by omega)]

/-- Outside the first-divisor case above 10,000, the larger denominator cannot divide the
seventh power of the smaller numerator, and its numerator is divisible by the seventh
power of the smaller denominator. -/
theorem seventhPower {a b m k : ℕ} (ha : 10000 < a) (hab : a < b)
    (hk : 0 < k) (hn : ¬ b ∣ 3 * a + 1)
    (hi : ∃ z : ℤ, ((3 : ℚ) + 1/a)^m * (3 + 1/b)^k = z) :
    ¬ b ∣ (3 * a + 1)^7 ∧ a^7 ∣ 3 * b + 1 := by
  obtain ⟨h₁, h₂⟩ := (Sigg.cross a b m k (by omega) (by omega)).mp hi
  have existsPow : ∃ n : ℕ, b ∣ (3 * a + 1)^n :=
    ⟨m, (dvd_pow_self b hk.ne').trans h₂⟩
  let d := Nat.find existsPow
  have hdb : b ∣ (3 * a + 1)^d := Nat.find_spec existsPow
  have hleast {n : ℕ} (hlt : n < d) : ¬ b ∣ (3 * a + 1)^n := Nat.find_min existsPow hlt
  have hd₂ : 2 ≤ d := by
    by_contra! h
    interval_cases d
    · simp at hdb
      omega
    · exact hn (by simpa using hdb)
  obtain ⟨j, hjd⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hprev : ¬ b ∣ (3 * a + 1)^j := hleast (by omega)
  have he : j * k ≤ m := by
    by_contra! h
    apply hprev
    apply (Nat.pow_dvd_pow_iff hk.ne').mp
    rw [← pow_mul]
    exact h₂.trans (pow_dvd_pow _ h.le)
  have hja : a^j ∣ 3 * b + 1 := by
    apply (Nat.pow_dvd_pow_iff hk.ne').mp
    rw [← pow_mul]
    exact (pow_dvd_pow a he).trans h₁
  have hnext : b ∣ (3 * a + 1)^(j+1) := by simpa [hjd] using hdb
  have hj₇ : 7 ≤ j := by
    by_contra! h
    by_cases hj : j = 1
    · subst j
      exact excludeSquare ha hab (by simpa using hja) hnext
    · exact excludeMiddle ha (by omega) (by omega) hja hnext
  exact ⟨hleast (by omega), (pow_dvd_pow a hj₇).trans hja⟩

/-- The valuation condition in the merged H2 target forces these same divisibilities. -/
theorem remainingCase {a b : ℕ} (ha : 10000 < a) (hab : a < b) (hn : ¬ b ∣ 3 * a + 1)
    (hv : ∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3 * b + 1).factorization p * (3 * a + 1).factorization q) :
    ¬ b ∣ (3 * a + 1)^7 ∧ a^7 ∣ 3 * b + 1 := by
  obtain ⟨m, k, _, hk, hi⟩ := (Sigg.criterion (by omega) (by omega)).mp hv
  exact seventhPower ha hab hk hn hi

/-- At the smallest positive cofactor, the smaller denominator determines the pair. -/
def H1 : Prop := ∀ a : ℕ, 10000 < a →
    let b := (a^7 - 1) / 3
    3 * b + 1 = a^7 → a.Coprime b → a.Coprime 3 → b.Coprime 3 →
    ¬(a.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ) ∧
      b.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ)) →
    ¬(b ∣ (3 * a + 1)^7) → ¬Squarefree b →
    ¬(∃ x l j : ℕ, 2 ≤ x ∧ 0 < l ∧ 0 < j ∧ 3 * a + 1 = x^l ∧ b = x^j) →
    ¬(∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3 * b + 1).factorization p * (3 * a + 1).factorization q)

/-- For every larger cofactor, only this explicitly determined denominator can occur. -/
def H2 : Prop := ∀ a t : ℕ, 10000 < a → 2 ≤ t →
    let b := (a^7 * t - 1) / 3
    3 * b + 1 = a^7 * t → a.Coprime b → a.Coprime 3 → b.Coprime 3 →
    ¬(a.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ) ∧
      b.primeFactors ⊆ ({2, 5, 7, 13} : Finset ℕ)) →
    ¬(b ∣ (3 * a + 1)^7) → ¬Squarefree b →
    ¬(∃ x l j : ℕ, 2 ≤ x ∧ 0 < l ∧ 0 < j ∧ 3 * a + 1 = x^l ∧ b = x^j) →
    ¬(∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3 * b + 1).factorization p * (3 * a + 1).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a356275_R1.H2 := by
  intro unitCase largerCase a b ha hab hcop ha3 hb3 hprimes hn hsq hpow hv
  obtain ⟨hshort, t, he⟩ := remainingCase ha hab hn hv
  have ht : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at he
  have hb : (a^7 * t - 1) / 3 = b := by
    rw [← he]
    omega
  by_cases ht1 : t = 1
  · subst t
    simp only [mul_one] at he hb
    have residual := unitCase a ha
    dsimp only at residual
    rw [hb] at residual
    exact residual he hcop ha3 hb3 hprimes hshort hsq hpow hv
  · have residual := largerCase a t ha (by omega)
    dsimp only at residual
    rw [hb] at residual
    exact residual he hcop ha3 hb3 hprimes hshort hsq hpow hv

end OMA.R_oeis_a356275_R1_H2_R1
