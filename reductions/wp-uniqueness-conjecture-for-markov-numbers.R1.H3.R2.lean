import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

-- Reduction wp-uniqueness-conjecture-for-markov-numbers.R1.H3.R2 of step wp-uniqueness-conjecture-for-markov-numbers.R1.H3
-- Credit: @pRizz

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers

private theorem companion_bound {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (ha : 2 ≤ a) : (3 * (a : ℤ) - 1) * (b : ℤ) < (c : ℤ) := by
  have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have hsq : (a : ℤ)^2 ≤ (b : ℤ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ (b : ℤ) + a by omega)]
  have hlt : (b : ℤ)^2 < (3 * (a : ℤ) - 2) * (b : ℤ)^2 := by
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (show (1 : ℤ) < 3 * (a : ℤ) - 2 by omega)
        (pow_pos (show (0 : ℤ) < b by omega) 2)
  have hfactor : ((c : ℤ) - b) * ((c : ℤ) - (3 * (a : ℤ) - 1) * b) =
      (3 * (a : ℤ) - 2) * (b : ℤ)^2 - (a : ℤ)^2 := by
    nlinarith only [heq]
  by_contra! hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc) (sub_nonpos.mpr hn)
  linarith only [hfactor, hnonpos, hsq, hlt]

private theorem prime_not_dvd_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬(q : ℤ) ∣ 2 := by
  intro hd
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast hd))

private theorem eq_of_sq_sub_dvd {q e : ℕ} {x y : ℤ}
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hlt : x + y < (q : ℤ)^e) (hqx : ¬(q : ℤ) ∣ x)
    (hd : (q : ℤ)^e ∣ x^2 - y^2) : x = y := by
  have hp := Nat.prime_iff_prime_int.mp hq
  rw [show x^2 - y^2 = (x - y) * (x + y) by ring] at hd
  have hdiff : |x - y| < (q : ℤ)^e := abs_lt.mpr ⟨by omega, by omega⟩
  have hsum : |x + y| < (q : ℤ)^e := by rwa [abs_of_nonneg (add_nonneg hx hy)]
  by_cases hm : (q : ℤ) ∣ x - y
  · have hn : ¬(q : ℤ) ∣ x + y := by
      intro hs
      have htwo : (q : ℤ) ∣ 2 * x := by
        rw [show 2 * x = (x - y) + (x + y) by ring]
        exact dvd_add hm hs
      exact hqx ((hp.dvd_or_dvd htwo).resolve_left (prime_not_dvd_two hq hq2))
    have hz := Int.eq_zero_of_abs_lt_dvd (hp.pow_dvd_of_dvd_mul_right e hn hd) hdiff
    omega
  · have hz := Int.eq_zero_of_abs_lt_dvd (hp.pow_dvd_of_dvd_mul_left e hm hd) hsum
    omega

private theorem matching_companions {q e : ℕ} {c offset x y : ℤ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0) (hoffset : offset = 2 ∨ offset = -2)
    (hn : (q : ℤ)^e ∣ 3 * c + offset)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hlt : x + y < (q : ℤ)^e)
    (hxdiv : (q : ℤ)^e ∣ x^2 + c^2) (hydiv : (q : ℤ)^e ∣ y^2 + c^2) :
    x = y := by
  have hqpow : (q : ℤ) ∣ (q : ℤ)^e := dvd_pow_self _ he
  have hqc : ¬ (q : ℤ) ∣ c := by
    intro hc
    have h : (q : ℤ) ∣ (3 * c + offset) - 3 * c :=
      dvd_sub (hqpow.trans hn) (dvd_mul_of_dvd_right hc 3)
    rw [add_sub_cancel_left] at h
    rcases hoffset with ho | ho
    · exact prime_not_dvd_two hq hq2 (ho ▸ h)
    · exact prime_not_dvd_two hq hq2 (dvd_neg.mp (ho ▸ h))
  have hqx : ¬ (q : ℤ) ∣ x := by
    intro hxd
    have h : (q : ℤ) ∣ (x^2 + c^2) - x^2 :=
      dvd_sub (hqpow.trans hxdiv) (dvd_trans hxd (dvd_pow_self _ (by decide)))
    rw [add_sub_cancel_left] at h
    exact hqc ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h)
  apply eq_of_sq_sub_dvd hq hq2 hx hy hlt hqx
  rw [show x^2 - y^2 = (x^2 + c^2) - (y^2 + c^2) by ring]
  exact dvd_sub hxdiv hydiv

private theorem scaled_companion_bound {a b c t : ℕ}
    (h : IsNormalizedMarkovTriple a b c) (ht : 2 ≤ t) (hta : t ≤ a) :
    (3 * (t : ℤ) - 1) * (b : ℤ) < (c : ℤ) := by
  have htaZ : (t : ℤ) ≤ a := by exact_mod_cast hta
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg b))
    (companion_bound h (ht.trans hta))

private theorem equal_of_match {a b c a' b' : ℕ} {s : ℤ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (hs : s = 1 ∨ s = -1)
    (hm : (b : ℤ) + s * a = (b' : ℤ) + s * a') : a = a' ∧ b = b' := by
  have ha : (0 : ℤ) < a := by exact_mod_cast h.1
  have ha' : (0 : ℤ) < a' := by exact_mod_cast h'.1
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hab' : (a' : ℤ) ≤ b' := by exact_mod_cast h'.2.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have heq' : (a' : ℤ)^2 + (b' : ℤ)^2 + (c : ℤ)^2 = 3 * a' * b' * c := by
    exact_mod_cast h'.2.2.2
  have hprod : (a : ℤ) * b = (a' : ℤ) * b' := by
    apply mul_left_cancel₀ (show 3 * (c : ℤ) + 2 * s ≠ 0 by rcases hs with rfl | rfl <;> omega)
    have hsq := congrArg (fun z : ℤ => z ^ 2) hm
    rcases hs with rfl | rfl <;> nlinarith only [heq, heq', hsq]
  have hf : ((a : ℤ) - a') * ((a : ℤ) - s * b') = 0 := by
    have hm' := congrArg (fun z : ℤ => (a : ℤ) * z) hm
    rcases hs with rfl | rfl <;> nlinarith only [hprod, hm']
  rcases mul_eq_zero.mp hf with hf | hf
  · have haeq : a = a' := by omega
    subst a'
    exact ⟨rfl, by omega⟩
  · rcases hs with rfl | rfl
    · simp only [one_mul] at hf hm
      exact ⟨by omega, by omega⟩
    · simp only [neg_mul, one_mul, sub_neg_eq_add] at hf
      omega

private theorem matching_under_bound {a b c a' b' q e : ℕ} {s : ℤ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (hs : s = 1 ∨ s = -1) (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : (q : ℤ)^e ∣ 3 * (c : ℤ) + 2 * s)
    (hlt : ((b : ℤ) + s * a) + ((b' : ℤ) + s * a') < (q : ℤ)^e) :
    a = a' ∧ b = b' := by
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hab' : (a' : ℤ) ≤ b' := by exact_mod_cast h'.2.1
  have heq : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have heq' : (a' : ℤ)^2 + (b' : ℤ)^2 + (c : ℤ)^2 = 3 * a' * b' * c := by
    exact_mod_cast h'.2.2.2
  have hx : ((b : ℤ) + s * a)^2 + (c : ℤ)^2 = (3 * (c : ℤ) + 2 * s) * (a * b) := by
    rcases hs with rfl | rfl <;> nlinarith only [heq]
  have hy : ((b' : ℤ) + s * a')^2 + (c : ℤ)^2 = (3 * (c : ℤ) + 2 * s) * (a' * b') := by
    rcases hs with rfl | rfl <;> nlinarith only [heq']
  apply equal_of_match h h' hs
  have ho : 2 * s = 2 ∨ 2 * s = -2 := by rcases hs with rfl | rfl <;> norm_num
  have hx0 : 0 ≤ (b : ℤ) + s * a := by
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> omega
  have hy0 : 0 ≤ (b' : ℤ) + s * a' := by
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> omega
  exact matching_companions hq hq2 he ho hd hx0 hy0 hlt
    (hx ▸ dvd_mul_of_dvd_left hd _) (hy ▸ dvd_mul_of_dvd_left hd _)

/-- A large odd prime power dividing the plus expression gives uniqueness for companions at least t. -/
private theorem unique_of_plus_factor {a b c a' b' t q e d : ℕ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (ht : 2 ≤ t) (hta : t ≤ a) (hta' : t ≤ a')
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : 3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ)^e)
    (hcofactor : 4 * (d : ℤ) ≤ 3 * (3 * (t : ℤ) - 1)) :
    a = a' ∧ b = b' := by
  let x : ℤ := (b : ℤ) + a + ((b' : ℤ) + a')
  let k : ℤ := 3 * (t : ℤ) - 1
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hab' : (a' : ℤ) ≤ b' := by exact_mod_cast h'.2.1
  have hlim := mul_le_mul_of_nonneg_left (show x ≤ 2 * ((b : ℤ) + b') by dsimp [x]; omega) hk
  have hsum : k * x < 4 * (c : ℤ) := by
    linarith only [hlim, scaled_companion_bound h ht hta, scaled_companion_bound h' ht hta']
  have hdvd : (q : ℤ)^e ∣ 3 * (c : ℤ) + 2 * (1 : ℤ) := by
    rw [mul_one, hd, mul_comm]
    exact dvd_mul_right _ _
  apply matching_under_bound h h' (Or.inl rfl) hq hq2 he hdvd
  simp only [one_mul]
  change x < (q : ℤ)^e
  by_contra! hbad
  have hdx := mul_le_mul_of_nonneg_left hbad (Int.natCast_nonneg d)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcap := mul_le_mul_of_nonneg_right (show 4 * (d : ℤ) ≤ 3 * k from hcofactor) hx
  linarith only [hdx, hcap, hsum, hd]

/-- A large odd prime power dividing the minus expression gives uniqueness for companions at least t. -/
private theorem unique_of_minus_factor {a b c a' b' t q e d : ℕ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (ht : 2 ≤ t) (hta : t ≤ a) (hta' : t ≤ a')
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : 3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ)^e)
    (hcofactor : 2 * (d : ℤ) ≤ 3 * (3 * (t : ℤ) - 1)) :
    a = a' ∧ b = b' := by
  let x : ℤ := (b : ℤ) - a + ((b' : ℤ) - a')
  let k : ℤ := 3 * (t : ℤ) - 1
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have htaZ : (t : ℤ) ≤ a := by exact_mod_cast hta
  have hta'Z : (t : ℤ) ≤ a' := by exact_mod_cast hta'
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hab' : (a' : ℤ) ≤ b' := by exact_mod_cast h'.2.1
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hlim := mul_le_mul_of_nonneg_left (show x ≤ (b : ℤ) + b' - 4 by dsimp [x]; omega) hk
  have hsum : k * x < 2 * (c : ℤ) - 4 * k := by
    linarith only [hlim, scaled_companion_bound h ht hta, scaled_companion_bound h' ht hta']
  have hdvd : (q : ℤ)^e ∣ 3 * (c : ℤ) + 2 * (-1 : ℤ) := by
    rw [show 3 * (c : ℤ) + 2 * (-1 : ℤ) = 3 * (c : ℤ) - 2 by ring, hd, mul_comm]
    exact dvd_mul_right _ _
  apply matching_under_bound h h' (Or.inr rfl) hq hq2 he hdvd
  simp only [neg_mul, one_mul, ← sub_eq_add_neg]
  change x < (q : ℤ)^e
  by_contra! hbad
  have hdx := mul_le_mul_of_nonneg_left hbad (Int.natCast_nonneg d)
  have hcap := mul_le_mul_of_nonneg_right (show 2 * (d : ℤ) ≤ 3 * k from hcofactor) hx
  have hkpos : 1 ≤ k := by dsimp [k]; omega
  linarith only [hdx, hcap, hsum, hd, hkpos]


private theorem unique_of_equal_first {a b b' c : ℕ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a b' c) : b = b' := by
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast h.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have hb'c : (b' : ℤ) ≤ c := by exact_mod_cast h'.2.2.1
  have hc : (0 : ℤ) < c := by exact_mod_cast h.1.trans_le (h.2.1.trans h.2.2.1)
  have heq : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have heq' : (a : ℤ)^2 + (b' : ℤ)^2 + (c : ℤ)^2 = 3 * a * b' * c := by
    exact_mod_cast h'.2.2.2
  have hfactor : ((b : ℤ) - b') * ((b : ℤ) + b' - 3 * a * c) = 0 := by
    nlinarith only [heq, heq']
  have hneg : (b : ℤ) + b' - 3 * a * c < 0 := by
    have hac := mul_le_mul_of_nonneg_right ha hc.le
    linarith only [hac, hc, hbc, hb'c]
  have hb : (b : ℤ) - b' = 0 := (mul_eq_zero.mp hfactor).resolve_right hneg.ne
  omega

/-- Exclude a competing triple for a largest entry on the branch with first coordinate one. -/
def H1 : Prop :=
  ∀ b c a' b' : ℕ,
    IsNormalizedMarkovTriple 1 b c →
    IsNormalizedMarkovTriple a' b' c →
    2 ≤ a' →
    c % 4 ≠ 0 →
    2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    False

/-- With distinct first coordinates at least two, only the large-cofactor cases remain. -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    2 ≤ a → a < a' →
    c % 4 ≠ 0 →
    2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    (∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
      3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ)^e → 3 * (3 * (a : ℤ) - 1) < 4 * (d : ℤ)) →
    (∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
      3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ)^e → 3 * (3 * (a : ℤ) - 1) < 2 * (d : ℤ)) →
    False

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H3 := by
  intro hOne hLarge a b c a' b' h h' hc hFactors hOdd
  have no_increase : ∀ m n m' n' : ℕ,
      IsNormalizedMarkovTriple m n c → IsNormalizedMarkovTriple m' n' c → m < m' → False := by
    intro m n m' n' hm hm' hlt
    have hmPos := hm.1
    by_cases hone : m = 1
    · subst m
      exact hOne n c m' n' hm hm' (by omega) hc hFactors hOdd
    · have ht : 2 ≤ m := by omega
      have hPlus : ∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
          3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ)^e → 3 * (3 * (m : ℤ) - 1) < 4 * (d : ℤ) := by
        intro q e d hq hq2 he hd
        by_contra! hcap
        exact hlt.ne (unique_of_plus_factor hm hm' ht le_rfl hlt.le hq hq2 he hd hcap).1
      have hMinus : ∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
          3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ)^e → 3 * (3 * (m : ℤ) - 1) < 2 * (d : ℤ) := by
        intro q e d hq hq2 he hd
        by_contra! hcap
        exact hlt.ne (unique_of_minus_factor hm hm' ht le_rfl hlt.le hq hq2 he hd hcap).1
      exact hLarge m n c m' n' hm hm' ht hlt hc hFactors hOdd hPlus hMinus
  have hEq : a = a' := le_antisymm
    (le_of_not_gt (no_increase a' b' a b h' h)) (le_of_not_gt (no_increase a b a' b' h h'))
  subst a'
  exact ⟨rfl, unique_of_equal_first h h'⟩

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2
