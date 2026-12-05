import OMAStatements.S_oeis_a275598

-- Reduction oeis-a275598.R1 of A275598: Primes p such that the number of odd divisors of p-1 is a prime q which is equal to the number of odd divisors of p+1.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (structure theorem):
-- * For p ≥ 5 write p - 1 = 2^a * X and p + 1 = 2^b * Y with X, Y odd. The odd divisors of
--   2^a * X are the divisors of X, so X and Y both have q divisors, q prime.
-- * A number with a prime number q of divisors is r^(q-1) for each prime r dividing it.
-- * 3 divides p - 1 or p + 1, so X = 3^(q-1) or Y = 3^(q-1); the other one is u^(q-1),
--   u an odd prime.
-- * q = 2: p = 3 * 2^a + 1 (or 3 * 2^b - 1). Mod 4 forces the other side to be 2 * u, so
--   p = 3 * 2^(c+1) + 1 with 3 * 2^c + 1 prime, or p = 3 * 2^(c+1) - 1 with 3 * 2^c - 1 prime.
-- * Residue kills: 5 divides 3 * 2^n + 1 for n ≡ 3 mod 4 and 7 divides it for n ≡ 1 mod 3,
--   so the + family needs c = 1 (p = 13) or c ≡ 5, 8 mod 12. 5 divides 3 * 2^n - 1 for
--   n ≡ 1 mod 4 and 13 divides it for n ≡ 8 mod 12, so the - family needs c ≤ 1 or
--   c ≡ 2, 3, 6, 10, 11 mod 12.
-- Left open: the two q = 2 prime-pair families in those classes (H1, H2) and the q ≥ 3
-- exponential Diophantine equations (H3, H4; elementary, the only solution gives p = 577).

namespace OMA.R_oeis_a275598_R1

/-- Only finitely many `c ≡ 5, 8 mod 12` make `3 * 2^(c+1) + 1` and `3 * 2^c + 1` both prime. -/
def H1 : Prop :=
  {c : ℕ | (c % 12 = 5 ∨ c % 12 = 8) ∧
    (3 * 2 ^ (c + 1) + 1).Prime ∧ (3 * 2 ^ c + 1).Prime}.Finite

/-- Only finitely many `c ≡ 2, 3, 6, 10, 11 mod 12` make `3 * 2^(c+1) - 1` and `3 * 2^c - 1`
both prime. -/
def H2 : Prop :=
  {c : ℕ | (c % 12 = 2 ∨ c % 12 = 3 ∨ c % 12 = 6 ∨ c % 12 = 10 ∨ c % 12 = 11) ∧
    (3 * 2 ^ (c + 1) - 1).Prime ∧ (3 * 2 ^ c - 1).Prime}.Finite

/-- For a prime `q ≥ 3` and an odd prime `u`, `2^a * 3^(q-1) + 2 = 2^b * u^(q-1)` forces
`2^a * 3^(q-1) = 576`. -/
def H3 : Prop :=
  ∀ q a b u : ℕ, q.Prime → 3 ≤ q → u.Prime → u ≠ 2 → 1 ≤ a → 1 ≤ b →
    2 ^ a * 3 ^ (q - 1) + 2 = 2 ^ b * u ^ (q - 1) → 2 ^ a * 3 ^ (q - 1) = 576

/-- For a prime `q ≥ 3` and an odd prime `u`, `2^a * u^(q-1) + 2 = 2^b * 3^(q-1)` has no
solution. -/
def H4 : Prop :=
  ∀ q a b u : ℕ, q.Prime → 3 ≤ q → u.Prime → u ≠ 2 → 1 ≤ a → 1 ≤ b →
    2 ^ a * u ^ (q - 1) + 2 = 2 ^ b * 3 ^ (q - 1) → False

open OMA.S_oeis_a275598

lemma odc_eq (a m : ℕ) (hm : Odd m) : oddDivCount (2 ^ a * m) = m.divisors.card := by
  unfold oddDivCount
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hm
    omega
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hodd⟩
    refine ⟨?_, hm0⟩
    have h2 : ¬ 2 ∣ d := by
      rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := hodd
      omega
    have hc : Nat.Coprime d (2 ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
    exact hc.dvd_of_dvd_mul_left hd
  · rintro ⟨hd, -⟩
    exact ⟨⟨Dvd.dvd.mul_left hd _, mul_ne_zero (pow_ne_zero _ two_ne_zero) hm0⟩,
      Odd.of_dvd_nat hm hd⟩

lemma pp_of_card (m r : ℕ) (hm : m ≠ 0) (hr : r.Prime) (hrm : r ∣ m)
    (hq : m.divisors.card.Prime) : m = r ^ (m.divisors.card - 1) := by
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm r hr.ne_one
  have hcop : Nat.Coprime (r ^ e) m' :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr hm')
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      rw [pow_zero, one_mul] at hrm
      exact absurd hrm hm'
    · exact h
  have hc : (r ^ e * m').divisors.card = (e + 1) * m'.divisors.card := by
    rw [Nat.Coprime.card_divisors_mul hcop, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hr]
  rw [hc] at hq ⊢
  rcases Nat.prime_mul_iff.mp hq with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [Nat.divisors_card_eq_one_iff] at h1
    subst h1
    simp
  · omega

lemma odd_ne_two (Y u : ℕ) (hY : Odd Y) (hu : u ∣ Y) : u ≠ 2 := by
  rintro rfl
  obtain ⟨k, hk⟩ := hu
  obtain ⟨j, hj⟩ := hY
  omega

lemma card_ne_one (Y : ℕ) (h : Y.divisors.card.Prime) : Y ≠ 1 := by
  rintro rfl
  simp only [Nat.divisors_one, Finset.card_singleton] at h
  exact Nat.not_prime_one h

lemma odd_ne_zero (Y : ℕ) (hY : Odd Y) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj⟩ := hY
  omega

lemma classify (hC : H3) (hD : H4) (p : ℕ) (hp : p ∈ S) :
    p ≤ 577 ∨
      (∃ c, (3 * 2 ^ (c + 1) + 1).Prime ∧ (3 * 2 ^ c + 1).Prime ∧ p = 3 * 2 ^ (c + 1) + 1) ∨
      (∃ c, (3 * 2 ^ (c + 1) - 1).Prime ∧ (3 * 2 ^ c - 1).Prime ∧ p = 3 * 2 ^ (c + 1) - 1) := by
  unfold H3 at hC
  unfold H4 at hD
  obtain ⟨hpp, hq, heq⟩ := hp
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · left; omega
  have hp2 : p % 2 = 1 := by
    by_contra h
    rcases hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
  have hp3 : p % 3 ≠ 0 := by
    intro h
    rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨a, X, hX, hpa⟩ := Nat.exists_eq_two_pow_mul_odd (n := p - 1) (by omega)
  obtain ⟨b, Y, hY, hpb⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  rw [hpa, odc_eq a X hX] at hq heq
  rw [hpb, odc_eq b Y hY] at heq
  have hqY : Y.divisors.card.Prime := heq ▸ hq
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      rw [pow_zero, one_mul] at hpa
      obtain ⟨x, hx⟩ := hX
      omega
    · exact h
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      rw [pow_zero, one_mul] at hpb
      obtain ⟨x, hx⟩ := hY
      omega
    · exact h
  have e1 : 2 ^ a * X + 2 = 2 ^ b * Y := by
    rw [← hpa, ← hpb]
    omega
  have h3 : 3 ∣ X ∨ 3 ∣ Y := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · left
      have h' : 3 ∣ 2 ^ a * X := by rw [← hpa]; omega
      exact (Nat.Coprime.pow_right a (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h'
    · right
      have h' : 3 ∣ 2 ^ b * Y := by rw [← hpb]; omega
      exact (Nat.Coprime.pow_right b (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h'
  rcases h3 with h3 | h3
  · -- 3 divides X: X = 3^(q-1), Y = u^(q-1).
    have hXe := pp_of_card X 3 (odd_ne_zero X hX) Nat.prime_three h3 hq
    have hu := Nat.minFac_prime (card_ne_one Y hqY)
    have hYe := pp_of_card Y Y.minFac (odd_ne_zero Y hY) hu (Nat.minFac_dvd Y) hqY
    have hu2 := odd_ne_two Y Y.minFac hY (Nat.minFac_dvd Y)
    rw [← heq] at hYe
    generalize Y.minFac = u at hu hYe hu2
    generalize X.divisors.card = q at hq hXe hYe
    rw [hXe, hYe] at e1
    rcases (by have := hq.two_le; omega : q = 2 ∨ 3 ≤ q) with hq2 | hq3
    · subst hq2
      rw [hXe] at hpa
      rw [hYe] at hpb
      norm_num at hpa hpb e1
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · subst hc0
        left
        norm_num at hpa
        omega
      have hb1 : b = 1 := by
        by_contra hne
        have h4a : 2 ^ 2 ∣ p - 1 := by
          rw [hpa]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 2 ≤ c + 1)) 3
        have h4b : 2 ^ 2 ∣ p + 1 := by
          rw [hpb]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 2 ≤ b)) u
        norm_num at h4a h4b
        omega
      subst hb1
      right; left
      rw [pow_succ] at hpa
      rw [pow_one] at hpb
      have hpe : p = 3 * 2 ^ (c + 1) + 1 := by
        rw [pow_succ]
        generalize 2 ^ c = t at hpa ⊢
        omega
      have hue : u = 3 * 2 ^ c + 1 := by
        generalize 2 ^ c = t at hpa ⊢
        omega
      exact ⟨c, hpe ▸ hpp, hue ▸ hu, hpe⟩
    · left
      have h576 := hC q a b u hq hq3 hu hu2 ha hb e1
      rw [hXe, h576] at hpa
      omega
  · -- 3 divides Y: Y = 3^(q-1), X = r^(q-1).
    have hYe := pp_of_card Y 3 (odd_ne_zero Y hY) Nat.prime_three h3 hqY
    have hr := Nat.minFac_prime (card_ne_one X hq)
    have hXe := pp_of_card X X.minFac (odd_ne_zero X hX) hr (Nat.minFac_dvd X) hq
    have hr2 := odd_ne_two X X.minFac hX (Nat.minFac_dvd X)
    rw [← heq] at hYe
    generalize X.minFac = r at hr hXe hr2
    generalize X.divisors.card = q at hq hXe hYe
    rw [hXe, hYe] at e1
    rcases (by have := hq.two_le; omega : q = 2 ∨ 3 ≤ q) with hq2 | hq3
    · subst hq2
      rw [hXe] at hpa
      rw [hYe] at hpb
      norm_num at hpa hpb e1
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · subst hc0
        left
        norm_num at hpb
        omega
      have ha1 : a = 1 := by
        by_contra hne
        have h4a : 2 ^ 2 ∣ p - 1 := by
          rw [hpa]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 2 ≤ a)) r
        have h4b : 2 ^ 2 ∣ p + 1 := by
          rw [hpb]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 2 ≤ c + 1)) 3
        norm_num at h4a h4b
        omega
      subst ha1
      right; right
      rw [pow_succ] at hpb
      rw [pow_one] at hpa
      have hpe : p = 3 * 2 ^ (c + 1) - 1 := by
        rw [pow_succ]
        generalize 2 ^ c = t at hpb ⊢
        omega
      have hre : r = 3 * 2 ^ c - 1 := by
        generalize 2 ^ c = t at hpa hpb ⊢
        omega
      exact ⟨c, hpe ▸ hpp, hre ▸ hr, hpe⟩
    · exact (hD q a b r hq hq3 hr hr2 ha hb e1).elim

lemma pow_mod_one (b m j : ℕ) (h : b % m = 1) : b ^ j % m = 1 % m := by
  rw [Nat.pow_mod, h, one_pow]

lemma k5p (j : ℕ) : 5 ∣ 3 * 2 ^ (4 * j + 3) + 1 := by
  rw [pow_add, pow_mul]
  have ht := pow_mod_one (2 ^ 4) 5 j (by norm_num)
  have e : (2 : ℕ) ^ 3 = 8 := by norm_num
  rw [e]
  generalize (2 ^ 4) ^ j = t at ht ⊢
  omega

lemma k7p (j : ℕ) : 7 ∣ 3 * 2 ^ (3 * j + 1) + 1 := by
  rw [pow_add, pow_mul, pow_one]
  have ht := pow_mod_one (2 ^ 3) 7 j (by norm_num)
  generalize (2 ^ 3) ^ j = t at ht ⊢
  omega

lemma k5m (j : ℕ) : 5 ∣ 3 * 2 ^ (4 * j + 1) - 1 := by
  rw [pow_add, pow_mul, pow_one]
  have ht := pow_mod_one (2 ^ 4) 5 j (by norm_num)
  generalize (2 ^ 4) ^ j = t at ht ⊢
  omega

lemma k13m (j : ℕ) : 13 ∣ 3 * 2 ^ (12 * j + 8) - 1 := by
  rw [pow_add, pow_mul]
  have ht := pow_mod_one (2 ^ 12) 13 j (by norm_num)
  have e : (2 : ℕ) ^ 8 = 256 := by norm_num
  rw [e]
  generalize (2 ^ 12) ^ j = t at ht ⊢
  omega

lemma hbig (c : ℕ) : (c = 0 ∧ 2 ^ c = 1) ∨ (c = 1 ∧ 2 ^ c = 2) ∨ 4 ≤ 2 ^ c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with h | h | h
  · subst h; left; simp
  · subst h; right; left; simp
  · right; right
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) h

lemma h1_res (c : ℕ) (hA : (3 * 2 ^ (c + 1) + 1).Prime) (hB : (3 * 2 ^ c + 1).Prime) :
    c = 1 ∨ c % 12 = 5 ∨ c % 12 = 8 := by
  have hs : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  have hg := hbig c
  have hB4 : 3 * 2 ^ c + 1 ≠ 4 := fun h => by rw [h] at hB; norm_num at hB
  have r4a : c % 4 ≠ 2 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, c + 1 = 4 * j + 3 := ⟨c / 4, by omega⟩
    have hd := k5p j
    rw [← hj] at hd
    rcases hA.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
  have r4b : c % 4 ≠ 3 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, c = 4 * j + 3 := ⟨c / 4, by omega⟩
    have hd := k5p j
    rw [← hj] at hd
    rcases hB.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
  have r3a : c % 3 ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, c + 1 = 3 * j + 1 := ⟨c / 3, by omega⟩
    have hd := k7p j
    rw [← hj] at hd
    rcases hA.eq_one_or_self_of_dvd 7 hd with h' | h' <;> omega
  have r3b : c % 3 ≠ 1 ∨ c = 1 := by
    by_cases h : c % 3 = 1
    · right
      obtain ⟨j, hj⟩ : ∃ j, c = 3 * j + 1 := ⟨c / 3, by omega⟩
      have hd := k7p j
      rw [← hj] at hd
      rcases hB.eq_one_or_self_of_dvd 7 hd with h' | h' <;> omega
    · left; exact h
  omega

lemma h2_res (c : ℕ) (hA : (3 * 2 ^ (c + 1) - 1).Prime) (hB : (3 * 2 ^ c - 1).Prime) :
    c ≤ 1 ∨ (c % 12 = 2 ∨ c % 12 = 3 ∨ c % 12 = 6 ∨ c % 12 = 10 ∨ c % 12 = 11) := by
  have hs : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  have hg := hbig c
  have r4a : c % 4 ≠ 0 ∨ c ≤ 1 := by
    by_cases h : c % 4 = 0
    · right
      obtain ⟨j, hj⟩ : ∃ j, c + 1 = 4 * j + 1 := ⟨c / 4, by omega⟩
      have hd := k5m j
      rw [← hj] at hd
      rcases hA.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
    · left; exact h
  have r4b : c % 4 ≠ 1 ∨ c ≤ 1 := by
    by_cases h : c % 4 = 1
    · right
      obtain ⟨j, hj⟩ : ∃ j, c = 4 * j + 1 := ⟨c / 4, by omega⟩
      have hd := k5m j
      rw [← hj] at hd
      rcases hB.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega
    · left; exact h
  have r12a : c % 12 ≠ 7 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, c + 1 = 12 * j + 8 := ⟨c / 12, by omega⟩
    have hd := k13m j
    rw [← hj] at hd
    rcases hA.eq_one_or_self_of_dvd 13 hd with h' | h' <;> omega
  have r12b : c % 12 ≠ 8 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, c = 12 * j + 8 := ⟨c / 12, by omega⟩
    have hd := k13m j
    rw [← hj] at hd
    rcases hB.eq_one_or_self_of_dvd 13 hd with h' | h' <;> omega
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a275598.main := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  apply Set.Finite.subset (((Set.finite_le_nat 577).union
    (h1.image fun c => 3 * 2 ^ (c + 1) + 1)).union (h2.image fun c => 3 * 2 ^ (c + 1) - 1))
  intro p hp
  rcases classify h3 h4 p hp with h | ⟨c, hc1, hc2, rfl⟩ | ⟨c, hc1, hc2, rfl⟩
  · exact Or.inl (Or.inl h)
  · rcases h1_res c hc1 hc2 with h | h
    · subst h
      exact Or.inl (Or.inl (by norm_num : 3 * 2 ^ (1 + 1) + 1 ≤ 577))
    · exact Or.inl (Or.inr ⟨c, ⟨h, hc1, hc2⟩, rfl⟩)
  · rcases h2_res c hc1 hc2 with h | h
    · have hle : 2 ^ (c + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle' : 3 * 2 ^ (c + 1) - 1 ≤ 577 := by
        generalize 2 ^ (c + 1) = t at hle ⊢
        norm_num at hle
        omega
      exact Or.inl (Or.inl hle')
    · exact Or.inr ⟨c, ⟨h, hc1, hc2⟩, rfl⟩

end OMA.R_oeis_a275598_R1
