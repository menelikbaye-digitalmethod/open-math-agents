import OMAStatements.S_oeis_a401377
import Mathlib

open OMA.S_oeis_a401377

private lemma no_mod2 {l x : ℕ} (hl : l.Prime) (hd : l ∣ x ^ 2 + x + 1) (h2 : l % 3 = 2) : False := by
  have := Fact.mk hl
  have h0 : (x : ZMod l) ^ 2 + x + 1 = 0 := by simpa using (ZMod.natCast_eq_zero_iff (x ^ 2 + x + 1) l).mpr hd
  have h3 : (x : ZMod l) ^ 3 = 1 := sub_eq_zero.mp (by linear_combination ((x : ZMod l) - 1) * h0)
  have hx0 : (x : ZMod l) ≠ 0 := fun h => by simp [h] at h0
  have hg : Nat.gcd 3 (l - 1) = 1 := by rw [Nat.gcd_rec, show (l - 1) % 3 = 1 by omega]; rfl
  have hx1 : (x : ZMod l) = 1 := by have := pow_gcd_eq_one.mpr ⟨h3, ZMod.pow_card_sub_one_eq_one hx0⟩; rwa [hg, pow_one] at this
  have h33 : ((3 : ℕ) : ZMod l) = 0 := by rw [hx1] at h0; push_cast; linear_combination h0
  have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 l).mp h33)
  omega

private lemma dvd_of_one {n b : ℕ} (hn : n ≠ 0) (h : ∀ d, d.Prime → d ∣ n → d = b) (hb2 : ¬ b ^ 2 ∣ n) : n ∣ b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = b ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun {d} hd hdn => h d hd hdn⟩
  have : k < 2 := by by_contra hk; exact hb2 (pow_dvd_pow b (by omega))
  interval_cases k <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a401377.main := by
  intro p q hp hq hpq hgap
  have hq2 : q ≤ 2 * p := by
    obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    by_contra h; exact hgap r hpr (by omega) hr
  have ssq (r : ℕ) (hr : r.Prime) : (r ^ 2).divisors.sum id = r ^ 2 + r + 1 := by
    rw [Nat.sum_divisors_prime_pow hr]; simp [Finset.sum_range_succ]; ring
  have spq : ((p * q) ^ 2).divisors.sum id = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
    have hc : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow 2 2
    have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    simp only [ArithmeticFunction.sigma_one_apply] at h
    change ∑ d ∈ (p * q) ^ 2 |>.divisors, d = _; rw [mul_pow, h]; exact congrArg₂ (· * ·) (ssq p hp) (ssq q hq)
  unfold coprimePrimeCount; rw [spq]
  set A := p ^ 2 + p + 1 with hA; set B := q ^ 2 + q + 1 with hB
  have good (r : ℕ) (hr : r.Prime) (hd : r ∣ A * B) (hrp : r ≠ p) (hrq : r ≠ q) :
      r ∈ ((A * B).primeFactors.filter fun r => ¬ r ∣ (p * q) ^ 2) := by
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hr, hd, by positivity⟩, fun h => ?_⟩
    rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow h) with h1 | h1
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1)
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1)
  have hp5 : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    by_contra hc; have : p = 4 := by have := hp.two_le; omega
    subst this; norm_num at hp
  rcases hp5 with rfl | rfl | hp5
  · obtain rfl : q = 3 := by
      by_contra hc; have : q = 4 := by omega
      subst this; norm_num at hq
    exact Finset.one_lt_card.mpr ⟨7, good 7 (by decide) (by decide) (by decide) (by decide),
      13, good 13 (by decide) (by decide) (by decide) (by decide), by decide⟩
  · obtain rfl : q = 5 := by
      by_contra hc; have : q = 4 ∨ q = 6 := by omega
      rcases this with rfl | rfl <;> norm_num at hq
    exact Finset.one_lt_card.mpr ⟨13, good 13 (by decide) (by decide) (by decide) (by decide),
      31, good 31 (by decide) (by decide) (by decide) (by decide), by decide⟩
  by_contra hcon
  have hcon' : ¬ 1 < _ := hcon
  rw [Finset.one_lt_card] at hcon'; push Not at hcon'
  have ndvd (r : ℕ) (hr : r.Prime) : ¬ r ∣ r ^ 2 + r + 1 := fun h =>
    hr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (by rw [pow_two]; exact dvd_add (dvd_mul_right r r) dvd_rfl)).mp h))
  have hpA : ¬ p ∣ A := ndvd p hp; have hqB : ¬ q ∣ B := ndvd q hq
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  have hq2A : ¬ q ^ 2 ∣ A := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by nlinarith)
  obtain ⟨r, hr, hrA, hrp, hrq⟩ : ∃ r, r.Prime ∧ r ∣ A ∧ r ≠ p ∧ r ≠ q := by
    by_contra hno; push Not at hno
    have := Nat.le_of_dvd hq.pos (dvd_of_one hA0 (fun d hd hdA => hno d hd hdA (fun h => hpA (h ▸ hdA))) hq2A)
    nlinarith
  have hall (s : ℕ) (hs : s.Prime) (hsd : s ∣ A * B) (hsp : s ≠ p) (hsq : s ≠ q) : s = r :=
    hcon' _ (good s hs hsd hsp hsq) _ (good r hr (dvd_mul_of_dvd_left hrA B) hrp hrq)
  have hAqr (d : ℕ) (hd : d.Prime) (hdA : d ∣ A) : d = q ∨ d = r := by
    by_cases hdq : d = q; · exact Or.inl hdq
    · exact Or.inr (hall d hd (dvd_mul_of_dvd_left hdA B) (fun h => hpA (h ▸ hdA)) hdq)
  have hBpr (d : ℕ) (hd : d.Prime) (hdB : d ∣ B) : d = p ∨ d = r := by
    by_cases hdp : d = p; · exact Or.inl hdp
    · exact Or.inr (hall d hd (dvd_mul_of_dvd_right hdB A) hdp (fun h => hqB (h ▸ hdB)))
  by_cases hr3 : r = 3
  · subst hr3
    have h9 : ¬ 3 ^ 2 ∣ A := fun h => by
      have := (ZMod.natCast_eq_zero_iff A 9).mpr (by simpa using h)
      push_cast [A] at this; generalize (p : ZMod 9) = y at this; revert y; decide
    have hA3q : A ∣ q * 3 := by
      by_cases hqA : q ∣ A
      · obtain ⟨m, hm⟩ := hqA
        have hmq : ¬ q ∣ m := fun h' => hq2A (by rw [hm, pow_two]; exact mul_dvd_mul_left q h')
        have : m ∣ 3 := dvd_of_one (by rintro rfl; simp at hm) (fun d hd hdm =>
          (hAqr d hd (hm ▸ dvd_mul_of_dvd_right hdm q)).resolve_left fun h => hmq (h ▸ hdm))
          (fun h2 => h9 (hm ▸ dvd_mul_of_dvd_right h2 q))
        rw [hm]; exact mul_dvd_mul_left q this
      · exact dvd_mul_of_dvd_right (dvd_of_one hA0 (fun d hd hdA => (hAqr d hd hdA).resolve_left fun h => hqA (h ▸ hdA)) h9) q
    have := Nat.le_of_dvd (Nat.mul_pos hq.pos (by omega)) hA3q; nlinarith
  · have h3 : ¬ 3 ∣ A * B := fun h => hr3 (hall 3 Nat.prime_three h (by omega) (by omega)).symm
    have mod2 (x : ℕ) (hx : x.Prime) (hx5 : 5 ≤ x) (h3x : ¬ 3 ∣ x ^ 2 + x + 1) : x % 3 = 2 := by
      have h0 : x % 3 ≠ 0 := fun h => absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp (Nat.dvd_of_mod_eq_zero h)) (by omega)
      have h1 : x % 3 ≠ 1 := fun h => h3x (by
        apply (ZMod.natCast_eq_zero_iff _ 3).mp
        have : (x : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, h]; rfl
        push_cast; rw [this]; decide)
      omega
    have hp3 := mod2 p hp hp5 (fun h => h3 (dvd_mul_of_dvd_left h B))
    have hq3 := mod2 q hq (by omega) (fun h => h3 (dvd_mul_of_dvd_right h A))
    have hqA : ¬ q ∣ A := fun h => no_mod2 hq h hq3
    have hpB : ¬ p ∣ B := fun h => no_mod2 hp h hp3
    obtain ⟨a, ha⟩ : ∃ a, A = r ^ a := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hA0
      fun {d} hd hdA => (hAqr d hd hdA).resolve_left fun h => hqA (h ▸ hdA)⟩
    obtain ⟨b, hb⟩ : ∃ b, B = r ^ b := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hB0
      fun {d} hd hdB => (hBpr d hd hdB).resolve_left fun h => hpB (h ▸ hdB)⟩
    have hr7 : 7 ≤ r := by
      have : r % 3 ≠ 2 := fun h => no_mod2 hr hrA h
      have : r % 3 ≠ 0 := fun h => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have : r ≠ 4 := by rintro rfl; norm_num at hr
      have := hr.two_le; omega
    have hab : a < b := (Nat.pow_lt_pow_iff_right hr.one_lt).mp (by rw [← ha, ← hb]; nlinarith)
    have hdv : A * r ∣ B := by rw [ha, hb, ← pow_succ]; exact pow_dvd_pow r hab
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hdv; nlinarith
