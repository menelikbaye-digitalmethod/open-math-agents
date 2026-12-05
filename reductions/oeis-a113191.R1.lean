import OMAStatements.S_oeis_a113191

-- Reduction oeis-a113191.R1 of A113191: Difference of two Lucas numbers.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a113191_R1

open OMA.S_oeis_a113191 (IsPerfectPower lucas)
open Nat (fib)

/-- The single-term case follows from Bugeaud, Mignotte and Siksek,
Classical and modular approaches to exponential Diophantine equations I.
Fibonacci and Lucas perfect powers, Ann. of Math. 163 (2006), 969–1018.
The only Lucas perfect powers in their classification are 1 and 4. -/
def H1 : Prop :=
  ∀ k a p : ℕ, p.Prime → 2 < p → ¬ IsSquare a → lucas k ≠ a ^ p

/-- The Fibonacci product case, with at least one index divisible by 5. -/
def H2 : Prop :=
  ∀ u v a p : ℕ, 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    p.Prime → 2 < p → ¬ IsSquare a → 5 * fib u * fib v ≠ a ^ p

/-- The Lucas product case, restricted to factors with a common prime. -/
def H3 : Prop :=
  ∀ u v a p : ℕ, v < u → Odd v → ¬ (lucas u).Coprime (lucas v) →
    p.Prime → 2 < p → ¬ IsSquare a → lucas u * lucas v ≠ a ^ p

/-- For odd gaps of at least three, exclude odd-prime powers above 27 with nonsquare base. -/
def H4 : Prop :=
  ∀ n k a p : ℕ, p.Prime → 2 < p → ¬ IsSquare a → 27 < a ^ p →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

theorem lucas_step (n : ℕ) :
    (lucas (n + 2) : ℤ) = lucas n + lucas (n + 1) := by
  exact_mod_cast (show lucas (n + 2) = lucas n + lucas (n + 1) from rfl)

private theorem fib_step (n : ℕ) :
    (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
  exact_mod_cast (Nat.fib_add_two (n := n))

private theorem fourth_step (f : ℕ → ℤ) (step : ∀ n, f (n + 2) = f n + f (n + 1))
    (n : ℕ) : f (n + 4) = 3 * f (n + 2) - f n := by
  have h₂ : f (n + 3) = f (n + 1) + f (n + 2) := step (n + 1)
  have h₃ : f (n + 4) = f (n + 2) + f (n + 3) := step (n + 2)
  linarith only [step n, h₂, h₃]

private theorem lucas_difference_four (n : ℕ) :
    (lucas (n + 4) : ℤ) - lucas n = 5 * (fib (n + 2) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => norm_num [lucas, show fib 3 = 2 by rfl]
  | more n h₀ h₁ =>
    have hL : (lucas (n + 6) : ℤ) = lucas (n + 4) + lucas (n + 5) := lucas_step (n + 4)
    have hF : (fib (n + 4) : ℤ) = fib (n + 2) + fib (n + 3) := fib_step (n + 2)
    change (lucas (n + 5) : ℤ) - lucas (n + 1) = 5 * (fib (n + 3) : ℤ) at h₁
    change (lucas (n + 6) : ℤ) - lucas (n + 2) = 5 * (fib (n + 4) : ℤ)
    linarith only [lucas_step n, hL, hF, h₀, h₁]

/-- The four-step recurrence at a fixed midpoint, written with the lower index as n. -/
private theorem difference_step (n v : ℕ) :
    (lucas (n + 2 * (v + 4)) : ℤ) - lucas n =
      3 * ((lucas ((n + 2) + 2 * (v + 2)) : ℤ) - lucas (n + 2)) -
        ((lucas ((n + 4) + 2 * v) : ℤ) - lucas (n + 4)) := by
  rw [show n + 2 * (v + 4) = (n + 4 + 2 * v) + 4 by omega,
    show n + 2 + 2 * (v + 2) = (n + 4 + 2 * v) + 2 by omega]
  linarith only [fourth_step (fun k => (lucas k : ℤ)) lucas_step n,
    fourth_step (fun k => (lucas k : ℤ)) lucas_step (n + 4 + 2 * v)]

/-- For the same-parity indices n and n + 2v, the factors depend on the parity of v. -/
private theorem difference_factor (v : ℕ) : ∀ n : ℕ,
    (Even v → (lucas (n + 2 * v) : ℤ) - lucas n = 5 * (fib (n + v) : ℤ) * fib v) ∧
    (Odd v → (lucas (n + 2 * v) : ℤ) - lucas n = (lucas (n + v) : ℤ) * lucas v) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro n
    rcases v with _ | _ | _ | _ | v
    · simp
    · constructor
      · intro hv
        simp [Nat.even_iff] at hv
      · intro _
        change (lucas (n + 2) : ℤ) - lucas n = (lucas (n + 1) : ℤ) * 1
        linarith only [lucas_step n]
    · constructor
      · intro _
        simpa using lucas_difference_four n
      · intro hv
        simp [Nat.odd_iff] at hv
    · constructor
      · intro hv
        simp [Nat.even_iff] at hv
      · intro _
        change (lucas (n + 6) : ℤ) - lucas n = (lucas (n + 3) : ℤ) * 4
        have h₁ : (lucas (n + 3) : ℤ) = lucas (n + 1) + lucas (n + 2) := lucas_step (n + 1)
        have h₂ : (lucas (n + 4) : ℤ) = lucas (n + 2) + lucas (n + 3) := lucas_step (n + 2)
        have h₃ : (lucas (n + 5) : ℤ) = lucas (n + 3) + lucas (n + 4) := lucas_step (n + 3)
        have h₄ : (lucas (n + 6) : ℤ) = lucas (n + 4) + lucas (n + 5) := lucas_step (n + 4)
        linarith only [lucas_step n, h₁, h₂, h₃, h₄]
    · change (Even (v + 4) → _) ∧ (Odd (v + 4) → _)
      have h₂ := ih (v + 2) (by omega) (n + 2)
      have h₀ := ih v (by omega) (n + 4)
      have index₂ : n + 2 + (v + 2) = n + (v + 4) := by omega
      have index₀ : n + 4 + v = n + (v + 4) := by omega
      rw [index₂] at h₂
      rw [index₀] at h₀
      rw [difference_step]
      constructor
      · intro hv
        rw [h₂.1 (by rw [Nat.even_iff] at hv ⊢; omega),
          h₀.1 (by rw [Nat.even_iff] at hv ⊢; omega),
          fourth_step (fun k => (fib k : ℤ)) fib_step]
        ring
      · intro hv
        rw [h₂.2 (by rw [Nat.odd_iff] at hv ⊢; omega),
          h₀.2 (by rw [Nat.odd_iff] at hv ⊢; omega),
          fourth_step (fun k => (lucas k : ℤ)) lucas_step]
        ring

private theorem nat_sub_of_int_sub {x y z : ℕ} (h : (x : ℤ) - y = z) : x - y = z := by
  omega

private theorem prime_exponent {x : ℕ} (hpower : IsPerfectPower x) (hsquare : ¬ IsSquare x) :
    ∃ a p : ℕ, p.Prime ∧ 2 < p ∧ ¬ IsSquare a ∧ x = a ^ p := by
  obtain ⟨b, r, _, hr, he⟩ := hpower
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have he' : x = (b ^ k) ^ p := by
    rw [he, ← pow_mul, mul_comm k p, ← hk]
  refine ⟨b ^ k, p, hp, ?_, ?_, he'⟩
  · have hpne : p ≠ 2 := by
      intro h
      apply hsquare
      rw [he', h]
      exact IsSquare.sq _
    have := hp.two_le
    omega
  · intro h
    rw [he'] at hsquare
    exact hsquare (h.pow p)

private theorem five_dvd_index {i : ℕ} (h : 5 ∣ fib i) : 5 ∣ i := by
  have h₅ : fib 5 = 5 := rfl
  have hg : fib (Nat.gcd 5 i) = 5 := by
    rw [Nat.fib_gcd, h₅, Nat.gcd_eq_left h]
  rcases (Nat.dvd_prime Nat.prime_five).mp (Nat.gcd_dvd_left 5 i) with hgcd | hgcd
  · simp [hgcd] at hg
  · exact hgcd ▸ Nat.gcd_dvd_right 5 i

private theorem five_dvd_fib_product {u v a p : ℕ} (hp : 2 < p)
    (h : 5 * fib u * fib v = a ^ p) : 5 ∣ u ∨ 5 ∣ v := by
  by_contra hn
  have hnot : ¬ 5 ∣ fib u * fib v := by
    intro hd
    rcases Nat.prime_five.dvd_mul.mp hd with h₁ | h₂
    · exact hn (Or.inl (five_dvd_index h₁))
    · exact hn (Or.inr (five_dvd_index h₂))
  have hcop := Nat.prime_five.coprime_iff_not_dvd.mpr hnot
  rw [mul_assoc] at h
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) h
  exact Nat.Prime.not_prime_pow (by omega : 2 ≤ p) (hb ▸ Nat.prime_five)

private theorem square_of_coprime_lucas_product (hsingle : H1)
    {u v a p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hcop : (lucas u).Coprime (lucas v))
    (he : lucas u * lucas v = a ^ p) : IsSquare (lucas u * lucas v) := by
  have term_square (i b : ℕ) (h : lucas i = b ^ p) : IsSquare (lucas i) := by
    have hb : IsSquare b := by
      by_contra hn
      exact hsingle i b p hp hp₂ hn h
    rw [h]
    exact hb.pow p
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) he
  rw [mul_comm] at he
  obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm) he
  exact (term_square u b hb).mul (term_square v c hc)

private theorem small_odd_prime_powers {a p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (ha : ¬ IsSquare a) (hsmall : a ^ p ≤ 27) : a ^ p = 8 ∨ a ^ p = 27 := by
  have ha₂ : 2 ≤ a := by
    by_contra! h
    interval_cases a
    · exact ha IsSquare.zero
    · exact ha IsSquare.one
  have hp₃ : p = 3 := by
    by_contra h
    have hp₄ : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have hlarge : 2 ^ 5 ≤ a ^ p :=
      (pow_le_pow_left' ha₂ 5).trans (pow_le_pow_right₀ (by omega) (by omega))
    norm_num at hlarge
    omega
  subst p
  have ha₃ : a ≤ 3 := by
    by_contra! h
    have hlarge : 4 ^ 3 ≤ a ^ 3 := pow_le_pow_left' (by omega) 3
    norm_num at hlarge
    omega
  interval_cases a <;> norm_num

private theorem lucas_mono_from_one : Monotone fun n : ℕ => lucas (n + 1) := by
  apply monotone_nat_of_le_succ
  intro n
  change lucas (n + 1) ≤ lucas n + lucas (n + 1)
  omega

/-- Once the upper index reaches eight, a gap of at least three gives a difference of at least 36. -/
private theorem large_gap_lower_bound {m n : ℕ} (hm : 8 ≤ m) (hgap : n + 3 ≤ m) :
    36 ≤ lucas m - lucas n := by
  let j := m - 8
  have hm' : m = j + 8 := by omega
  have hlower : 18 ≤ lucas (j + 6) :=
    lucas_mono_from_one (show 5 ≤ j + 5 by omega)
  have hupper : lucas n ≤ lucas (j + 5) := by
    cases n with
    | zero =>
      exact (show lucas 0 ≤ lucas 2 by norm_num [lucas]).trans
        (lucas_mono_from_one (show 1 ≤ j + 4 by omega))
    | succ n =>
      exact lucas_mono_from_one (show n ≤ j + 4 by omega)
  have h₁ : lucas (j + 7) = lucas (j + 5) + lucas (j + 6) := rfl
  have h₂ : lucas (j + 8) = lucas (j + 6) + lucas (j + 7) := rfl
  rw [hm']
  omega

private theorem small_odd_gap {n k x : ℕ} (hm : n + (2 * k + 3) ≤ 7)
    (he : lucas (n + (2 * k + 3)) = lucas n + x) (hx : x = 8 ∨ x = 27) :
    (n = 0 ∧ k = 2) ∨ (n = 2 ∧ k = 0) := by
  have hn : n ≤ 4 := by omega
  have hk : k ≤ 2 := by omega
  interval_cases k <;> interval_cases n <;> norm_num [lucas] at he ⊢ <;> omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a113191.main := by
  intro hsingle hfib hlucas hodd m n hm hnm hpower hsquare
  obtain ⟨a, p, hp, hp₂, ha, hpow⟩ := prime_exponent hpower hsquare
  by_cases hadj : m = n + 1
  · have hn : 0 < n := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hd : lucas m - lucas n = lucas k := by
      rw [show m = k + 2 by omega, show n = k + 1 by omega]
      change lucas k + lucas (k + 1) - lucas (k + 1) = lucas k
      omega
    exact (hsingle k a p hp hp₂ ha (hd.symm.trans hpow)).elim
  by_cases heven : Even (m - n)
  · obtain ⟨v, hv⟩ := heven
    have hvpos : 0 < v := by omega
    have hm' : m = n + 2 * v := by omega
    obtain ⟨he, ho⟩ := difference_factor v n
    by_cases hv' : Even v
    · have hd : lucas m - lucas n = 5 * fib (n + v) * fib v := by
        rw [hm']
        apply nat_sub_of_int_sub
        push_cast
        exact he hv'
      have h := hd.symm.trans hpow
      exact (hfib (n + v) v a p hvpos (by omega) hv' (five_dvd_fib_product hp₂ h) hp hp₂ ha h).elim
    · have hvodd := Nat.not_even_iff_odd.mp hv'
      have hd : lucas m - lucas n = lucas (n + v) * lucas v := by
        rw [hm']
        apply nat_sub_of_int_sub
        push_cast
        exact ho hvodd
      have h := hd.symm.trans hpow
      rw [hd] at hsquare
      by_cases hn : n = 0
      · exact (hsquare (by simpa only [hn, zero_add] using IsSquare.mul_self (lucas v))).elim
      by_cases hcop : (lucas (n + v)).Coprime (lucas v)
      · exact (hsquare (square_of_coprime_lucas_product hsingle hp hp₂ hcop h)).elim
      exact (hlucas (n + v) v a p (by omega) hvodd hcop hp hp₂ ha h).elim
  · obtain ⟨v, hv⟩ := Nat.not_even_iff_odd.mp heven
    have hm' : m = n + (2 * (v - 1) + 3) := by omega
    have hdpos : 0 < lucas m - lucas n := by
      by_contra! h
      apply hsquare
      rw [Nat.le_zero.mp h]
      exact IsSquare.zero
    have hadd := Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp hdpos).le
    rw [hpow, add_comm] at hadd
    have h' : lucas (n + (2 * (v - 1) + 3)) = lucas n + a ^ p := by
      rw [← hm', hadd]
    have hsmall : a ^ p ≤ 27 := by
      by_contra! h
      exact hodd n (v - 1) a p hp hp₂ ha h h'
    have hm₇ : m ≤ 7 := by
      by_contra! h
      have hlarge := large_gap_lower_bound (by omega : 8 ≤ m) (by omega : n + 3 ≤ m)
      omega
    rw [hm'] at hm₇
    rcases small_odd_gap hm₇ h' (small_odd_prime_powers hp hp₂ ha hsmall) with h | h
    · exact Or.inl ⟨by omega, h.1⟩
    · exact Or.inr ⟨by omega, h.1⟩

end OMA.R_oeis_a113191_R1
