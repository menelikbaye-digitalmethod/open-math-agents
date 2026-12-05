import OMAStatements.S_oeis_a253647

-- Reduction oeis-a253647.R1 of A253647: Numbers n such that n^k is zeroless for k=0,...,6.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a253647_R1

-- Elementary congruence: modulo 16, a fourth power is either 0 or 1.
-- Multiplying by 5^4 lifts this to the last four decimal digits.
def H1 : Prop :=
  ∀ n : ℕ, 5 ∣ n → n ^ 4 % 10000 = 0 ∨ n ^ 4 % 10000 = 625

-- Fix an even suffix whose six powers pass the two-digit modular sieve.
-- Only the digits above those two places remain to be tested.
def H2 : Prop :=
  ∀ r : ℕ, r < 100 → r % 2 = 0 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

-- The corresponding prefix problem for odd decimal units.
def H3 : Prop :=
  ∀ r : ℕ, r < 100 → r % 2 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

open OMA.S_oeis_a253647 (IsTerm)

private lemma digit_ne_zero {m i : ℕ} (hm : 0 ∉ Nat.digits 10 m) (hi : 10 ^ i ≤ m) :
    m / 10 ^ i % 10 ≠ 0 := by
  have hi' := (Nat.lt_digits_length_iff (b := 10) (k := i) (by norm_num) m).2 hi
  rw [← Nat.getD_digits m i (by norm_num : 2 ≤ 10), List.getD_eq_getElem _ _ hi']
  intro hz
  exact hm (hz ▸ List.getElem_mem hi')

private lemma digits_div100 {m : ℕ} (hm : 0 ∉ Nat.digits 10 m) :
    0 ∉ Nat.digits 10 (m / 100) := by
  by_cases h : m / 100 = 0
  · simp [h]
  · have hm0 : m ≠ 0 := by omega
    have hdiv : m / 10 ≠ 0 := by omega
    rw [Nat.digits_eq_cons_digits_div (by norm_num : 1 < 10) hm0,
      Nat.digits_eq_cons_digits_div (by norm_num : 1 < 10) hdiv,
      Nat.div_div_eq_div_mul] at hm
    intro hzero
    exact hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzero))

private lemma suffix_sieve {n k : ℕ} (hn : IsTerm n) (hn10 : 10 ≤ n)
    (hk : 1 ≤ k) (hk6 : k ≤ 6) :
    10 ≤ (n % 100) ^ k % 100 ∧ (n % 100) ^ k % 10 ≠ 0 := by
  have hsize : 10 ≤ n ^ k := hn10.trans (Nat.le_self_pow (by omega) n)
  have htens := digit_ne_zero (i := 1) (hn k hk6).2 (by simpa using hsize)
  have hunits := digit_ne_zero (i := 0) (hn k hk6).2 (by simpa using (show 1 ≤ n ^ k by omega))
  have hmod : (n % 100) ^ k % 100 = n ^ k % 100 := (Nat.pow_mod n k 100).symm
  have hmod10 : (n % 100) ^ k % 10 = n ^ k % 10 := by omega
  rw [hmod, hmod10]
  have hten : n ^ k / 10 % 10 ≠ 0 := by simpa using htens
  exact ⟨by omega, by simpa using hunits⟩

private lemma five_not_dvd (hcongr : H1) {n : ℕ} (hn : IsTerm n) (hn10 : 10 ≤ n) :
    ¬ 5 ∣ n := by
  intro h5
  have hsize : 10 ^ 3 ≤ n ^ 4 :=
    (by norm_num : (10 : ℕ) ^ 3 ≤ 10 ^ 4).trans (Nat.pow_le_pow_left hn10 4)
  have h := digit_ne_zero (i := 3) (hn 4 (by norm_num)).2 hsize
  have hdigit : n ^ 4 / 1000 % 10 ≠ 0 := by simpa using h
  rcases hcongr n h5 with heq | heq <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a253647.main := by
  intro hcongr heven hodd
  let largeTerms := fun r : ℕ => {n : ℕ | IsTerm n ∧ 10 ≤ n ∧ n % 100 = r}
  have hfinite : ∀ r ∈ Set.Iio (100 : ℕ), (largeTerms r).Finite := by
    intro r hr
    by_cases hexists : (largeTerms r).Nonempty
    · obtain ⟨n, hn, hn10, hres⟩ := hexists
      have h5 : ¬ 5 ∣ r := by
        intro hdiv
        apply five_not_dvd hcongr hn hn10
        rw [← Nat.mod_add_div n 100, hres]
        exact Nat.dvd_add hdiv
          ((show 5 ∣ 100 by norm_num).trans (Nat.dvd_mul_right 100 (n / 100)))
      have hsieve (k : ℕ) (hk : 1 ≤ k) (hk6 : k ≤ 6) :
          10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0 :=
        hres ▸ suffix_sieve hn hn10 hk hk6
      have hprefix : Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
          0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)} := by
        by_cases hp : r % 2 = 0
        · exact heven r hr hp h5 hsieve
        · exact hodd r hr (by omega) h5 hsieve
      refine (hprefix.image (fun q => 100 * q + r)).subset ?_
      rintro m ⟨hm, _, hmres⟩
      have hsplit : 100 * (m / 100) + r = m := by
        simpa only [hmres, Nat.add_comm] using Nat.mod_add_div m 100
      refine ⟨m / 100, ?_, hsplit⟩
      intro k _ hk6
      rw [hsplit]
      exact digits_div100 (hm k hk6).2
    · rw [Set.not_nonempty_iff_eq_empty.mp hexists]
      exact Set.finite_empty
  refine ((Set.finite_Iio (10 : ℕ)).union ((Set.finite_Iio (100 : ℕ)).biUnion hfinite)).subset ?_
  intro n hn
  by_cases hn10 : n < 10
  · exact Or.inl hn10
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n % 100, Nat.mod_lt _ (by norm_num), hn, by omega, rfl⟩)

end OMA.R_oeis_a253647_R1
