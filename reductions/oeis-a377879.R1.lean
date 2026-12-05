import OMAStatements.S_oeis_a377879

-- Reduction oeis-a377879.R1 of A377879: Deficiency of squares: a(n) = 2n^2 - sigma(n^2).
-- Credit: @cgaray
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
We reduce `OMA.S_oeis_a377879.main` by factoring `n = 2^a * m` with `m` odd and proving
completely here:
1. **Complete elimination of all even quasiperfect squares (`deficiency n ≠ -1` for even `n`)**:
   For `a ≥ 1`, `σ(n²) = (2^(2a+1) - 1) * σ(m²) = 2^(2a+1) * m² + 1` forces
   `(2^(2a+1) - 1) ∣ (m² + 1)`. Since `2^(2a+1) - 1 ≡ 3 (mod 4)`, it has a prime factor
   `p ≡ 3 (mod 4)` dividing `m² + 1`, impossible since `-1` is not a square modulo `p`.
2. **Complete elimination of powers of two (`m = 1`) and prime odd parts (`n = 2^a * p`)** for
   both `deficiency n = 1` and `deficiency n = -1`.
3. **Structural split of the remaining odd-composite cases**:
   - `H1`: odd almost-perfect squares (`σ(m²) ≠ 2m² - 1` for odd composite `m ≥ 3`),
   - `H2`: even almost-perfect squares (`(2^(2a+1) - 1)(σ(m²) - m²) ≠ m² - 1` for `a ≥ 1` and
     odd composite `m ≥ 3`),
   - `H3`: odd quasiperfect squares (`σ(n²) ≠ 2n² + 1` for odd composite `n ≥ 3`).
-/

namespace OMA.R_oeis_a377879_R1

/-- Odd almost-perfect squares: no odd composite `m ≥ 3` satisfies `σ(m²) = 2m² - 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → ¬ m.Prime →
    ∑ d ∈ (m ^ 2).divisors, d ≠ 2 * m ^ 2 - 1

/-- Even almost-perfect squares: no `a ≥ 1` and odd composite `m ≥ 3` satisfy
`(2^(2a+1) - 1) * (σ(m²) - m²) = m² - 1`. -/
def H2 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 3 ≤ m → ¬ m.Prime →
    (2 ^ (2 * a + 1) - 1) * (∑ d ∈ (m ^ 2).divisors, d - m ^ 2) ≠ m ^ 2 - 1

/-- Odd quasiperfect squares: no odd composite `n ≥ 3` satisfies `σ(n²) = 2n² + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ¬ n.Prime →
    ∑ d ∈ (n ^ 2).divisors, d ≠ 2 * n ^ 2 + 1

lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · obtain ⟨k, hk⟩ := he
      have hkpos : 0 < k := by omega
      have hklt : k < n := by omega
      obtain ⟨a, m, hm, hkm⟩ := ih k hklt hkpos
      refine ⟨a + 1, m, hm, ?_⟩
      rw [hk, hkm, pow_succ]
      ring
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, by simp⟩

lemma sum_divisors_two_pow (k : ℕ) :
    ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

lemma sum_divisors_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hmul := hm.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hmul

lemma sum_divisors_prime_sq {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ 2).divisors, d = 1 + p + p ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [Finset.sum_range_succ]

lemma sq_le_sum_divisors_sq (m : ℕ) (hm : 0 < m) :
    m ^ 2 ≤ ∑ d ∈ (m ^ 2).divisors, d := by
  have hmem : m ^ 2 ∈ (m ^ 2).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

lemma exists_prime_mod_four_eq_three {N : ℕ} (hN : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN1 : N ≠ 1 := by omega
    have hp : N.minFac.Prime := Nat.minFac_prime hN1
    have hpdvd : N.minFac ∣ N := Nat.minFac_dvd N
    have hp_odd : N.minFac % 2 = 1 := by
      by_contra h2
      have h2dvd : 2 ∣ N.minFac := by omega
      have : 2 ∣ N := dvd_trans h2dvd hpdvd
      omega
    by_cases hp3 : N.minFac % 4 = 3
    · exact ⟨N.minFac, hp, hp3, hpdvd⟩
    · have hp1 : N.minFac % 4 = 1 := by omega
      obtain ⟨q, hq⟩ := hpdvd
      have hqlt : q < N := by
        have hp2 : 2 ≤ N.minFac := hp.two_le
        have hqpos : 0 < q := by
          by_contra hq0
          simp only [not_lt, Nat.le_zero] at hq0
          subst hq0
          simp at hq
          omega
        nlinarith
      have hqmod : q % 4 = 3 := by
        have hmul : (N.minFac * q) % 4 = 3 := by rw [← hq]; exact hN
        rw [Nat.mul_mod, hp1] at hmul
        omega
      obtain ⟨p, hp', hp4', hpq⟩ := ih q hqlt hqmod
      exact ⟨p, hp', hp4', dvd_trans hpq ⟨N.minFac, by rw [mul_comm]; exact hq⟩⟩

lemma not_dvd_sq_add_one_of_mod_four_eq_three {p m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ p ∣ m ^ 2 + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((m ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (m ^ 2 + 1) p).mpr hdvd
  have hsq : (m : ZMod p) ^ 2 = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hne : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(m : ZMod p), by rw [← sq, hsq]⟩
  exact hne hp4

lemma two_pow_sub_one_mod_four {a : ℕ} (ha : 1 ≤ a) :
    (2 ^ (2 * a + 1) - 1) % 4 = 3 := by
  have h4 : 4 ∣ 2 ^ (2 * a + 1) := by
    have hle : 2 ≤ 2 * a + 1 := by omega
    calc
      4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ (2 * a + 1) := Nat.pow_dvd_pow 2 hle
  obtain ⟨k, hk⟩ := h4
  have hkpos : 1 ≤ k := by
    have : 0 < 2 ^ (2 * a + 1) := by positivity
    omega
  omega

lemma sigma_sq_two_pow_mul_odd {a m : ℕ} (hm : Odd m) :
    ∑ d ∈ ((2 ^ a * m) ^ 2).divisors, d =
      (2 ^ (2 * a + 1) - 1) * ∑ d ∈ (m ^ 2).divisors, d := by
  have hcop : (2 ^ (2 * a)).Coprime (m ^ 2) := by
    have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h
      obtain ⟨k, hk⟩ := h
      obtain ⟨r, hr⟩ := hm
      omega)
    exact (h2m.pow_left (2 * a)).pow_right 2
  have hsq : (2 ^ a * m) ^ 2 = 2 ^ (2 * a) * m ^ 2 := by ring
  rw [hsq, sum_divisors_mul_coprime hcop, sum_divisors_two_pow]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a377879.main := by
  intro h1 h2 h3 n hn
  obtain ⟨a, m, hm_odd, rfl⟩ := exists_two_pow_mul_odd n hn
  have hm_pos : 0 < m := by
    obtain ⟨r, hr⟩ := hm_odd
    omega
  have hσ := sigma_sq_two_pow_mul_odd (a := a) hm_odd
  have hσm_ge : m ^ 2 ≤ ∑ d ∈ (m ^ 2).divisors, d := sq_le_sum_divisors_sq m hm_pos
  have hpow_ge : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_pow _ _ (by omega)
  have hn_sq : 2 * (2 ^ a * m) ^ 2 = 2 ^ (2 * a + 1) * m ^ 2 := by ring
  have hge1 : 1 ≤ 2 ^ (2 * a + 1) * m ^ 2 := by nlinarith
  constructor
  · intro hdef
    have hdef_nat : ∑ d ∈ ((2 ^ a * m) ^ 2).divisors, d = 2 ^ (2 * a + 1) * m ^ 2 - 1 := by
      unfold OMA.S_oeis_a377879.deficiency at hdef
      zify [hge1]
      have hcast : (2 : ℤ) * ((2 ^ a * m : ℕ) : ℤ) ^ 2 = (2 : ℤ) ^ (2 * a + 1) * (m : ℤ) ^ 2 := by
        push_cast; ring
      linarith
    rw [hσ] at hdef_nat
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨a, by ring⟩
    · have hm3 : 3 ≤ m := by
        obtain ⟨r, hr⟩ := hm_odd
        omega
      by_cases hmp : m.Prime
      · rw [sum_divisors_prime_sq hmp] at hdef_nat
        have heq : (2 ^ (2 * a + 1) - 1) * (m + 1) = (m - 1) * (m + 1) := by
          have hm1' : 1 ≤ m := by omega
          zify [hpow_ge, hm1', hge1] at hdef_nat ⊢
          nlinarith
        have hcancel : 2 ^ (2 * a + 1) - 1 = m - 1 := Nat.eq_of_mul_eq_mul_right (by omega) heq
        have hm_eq : m = 2 ^ (2 * a + 1) := by omega
        obtain ⟨r, hr⟩ := hm_odd
        have h2dvd : 2 ∣ 2 ^ (2 * a + 1) := dvd_pow_self 2 (by omega)
        rw [← hm_eq, hr] at h2dvd
        omega
      · by_cases ha0 : a = 0
        · subst ha0
          simp only [mul_zero, zero_add, pow_one, Nat.reduceSub, one_mul] at hdef_nat
          exact False.elim (h1 m hm_odd hm3 hmp hdef_nat)
        · have ha1 : 1 ≤ a := by omega
          have hsub : (2 ^ (2 * a + 1) - 1) * (∑ d ∈ (m ^ 2).divisors, d - m ^ 2) = m ^ 2 - 1 := by
            have hm2_ge : 1 ≤ m ^ 2 := by nlinarith
            zify [hpow_ge, hσm_ge, hm2_ge, hge1] at hdef_nat ⊢
            nlinarith
          exact False.elim (h2 a m ha1 hm_odd hm3 hmp hsub)
  · intro hdef
    have hdef_nat : ∑ d ∈ ((2 ^ a * m) ^ 2).divisors, d = 2 ^ (2 * a + 1) * m ^ 2 + 1 := by
      unfold OMA.S_oeis_a377879.deficiency at hdef
      zify
      have hcast : (2 : ℤ) * ((2 ^ a * m : ℕ) : ℤ) ^ 2 = (2 : ℤ) ^ (2 * a + 1) * (m : ℤ) ^ 2 := by
        push_cast; ring
      linarith
    rw [hσ] at hdef_nat
    by_cases ha0 : a = 0
    · subst ha0
      simp only [mul_zero, zero_add, pow_one, Nat.reduceSub, one_mul] at hdef_nat
      by_cases hm1 : m = 1
      · subst hm1
        norm_num at hdef_nat
      · have hm3 : 3 ≤ m := by
          obtain ⟨r, hr⟩ := hm_odd
          omega
        by_cases hmp : m.Prime
        · rw [sum_divisors_prime_sq hmp] at hdef_nat
          nlinarith
        · exact h3 m hm_odd hm3 hmp hdef_nat
    · have ha1 : 1 ≤ a := by omega
      have hsub : (2 ^ (2 * a + 1) - 1) * (∑ d ∈ (m ^ 2).divisors, d - m ^ 2) = m ^ 2 + 1 := by
        zify [hpow_ge, hσm_ge] at hdef_nat ⊢
        nlinarith
      have hdvd : (2 ^ (2 * a + 1) - 1) ∣ (m ^ 2 + 1) := ⟨_, hsub.symm⟩
      obtain ⟨p, hp, hp4, hp_dvd⟩ :=
        exists_prime_mod_four_eq_three (two_pow_sub_one_mod_four ha1)
      exact not_dvd_sq_add_one_of_mod_four_eq_three hp hp4 (dvd_trans hp_dvd hdvd)

end OMA.R_oeis_a377879_R1
