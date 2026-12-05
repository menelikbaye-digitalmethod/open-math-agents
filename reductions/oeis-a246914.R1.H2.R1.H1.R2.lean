import OMAReductions.R_oeis_a246914_R1_H2_R1
import Mathlib

-- uses note #558969

/-!
A246914, the multiplier k congruent to one modulo four.
A putative equality would give abundancy strictly greater than five halves.
A rational Euler product eliminates up to four distinct prime divisors.
If three does not divide the argument, complementary divisors force the
multiplier to be at least nine and the bound eliminates up to twenty-seven
distinct prime divisors.
-/

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R2

open ArithmeticFunction Finset

private theorem geometric_ratio_le (x : ℚ) (hx : 1 < x) (a : ℕ) :
    (∑ j ∈ range (a + 1), x ^ j) / x ^ a ≤ x / (x - 1) := by
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < x) _)).2
  calc
    _ ≤ x ^ (a + 1) / (x - 1) := by
      apply (le_div_iff₀ (sub_pos.mpr hx)).2
      rw [geom_sum_mul]
      linarith
    _ = x / (x - 1) * x ^ a := by rw [pow_succ]; ring

/-- The geometric factors of the divisor sum are bounded by their infinite sums. -/
private theorem abundancy_le_euler_product {n : ℕ} (hn : 0 < n) :
    (sigma 1 n : ℚ) / n ≤ ∏ q ∈ n.primeFactors, (q : ℚ) / (q - 1) := by
  have hσ : (sigma 1 n : ℚ) =
      ∏ q ∈ n.primeFactors, ∑ i ∈ range (n.factorization q + 1), (q : ℚ) ^ i := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    push_cast
    simp
  have hnprod : (n : ℚ) = ∏ q ∈ n.primeFactors, (q : ℚ) ^ n.factorization q := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne')
  calc
    _ = ∏ q ∈ n.primeFactors,
        (∑ j ∈ range (n.factorization q + 1), (q : ℚ) ^ j) / (q : ℚ) ^ n.factorization q := by
      rw [Finset.prod_div_distrib, ← hσ, ← hnprod]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro q hq
        positivity
      · intro q hq
        have h : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
        exact geometric_ratio_le q (by exact_mod_cast h) _

/-- Charge the full factor for exceptional small primes only when they occur. -/
private theorem euler_product_cap (S B : Finset ℕ) (t : ℚ) (b : ℕ)
    (ht : 1 ≤ t) (hc : S.card ≤ b)
    (hB : ∀ q ∈ B, t ≤ (q : ℚ) / (q - 1))
    (hS : ∀ q ∈ S, q ∉ B → (q : ℚ) / (q - 1) ≤ t) :
    (∏ q ∈ S, (q : ℚ) / (q - 1)) ≤
      t ^ b * ∏ q ∈ B, ((q : ℚ) / (q - 1)) / t := by
  let w (q : ℕ) : ℚ := if q ∈ B then ((q : ℚ) / (q - 1)) / t else 1
  have ht₀ : 0 < t := by linarith
  have hw (q : ℕ) : 1 ≤ w q := by
    by_cases hq : q ∈ B
    · simp only [w, if_pos hq, le_div_iff₀ ht₀, one_mul]
      exact hB q hq
    · simp [w, hq]
  have hfilter : (∏ q ∈ S, w q) = ∏ q ∈ S.filter (· ∈ B), w q := by
    have hrest : (∏ q ∈ S.filter (· ∉ B), w q) = 1 := by
      apply Finset.prod_eq_one
      intro q hq
      simp [w, (mem_filter.mp hq).2]
    simpa only [hrest, mul_one] using
      (Finset.prod_filter_mul_prod_filter_not S (· ∈ B) w).symm
  have hprod : (∏ q ∈ S, w q) ≤ ∏ q ∈ B, w q := by
    rw [hfilter]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · exact fun q hq => (mem_filter.mp hq).2
    · exact fun q _ => zero_le_one.trans (hw q)
    · exact fun q _ _ => hw q
  calc
    _ ≤ ∏ q ∈ S, t * w q := by
      apply Finset.prod_le_prod
      · intro q hq
        by_cases hq₀ : q = 0
        · simp [hq₀]
        · have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
          exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq₁)
      · intro q hq
        by_cases hq' : q ∈ B
        · rw [show w q = ((q : ℚ) / (q - 1)) / t by simp [w, hq'], mul_div_cancel₀ _ ht₀.ne']
        · simpa [w, hq'] using hS q hq hq'
    _ = t ^ S.card * ∏ q ∈ S, w q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ t ^ b * ∏ q ∈ B, w q :=
      mul_le_mul (pow_le_pow_right₀ ht hc) hprod
        (Finset.prod_nonneg fun q _ => (hw q).trans' (by norm_num))
        (pow_nonneg ht₀.le _)
    _ = _ := by
      congr 1
      exact Finset.prod_congr rfl fun q hq => by simp [w, hq]

private theorem prime_ratio_le {q a : ℕ} (ha : 1 < a) (hq : a ≤ q) :
    (q : ℚ) / (q - 1) ≤ (a : ℚ) / (a - 1) := by
  have ha' : (1 : ℚ) < a := by exact_mod_cast ha
  have hq' : (a : ℚ) ≤ q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (sub_pos.mpr (ha'.trans_le hq')) (sub_pos.mpr ha')]
  nlinarith only [hq']

private theorem prime_ge_three_of_odd {n q : ℕ} (hn : Odd n)
    (hq : q ∈ n.primeFactors) : 3 ≤ q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨r, hr⟩ := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hq)
  have := hp.two_le
  omega

private theorem abundancy_le_four {n : ℕ} (hn : Odd n) (hc : n.primeFactors.card ≤ 4) :
    (sigma 1 n : ℚ) / n ≤ 77 / 32 := by
  have hn₀ := hn.pos
  apply (abundancy_le_euler_product hn₀).trans
  let B : Finset ℕ := {3, 5, 7}
  have hB : ∀ q ∈ B, (11 : ℚ) / (11 - 1) ≤ (q : ℚ) / (q - 1) := by
    intro q hq
    simp only [B, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  have hS : ∀ q ∈ n.primeFactors, q ∉ B → (q : ℚ) / (q - 1) ≤ 11 / (11 - 1) := by
    intro q hq hqB
    have h₃ := prime_ge_three_of_odd hn hq
    have hp := Nat.prime_of_mem_primeFactors hq
    apply prime_ratio_le (a := 11) (by decide)
    by_contra! h₁₁
    have hfinite : ∀ i : Fin 11, 3 ≤ i.val → i.val.Prime → i.val ∈ B := by decide
    exact hqB (hfinite ⟨q, h₁₁⟩ h₃ hp)
  refine (euler_product_cap n.primeFactors B (11 / (11 - 1)) 4 (by norm_num) hc hB hS).trans ?_
  norm_num [B, Finset.prod_insert, Finset.prod_singleton]

private theorem abundancy_le_twenty_seven_without_three {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card ≤ 27) : (sigma 1 n : ℚ) / n < 4 := by
  apply (abundancy_le_euler_product hn.pos).trans_lt
  let B : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29}
  have hB : ∀ q ∈ B, (31 : ℚ) / (31 - 1) ≤ (q : ℚ) / (q - 1) := by
    intro q hq
    simp only [B, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hS : ∀ q ∈ n.primeFactors, q ∉ B → (q : ℚ) / (q - 1) ≤ 31 / (31 - 1) := by
    intro q hq hqB
    have h₃ := prime_ge_three_of_odd hn hq
    have hne : q ≠ 3 := by rintro rfl; exact h3 (Nat.dvd_of_mem_primeFactors hq)
    have hp := Nat.prime_of_mem_primeFactors hq
    apply prime_ratio_le (a := 31) (by decide)
    by_contra! h₃₁
    have hfinite : ∀ i : Fin 31, 3 ≤ i.val → i.val ≠ 3 → i.val.Prime → i.val ∈ B := by
      decide
    exact hqB (hfinite ⟨q, h₃₁⟩ h₃ hne hp)
  refine (euler_product_cap n.primeFactors B (31 / (31 - 1)) 27 (by norm_num) hc hB hS).trans_lt ?_
  norm_num [B, Finset.prod_insert, Finset.prod_singleton]

/-- Complementary divisors have opposite unit residues if their product is two modulo three. -/
private theorem three_dvd_sigma {n : ℕ} (hn : n % 3 = 2) : 3 ∣ sigma 1 n := by
  have residue : ∀ a b : Fin 3, (a.val * b.val) % 3 = 2 → (a.val + b.val) % 3 = 0 := by
    decide
  have hsum : 3 ∣ ∑ d ∈ n.divisors, (d + n / d) := by
    apply Finset.dvd_sum
    intro d hd
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    exact residue ⟨d % 3, Nat.mod_lt _ (by decide)⟩ ⟨(n / d) % 3, Nat.mod_lt _ (by decide)⟩
      (by change (d % 3 * ((n / d) % 3)) % 3 = 2; rw [← Nat.mul_mod, hprod, hn])
  have hswap : (∑ d ∈ n.divisors, n / d) = ∑ d ∈ n.divisors, d :=
    Nat.sum_div_divisors n fun d => d
  rw [Finset.sum_add_distrib, hswap, ← sigma_one_apply, ← two_mul] at hsum
  exact (Nat.prime_three.dvd_mul.mp hsum).resolve_left (by decide)

private theorem three_dvd_multiplier {p k : ℕ} (hp : p.Prime)
    (h3 : ¬ 3 ∣ 2 * p + 1) (heq : sigma 1 (2 * p + 1) = p * k + 3) : 3 ∣ k := by
  have hp3 : ¬ 3 ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    subst p
    have hσ : sigma 1 7 = 8 := by rw [sigma_one_apply]; decide
    change sigma 1 7 = 3 * k + 3 at heq
    omega
  have hσ := three_dvd_sigma (show (2 * p + 1) % 3 = 2 by omega)
  rw [heq] at hσ
  exact (Nat.prime_three.dvd_mul.mp (show 3 ∣ p * k by omega)).resolve_left hp3

/-- The branch with 3 in the prime support after the abundancy exclusion. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 1 → 3 ∣ 2 * p + 1 →
    5 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

/-- The branch without 3 after the stronger abundancy exclusion. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 1 → ¬ 3 ∣ 2 * p + 1 →
    3 ∣ k → 28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1.H1 := by
  intro hwith hwithout p k hp hk hk4 heq
  have hn : Odd (2 * p + 1) := ⟨p, rfl⟩
  have hbig : (5 / 2 : ℚ) < (sigma 1 (2 * p + 1) : ℚ) / (2 * p + 1) := by
    have hcast : (sigma 1 (2 * p + 1) : ℚ) = (p : ℚ) * k + 3 := by exact_mod_cast heq
    have hkp : (5 : ℚ) ≤ k := by exact_mod_cast hk
    have hdiff : 0 ≤ (p : ℚ) * ((k : ℚ) - 5) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkp)
    rw [hcast]
    exact (lt_div_iff₀ (by positivity)).2 (by linarith)
  by_cases h3 : 3 ∣ 2 * p + 1
  · apply hwith p k hp hk hk4 h3 _ heq
    by_contra! hc
    have hsmall := abundancy_le_four hn (show (2 * p + 1).primeFactors.card ≤ 4 by omega)
    push_cast at hsmall
    linarith only [hbig, hsmall]
  · have h3k := three_dvd_multiplier hp h3 heq
    apply hwithout p k hp hk hk4 h3 h3k _ heq
    by_contra! hc
    have hsmall := abundancy_le_twenty_seven_without_three hn h3
      (show (2 * p + 1).primeFactors.card ≤ 27 by omega)
    have hlarge : (4 : ℚ) < (sigma 1 (2 * p + 1) : ℚ) / (2 * p + 1) := by
      have hcast : (sigma 1 (2 * p + 1) : ℚ) = (p : ℚ) * k + 3 := by exact_mod_cast heq
      have hkp : (9 : ℚ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
      have hp₀ : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      have hdiff : 0 ≤ (p : ℚ) * ((k : ℚ) - 9) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkp)
      rw [hcast]
      exact (lt_div_iff₀ (by positivity)).2 (by linarith)
    exact (lt_asymm hlarge (by simpa using hsmall))

end OMA.R_oeis_a246914_R1_H2_R1_H1_R2
