import OMAReductions.R_OeisA215926_conjecture_1_R1
import Mathlib

/-!
For an odd almost-perfect number other than 1, separate the branches by the
least prime among 3, 5 and 7. In each branch excluding 3, the largest
permitted Euler factors give a lower bound on the number of prime factors.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R3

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

private theorem abundancy_le_cutoff {n a cut b : ℕ} (hn : 0 < n) (hcut : 1 < cut)
    (hc : n.primeFactors.card ≤ b) (B : Finset ℕ)
    (hB : ∀ q ∈ B, 1 < q ∧ q ≤ cut)
    (ha : ∀ q ∈ n.primeFactors, a ≤ q)
    (hsmall : ∀ q : Fin cut, a ≤ q.val → q.val.Prime → q.val ∈ B) :
    (sigma 1 n : ℚ) / n ≤ (cut / ((cut : ℚ) - 1)) ^ b *
      ∏ q ∈ B, ((q : ℚ) / (q - 1)) / (cut / ((cut : ℚ) - 1)) := by
  apply (abundancy_le_euler_product hn).trans
  refine euler_product_cap n.primeFactors B _ _ ?_ hc ?_ ?_
  · have h : (1 : ℚ) < cut := by exact_mod_cast hcut
    exact (le_div_iff₀ (by linarith)).2 (by linarith)
  · intro q hq
    exact prime_ratio_le (hB q hq).1 (hB q hq).2
  · intro q hq hqB
    apply prime_ratio_le hcut
    by_contra! hqcut
    exact hqB (hsmall ⟨q, hqcut⟩ (ha q hq) (Nat.prime_of_mem_primeFactors hq))

private theorem prime_ge_without_three {n q : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (hq : q ∈ n.primeFactors) : 5 ≤ q := by
  have hq₃ := prime_ge_three_of_odd hn hq
  have hqodd := Nat.odd_iff.mp (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
  have hne : q ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
  omega

private theorem prime_ge_without_three_five {n q : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (h5 : ¬ 5 ∣ n) (hq : q ∈ n.primeFactors) : 7 ≤ q := by
  have hq₅ := prime_ge_without_three hn h3 hq
  have hqodd := Nat.odd_iff.mp (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
  have hne : q ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hq)
  omega

private theorem prime_ge_without_three_five_seven {n q : ℕ} (hn : Odd n)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (hq : q ∈ n.primeFactors) : 11 ≤ q := by
  have hq₇ := prime_ge_without_three_five hn h3 h5 hq
  have hqodd := Nat.odd_iff.mp (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
  have hne : q ≠ 7 := fun h => h7 (h ▸ Nat.dvd_of_mem_primeFactors hq)
  have hne9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ Nat.prime_of_mem_primeFactors hq)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem finiteAlmost :
    ∀ n : Fin 150, 1 < n.val → n.val % 2 = 1 → n.val % 3 ≠ 0 →
      1 + sigma 1 n.val ≠ 2 * n.val := by
  simp only [sigma_one_apply]
  decide

private theorem lowerAbundancy {n : ℕ} (hn : Odd n) (hn1 : 1 < n)
    (h3 : ¬ 3 ∣ n) (heq : 1 + sigma 1 n = 2 * n) :
    (299 / 150 : ℚ) ≤ (sigma 1 n : ℚ) / n := by
  have hlarge : 150 ≤ n := by
    by_contra! h
    exact finiteAlmost ⟨n, h⟩ hn1 (Nat.odd_iff.mp hn) (fun hz => h3 (Nat.dvd_iff_mod_eq_zero.mpr hz)) heq
  have hn' : (150 : ℚ) ≤ n := by exact_mod_cast hlarge
  have heq' : (1 : ℚ) + sigma 1 n = 2 * n := by exact_mod_cast heq
  apply (le_div_iff₀ (show (0 : ℚ) < n by positivity)).2
  linarith only [hn', heq']

set_option maxHeartbeats 2000000 in
private theorem upperAbundancy6 {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card ≤ 6) : (sigma 1 n : ℚ) / n < 299 / 150 := by
  let B : Finset ℕ := {5, 7, 11, 13, 17}
  have hB : ∀ q ∈ B, 1 < q ∧ q ≤ 19 := by
    intro q hq
    simp only [B, mem_insert, mem_singleton] at hq
    omega
  have hsmall : ∀ q : Fin 19, 5 ≤ q.val → q.val.Prime → q.val ∈ B := by decide
  refine (abundancy_le_cutoff hn.pos (a := 5) (cut := 19) (by decide) hc B hB
    (fun _ hq => prime_ge_without_three hn h3 hq) hsmall).trans_lt ?_
  norm_num [B, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 2000000 in
private theorem upperAbundancy14 {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hc : n.primeFactors.card ≤ 14) : (sigma 1 n : ℚ) / n < 299 / 150 := by
  let B : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
  have hB : ∀ q ∈ B, 1 < q ∧ q ≤ 59 := by
    intro q hq
    simp only [B, mem_insert, mem_singleton] at hq
    omega
  have hsmall : ∀ q : Fin 59, 7 ≤ q.val → q.val.Prime → q.val ∈ B := by decide
  refine (abundancy_le_cutoff hn.pos (a := 7) (cut := 59) (by decide) hc B hB
    (fun _ hq => prime_ge_without_three_five hn h3 h5 hq) hsmall).trans_lt ?_
  norm_num [B, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem upperAbundancy26 {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n)
    (hc : n.primeFactors.card ≤ 26) : (sigma 1 n : ℚ) / n < 299 / 150 := by
  let B : Finset ℕ := {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109}
  have hB : ∀ q ∈ B, 1 < q ∧ q ≤ 113 := by
    intro q hq
    simp only [B, mem_insert, mem_singleton] at hq
    omega
  have hsmall : ∀ q : Fin 113, 11 ≤ q.val → q.val.Prime → q.val ∈ B := by decide
  refine (abundancy_le_cutoff hn.pos (a := 11) (cut := 113) (by decide) hc B hB
    (fun _ hq => prime_ge_without_three_five_seven hn h3 h5 h7 hq) hsmall).trans_lt ?_
  norm_num [B, Finset.prod_insert, Finset.prod_singleton]

/-- The branch whose prime factors include 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ∣ n → 1 + sigma 1 n ≠ 2 * n

/-- The branch whose smallest prime factor is 5. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬ 3 ∣ n → 5 ∣ n → 7 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

/-- The branch whose smallest prime factor is 7. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → ¬ 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n → 15 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

/-- The branch whose prime factors are at least 11. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n → 27 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA215926_conjecture_1_R1.H1 := by
  intro h3 h5 h7 hlarge n hn heq
  by_contra h1
  have hn1 : 1 < n := by have := hn.pos; omega
  by_cases hd3 : 3 ∣ n
  · exact h3 n hn hd3 heq
  have hl := lowerAbundancy hn hn1 hd3 heq
  by_cases hd5 : 5 ∣ n
  · apply h5 n hn hd3 hd5 _ heq
    by_contra! hs
    exact (upperAbundancy6 hn hd3 (by omega)).not_ge hl
  by_cases hd7 : 7 ∣ n
  · apply h7 n hn hd3 hd5 hd7 _ heq
    by_contra! hs
    exact (upperAbundancy14 hn hd3 hd5 (by omega)).not_ge hl
  · apply hlarge n hn1 hn hd3 hd5 hd7 _ heq
    by_contra! hs
    exact (upperAbundancy26 hn hd3 hd5 hd7 (by omega)).not_ge hl

end OMA.R_OeisA215926_conjecture_1_R1_H1_R3

