import OMAReductions.R_OeisA233544_conjecture_3_R1

/-!
# Parity and odd-`σ(k)` reduction of `OeisA233544.conjecture_3.R1.H2`

For `n > 401`, whenever `k > 0` and `m = n - k > 2`, Euler's totient `φ(m)` is even,
so `4 ∣ φ(m)^2` and `φ(m)^2 ≥ 4`. Consequently `σ(k) + φ(m)^2 > 2`, so primality forces
`σ(k)` to be odd, which happens when `k = r^2` or `k = 2 * r^2`.

We prove these parity and lower-bound facts for `σ(k)` and `φ(m)^2`, and split `n > 401`
into two subcases:
* `H1`: `n > 401` even, admitting a witness `k ∈ {r^2, 2 * r^2}` with `k + 2 < n`;
* `H2`: `n > 401` odd, admitting a witness `k ∈ {r^2, 2 * r^2}` with `k + 2 < n`.
-/

namespace OMA.R_OeisA233544_conjecture_3_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma odd_sum_range_two_pow (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), 2 ^ i) := by
  rw [Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range e, 2 ^ i, ?_⟩
  simp [pow_succ', Finset.mul_sum]

private lemma odd_sum_range_odd_pow {p a : ℕ} (hp : Odd p) :
    Odd (∑ i ∈ Finset.range (2 * a + 1), p ^ i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hp1 : Odd (p ^ (2 * a + 1)) := hp.pow
    have hp2 : Odd (p ^ (2 * a + 2)) := hp.pow
    exact ih.add_even (hp1.add_odd hp2)

private lemma odd_sigma_one_sq {r : ℕ} (hr : 0 < r) : Odd (σ 1 (r ^ 2)) := by
  have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hne]
  refine Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hfac : (r ^ 2).factorization p = 2 * r.factorization p := by
    simp [Nat.factorization_pow]
  simp only [mul_one, hfac]
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact odd_sum_range_two_pow (2 * r.factorization 2)
  · exact odd_sum_range_odd_pow hp_odd

private lemma odd_sigma_one_two_mul_sq {r : ℕ} (hr : 0 < r) : Odd (σ 1 (2 * r ^ 2)) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hne : 2 * r ^ 2 ≠ 0 := mul_ne_zero (by decide) hr2
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hne]
  refine Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  simp only [mul_one]
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact odd_sum_range_two_pow ((2 * r ^ 2).factorization 2)
  · have hndvd : ¬ p ∣ 2 := by
      intro hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have h2 : 2 ≤ p := hp.two_le
      have : p = 2 := by omega
      subst this
      exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
    have hfac2 : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    have hfac : (2 * r ^ 2).factorization p = 2 * r.factorization p := by
      rw [Nat.factorization_mul (by decide) hr2]
      simp [hfac2, Nat.factorization_pow]
    rw [hfac]
    exact odd_sum_range_odd_pow hp_odd

private lemma four_dvd_totient_sq_of_two_lt {m : ℕ} (hm : 2 < m) : 4 ∣ m.totient ^ 2 := by
  rcases Nat.totient_even hm with ⟨t, ht⟩
  refine ⟨t ^ 2, ?_⟩
  rw [ht]
  ring

private lemma four_le_totient_sq_of_two_lt {m : ℕ} (hm : 2 < m) : 4 ≤ m.totient ^ 2 := by
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  exact Nat.le_of_dvd (pow_pos hpos 2) (four_dvd_totient_sq_of_two_lt hm)

private lemma sigma_add_totient_sq_gt_two_and_odd {k m : ℕ} (hk : 0 < k) (hm : 2 < m)
    (hodd : Odd (σ 1 k)) :
    2 < σ 1 k + m.totient ^ 2 ∧ Odd (σ 1 k + m.totient ^ 2) := by
  have hs : 0 < σ 1 k := sigma_pos 1 k hk.ne'
  have hm4 : 4 ≤ m.totient ^ 2 := four_le_totient_sq_of_two_lt hm
  have hm_even : Even (m.totient ^ 2) :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (four_dvd_totient_sq_of_two_lt hm))
  exact ⟨by omega, hodd.add_even hm_even⟩

/-- Even `n > 401`: existence of a square or twice-square `k` with `m = n - k > 2`
producing an odd prime `σ(k) + φ(m)^2 > 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 401 < n → Even n →
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2))

/-- Odd `n > 401`: existence of a square or twice-square `k` with `m = n - k > 2`
producing an odd prime `σ(k) + φ(m)^2 > 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 401 < n → Odd n →
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2))

theorem main : H1 → H2 → OMA.R_OeisA233544_conjecture_3_R1.H2 := by
  intro h1 h2 n _ hn
  have hcase : ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2)) := by
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he
    · exact h2 n hn ho
  rcases hcase with ⟨k, r, hr, hkr, hk2, hprime⟩
  have hk_pos : 0 < k := by
    rcases hkr with rfl | rfl
    · exact pow_pos hr 2
    · exact mul_pos (by decide) (pow_pos hr 2)
  have hodd_sigma : Odd (σ 1 k) := by
    rcases hkr with rfl | rfl
    · exact odd_sigma_one_sq hr
    · exact odd_sigma_one_two_mul_sq hr
  have hm_gt2 : 2 < n - k := by omega
  have ⟨hgt2, hodd⟩ := sigma_add_totient_sq_gt_two_and_odd hk_pos hm_gt2 hodd_sigma
  exact ⟨k, n - k, hk_pos, by omega, by omega, hprime hgt2 hodd⟩

end OMA.R_OeisA233544_conjecture_3_R1_H2_R1
