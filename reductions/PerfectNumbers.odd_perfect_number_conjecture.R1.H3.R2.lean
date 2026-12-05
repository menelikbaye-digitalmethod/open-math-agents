import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1

/-! Split by the exponent of the least prime divisor of an odd perfect number. -/

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H3.R2 of step PerfectNumbers.odd_perfect_number_conjecture.R1.H3
-- Credit: @Alewawa

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2

open scoped BigOperators

/-- The least prime occurs to exponent two, and its divisor sum is a prime divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    19 ≤ p → n.factorization p = 2 →
      Nat.Prime (p ^ 2 + p + 1) → (p ^ 2 + p + 1) ∣ n → False

/-- The least prime occurs to even exponent at least four, and its divisor sum divides the number. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    let e := n.factorization p
    19 ≤ p → 4 ≤ e → Even e → (∑ i ∈ Finset.range (e + 1), p ^ i) ∣ n → False

private theorem add_one_dvd_even_geom_sum (p k : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    simp only [Finset.sum_range_succ]
    rw [add_assoc, pow_succ p (2 * k)]
    apply dvd_add ih
    exact ⟨p ^ (2 * k), by ring⟩

private theorem prime_of_quadratic_dvd {n p : ℕ} (hp : p = n.minFac) (hp19 : 19 ≤ p)
    (hd : p ^ 2 + p + 1 ∣ n) : Nat.Prime (p ^ 2 + p + 1) := by
  let q := p ^ 2 + p + 1
  have hq1 : 1 < q := by dsimp [q]; nlinarith
  have hpq : ¬p ∣ q := by
    intro h
    have hdiv : p ∣ p ^ 2 + p := dvd_add (dvd_pow_self p (by decide)) dvd_rfl
    exact (by omega : p ≠ 1) (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hdiv).mpr h))
  by_contra hq
  have hr : q.minFac.Prime := Nat.minFac_prime hq1.ne'
  have hrd : q.minFac ∣ n := (Nat.minFac_dvd q).trans hd
  have hle : p ≤ q.minFac := hp ▸ Nat.minFac_le_of_dvd hr.two_le hrd
  have hlt : p < q.minFac :=
    lt_of_le_of_ne hle (fun heq => hpq (heq ▸ Nat.minFac_dvd q))
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hq
  have hsq := pow_le_pow_left' (show p + 1 ≤ q.minFac by omega) 2
  change q.minFac ^ 2 ≤ p ^ 2 + p + 1 at hs
  nlinarith [hsq.trans hs]

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1.H3 := by
  intro h1 h2 n hn hodd
  by_contra! hleast
  let p := n.minFac
  let e := n.factorization p
  let m := n / p ^ e
  have hp19 : 19 ≤ p := hleast
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    norm_num [p] at hp19
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.minFac_dvd n)
  have hepos : 0 < e := hp.factorization_pos_of_dvd hn.2.ne' (Nat.minFac_dvd n)
  have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : (p ^ e).Coprime m := (Nat.coprime_ordCompl hp hn.2.ne').pow_left e
  have hσ : (∑ i ∈ Finset.range (e + 1), p ^ i) ∣ 2 * n := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
    conv_rhs => rw [← hsplit]
    rw [hc.sum_divisors_mul, Nat.sum_divisors_prime_pow hp]
    exact dvd_mul_right _ _
  have he : Even e := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    have hs : p + 1 ∣ 2 * n := by
      apply dvd_trans _ hσ
      rw [show e + 1 = 2 * (k + 1) by omega]
      exact add_one_dvd_even_geom_sum p (k + 1)
    obtain ⟨a, ha⟩ := hpodd
    have hhalf : a + 1 ∣ n := by
      apply Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
      rwa [show 2 * (a + 1) = p + 1 by omega]
    have hsmall : p ≤ a + 1 := Nat.minFac_le_of_dvd (by omega) hhalf
    omega
  have hσodd : Odd (∑ i ∈ Finset.range (e + 1), p ^ i) := by
    rw [Finset.odd_sum_iff_odd_card_odd]
    have hf : (Finset.range (e + 1)).filter (fun i => Odd (p ^ i)) =
        Finset.range (e + 1) := Finset.filter_true_of_mem fun i _ => hpodd.pow
    rw [hf, Finset.card_range]
    exact he.add_one
  have hσdvd : (∑ i ∈ Finset.range (e + 1), p ^ i) ∣ n := by
    exact (Nat.coprime_two_right.mpr hσodd).dvd_of_dvd_mul_left hσ
  by_cases htwo : e = 2
  · have hquad : p ^ 2 + p + 1 ∣ n := by
      simpa [htwo, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using hσdvd
    exact h1 n hn hodd hp19 htwo (prime_of_quadratic_dvd rfl hp19 hquad) hquad
  · have hfour : 4 ≤ e := by
      obtain ⟨k, hk⟩ := he
      omega
    exact h2 n hn hodd hp19 hfour he hσdvd

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2
