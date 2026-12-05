import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4
import Mathlib

private lemma countP_primeFactorsList_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (P : ℕ → Bool) :
    (x * y).primeFactorsList.countP P =
      x.primeFactorsList.countP P + y.primeFactorsList.countP P := by
  have hperm := Nat.perm_primeFactorsList_mul hx hy
  rw [hperm.countP_eq, List.countP_append]

private lemma countP_primeFactorsList_le_of_dvd {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y)
    (P : ℕ → Bool) :
    x.primeFactorsList.countP P ≤ y.primeFactorsList.countP P := by
  rcases hd with ⟨k, rfl⟩
  have hx : x ≠ 0 := left_ne_zero_of_mul hy
  have hk : k ≠ 0 := right_ne_zero_of_mul hy
  rw [countP_primeFactorsList_mul hx hk]
  omega

private lemma countP_primeFactorsList_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (P : ℕ → Bool) :
    (∏ p ∈ T, p).primeFactorsList.countP P = (T.filter (fun q => P q = true)).card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs_prime q hq).ne_zero
    rw [Finset.prod_insert hp, countP_primeFactorsList_mul hp_prime.ne_zero hprod_ne,
      Nat.primeFactorsList_prime hp_prime, ih hs_prime, Finset.filter_insert]
    cases hPp : P p <;> simp [hPp, hp, add_comm]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4.H1 := by
  classical
  intro c a hc ha S hS b u hu
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hc
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero a two_ne_zero) hc0
  have h2dvd_b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have h2mem : 2 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd_b, hb0⟩
  have h2fac : b.factorization 2 = a := by
    change (2 ^ a * c).factorization 2 = a
    rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hnot2 : ¬ 2 ∣ c := by
      rcases hc with ⟨k, rfl⟩
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  have hdvd_u : 2 ^ a + 1 ∣ u := by
    have h1 : 1 + 2 ^ b.factorization 2 ∣ u := Finset.dvd_prod_of_mem _ h2mem
    simpa [h2fac, add_comm] using h1
  have hdvd_rhs : 2 ^ a + 1 ∣ (2 * b) * (∏ p ∈ S, p) := by
    rw [← hu]
    exact dvd_mul_of_dvd_left hdvd_u _
  have hcop2 : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    have heven : Even (2 ^ a) := (even_two).pow_of_ne_zero ha.ne'
    exact heven.add_one
  have hdvd_cm : 2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
    have hrew : (2 * b) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      dsimp [b]
      ring
    rw [hrew] at hdvd_rhs
    exact hcop2.dvd_of_dvd_mul_left hdvd_rhs
  let S1 := S.filter (fun q => q ∣ 2 ^ a + 1)
  let S2 := S.filter (fun q => ¬ q ∣ 2 ^ a + 1)
  have hprod_split : ∏ p ∈ S, p = (∏ p ∈ S1, p) * (∏ p ∈ S2, p) := by
    exact (Finset.prod_filter_mul_prod_filter_not S (fun q => q ∣ 2 ^ a + 1) (fun p => p)).symm
  have hcop_S2 : Nat.Coprime (2 ^ a + 1) (∏ p ∈ S2, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpnot : ¬ p ∣ 2 ^ a + 1 := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := (hS p hpS).1
    exact (hp_prime.coprime_iff_not_dvd.mpr hpnot).symm
  have hdvd_cm1 : 2 ^ a + 1 ∣ c * (∏ p ∈ S1, p) := by
    rw [hprod_split, ← mul_assoc] at hdvd_cm
    exact hcop_S2.dvd_of_dvd_mul_right hdvd_cm
  have hS1_prime : ∀ p ∈ S1, p.Prime := fun p hp => (hS p (Finset.mem_filter.mp hp).1).1
  have hm1_ne : (∏ p ∈ S1, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS1_prime p hp).ne_zero
  have hle := countP_primeFactorsList_le_of_dvd (mul_ne_zero hc0 hm1_ne) hdvd_cm1
    (fun q => decide (q % 24 = 1))
  rw [countP_primeFactorsList_mul hc0 hm1_ne,
    countP_primeFactorsList_prod_primes S1 hS1_prime] at hle
  have hfilt :
      S1.filter (fun q => decide (q % 24 = 1) = true) =
        S.filter (fun q => q % 24 = 1 ∧ q ∣ 2 ^ a + 1) := by
    ext q
    simp only [S1, Finset.mem_filter, decide_eq_true_eq]
    tauto
  rw [hfilt] at hle
  exact hle
