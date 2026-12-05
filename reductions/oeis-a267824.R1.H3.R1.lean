import OMAReductions.R_oeis_a267824_R1

-- Reduction oeis-a267824.R1.H3.R1 of step oeis-a267824.R1.H3
-- Credit: @Alewawa

namespace OMA.R_oeis_a267824_R1_H3_R1

private def W (n : ℕ) : ℕ := (2 * n - 1).choose (n - 1)

-- The two local congruences for a product of powers of two distinct odd primes.
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    ¬ (W (p ^ a * q ^ (b + 1)) ≡ 1 [MOD (p ^ (a + 1)) ^ 2] ∧
       W (p ^ (a + 1) * q ^ b) ≡ 1 [MOD (q ^ (b + 1)) ^ 2])

-- At least one local obstruction when there are three or more distinct primes.
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card →
    ∃ p ∈ n.primeFactors,
      ¬ (W (n / p) ≡ 1 [MOD (p ^ n.factorization p) ^ 2])

open OMA.R_oeis_a267824_R1 (choose_mul_step_identity prod_modEq_of_forall)

-- Pair the indices not divisible by p via j ↦ N - j.
private lemma pair_units (N p : ℕ) (hN : Odd N) (hpN : p ∣ N) :
    (∏ j ∈ (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j), (N + j)) ≡
      (∏ j ∈ (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j), j) [MOD N ^ 2] := by
  let S := (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j)
  have hreflect {j : ℕ} (hj : j < N) (h : ¬ p ∣ j) : ¬ p ∣ N - j := by
    intro hd
    exact h (by simpa only [Nat.sub_sub_self hj.le] using Nat.dvd_sub hpN hd)
  have hpair (f : ℕ → ℕ) :
      ∏ j ∈ S, f j = ∏ j ∈ S.filter (fun j => 2 * j < N), (f j * f (N - j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => 2 * j < N) f,
      Finset.prod_mul_distrib]
    congr 1
    symm
    refine Finset.prod_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hreflect hj.1.1.2 hj.1.2⟩, by omega⟩
    · intro j k hj hk heq
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj hk
      omega
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj
      obtain ⟨r, hr⟩ := hN
      refine ⟨N - j, ?_, Nat.sub_sub_self hj.1.1.2.le⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, hreflect hj.1.1.2 hj.1.2⟩, by omega⟩
    · intro j _
      rfl
  change (∏ j ∈ S, (N + j)) ≡ (∏ j ∈ S, j) [MOD N ^ 2]
  rw [hpair (N + ·), hpair (fun j => j)]
  refine prod_modEq_of_forall _ _ _ _ fun j hj => ?_
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj
  have hs : j + (N - j) = N := by omega
  rw [show (N + j) * (N + (N - j)) = 2 * N ^ 2 + j * (N - j) by
    linear_combination N * hs]
  have hz : 2 * N ^ 2 ≡ 0 [MOD N ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (N ^ 2) 2)
  simpa only [zero_add] using hz.add_right (j * (N - j))

private lemma one_prime_step {a p e : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hodd : Odd (a * p)) (hd : p ^ e ∣ a * p) :
    W (a * p) ≡ W a [MOD (p ^ e) ^ 2] := by
  let S := (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j)
  let P := ∏ j ∈ S, j
  let Q := ∏ j ∈ S, (a * p + j)
  have hid : P * W (a * p) = W a * Q := choose_mul_step_identity a p ha hp.pos
  have hQP : Q ≡ P [MOD (p ^ e) ^ 2] :=
    (pair_units _ _ hodd (dvd_mul_left p a)).of_dvd (pow_dvd_pow_of_dvd hd 2)
  have hcop : ((p ^ e) ^ 2).Coprime P := by
    refine Nat.Coprime.prod_right fun j hj => ?_
    simp only [S, Finset.mem_filter] at hj
    exact ((hp.coprime_iff_not_dvd.mpr hj.2).pow_left e).pow_left 2
  apply Nat.ModEq.cancel_left_of_coprime hcop
  rw [hid, mul_comm P (W a)]
  exact hQP.mul_left _

private lemma local_congruence {n p e : ℕ} (hn : 0 < n) (hodd : Odd n) (hp : p.Prime)
    (hpn : p ∣ n) (he : p ^ e ∣ n) (h : W n ≡ 1 [MOD n ^ 2]) :
    W (n / p) ≡ 1 [MOD (p ^ e) ^ 2] := by
  have hmul := Nat.div_mul_cancel hpn
  have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hs := one_prime_step hpos hp (by rwa [hmul]) (by rwa [hmul])
  rw [hmul] at hs
  exact hs.symm.trans (h.of_dvd (pow_dvd_pow_of_dvd he 2))

theorem main : H1 → H2 → OMA.R_oeis_a267824_R1.H3 := by
  intro h1 h2 n hn hodd hnp h
  have hnpos : 0 < n := by omega
  have hn0 := hnpos.ne'
  have hc : 1 < n.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hnp)
  by_cases htwo : n.primeFactors.card = 2
  · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp htwo
    have hpm : p ∈ n.primeFactors := by simp [hs]
    have hqm : q ∈ n.primeFactors := by simp [hs]
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
    obtain ⟨hq, hqn, _⟩ := Nat.mem_primeFactors.mp hqm
    have hpa := hp.factorization_pos_of_dvd hn0 hpn
    have hqb := hq.factorization_pos_of_dvd hn0 hqn
    obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a + 1 := ⟨n.factorization p - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n.factorization q = b + 1 := ⟨n.factorization q - 1, by omega⟩
    have hprod : n = p ^ (a + 1) * q ^ (b + 1) := by
      simpa only [hs, Finset.prod_pair hpq, ha, hb] using
        (Nat.prod_primeFactors_pow_factorization hn0)
    have hdivp : n / p = p ^ a * q ^ (b + 1) := by
      rw [hprod, pow_succ p a, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
    have hdivq : n / q = p ^ (a + 1) * q ^ b := by
      rw [hprod, pow_succ q b, ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
    have hcp := local_congruence hnpos hodd hp hpn (Nat.ordProj_dvd n p) h
    have hcq := local_congruence hnpos hodd hq hqn (Nat.ordProj_dvd n q) h
    rw [hdivp, ha] at hcp
    rw [hdivq, hb] at hcq
    exact h1 p q a b hp hq (hodd.of_dvd_nat hpn) (hodd.of_dvd_nat hqn) hpq ⟨hcp, hcq⟩
  · obtain ⟨p, hpm, hbad⟩ := h2 n hodd (by omega)
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
    exact hbad (local_congruence hnpos hodd hp hpn (Nat.ordProj_dvd n p) h)

end OMA.R_oeis_a267824_R1_H3_R1
