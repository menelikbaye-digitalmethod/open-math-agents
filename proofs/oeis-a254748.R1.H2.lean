import OMAReductions.R_oeis_a254748_R1

/-!
# Proof of `oeis-a254748.R1.H2`: Euclid–Euler theorem for even perfect numbers

Every even perfect number `n` has the form `2^(p - 1) * (2^p - 1)` with `2^p - 1` prime.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a254748_R1_H2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma sigma_one_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]
  have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), 2 ^ i) + 1 = 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom k
  omega

private lemma prime_of_sigma_one_eq_add_one {m : ℕ} (hm : 1 < m) (hs : σ 1 m = m + 1) :
    m.Prime := by
  rw [Nat.prime_def]
  refine ⟨by omega, fun d hd => ?_⟩
  by_contra hne
  push_neg at hne
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hdm : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne.2
  have hd1 : 1 < d := lt_of_le_of_ne hd0 (Ne.symm hne.1)
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have hle : ∑ x ∈ ({1, d, m} : Finset ℕ), x ≤ σ 1 m := by
    rw [sigma_apply]
    simpa only [pow_one] using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum : ∑ x ∈ ({1, d, m} : Finset ℕ), x = 1 + d + m := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega
  omega

theorem H2_proof : OMA.R_oeis_a254748_R1.H2 := by
  intro n hperf heven
  obtain ⟨hn1, hprop⟩ := hperf
  have hsig : σ 1 n = 2 * n := by
    rw [sigma_apply]
    have hdiv : n.divisors = insert n n.properDivisors := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
      constructor
      · rintro ⟨hd, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hd, hlt⟩
      · rintro (rfl | ⟨hd, _⟩)
        · exact ⟨dvd_refl _, by omega⟩
        · exact ⟨hd, by omega⟩
    rw [hdiv, Finset.sum_insert (by simp [Nat.mem_properDivisors])]
    simp only [pow_one]
    omega
  obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    simp only [pow_zero, one_mul] at hn_eq
    rw [hn_eq] at heven
    exact (Nat.not_even_iff_odd.mpr hm_odd) heven
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2
      have : Even m := even_iff_two_dvd.mpr h2
      exact (Nat.not_even_iff_odd.mpr hm_odd) this)).pow_left k
  have hmul : σ 1 n = (2 ^ (k + 1) - 1) * σ 1 m := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two_pow]
  have heq : (2 ^ (k + 1) - 1) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← hmul, hsig, hn_eq, pow_succ']
    ring
  have hpow_ge : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcop2 : Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 1)) := by
    have h1 : (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1) := by omega
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdvd_m : (2 ^ (k + 1) - 1) ∣ m :=
    hcop2.dvd_of_dvd_mul_left ⟨σ 1 m, heq.symm⟩
  obtain ⟨q, hmq⟩ := hdvd_m
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hm_odd
    · exact hp
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hp
    · simp at hmq; omega
    · exact hp
  have hsig_m : σ 1 m = 2 ^ (k + 1) * q := by
    have hpos : 0 < 2 ^ (k + 1) - 1 := by omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [heq, hmq]
    ring
  have hsig_mq : σ 1 m = m + q := by
    rw [hsig_m, hmq]
    have : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hq1 : q = 1 := by
    by_contra hqne
    have hq_gt : 1 < q := by omega
    have hq_lt : q < m := by
      rw [hmq]
      have : 1 < 2 ^ (k + 1) - 1 := by omega
      nlinarith
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨⟨2 ^ (k + 1) - 1, by rw [hmq]; ring⟩, by omega⟩
      · exact Nat.mem_divisors_self _ (by omega)
    have hle : ∑ x ∈ ({1, q, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_apply]
      simpa only [pow_one] using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hsum : ∑ x ∈ ({1, q, m} : Finset ℕ), x = 1 + q + m := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      omega
    omega
  subst hq1
  simp only [mul_one] at hmq
  have hm_prime : (2 ^ (k + 1) - 1).Prime := by
    rw [← hmq]
    exact prime_of_sigma_one_eq_add_one (by omega) hsig_mq
  exact ⟨k + 1, hm_prime, by simpa only [Nat.add_sub_cancel, hmq] using hn_eq⟩

end OMA.P_oeis_a254748_R1_H2

theorem OMA.solution : OMA.R_oeis_a254748_R1.H2 :=
  OMA.P_oeis_a254748_R1_H2.H2_proof
