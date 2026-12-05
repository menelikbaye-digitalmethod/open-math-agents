import OMAStatements.S_oeis_a396324

/-!
Proof. For a powerful `k > 4` put `R = rad k` and `K = k / R`. Every prime factor of `k` divides
`K` (its square divides `k = R * K` while `R` is squarefree), and `K ≥ 3`. Take `r = k - R`.
Then `r + m*k = R * t` with `t = (m+1)*K - 1 ≥ 2`, so `R` divides `gcd(r + m*k, k)`, and the
least prime factor of `t` does not divide `k` (it would divide `K`, hence `t + 1`), so
`rad(r + m*k)` does not divide `k`. Every member of A359280 is a powerful number `> 4`, and `8`
is in A396324 but not in A359280 (it is a prime power), so the inclusion is proper.
-/

namespace OMA.S_oeis_a396324.Pf
open OMA.S_oeis_a396324

lemma rad_pos (k : ℕ) : 0 < rad k :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd (k : ℕ) : rad k ∣ k := Nat.prod_primeFactors_dvd k

lemma dvd_rad {q s : ℕ} (hq : q.Prime) (hqs : q ∣ s) (hs : s ≠ 0) : q ∣ rad s :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hq, hqs, hs⟩)

lemma not_sq_dvd_rad {p : ℕ} (hp : p.Prime) (k : ℕ) : ¬ p ^ 2 ∣ rad k := by
  intro h
  unfold rad at h
  by_cases hmem : p ∈ k.primeFactors
  · rw [← Finset.mul_prod_erase _ _ hmem, pow_two] at h
    have h2 : p ∣ ∏ q ∈ k.primeFactors.erase p, q :=
      Nat.dvd_of_mul_dvd_mul_left hp.pos h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have := (Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq
    exact (Finset.ne_of_mem_erase hq) this.symm
  · have h2 : p ∣ ∏ q ∈ k.primeFactors, q := dvd_trans (dvd_pow_self p two_ne_zero) h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have := (Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq
    exact hmem (this ▸ hq)

lemma dvd_K {k p : ℕ} (hk : IsPowerful k) (hp : p.Prime) (hpk : p ∣ k) : p ∣ k / rad k := by
  obtain ⟨K, hK⟩ := rad_dvd k
  have hdiv : k / rad k = K :=
    Nat.div_eq_of_eq_mul_left (rad_pos k) (by rw [Nat.mul_comm]; exact hK)
  rw [hdiv]
  by_contra h
  have hcop : Nat.Coprime (p ^ 2) K :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  have h2 : p ^ 2 ∣ rad k * K := hK ▸ hk.2 p hp hpk
  exact not_sq_dvd_rad hp k (hcop.dvd_of_dvd_mul_right h2)

lemma K_ge_three {k : ℕ} (hk : IsPowerful k) (h4 : 4 < k) : 3 ≤ k / rad k := by
  obtain ⟨K, hK⟩ := rad_dvd k
  have hdiv : k / rad k = K :=
    Nat.div_eq_of_eq_mul_left (rad_pos k) (by rw [Nat.mul_comm]; exact hK)
  have hmin := Nat.minFac_prime (show k ≠ 1 by omega)
  have hK2 : k.minFac ∣ K := hdiv ▸ dvd_K hk hmin (Nat.minFac_dvd k)
  rw [hdiv]
  by_contra hlt
  have hK0 : K ≠ 0 := by rintro rfl; simp at hK; omega
  have hKle : K ≤ 2 := by omega
  have hmK := Nat.le_of_dvd (by omega) hK2
  have hm2 := hmin.two_le
  have hK2' : K = 2 := by omega
  -- every prime factor of k divides K = 2, so it is 2
  have hall : ∀ q ∈ k.primeFactors, q = 2 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqK : q ∣ K := hdiv ▸ dvd_K hk hqp (Nat.dvd_of_mem_primeFactors hq)
    rw [hK2'] at hqK
    exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 hqK
  have hmem : 2 ∈ k.primeFactors := by
    have : k.minFac ∈ k.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hmin, Nat.minFac_dvd k, by omega⟩
    rwa [hall _ this] at this
  have hset : k.primeFactors = {2} := Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, hall⟩
  have hr : rad k = 2 := by unfold rad; rw [hset, Finset.prod_singleton]
  rw [hr, hK2'] at hK
  omega

lemma powerful_mem {k : ℕ} (hk : IsPowerful k) (h4 : 4 < k) : IsA396324 k := by
  have hR := rad_pos k
  obtain ⟨K, hK⟩ := rad_dvd k
  have hdiv : k / rad k = K :=
    Nat.div_eq_of_eq_mul_left hR (by rw [Nat.mul_comm]; exact hK)
  have h3 : 3 ≤ K := hdiv ▸ K_ge_three hk h4
  refine ⟨k - rad k, by omega, fun m => ?_⟩
  set R := rad k with hRdef
  have hs : k - R + m * k = R * (K - 1 + m * K) := by
    rw [hK]
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have : R * j + R - R = R * j := Nat.add_sub_cancel _ _
    rw [this]; ring
  refine ⟨Nat.dvd_gcd ⟨_, hs⟩ (rad_dvd k), ?_⟩
  intro hdvd
  set t := K - 1 + m * K with ht
  have ht2 : t ≠ 1 := by
    have : K ≤ t + 1 := by omega
    omega
  have hq := Nat.minFac_prime ht2
  have hqt : t.minFac ∣ t := Nat.minFac_dvd t
  have hs0 : k - R + m * k ≠ 0 := by
    rw [hs]; exact Nat.mul_ne_zero (by omega) (by omega)
  have hqs : t.minFac ∣ k - R + m * k := by rw [hs]; exact Dvd.dvd.mul_left hqt R
  have hqk : t.minFac ∣ k := dvd_trans (dvd_rad hq hqs hs0) hdvd
  have hqK : t.minFac ∣ K := hdiv ▸ dvd_K hk hq hqk
  have hsum : t + 1 = (m + 1) * K := by rw [ht]; ring_nf; omega
  have h1 : t.minFac ∣ t + 1 := by rw [hsum]; exact Dvd.dvd.mul_left hqK _
  have : t.minFac ∣ 1 := (Nat.dvd_add_right hqt).1 h1
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

lemma powerful_eight : IsPowerful 8 := by
  refine ⟨by norm_num, fun p hp hpk => ?_⟩
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact hpk)
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2]
  norm_num

end OMA.S_oeis_a396324.Pf

open OMA.S_oeis_a396324 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396324.main := by
  have hsub : {k | IsA359280 k} ⊆ {k | IsA396324 k} := by
    intro k hk
    obtain ⟨hpow, hnot, -⟩ := hk
    apply OMA.S_oeis_a396324.Pf.powerful_mem hpow
    by_contra hle
    have hk0 := hpow.1
    have hle' : k ≤ 4 := by omega
    apply hnot
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr ⟨2, 1, Nat.prime_two.prime, by norm_num, by norm_num⟩
    · exact Or.inr ⟨3, 1, Nat.prime_three.prime, by norm_num, by norm_num⟩
    · exact Or.inr ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩
  refine ⟨(Set.ssubset_iff_of_subset hsub).2 ⟨8, ?_, ?_⟩,
    fun k hk h4 => OMA.S_oeis_a396324.Pf.powerful_mem hk h4⟩
  · exact OMA.S_oeis_a396324.Pf.powerful_mem OMA.S_oeis_a396324.Pf.powerful_eight (by norm_num)
  · rintro ⟨-, hnot, -⟩
    exact hnot (Or.inr ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩)
