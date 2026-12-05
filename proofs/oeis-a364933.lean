import OMAStatements.S_oeis_a364933

-- Problem: oeis-a364933, Granvik's conjecture a(n) = A057859(n) - A008472(n) - 1.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Write P(m) = Product_{p | m} (1 - p). For k not dividing n the bracket asks P(gcd(n,k)) = 1,
-- which holds only for gcd(n,k) = 1: every factor 1 - p would divide 1, forcing all prime factors
-- to be 2, and then P = -1. For k dividing n it asks P(k) = 1 - k, which holds exactly for k prime:
-- for k = 1 the sides are 1 and 0, and for composite k with least prime q,
-- |P(k)| <= (q - 1) * (k / q) <= k - 2 < k - 1. So a(n) counts the k <= n coprime to n other than
-- k = 1, giving phi(n) - 1, and adds 1 - p over the primes p dividing n.

namespace A364933Aux

open OMA.S_oeis_a364933

theorem abs_one_sub (p : ℕ) (hp : 1 ≤ p) : |1 - (p : ℤ)| = (p : ℤ) - 1 := by
  rw [abs_sub_comm]
  exact abs_of_nonneg (by omega)

theorem P_eq_one {g : ℕ} (hg : 1 ≤ g) : A023900 g = 1 ↔ g = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlt : 1 < g := by omega
    have hall : ∀ p ∈ g.primeFactors, p = 2 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hd : (1 - (p : ℤ)) ∣ A023900 g := Finset.dvd_prod_of_mem _ hp
      rw [h] at hd
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h1 | h1
      · have := hpp.two_le
        omega
      · omega
    have hne' : g.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hlt
    obtain ⟨p, hp⟩ := hne'
    have h2 : (2 : ℕ) ∈ g.primeFactors := by
      have := hall p hp
      rw [this] at hp
      exact hp
    have hS : g.primeFactors = {2} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, hall⟩
    unfold A023900 at h
    rw [hS, Finset.prod_singleton] at h
    norm_num at h
  · intro h
    subst h
    simp [A023900]

theorem P_eq_one_sub {k : ℕ} (hk : 1 ≤ k) : A023900 k = 1 - (k : ℤ) ↔ k.Prime := by
  constructor
  · intro h
    by_contra hnp
    have hk1 : k ≠ 1 := by
      intro h1
      subst h1
      simp [A023900] at h
    have hk2 : 2 ≤ k := by omega
    set q := k.minFac with hq
    have hqp : q.Prime := Nat.minFac_prime hk1
    have hqk : q ∣ k := Nat.minFac_dvd k
    obtain ⟨m, hm⟩ := hqk
    have hq2 := hqp.two_le
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h' | h'
      · interval_cases m
        · omega
        · rw [mul_one] at hm
          exact (hnp (by rw [hm]; exact hqp)).elim
      · exact h'
    have hqS : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, ⟨m, hm⟩, by omega⟩
    -- |A023900 k| as a product of p - 1
    have habs : |A023900 k| = ∏ p ∈ k.primeFactors, ((p : ℤ) - 1) := by
      unfold A023900
      rw [Finset.abs_prod]
      apply Finset.prod_congr rfl
      intro p hp
      exact abs_one_sub p (Nat.prime_of_mem_primeFactors hp).one_le
    have hsplit : ∏ p ∈ k.primeFactors, ((p : ℤ) - 1) =
        ((q : ℤ) - 1) * ∏ p ∈ k.primeFactors.erase q, ((p : ℤ) - 1) :=
      (Finset.mul_prod_erase _ _ hqS).symm
    have hle1 : ∏ p ∈ k.primeFactors.erase q, ((p : ℤ) - 1) ≤ ∏ p ∈ k.primeFactors.erase q, (p : ℤ) := by
      apply Finset.prod_le_prod
      · intro p hp
        have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_le
        have : (1 : ℤ) ≤ p := by exact_mod_cast this
        linarith
      · intro p _
        linarith
    have hdvd : ∏ p ∈ k.primeFactors.erase q, p ∣ m := by
      have e : q * ∏ p ∈ k.primeFactors.erase q, p = ∏ p ∈ k.primeFactors, p :=
        Finset.mul_prod_erase _ (fun p => p) hqS
      have h1 : q * ∏ p ∈ k.primeFactors.erase q, p ∣ q * m := by
        rw [e, ← hm]
        exact Nat.prod_primeFactors_dvd k
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h1
    have hle2 : ∏ p ∈ k.primeFactors.erase q, (p : ℤ) ≤ (m : ℤ) := by
      have := Nat.le_of_dvd (by omega) hdvd
      have h' : ((∏ p ∈ k.primeFactors.erase q, p : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast this
      simpa [Nat.cast_prod] using h'
    have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by
      have : (2 : ℤ) ≤ q := by exact_mod_cast hq2
      linarith
    have hbound : |A023900 k| ≤ ((q : ℤ) - 1) * (m : ℤ) := by
      rw [habs, hsplit]
      exact mul_le_mul_of_nonneg_left (hle1.trans hle2) hq1
    have hk' : (k : ℤ) = (q : ℤ) * (m : ℤ) := by exact_mod_cast hm
    rw [h, abs_one_sub k hk] at hbound
    have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm2
    nlinarith
  · intro hp
    unfold A023900
    rw [hp.primeFactors, Finset.prod_singleton]

theorem summand (n k : ℕ) (hk : 1 ≤ k) :
    (if A191904 n k = A191898 n k then A191898 n k else 0) =
      (if Nat.Coprime n k ∧ ¬ k ∣ n then (1 : ℤ) else 0) +
        (if k.Prime ∧ k ∣ n then 1 - (k : ℤ) else 0) := by
  unfold A191904 A191898
  by_cases hd : k ∣ n
  · have hg : Nat.gcd n k = k := Nat.gcd_eq_right hd
    rw [if_pos hd, hg]
    by_cases hp : k.Prime
    · rw [if_pos ((P_eq_one_sub hk).mpr hp).symm, if_neg (by tauto), if_pos ⟨hp, hd⟩,
        (P_eq_one_sub hk).mpr hp]
      all_goals ring
    · rw [if_neg (fun h : 1 - (k : ℤ) = A023900 k => hp ((P_eq_one_sub hk).mp h.symm)),
        if_neg (by tauto), if_neg (by tauto)]
      all_goals ring
  · rw [if_neg hd]
    have hg1 : 1 ≤ Nat.gcd n k := Nat.gcd_pos_of_pos_right n (by omega)
    by_cases hc : Nat.Coprime n k
    · have hc' : Nat.gcd n k = 1 := hc
      rw [hc', if_pos ((P_eq_one (le_refl 1)).mpr rfl).symm, if_pos ⟨hc, hd⟩, if_neg (by tauto)]
      simp [A023900]
    · rw [if_neg (fun h : (1 : ℤ) = A023900 (Nat.gcd n k) => hc ((P_eq_one hg1).mp h.symm)),
        if_neg (by tauto), if_neg (by tauto)]
      all_goals ring

theorem count_coprime (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (if Nat.Coprime n k ∧ ¬ k ∣ n then (1 : ℤ) else 0) =
      (Nat.totient n : ℤ) - 1 := by
  have h1 : ∀ k ∈ Finset.Icc 1 n, (if Nat.Coprime n k ∧ ¬ k ∣ n then (1 : ℤ) else 0) =
      (if Nat.Coprime n k then (1 : ℤ) else 0) - (if k = 1 then (1 : ℤ) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hc : Nat.Coprime n k
    · by_cases hd : k ∣ n
      · have : k = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hc) hd
        subst this
        simp
      · have hk1' : k ≠ 1 := by
          intro h
          subst h
          exact hd (one_dvd n)
        simp [hc, hd, hk1']
    · have hk1' : k ≠ 1 := by
        intro h
        subst h
        exact hc (Nat.coprime_one_right n)
      simp [hc, hk1']
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩
  rw [if_pos hmem]
  have htot : ∑ k ∈ Finset.Icc 1 n, (if Nat.Coprime n k then (1 : ℤ) else 0) = (Nat.totient n : ℤ) := by
    rw [Finset.sum_boole]
    have e : Finset.Icc 1 n = Finset.Ico 1 (1 + n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [e, Nat.filter_coprime_Ico_eq_totient]
  rw [htot]

theorem sum_primes (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (if k.Prime ∧ k ∣ n then 1 - (k : ℤ) else 0) =
      (n.primeFactors.card : ℤ) - ∑ p ∈ n.primeFactors, (p : ℤ) := by
  rw [← Finset.sum_filter]
  have e : (Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hp, hd⟩
      exact ⟨hp, hd, by omega⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨hp.one_le, Nat.le_of_dvd (by omega) hd⟩, hp, hd⟩
  rw [e, Finset.sum_sub_distrib]
  simp

theorem main' (n : ℕ) (hn : 1 ≤ n) : a n = A057859 n - A008472 n - 1 := by
  unfold a
  have h := fun k (hk : k ∈ Finset.Icc 1 n) => summand n k (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, count_coprime n hn, sum_primes n hn]
  unfold A057859 A008472
  ring

end A364933Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a364933.main := fun n hn => A364933Aux.main' n hn
