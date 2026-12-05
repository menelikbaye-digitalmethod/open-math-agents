import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat

/-! # Singleton classification and finite localization for the thin 8191/16381 branch -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @cbastean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- The lower product estimate from the parent traps a repeated odd prime in a finite interval.
-- For a singleton, Fermat divisibility and the unitary divisor identity determine the prime
-- and the exponent class. In the other case the bound may depend on a fixed prime in that
-- interval. A finite maximum restores uniformity. Both residual bounds are open.

namespace FermatKernel

theorem mem_of_fermat_dvd {n k t p : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t)
    (hp : p.Prime) (hmod : p % 3 = 2) (hF : p ∣ Nat.fermatNumber k) : p ∈ S := by
  have hn : n ≠ 0 := hu.2.ne'
  have hp2 : p ≠ 2 := fun e => (Nat.odd_fermatNumber k).not_two_dvd_nat (e ▸ hF)
  have hp5 : p ≠ 5 := by
    rintro rfl
    have hc := Nat.coprime_fermatNumber_fermatNumber (show 1 ≠ k by omega)
    have h1 := Nat.eq_one_of_dvd_coprimes hc (show 5 ∣ Nat.fermatNumber 1 by decide) hF
    omega
  have hdiv : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm]
    exact hF.trans (by simpa [Nat.fermatNumber] using
      (Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht))
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have balance : ∏ r ∈ n.primeFactors, f r = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have hpn : p ∣ n := by
    have hfg := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩)
    rw [balance] at hfg
    exact (hp.dvd_mul.mp (hdiv.trans hfg)).resolve_left fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  by_contra hnot
  have hsimp (q : ℕ) (hq : q.Prime) (hneq : q ≠ 2) (hqn : q ∣ n) (hnotS : q ∉ S) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn hqn
    have hle : ¬ 2 ≤ n.factorization q := fun e =>
      hnotS ((hS q).mpr ⟨hq, hneq, (hq.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  have h5not : 5 ∉ S := fun h => by have := hge 5 h; omega
  have hf5 : f 5 = 6 := by
    simp [f, hsimp 5 (by decide) (by decide) h5 h5not]
  have hfp : f p = 1 + p := by
    simp [f, hsimp p hp hp2 hpn hnot]
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hp5, hfp, hf5, balance] at hpair
  have h9 : 9 ∣ 2 * n := (mul_dvd_mul (show 3 ∣ 1 + p by omega) (show 3 ∣ 6 by decide)).trans hpair
  have h9n : 9 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have h3mem := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := hge 3 h3mem
  omega

theorem exists_mem_fermat {n k t : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t) :
    ∃ p ∈ S, p.Prime ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber k ∧
      ∃ j, p = j * 2 ^ (k + 2) + 1 := by
  obtain ⟨k', heq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have hmod : Nat.fermatNumber k % 3 = 2 := by
    rw [heq, Nat.fermatNumber, pow_add, pow_one, mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hF, hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hmod
  exact ⟨p, mem_of_fermat_dvd hu h2 h5 hS hge hk ha ht hp hp3 hF, hp, hp3, hF,
    Nat.fermat_primeFactors_one_lt k p (by omega) hp hF⟩

end FermatKernel

lemma small_fermat_factor {k z : ℕ} (hk : 1 < k) (hz : z.Prime)
    (hdiv : z ∣ 2 ^ (2 ^ k) + 1) (hbound : z < 158260) :
    2 ^ (k + 2) ∣ z - 1 ∧ k ≤ 14 := by
  obtain ⟨t, ht⟩ := Nat.fermat_primeFactors_one_lt k z hk hz hdiv
  refine ⟨⟨t, by rw [ht, Nat.add_sub_cancel, Nat.mul_comm]⟩, ?_⟩
  by_contra! hbig
  have hpow : 2 ^ 17 ≤ 2 ^ (k + 2) := by
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : t ≠ 0 := by
    intro ht0
    rw [ht0] at ht
    simp at ht
    exact hz.ne_one ht
  have ht1 : t = 1 := by
    by_contra! ht2
    have htwo : 2 ≤ t := by omega
    have hprod := Nat.mul_le_mul htwo hpow
    norm_num at hprod
    omega
  have hk15 : k = 15 := by
    by_contra! hne
    have hpow' : 2 ^ 18 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow'
    simp only [ht1, one_mul] at ht
    omega
  subst k
  subst t
  norm_num at ht
  rw [ht] at hz
  have hf := hz.eq_one_or_self_of_dvd 3 (by exact ⟨43691, by decide⟩)
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma small_fermat_factor_table :
    ∀ j : Fin 12, ∀ t : Fin (158260 / 2 ^ (j.val + 6) + 1),
      let k := j.val + 4
      let p := t.val * 2 ^ (j.val + 6) + 1
      25000 ≤ p → p < 158260 → Nat.fermatNumber k % p = 0 →
      (k = 4 ∧ p = 65537) ∨ (k = 12 ∧ p = 114689) := by
  decide +kernel

lemma small_fermat_factor_class {k p : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 15)
    (hp : Nat.Prime p) (hlo : 25000 ≤ p) (hhi : p < 158260)
    (hdiv : p ∣ Nat.fermatNumber k) :
    (k = 4 ∧ p = 65537) ∨ (k = 12 ∧ p = 114689) := by
  obtain ⟨t, ht⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) hp hdiv
  let j : Fin 12 := ⟨k - 4, by omega⟩
  have hj : j.val + 4 = k := by dsimp [j]; omega
  have he : j.val + 6 = k + 2 := by omega
  have ht' : t < 158260 / 2 ^ (j.val + 6) + 1 := by
    rw [he]
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    omega
  have h := small_fermat_factor_table j ⟨t, ht'⟩
  dsimp only at h
  rw [hj, he, ← ht] at h
  exact h hlo hhi (Nat.mod_eq_zero_of_dvd hdiv)

set_option maxRecDepth 16000 in
lemma second_fermat_twelve_factor :
    Nat.Prime 26017793 ∧ 26017793 % 3 = 2 ∧ 26017793 ∣ Nat.fermatNumber 12 := by
  refine ⟨by norm_num1, by decide, by decide +kernel⟩

lemma singleton_fermat_class {a : ℕ} {S : Finset ℕ} (ha : 0 < a) (h16 : 16 ∣ a)
    (hcard : S.card = 1) (hlo : ∀ z ∈ S, 25000 ≤ z)
    (hprod : (31653 : ℚ) / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hex : ∀ k t : ℕ, a = 2 ^ k * t → Odd t → 4 ≤ k → ∃ p : ℕ,
      p.Prime ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber k)
    (hF : ∀ k t : ℕ, a = 2 ^ k * t → Odd t → 4 ≤ k → ∀ p : ℕ,
      p.Prime → p % 3 = 2 → p ∣ Nat.fermatNumber k → p ∈ S) :
    S = {65537} ∧ a % 32 = 16 := by
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard
  have hlow : 25000 ≤ z := hlo z (by simp)
  have hzpos : 0 < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hhi : z < 158260 := by
    simp only [Finset.prod_singleton] at hprod
    have hfrac : (1 : ℚ) / 31652 < 5 / (z : ℚ) := by linarith
    have hmul := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 31652) hzpos).mp hfrac
    exact_mod_cast (by linarith : (z : ℚ) < 158260)
  obtain ⟨k, t, ht, hrep⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hfour : 4 ≤ k := by
    by_contra! hsmall
    obtain ⟨u, hu⟩ := ht
    interval_cases k <;> norm_num at hrep <;> omega
  obtain ⟨p, hp, hpmod, hpdvd⟩ :=
    hex k t hrep ht hfour
  have hpz := Finset.mem_singleton.mp (hF k t hrep ht hfour p hp hpmod hpdvd)
  subst p
  have hk14 := (small_fermat_factor (by omega) hp hpdvd hhi).2
  rcases small_fermat_factor_class hfour (by omega) hp hlow hhi hpdvd with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    obtain ⟨u, hu⟩ := ht
    norm_num at hrep
    omega
  · obtain ⟨hq, hqm, hqd⟩ := second_fermat_twelve_factor
    have hcontra := Finset.mem_singleton.mp (hF 12 t hrep ht hfour 26017793 hq hqm hqd)
    omega

theorem small_repeated_prime_of_product (S : Finset ℕ) (hcard : S.card ≤ 298)
    (hprod : (31653 / 31652 : ℚ) < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z < 47162223 := by
  by_contra! hlarge
  apply (not_le_of_gt hprod)
  calc
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ ∏ _z ∈ S, (1 + 5 / 47162223 : ℚ) := by
      apply Finset.prod_le_prod
      · intro z hz
        positivity
      · intro z hz
        have hz' : (47162223 : ℚ) ≤ z := by exact_mod_cast hlarge z hz
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz') _
    _ = (1 + 5 / 47162223 : ℚ) ^ S.card := by simp
    _ ≤ (1 + 5 / 47162223 : ℚ) ^ 298 :=
      pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ 31653 / 31652 := by decide +kernel

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p ^ 2 ∣ n ↔ p = 65537)) →
    padicValNat 2 n % 32 = 16 → 48 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    607 ∣ n → 3967 ∣ n → 8191 ∣ n → 16381 ∣ n →
    ¬ 7933 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n → ¬ 131071 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
      q = 3967 ∨ q = 8191 ∨ q = 16381) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ q ∈ Finset.Ico 25000 47162223, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card → q ∈ S → padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  rintro ⟨A, hA⟩ hB
  let I : Finset ℕ := Finset.Ico 25000 47162223
  let B (q : ℕ) := if hq : q ∈ I then (hB q hq).choose else 0
  refine ⟨max A (I.sup B), ?_⟩
  intro n hu hsq S hS hadm hweight h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131 hprod hcard hgap
  obtain ⟨q, hq, hql⟩ := small_repeated_prime_of_product S hcard hprod
  by_cases hs : S.card = 1
  · have h2 : 2 ∣ n := by
      by_contra h
      exact (lt_of_lt_of_le (by decide : 0 < 48) h48).ne' (padicValNat.eq_zero_of_not_dvd h)
    obtain ⟨hset, hmod⟩ := singleton_fermat_class (lt_of_lt_of_le (by decide : 0 < 48) h48) h16 hs hfloor hprod
      (fun k t hrep ht hk => by
        obtain ⟨p, _, hp, hp3, hd, _⟩ :=
          FermatKernel.exists_mem_fermat hu h2 h5 hS hfloor hk hrep ht
        exact ⟨p, hp, hp3, hd⟩)
      (fun k t hrep ht hk p hp hp3 hd =>
        FermatKernel.mem_of_fermat_dvd hu h2 h5 hS hfloor hk hrep ht hp hp3 hd)
    have hchar (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : p ^ 2 ∣ n ↔ p = 65537 := by
      have h := hS p
      rw [hset, Finset.mem_singleton] at h
      exact ⟨fun hd => h.mpr ⟨hp, hp2, hd⟩, fun he => (h.mp he).2.2⟩
    have hn126 : ¬ 126943 ∣ n := fun h =>
      (by decide : (126943 : ℕ) ≠ 65537) ((hchar 126943 (by norm_num1) (by decide)).mp (h126 h))
    have hn131 : ¬ 131071 ∣ n := fun h =>
      (by decide : (131071 : ℕ) ≠ 65537) ((hchar 131071 (by norm_num1) (by decide)).mp (h131 h))
    exact (hA n hu hchar hmod h48 h3 h5 h7 h19 h31 h223 h607 h3967 h8191 h16381
      hn7933 hn19423 hn126 hn131 hgap).trans (le_max_left ..)
  · have hqI : q ∈ I := Finset.mem_Ico.mpr ⟨hfloor q hq, hql⟩
    have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨q, hq⟩)
    have hval := (hB q hqI).choose_spec n hu hsq S hS hadm hweight h4 h3 h5 h7 h19 hres h16
      h64 h31 h223 h607 h3967 h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131
      hprod hcard hgap (Nat.succ_le_of_lt (lt_of_le_of_ne hpos (Ne.symm hs))) hq
    have hb : padicValNat 2 n ≤ B q := by simpa only [B, dif_pos hqI] using hval
    exact hb.trans ((Finset.le_sup hqI).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
