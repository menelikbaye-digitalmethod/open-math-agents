import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3

/-!
# Unique shifted-parent extraction and Mersenne vs. non-Mersenne odd-part split

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H2` (uniformly bounding
`(1 + p).factorization 2` for `p ∈ S` in the multi-prime odd powerful core regime)
into two structurally simpler regimes, distinct from merged `R1` and `R2`:

1. Unconditionally inside `main`:
   - Any `p ∈ S` with `3 ≤ (1 + p).factorization 2` satisfies `p % 8 = 7`, hence
     `¬ p ∣ 2 ^ a + 1` by quadratic reciprocity (crediting note #227114).
   - Any `p ∣ σ*(c)` is bounded directly by `1 + σ*(c)` (depending only on `c`).
   - Every remaining `p ∈ S` with `3 ≤ (1 + p).factorization 2` and `¬ p ∣ σ*(c)` has
     exact shift-valuation sum `∑ x ∈ S, (1 + x).factorization p = 1`, yielding a
     UNIQUE parent `r ∈ S` with `p ∣ 1 + r`, `2 * p - 1 ≤ r`, `(1 + r).factorization p = 1`,
     and `ordCompl[2] (1 + r) ≠ 1`.
2. Splitting on `ordCompl[2] (1 + p)`:
   - `H1` (Mersenne primes `ordCompl[2] (1 + p) = 1`): proves `Odd ((1 + p).factorization 2)`
     and `2 ^ ((1 + p).factorization 2) = 1 + p`.
   - `H2` (non-Mersenne primes `3 ≤ ordCompl[2] (1 + p)`): carries the exact factorization
     `2 ^ ((1 + p).factorization 2) * ordCompl[2] (1 + p) = 1 + p` alongside the unique
     shifted parent.
-/

-- uses note #227114
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3

/-- Uniform 2-adic exponent bound for Mersenne primes `p ∈ S` (`ordCompl[2] (1 + p) = 1`,
`3 ≤ (1 + p).factorization 2`, `Odd ((1 + p).factorization 2)`) possessing a unique
non-Mersenne shifted parent `r ∈ S` with `p ∣ 1 + r` and `2 * p - 1 ≤ r`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → Odd ((1 + p).factorization 2) →
        ordCompl[2] (1 + p) = 1 → 2 ^ ((1 + p).factorization 2) = 1 + p →
        ¬ p ∣ 2 ^ a + 1 →
        (∃! r : ℕ, r ∈ S ∧ p ∣ 1 + r) →
        (∃ r ∈ S, 2 * p - 1 ≤ r ∧ p ∣ 1 + r ∧ (1 + r).factorization p = 1 ∧
          ordCompl[2] (1 + r) ≠ 1) →
        (1 + p).factorization 2 ≤ V

/-- Uniform 2-adic exponent bound for non-Mersenne primes `p ∈ S` (`3 ≤ ordCompl[2] (1 + p)`,
`3 ≤ (1 + p).factorization 2`) possessing a unique non-Mersenne shifted parent `r ∈ S`
with `p ∣ 1 + r`, `2 * p - 1 ≤ r`, and `(1 + r).factorization p = 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → 3 ≤ ordCompl[2] (1 + p) →
        ¬ p ∣ 2 ^ a + 1 →
        (∃! r : ℕ, r ∈ S ∧ p ∣ 1 + r) →
        (∃ r ∈ S, 2 * p - 1 ≤ r ∧ p ∣ 1 + r ∧ (1 + r).factorization p = 1 ∧
          ordCompl[2] (1 + r) ≠ 1) →
        (1 + p).factorization 2 ≤ V

lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

lemma not_dvd_seed_of_val_ge_three {p a : ℕ} (hp : p.Prime)
    (hv : 3 ≤ (1 + p).factorization 2) : ¬ p ∣ 2 ^ a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h8 : 8 ∣ 1 + p := by
    have hpow : 2 ^ 3 ∣ 2 ^ (1 + p).factorization 2 := pow_dvd_pow 2 hv
    exact hpow.trans (Nat.ordProj_dvd (1 + p) 2)
  obtain ⟨k, hk⟩ := h8
  have h8m : p % 8 = 7 := by omega
  have h4m : p % 4 = 3 := by omega
  have hs : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr h8m)
  intro hd
  have he : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at he
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination he
  exact (ZMod.exists_sq_eq_neg_one_iff.mp (hneg ▸ hs.pow a)) h4m

lemma mersenne_exp_odd_of_val_ge_three {p : ℕ} (hp : p.Prime)
    (hv : 3 ≤ (1 + p).factorization 2) (hmer : ordCompl[2] (1 + p) = 1) :
    Odd ((1 + p).factorization 2) := by
  let e := (1 + p).factorization 2
  have h2e : 2 ^ e = 1 + p := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have hp7 : 7 ≤ p := by
    have h8 : 8 ≤ 2 ^ e := calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hv
    omega
  rw [Nat.odd_iff]
  by_contra heven
  have h2dvd : 2 ∣ e := by omega
  obtain ⟨m, hm⟩ := h2dvd
  have hm2 : 2 ≤ m := by omega
  have h2m_ge4 : 4 ≤ 2 ^ m := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
  have hfactor : p = (2 ^ m - 1) * (2 ^ m + 1) := by
    have h1 : 1 ≤ 2 ^ m := by omega
    have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    rw [hm] at h2e
    zify [h1, h2] at h2e ⊢
    rw [mul_comm 2 m, pow_mul] at h2e
    linarith [show ((2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ m : ℤ) - 1) * ((2 ^ m : ℤ) + 1) by ring]
  have hdvd_sub : 2 ^ m - 1 ∣ p := ⟨2 ^ m + 1, hfactor⟩
  rcases hp.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd_sub with h1 | hself
  · omega
  · have hgt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) :=
      lt_mul_of_one_lt_right (by omega) (by omega)
    omega

lemma unique_shifted_parent {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hnot_seed : ¬ p ∣ 2 ^ a + 1)
    (hnot_core : ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) :
    (∃! r : ℕ, r ∈ S ∧ p ∣ 1 + r) ∧
      ∃ r ∈ S, 2 * p - 1 ≤ r ∧ p ∣ 1 + r ∧ (1 + r).factorization p = 1 ∧
        ordCompl[2] (1 + r) ≠ 1 := by
  have hp := (hS p hpS).1
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hσ_ne0 : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have h2a1_ne0 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hprod1_ne0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodS_ne0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hbal' : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
    rwa [sigma_power_two_times ha hc] at hbal
  have hp2_not : ¬ p ∣ 2 := fun h =>
    (hS p hpS).2 (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hp2 : p ≠ 2 := by rintro rfl; exact hp2_not (dvd_refl 2)
  have hpbase : ¬ p ∣ 2 * (2 ^ a * c) := fun h =>
    (hp.dvd_mul.mp h).elim hp2_not (hS p hpS).2
  have hprod1_val : (∏ q ∈ S, (1 + q)).factorization p = ∑ q ∈ S, (1 + q).factorization p := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have hprodS_val : (∏ q ∈ S, q).factorization p = 1 := by
    rw [Nat.factorization_prod (fun q hq => (hS q hq).1.ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ S, q.factorization p = if q = p then 1 else 0 := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp; simp [hp.factorization_self]
      · rw [if_neg hqp]
        exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hd).symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S p, if_pos hpS]
  have hval := congrArg (fun n : ℕ => n.factorization p) hbal'
  rw [Nat.factorization_mul (mul_ne_zero h2a1_ne0 hσ_ne0) hprod1_ne0,
    Nat.factorization_mul h2a1_ne0 hσ_ne0,
    Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot_seed,
    Nat.factorization_eq_zero_of_not_dvd hnot_core,
    Nat.factorization_eq_zero_of_not_dvd hpbase,
    zero_add, zero_add, zero_add, hprod1_val, hprodS_val] at hval
  have hex : ∃ r ∈ S, p ∣ 1 + r := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ q ∈ S, (1 + q).factorization p = 0 :=
      Finset.sum_eq_zero fun q hq => Nat.factorization_eq_zero_of_not_dvd (hnone q hq)
    omega
  obtain ⟨r, hrS, hpr⟩ := hex
  have hrp := (hS r hrS).1
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (hS 2 hrS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hval_r : (1 + r).factorization p = 1 := by
    have hge1 : 1 ≤ (1 + r).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpr)
    have hle1 : (1 + r).factorization p ≤ ∑ q ∈ S, (1 + q).factorization p :=
      Finset.single_le_sum (f := fun q => (1 + q).factorization p) (fun _ _ => Nat.zero_le _) hrS
    omega
  have huniq : ∀ r' : ℕ, r' ∈ S ∧ p ∣ 1 + r' → r' = r := by
    intro r' ⟨hr'S, hpr'⟩
    by_contra hne
    have hge1 : 1 ≤ (1 + r').factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpr')
    have hsub : ({r, r'} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hrS
      · exact (Finset.mem_singleton.mp hx') ▸ hr'S
    have hsum_ge : (1 + r).factorization p + (1 + r').factorization p ≤
        ∑ q ∈ S, (1 + q).factorization p := by
      have hpair : ∑ q ∈ ({r, r'} : Finset ℕ), (1 + q).factorization p =
          (1 + r).factorization p + (1 + r').factorization p := by
        rw [Finset.sum_pair (Ne.symm hne)]
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  have h2r : 2 ∣ 1 + r := by
    obtain ⟨k, hk⟩ := hrp.odd_of_ne_two hr2; omega
  have hcop2p : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp2 ((hp.dvd_iff_eq (by decide)).mp h)
  have h2p_dvd : 2 * p ∣ 1 + r := hcop2p.mul_dvd_of_dvd_of_dvd h2r hpr
  have hr_ge : 2 * p - 1 ≤ r := by
    have := Nat.le_of_dvd (by omega : 0 < 1 + r) h2p_dvd
    omega
  have hr_not_mer : ordCompl[2] (1 + r) ≠ 1 := by
    intro hmer
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
    rw [hmer, mul_one] at hfac
    rw [← hfac] at hpr
    exact hp2_not (hp.dvd_of_dvd_pow hpr)
  exact ⟨⟨r, ⟨hrS, hpr⟩, huniq⟩, r, hrS, hr_ge, hpr, hval_r, hr_not_mer⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H2 := by
  intro h1 h2 c hc hpow hcard
  obtain ⟨V1, hV1⟩ := h1 c hc hpow hcard
  obtain ⟨V2, hV2⟩ := h2 c hc hpow hcard
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨max 2 (max (1 + σ) (max V1 V2)), ?_⟩
  intro a S b u ha hS4 hSsub hS hbal p hpS
  by_cases hv2 : (1 + p).factorization 2 ≤ 2
  · exact hv2.trans (le_max_left _ _)
  have hv3 : 3 ≤ (1 + p).factorization 2 := by omega
  have hp := (hS p hpS).1
  by_cases hcore : p ∣ σ
  · have hσ_pos : 0 < σ := Finset.prod_pos fun _ _ => by omega
    have hp_le : p ≤ σ := Nat.le_of_dvd hσ_pos hcore
    have hv_le_pow : (1 + p).factorization 2 < 2 ^ ((1 + p).factorization 2) :=
      Nat.lt_two_pow_self
    have hpow_le : 2 ^ ((1 + p).factorization 2) ≤ 1 + p :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (1 + p) 2)
    have hv_le_core : (1 + p).factorization 2 ≤ 1 + σ := by omega
    exact hv_le_core.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hnot_seed : ¬ p ∣ 2 ^ a + 1 := not_dvd_seed_of_val_ge_three hp hv3
  obtain ⟨huniq, hpar⟩ := unique_shifted_parent (by omega : 0 < a) hc hpS hS hbal hnot_seed hcore
  by_cases hmer : ordCompl[2] (1 + p) = 1
  · have hodd_v : Odd ((1 + p).factorization 2) := mersenne_exp_odd_of_val_ge_three hp hv3 hmer
    have h2v : 2 ^ ((1 + p).factorization 2) = 1 + p := by
      have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      rw [hmer, mul_one] at hfac
      exact hfac
    have hle1 : (1 + p).factorization 2 ≤ V1 :=
      hV1 a S ha hS4 hSsub hS hbal p hpS hv3 hodd_v hmer h2v hnot_seed huniq hpar
    exact hle1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hoc_odd : Odd (ordCompl[2] (1 + p)) := by
      rw [Nat.odd_iff]
      by_contra h
      exact Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hoc_ge3 : 3 ≤ ordCompl[2] (1 + p) := by
      obtain ⟨k, hk⟩ := hoc_odd; omega
    have hle2 : (1 + p).factorization 2 ≤ V2 :=
      hV2 a S ha hS4 hSsub hS hbal p hpS hv3 hoc_ge3 hnot_seed huniq hpar
    exact hle2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3
