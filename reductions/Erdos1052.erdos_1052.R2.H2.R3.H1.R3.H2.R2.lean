import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

/-!
# Depth-one vs. multi-step Mersenne descendant split under a seed prime

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2` (uniformly bounding the
number of Mersenne primes `q ∈ S` reachable from a seed prime `r ∈ S` with
`r ∣ 2 ^ a + 1`) into two structurally simpler counting hypotheses:

1. Unconditionally inside `main`, we prove:
   - Exact `2`-adic seed order congruence `2 ^ (a.factorization 2 + 1) ∣ r - 1`.
   - Mersenne seed exclusion: no Mersenne prime `q > 3` divides `2 ^ a + 1`, so
     `q ≠ r` for every `q > 3` (handling `{3}` directly in the constant `+ 1`).
   - Mersenne sink property: every Mersenne prime `p ∈ S` has no outgoing shift
     edge in `S`, so any multi-step path from `r` to `q > 3` with `¬ q ∣ 1 + r`
     must pass through a non-Mersenne child `p ∈ S` (`ordCompl[2] (1 + p) ≠ 1`,
     `q < p < r`, `p ∣ 1 + r`).
   - Quadratic `2`-adic Mersenne-exponent budget `M.card ^ 2 + 2 * M.card ≤ a + 1`
     for any subset `M ⊆ S` of Mersenne primes `> 3`, and product divisibility
     `(∏ q ∈ M1, q) ∣ 1 + r` for direct Mersenne children.
2. Splitting `D(r) \ {3}` into `H1` (direct depth-1 Mersenne children `q ∣ 1 + r`)
   and `H2` (multi-step Mersenne descendants through a non-Mersenne child `p ∣ 1 + r`)
   completes the reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2

open scoped Classical

/-- Direct depth-one Mersenne children `q > 3` dividing `1 + r` for a seed prime
`r ∣ 2 ^ a + 1`, carrying the proven 2-adic seed congruence, product divisibility,
and quadratic Mersenne-exponent budget. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + r)
        (∏ q ∈ M, q) ∣ 1 + r → M.card ^ 2 + 2 * M.card ≤ a + 1 →
        M.card ≤ K

/-- Multi-step Mersenne descendants `q > 3` of a seed prime `r ∣ 2 ^ a + 1` passing
through a non-Mersenne child `p ∈ S` (`q < p < r`, `p ∣ 1 + r`), carrying the proven
2-adic seed congruence and quadratic Mersenne-exponent budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          ∃ p ∈ S, p < r ∧ p ∣ 1 + r ∧ ordCompl[2] (1 + p) ≠ 1 ∧ q < p ∧ reaches p q)
        M.card ^ 2 + 2 * M.card ≤ a + 1 →
        M.card ≤ K

lemma mersenne_exp_ge_three_and_odd {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Odd ((1 + q).factorization 2) := by
  let e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have he3 : 3 ≤ e := by
    by_contra! hlt
    interval_cases e <;> norm_num at h2e <;> omega
  have he_odd : Odd e := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ e := by omega
    obtain ⟨m, hm⟩ := h2dvd
    have hm2 : 2 ≤ m := by omega
    have h2m_ge4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hfactor : q = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ m := by omega
      have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      rw [hm] at h2e
      zify [h1, h2] at h2e ⊢
      rw [mul_comm 2 m, pow_mul] at h2e
      linarith [show ((2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ m : ℤ) - 1) * ((2 ^ m : ℤ) + 1) by ring]
    have hdvd_sub : 2 ^ m - 1 ∣ q := ⟨2 ^ m + 1, hfactor⟩
    rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd_sub with h1 | hself
    · omega
    · have hgt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) :=
        lt_mul_of_one_lt_right (by omega) (by omega)
      omega
  exact ⟨he3, he_odd⟩

lemma mersenne_not_dvd_seed {q a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) : ¬ q ∣ 2 ^ a + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, he_odd⟩ := mersenne_exp_ge_three_and_odd hq hq3 hmer
  let e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  intro hd
  have h2e_mod : (2 : ZMod q) ^ e = 1 := by
    have hc : ((2 ^ e : ℕ) : ZMod q) = ((1 + q : ℕ) : ZMod q) := congrArg Nat.cast h2e
    push_cast at hc
    simpa [ZMod.natCast_self] using hc
  have h2a_mod : (2 : ZMod q) ^ a = -1 := by
    have hc : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hc
    linear_combination hc
  have hbad : (1 : ZMod q) = -1 := calc
    (1 : ZMod q) = ((2 : ZMod q) ^ e) ^ a := by simp [h2e_mod]
    _ = ((2 : ZMod q) ^ a) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = -1 := by rw [h2a_mod, he_odd.neg_one_pow]
  have h2z : ((2 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) = 0 := by linear_combination hbad
    simpa using this
  have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
  have := Nat.le_of_dvd (by decide) hq2
  omega

lemma mersenne_sink {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    {p q : ℕ} (hpmer : ordCompl[2] (1 + p) = 1)
    (hreach : Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x) p q) :
    p = q := by
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨t, ⟨htS, _, htdvd⟩, _⟩
  · rfl
  · have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hpmer, mul_one] at hfac
    rw [← hfac] at htdvd
    have ht := (hS t htS).1
    have ht3 := (hS t htS).2
    have ht2 : t ∣ 2 := ht.dvd_of_dvd_pow htdvd
    have := Nat.le_of_dvd (by decide) ht2
    omega

lemma reaches_le {S : Finset ℕ} {x y : ℕ}
    (hreach : Relation.ReflTransGen (fun a b : ℕ => b ∈ S ∧ b < a ∧ b ∣ 1 + a) x y) :
    y ≤ x := by
  induction hreach with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (le_of_lt hstep.2.1).trans ih

lemma sum_odd_ge_three (E : Finset ℕ) (hE : ∀ e ∈ E, 3 ≤ e ∧ Odd e) :
    E.card ^ 2 + 2 * E.card ≤ ∑ e ∈ E, e := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hm_not : m ∉ s := fun hm => (hmax m hm).false
    have hm_mem : m ∈ insert m s := Finset.mem_insert_self m s
    have hm_prop : 3 ≤ m ∧ Odd m := hE m hm_mem
    have hs_prop : ∀ e ∈ s, 3 ≤ e ∧ Odd e := fun e he => hE e (Finset.mem_insert_of_mem he)
    have hih := ih hs_prop
    have hm_ge : 2 * s.card + 3 ≤ m := by
      have hsub : s.image (fun e => (e - 3) / 2) ⊆ Finset.range ((m - 3) / 2) := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have he_lt := hmax e he
        obtain ⟨he3, ⟨k, hk⟩⟩ := hs_prop e he
        obtain ⟨j, hj⟩ := hm_prop.2
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun e => (e - 3) / 2) (s : Set ℕ) := by
        intro x hx y hy heq
        obtain ⟨hx3, ⟨kx, hkx⟩⟩ := hs_prop x hx
        obtain ⟨hy3, ⟨ky, hky⟩⟩ := hs_prop y hy
        dsimp only at heq
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
      obtain ⟨j, hj⟩ := hm_prop.2
      omega
    rw [Finset.card_insert_of_notMem hm_not, Finset.sum_insert hm_not]
    nlinarith

lemma prod_primes_dvd {M : Finset ℕ} {n : ℕ}
    (hprime : ∀ q ∈ M, q.Prime) (hdvd : ∀ q ∈ M, q ∣ n) :
    (∏ q ∈ M, q) ∣ n := by
  induction M using Finset.induction with
  | empty => simp
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq_prime : q.Prime := hprime q (Finset.mem_insert_self q s)
    have hq_dvd : q ∣ n := hdvd q (Finset.mem_insert_self q s)
    have hs_dvd : (∏ x ∈ s, x) ∣ n := ih
      (fun x hx => hprime x (Finset.mem_insert_of_mem hx))
      (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hcop : Nat.Coprime q (∏ x ∈ s, x) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro x hx
      have hx_prime := hprime x (Finset.mem_insert_of_mem hx)
      have hne : q ≠ x := fun h => hqs (h ▸ hx)
      exact (Nat.coprime_primes hq_prime hx_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hs_dvd

lemma mersenne_card_quad_bound {a c : ℕ} {S M : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hMS : M ⊆ S) (hM : ∀ q ∈ M, 3 < q ∧ ordCompl[2] (1 + q) = 1) :
    M.card ^ 2 + 2 * M.card ≤ a + 1 := by
  let f : ℕ → ℕ := fun q => (1 + q).factorization 2
  have hinj : Set.InjOn f (M : Set ℕ) := by
    intro x hx y hy hxy
    have hfx := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
    have hfy := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
    rw [(hM x hx).2, mul_one] at hfx
    rw [(hM y hy).2, mul_one] at hfy
    have : 1 + x = 1 + y := by rw [← hfx, ← hfy]; exact congrArg (2 ^ ·) hxy
    omega
  have hE : ∀ e ∈ M.image f, 3 ≤ e ∧ Odd e := by
    intro e he
    obtain ⟨q, hqM, rfl⟩ := Finset.mem_image.mp he
    exact mersenne_exp_ge_three_and_odd (hS q (hMS hqM)).1 (hM q hqM).1 (hM q hqM).2
  have hsum_quad : M.card ^ 2 + 2 * M.card ≤ ∑ q ∈ M, f q := by
    have h := sum_odd_ge_three (M.image f) hE
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h
    exact h
  have hdvd_prod : (∏ q ∈ M, (1 + q)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact (Finset.prod_dvd_prod_of_subset M S (fun q => 1 + q) hMS).trans (dvd_mul_left _ _)
  have hprodM_ne0 : (∏ q ∈ M, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodS_ne0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs_ne0 : 2 * (2 ^ a * c) * (∏ p ∈ S, p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0
  have hval_le := (Nat.factorization_le_iff_dvd hprodM_ne0 hrhs_ne0).mpr hdvd_prod 2
  have hlhs_val : (∏ q ∈ M, (1 + q)).factorization 2 = ∑ q ∈ M, f q := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2S : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    have hp2 : p = 2 := ((hS p hp).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2p
    subst hp2
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hrhs_val : (2 * (2 ^ a * c) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
      Nat.factorization_mul (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
      Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.factorization_eq_zero_of_not_dvd h2S]
    omega
  rw [hlhs_val, hrhs_val] at hval_le
  exact hsum_quad.trans hval_le

lemma seed_two_adic_congr {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2_ne0
    linear_combination -h
  let d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    norm_num
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2a (by omega)
  have hd_dvd_pm1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne0
  have hd_val_ge : a.factorization 2 + 1 ≤ d.factorization 2 := by
    by_contra! hlt
    have hle : d.factorization 2 ≤ a.factorization 2 := by omega
    apply hd_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' ha]
    intro r
    by_cases hr2 : r = 2
    · subst hr2; exact hle
    · have h := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_2a r
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2), zero_add] at h
      exact h
  exact ((Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hd_val_ge).trans hd_dvd_pm1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨1 + K1 + K2, ?_⟩
  intro a S b u ha hS4 hSsub hpS hbal reaches r hrS hrseed
  have hrp := (hpS r hrS).1
  have hr2 : r ≠ 2 := by
    have := (Finset.mem_Icc.mp (hSsub hrS)).1; omega
  have hcongr : 2 ^ (a.factorization 2 + 1) ∣ r - 1 :=
    seed_two_adic_congr hrp hr2 (by omega) hrseed
  let M1 := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + r)
  let M2 := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
    ∃ p ∈ S, p < r ∧ p ∣ 1 + r ∧ ordCompl[2] (1 + p) ≠ 1 ∧ q < p ∧ reaches p q)
  have hM1_prod : (∏ q ∈ M1, q) ∣ 1 + r :=
    prod_primes_dvd (fun q hq => (hpS q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => (Finset.mem_filter.mp hq).2.2.2)
  have hM1_quad : M1.card ^ 2 + 2 * M1.card ≤ a + 1 :=
    mersenne_card_quad_bound (by omega : 0 < a) hc hpS hbal
      (Finset.filter_subset _ S) (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.1⟩)
  have hM2_quad : M2.card ^ 2 + 2 * M2.card ≤ a + 1 :=
    mersenne_card_quad_bound (by omega : 0 < a) hc hpS hbal
      (Finset.filter_subset _ S) (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.1⟩)
  have hM1_le : M1.card ≤ K1 := hK1 a S ha hS4 hSsub hpS hbal r hrS hrseed hcongr hM1_prod hM1_quad
  have hM2_le : M2.card ≤ K2 := hK2 a S ha hS4 hSsub hpS hbal r hrS hrseed hcongr hM2_quad
  have hcover : S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q) ⊆
      ({3} : Finset ℕ) ∪ (M1 ∪ M2) := by
    intro q hqF
    obtain ⟨hqS, hqmer, hreach⟩ := Finset.mem_filter.mp hqF
    have hq3le : 3 ≤ q := (Finset.mem_Icc.mp (hSsub hqS)).1
    by_cases hq3 : q = 3
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hq3)
    have hq_gt3 : 3 < q := by omega
    refine Finset.mem_union_right _ ?_
    by_cases hdir : q ∣ 1 + r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, hq_gt3, hqmer, hdir⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hq_gt3, hqmer, ?_⟩)
      have hne_qr : r ≠ q := by
        rintro rfl
        exact mersenne_not_dvd_seed hrp hq_gt3 hqmer hrseed
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨p, hstep, hpq⟩
      · exact absurd rfl hne_qr
      · obtain ⟨hp_in_S, hpr, hpdvd⟩ := hstep
        have hp_ne_q : p ≠ q := by rintro rfl; exact hdir hpdvd
        have hp_not_mer : ordCompl[2] (1 + p) ≠ 1 := by
          intro hpm
          exact hp_ne_q (mersenne_sink
            (fun x hx => ⟨(hpS x hx).1, (Finset.mem_Icc.mp (hSsub hx)).1⟩) hpm hpq)
        have hq_lt_p : q < p := lt_of_le_of_ne (reaches_le hpq) (Ne.symm hp_ne_q)
        exact ⟨p, hp_in_S, hpr, hpdvd, hp_not_mer, hq_lt_p, hpq⟩
  calc (S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q)).card
      ≤ (({3} : Finset ℕ) ∪ (M1 ∪ M2)).card := Finset.card_le_card hcover
    _ ≤ ({3} : Finset ℕ).card + (M1 ∪ M2).card := Finset.card_union_le _ _
    _ ≤ 1 + (M1.card + M2.card) := by
        simpa only [Finset.card_singleton] using Nat.add_le_add_left (Finset.card_union_le M1 M2) 1
    _ ≤ 1 + K1 + K2 := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2
