import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1
import Mathlib

-- Adapted from Additive.lean, Basic.lean, Mertens.lean, IntegerMoments.lean,
-- Cumulative.lean, CrossTerm.lean, Renewal.lean, and FinalAssembly.lean by
-- Jacob Parish (Plasma AI), Apache-2.0:
-- https://github.com/plasma-ai/erdos-408/tree/4ea44bf911f8
-- Elementary proofs of Mertens' first and second theorems and Chebyshev prime bounds
-- are proved directly from Mathlib with zero external dependencies.

open Erdos408 Filter Finset Real MeasureTheory
open scoped Topology

namespace OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R2

def H1 : Prop :=
  let F := fun n : ℕ => ∑ p ∈ n.primeFactors, n.factorization p * (if p = 2 then 1 else f p - 1)
  let dyadicPrimes := fun y : ℝ => (Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime
  let harmonicF := fun y : ℝ => ∑ q ∈ (Finset.Ioc 1 ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q
  ∃ K : ℝ, ∀ᶠ y : ℝ in atTop,
    |∑ p ∈ dyadicPrimes y, (F p : ℝ) - (dyadicPrimes y).card * harmonicF y| ≤
      K * (dyadicPrimes y).card * Real.log y / Real.log (Real.log y) ^ 6

def H2 : Prop :=
  let F := fun n : ℕ => ∑ p ∈ n.primeFactors, n.factorization p * (if p = 2 then 1 else f p - 1)
  let dyadicPrimes := fun y : ℝ => (Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime
  let primesLE := fun y : ℝ => (Finset.Ioc 1 ⌊y⌋₊).filter Nat.Prime
  let harmonicFSq := fun y : ℝ => ∑ q ∈ primesLE y, (F q : ℝ) ^ 2 / q
  let harmonicFPair := fun y : ℝ =>
    ∑ q ∈ primesLE y, ∑ r ∈ (primesLE (y / q)).filter (fun r => r ≠ q),
      (F q : ℝ) * F r / (q * r)
  ∃ K : ℝ, ∀ᶠ y : ℝ in atTop,
    |∑ p ∈ dyadicPrimes y, (F p : ℝ) ^ 2 -
        (dyadicPrimes y).card * (harmonicFSq y + harmonicFPair y)| ≤
      K * (dyadicPrimes y).card * Real.log y ^ 2 / Real.log (Real.log y) ^ 6

section Proofs

/- ### 1. Additive Height `F` and Pillai Bounds -/

private lemma totient_iterate_exists_408 (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, 1 ≤ k ∧ Nat.totient^[k] n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact ⟨1, le_rfl, by simp⟩
    · obtain ⟨k, hk1, hk⟩ := ih (Nat.totient n) (Nat.totient_lt n (by omega))
        (Nat.totient_pos.mpr (by omega))
      exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma f408_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ Erdos408.f n ∧ Nat.totient^[Erdos408.f n] n = 1 :=
  Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}) (totient_iterate_exists_408 n hn)

private lemma f408_le_of {n k : ℕ} (hk : 1 ≤ k) (h : Nat.totient^[k] n = 1) :
    Erdos408.f n ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

private lemma f408_rec {n : ℕ} (hn : 3 ≤ n) :
    Erdos408.f n = Erdos408.f (Nat.totient n) + 1 := by
  have hφ : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (by omega)
  obtain ⟨h1, h2⟩ := f408_spec (Nat.totient n) hφ
  obtain ⟨h3, h4⟩ := f408_spec n (by omega)
  apply le_antisymm
  · apply f408_le_of (by omega)
    rw [Function.iterate_succ_apply]
    exact h2
  · have hne : Erdos408.f n ≠ 1 := by
      intro h
      rw [h, Function.iterate_one, Nat.totient_eq_one_iff] at h4
      omega
    have h5 : Nat.totient^[Erdos408.f n - 1] (Nat.totient n) = 1 := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel h3]
      exact h4
    have := f408_le_of (n := Nat.totient n) (by omega) h5
    omega

private lemma induction_on_primes_mul {P : ℕ → Prop} (h1 : P 1)
    (hp : ∀ p, p.Prime → (∀ m, m ≠ 0 → m < p → P m) → P p)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → P a → P b → P (a * b)) : ∀ n, n ≠ 0 → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact h1
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < n by omega)
    have hdvd := Nat.minFac_dvd n
    have hq : n / n.minFac < n := Nat.div_lt_self (by omega) hmin.one_lt
    have hq0 : n / n.minFac ≠ 0 := (Nat.div_pos hle hmin.pos).ne'
    rw [← Nat.mul_div_cancel' hdvd]
    exact hmul _ _ hmin.ne_zero hq0
      (hp _ hmin fun m hm hlt => ih m (by omega) hm) (ih _ hq hq0)

private lemma additive_height_props :
    let F := fun n : ℕ => ∑ p ∈ n.primeFactors, n.factorization p * (if p = 2 then 1 else Erdos408.f p - 1)
    F 1 = 0 ∧
    (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → F (m * n) = F m + F n) ∧
    (∀ {n : ℕ}, n ≠ 0 → F n = ∑ q ∈ n.primeFactors, n.factorization q * F q) ∧
    (∀ {n : ℕ}, n ≠ 0 → Real.log n / Real.log 3 ≤ (F n : ℝ)) ∧
    (∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2) := by
  intro F
  let wt : ℕ → ℕ := fun p => if p = 2 then 1 else Erdos408.f p - 1
  have hF_finsupp : ∀ n : ℕ, F n = n.factorization.sum (fun p k => k * wt p) := fun _ => rfl
  have hF_one : F 1 = 0 := by simp [F]
  have hF_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → F (a * b) = F a + F b := by
    intro a b ha hb
    rw [hF_finsupp, hF_finsupp, hF_finsupp, Nat.factorization_mul ha hb]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have hF_prime_pow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, F (p ^ k) = k * wt p := by
    intro p hp k
    rw [hF_finsupp, hp.factorization_pow, Finsupp.sum_single_index (zero_mul _)]
  have hF_prime : ∀ {p : ℕ}, p.Prime → F p = wt p := by
    intro p hp
    simpa using hF_prime_pow hp 1
  have hF_two : F 2 = 1 := by
    simpa [wt] using hF_prime Nat.prime_two
  have hF_fact : ∀ {n : ℕ}, n ≠ 0 → F n = ∑ q ∈ n.primeFactors, n.factorization q * F q := by
    intro n _
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hF_prime (Nat.prime_of_mem_primeFactors hq)]
  have hF_prod : ∀ (s : Finset ℕ) (g : ℕ → ℕ), (∀ i ∈ s, g i ≠ 0) →
      F (∏ i ∈ s, g i) = ∑ i ∈ s, F (g i) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [hF_one]
    | insert a s ha ih =>
      have hs : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        hF_mul (hg a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]
  have hF_totient : ∀ {n : ℕ}, n ≠ 0 →
      (∀ p, p.Prime → p ∣ n → p ≠ 2 → F (p - 1) = wt p) →
      F (Nat.totient n) + (if 2 ∣ n then 1 else 0) = F n := by
    intro n hn hw
    have hne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) ≠ 0 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega)
    rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization,
      hF_prod _ _ hne]
    have h2 : (if 2 ∣ n then 1 else 0) = ∑ p ∈ n.primeFactors, (if p = 2 then 1 else 0) := by
      rw [Finset.sum_ite_eq']
      simp [Nat.mem_primeFactors, Nat.prime_two, hn]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have ha : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn hpn
    have hp1 : p - 1 ≠ 0 := by have := hpp.two_le; omega
    rw [hF_mul (pow_ne_zero _ hpp.ne_zero) hp1, hF_prime_pow hpp]
    obtain ⟨b, hb⟩ : ∃ b, n.factorization p = b + 1 := ⟨n.factorization p - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]
    by_cases hp2 : p = 2
    · subst hp2; simp [wt, hF_one]
    · rw [hw p hpp hpn hp2]; simp [wt, hp2]; ring
  have hf_eq_F : ∀ n : ℕ, 1 ≤ n → Erdos408.f n = F n + n % 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
      · rw [Erdos408.f_one, hF_one]
      · rw [Erdos408.f_two, hF_two]
      · have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
        have hev : Even (Nat.totient n) := Nat.totient_even (by omega)
        have hpos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (by omega)
        have ihφ := ih _ hlt hpos
        have hmod : Nat.totient n % 2 = 0 := Nat.even_iff.mp hev
        have hw : ∀ p, p.Prime → p ∣ n → p ≠ 2 → F (p - 1) = wt p := by
          intro p hp hpn hp2
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hple : p ≤ n := Nat.le_of_dvd (by omega) hpn
          have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
          have ihp := ih (p - 1) (by omega) (by omega)
          have hfp := f408_rec hp3
          rw [Nat.totient_prime hp] at hfp
          dsimp [wt]; rw [if_neg hp2]; omega
        have key := hF_totient (by omega : n ≠ 0) hw
        rw [f408_rec h3, ihφ, hmod]
        split_ifs at key with h2 <;> omega
  have hF_odd_prime : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      1 ≤ (p - 1) / 2 ∧ p = 2 * ((p - 1) / 2) + 1 ∧ F p = 1 + F ((p - 1) / 2) := by
    intro p hp h2
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two h2
    have hp2_le := hp.two_le
    refine ⟨by omega, by omega, ?_⟩
    have hfp := f408_rec (show 3 ≤ p by omega)
    rw [Nat.totient_prime hp] at hfp
    have hf_pm1 := hf_eq_F (p - 1) (by omega)
    have hev_pm1 : (p - 1) % 2 = 0 := by omega
    have hFp : F p = F (p - 1) := by
      rw [hF_prime hp]; dsimp [wt]; rw [if_neg h2]; omega
    rw [hFp, show p - 1 = 2 * ((p - 1) / 2) by omega,
      hF_mul two_ne_zero (by omega), hF_two]
    congr 2
    omega
  have h_lower : ∀ {n : ℕ}, n ≠ 0 → Real.log n / Real.log 3 ≤ (F n : ℝ) := by
    intro n hn
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    refine induction_on_primes_mul (P := fun k => Real.log k / Real.log 3 ≤ (F k : ℝ))
      (by simp [hF_one]) (fun p hp ih => ?_) (fun a b ha hb iha ihb => ?_) n hn
    · by_cases h2 : p = 2
      · subst h2
        simp only [hF_two, Nat.cast_one, Nat.cast_ofNat]
        rw [div_le_one h3]
        exact Real.log_le_log (by norm_num) (by norm_num)
      obtain ⟨hm1, hpm, hFp⟩ := hF_odd_prime hp h2
      set m := (p - 1) / 2
      have ihm := ih m (by omega) (by omega)
      have hlog : Real.log p ≤ Real.log 3 + Real.log m := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by rw [hpm]; push_cast; linarith)
      rw [hFp, Nat.cast_add, Nat.cast_one, div_le_iff₀ h3]
      rw [div_le_iff₀ h3] at ihm
      linarith
    · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div, hF_mul ha hb,
        Nat.cast_add]
      exact add_le_add iha ihb
  have h_upper : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2 := by
    intro n hn
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine induction_on_primes_mul (P := fun k => (F k : ℝ) ≤ Real.log k / Real.log 2)
      (by simp [hF_one]) (fun p hp ih => ?_) (fun a b ha hb iha ihb => ?_) n hn
    · by_cases hp2 : p = 2
      · subst hp2
        simp only [hF_two, Nat.cast_one, Nat.cast_ofNat, div_self h2.ne', le_refl]
      obtain ⟨hm1, hpm, hFp⟩ := hF_odd_prime hp hp2
      set m := (p - 1) / 2
      have ihm := ih m (by omega) (by omega)
      have hlog : Real.log 2 + Real.log m ≤ Real.log p := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) (by rw [hpm]; push_cast; linarith)
      rw [hFp, Nat.cast_add, Nat.cast_one, le_div_iff₀ h2]
      rw [le_div_iff₀ h2] at ihm
      linarith
    · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div, hF_mul ha hb,
        Nat.cast_add]
      exact add_le_add iha ihb
  exact ⟨hF_one, hF_mul, hF_fact, h_lower, h_upper⟩

/- ### 2. Prime Intervals and Elementary Mertens' First & Second Theorems -/

private lemma mem_primesIoc {y z : ℝ} {q : ℕ} :
    q ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime ↔ q.Prime ∧ y < q ∧ (q : ℝ) ≤ z := by
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hy, hz⟩, hq⟩
    exact ⟨hq, (Nat.floor_lt' hq.ne_zero).1 hy, (Nat.le_floor_iff' hq.ne_zero).1 hz⟩
  · rintro ⟨hq, hy, hz⟩
    exact ⟨⟨(Nat.floor_lt' hq.ne_zero).2 hy, (Nat.le_floor_iff' hq.ne_zero).2 hz⟩, hq⟩

private lemma mem_primesIoc_one {x : ℝ} {q : ℕ} :
    q ∈ (Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime ↔ q.Prime ∧ (q : ℝ) ≤ x := by
  rw [mem_primesIoc]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by exact_mod_cast h.1.one_lt, h.2⟩⟩

private lemma sum_primesIoc_add (g : ℕ → ℝ) {y z w : ℝ} (hyz : y ≤ z) (hzw : z ≤ w) :
    ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, g p +
      ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime, g p =
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊w⌋₊).filter Nat.Prime, g p := by
  simp only [Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor hyz) (Nat.floor_le_floor hzw)

private lemma sum_primesIoc_eq (f : ℕ → ℝ) {y z : ℝ} (hyz : y ≤ z) :
    ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p =
      ∑ p ∈ (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime, f p -
        ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, f p := by
  have h := Finset.sum_Ioc_consecutive (fun p => if p.Prime then f p else 0) (Nat.zero_le ⌊y⌋₊)
    (Nat.floor_le_floor hyz)
  simp only [Finset.sum_filter] at *
  linarith

private lemma primesIoc_one (x : ℝ) :
    (Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime = (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [Nat.floor_one, mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨_, h⟩, hp⟩ => ⟨⟨hp.pos, h⟩, hp⟩, fun ⟨⟨_, h⟩, hp⟩ => ⟨⟨hp.one_lt, h⟩, hp⟩⟩

private lemma sum_log_div_mul_pred_le_aux {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 - (Real.log N + 2) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hlog : Real.log (N + 1) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (x := (N + 1) / N) (by positivity)
      have h' : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
      linarith
    have hmul : ((N : ℝ) + 1) * (Real.log (N + 1) - Real.log N) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ N + 1)
      have h' : ((N : ℝ) + 1) * (1 / N) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have key : (Real.log N + 2) / N - (Real.log (N + 1) + 2) / (N + 1) -
        Real.log (N + 1) / ((N + 1) * N) =
        (2 - (N + 1) * (Real.log (N + 1) - Real.log N)) / (N * (N + 1)) := by
      field_simp; ring
    have : 0 ≤ (2 - (N + 1) * (Real.log (N + 1) - Real.log N)) / (N * (N + 1)) :=
      div_nonneg (by linarith) (by positivity)
    push_cast
    rw [add_sub_cancel_right]
    linarith

private lemma sum_log_div_mul_pred_le (N : ℕ) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have := div_nonneg (by linarith [Real.log_nonneg h1] : 0 ≤ Real.log N + 2)
    (by linarith : (0 : ℝ) ≤ N)
  linarith [sum_log_div_mul_pred_le_aux hN]

private lemma log_factorial_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
  have heq : ∀ M : ℕ, Real.log (M.factorial : ℝ) = ∑ k ∈ Icc 1 M, Real.log k := by
    intro M
    induction M with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
        sum_Icc_succ_top (by omega), ihm]
      push_cast; ring
  rw [heq N]
  refine ⟨?_, ?_⟩
  · induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      rw [sum_Icc_succ_top (by omega)]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hlog : Real.log (m + 1) - Real.log m ≤ 1 / m := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have h := Real.log_le_sub_one_of_pos (x := (m + 1) / m) (by positivity)
        have h' : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
        linarith
      have hmul : (m : ℝ) * (Real.log (m + 1) - Real.log m) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ m)
        have h' : (m : ℝ) * (1 / m) = 1 := by field_simp
        linarith
      push_cast
      nlinarith
  · calc ∑ k ∈ Icc 1 N, Real.log k ≤ ∑ _k ∈ Icc 1 N, Real.log N := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
          exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkN)
      _ = (N : ℝ) * Real.log N := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma log_factorial_eq_sum_primes (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ (Ioc 0 N).filter Nat.Prime, (N.factorial.factorization p : ℝ) * Real.log p := by
  have hne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hprod : ∏ p ∈ N.factorial.primeFactors, p ^ N.factorial.factorization p = N.factorial := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hne
  conv_lhs => rw [← hprod, Nat.cast_prod]
  rw [Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
    refine sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos, hpp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩, hpp⟩
    · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), Nat.cast_zero, zero_mul]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma mertens_first_nat {N : ℕ} (hN : 1 ≤ N) :
    |∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log p / p - Real.log N| ≤ Real.log 4 + 3 := by
  let P := (Ioc 0 N).filter Nat.Prime
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hf_lo, hf_hi⟩ := log_factorial_bounds hN
  rw [log_factorial_eq_sum_primes N] at hf_lo hf_hi
  -- Upper bound on ∑_{p ≤ N} log p / p - log N ≤ log 4:
  have h_up : ∑ p ∈ P, Real.log p / p - Real.log N ≤ Real.log 4 := by
    have hlow_term : ∀ p ∈ P, ((N : ℝ) / p - 1) * Real.log p ≤
        (N.factorial.factorization p : ℝ) * Real.log p := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hdiv_le : N / p ≤ N.factorial.factorization p := by
        rw [Nat.factorization_factorial hpp (by omega : Nat.log p N < Nat.log p N + 2)]
        simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hfl : (N : ℝ) / p - 1 ≤ (↑(N / p) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hp0]
        have hmod : N % p < p := Nat.mod_lt N hpp.pos
        have hdm : p * (N / p) + N % p = N := Nat.div_add_mod N p
        have hcast : (p : ℝ) * (↑(N / p) : ℝ) + (↑(N % p) : ℝ) = N := by exact_mod_cast hdm
        have hmcast : (↑(N % p) : ℝ) ≤ p := by exact_mod_cast hmod.le
        nlinarith
      exact mul_le_mul_of_nonneg_right (hfl.trans (by exact_mod_cast hdiv_le))
        (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    have hsum_low := (sum_le_sum hlow_term).trans hf_hi
    have hsplit : ∑ p ∈ P, ((N : ℝ) / p - 1) * Real.log p =
        (N : ℝ) * (∑ p ∈ P, Real.log p / p) - ∑ p ∈ P, Real.log p := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [hsplit] at hsum_low
    have htheta : ∑ p ∈ P, Real.log p ≤ Real.log 4 * N := by
      have h := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
      simpa [Chebyshev.theta, P] using h
    have hmulN : (N : ℝ) * (∑ p ∈ P, Real.log p / p - Real.log N) ≤ (N : ℝ) * Real.log 4 := by
      nlinarith
    exact le_of_mul_le_mul_left hmulN hNpos
  -- Lower bound on ∑_{p ≤ N} log p / p - log N ≥ -3:
  have h_lo : -(Real.log 4 + 3) ≤ ∑ p ∈ P, Real.log p / p - Real.log N := by
    have hhi_term : ∀ p ∈ P, (N.factorial.factorization p : ℝ) * Real.log p ≤
        ((N : ℝ) / p + (N : ℝ) / (p * (p - 1))) * Real.log p := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have hp0' : (p : ℝ) ≠ 0 := by positivity
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1 : (N.factorial.factorization p : ℝ) ≤ (N : ℝ) / (p - 1) := by
        have hnat := Nat.factorization_factorial_le_div_pred hpp N
        have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / (p - 1) := by
          refine Nat.cast_div_le.trans ?_
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
        exact (Nat.cast_le.mpr hnat).trans h2
      have h2 : (N : ℝ) / (p - 1) = (N : ℝ) / p + (N : ℝ) / (p * (p - 1)) := by
        field_simp; ring
      exact mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.log_nonneg hp1.le)
    have hsum_hi := hf_lo.trans (sum_le_sum hhi_term)
    have hsplit : ∑ p ∈ P, ((N : ℝ) / p + (N : ℝ) / (p * (p - 1))) * Real.log p =
        (N : ℝ) * (∑ p ∈ P, Real.log p / p) +
          (N : ℝ) * ∑ p ∈ P, Real.log p / (p * (p - 1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [hsplit] at hsum_hi
    have htail : ∑ p ∈ P, Real.log p / (p * (p - 1)) ≤ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun n hn _ => ?_)).trans
        (sum_log_div_mul_pred_le N)
      · obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hpp.two_le, (mem_Ioc.mp hpI).2⟩
      · have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    have hNtail : (N : ℝ) * ∑ p ∈ P, Real.log p / (p * (p - 1)) ≤ 2 * N :=
      (mul_le_mul_of_nonneg_left htail hNpos.le).trans_eq (mul_comm _ _)
    have hmulN : (N : ℝ) * (-3) ≤ (N : ℝ) * (∑ p ∈ P, Real.log p / p - Real.log N) := by
      nlinarith
    have hge3 : -3 ≤ ∑ p ∈ P, Real.log p / p - Real.log N :=
      le_of_mul_le_mul_left hmulN hNpos
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨h_lo, by linarith⟩

private lemma mertens_first_prefix :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p / p - Real.log x| ≤ c := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 4 + 4, by linarith, fun x hx => ?_⟩
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hN1
  have hnat := mertens_first_nat hN1
  have hlog1 : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log hN_pos (Nat.floor_le (by linarith))
  have hlog2 : Real.log x - Real.log ⌊x⌋₊ ≤ 1 := by
    rw [← Real.log_div (by linarith) hN_pos.ne']
    have hlt : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hdiv : x / ⌊x⌋₊ ≤ 2 := by
      rw [div_le_iff₀ hN_pos]
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
      linarith
    calc Real.log (x / ⌊x⌋₊) ≤ x / ⌊x⌋₊ - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
      _ ≤ 1 := by linarith
  rw [abs_le] at hnat ⊢
  constructor <;> linarith

/-- **Mertens' First Theorem** on `(y, z]` (zero external dependencies!). -/
private lemma mertens_first : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
    |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p - Real.log (z / y)| ≤ E := by
  obtain ⟨c, hc, hE⟩ := mertens_first_prefix
  refine ⟨2 * c, by linarith, fun y z hy hyz => ?_⟩
  rw [sum_primesIoc_eq _ hyz, Real.log_div (by linarith) (by linarith)]
  have hy' := abs_le.mp (hE y hy)
  have hz' := abs_le.mp (hE z (by linarith))
  rw [abs_le]
  constructor <;> linarith

private lemma sum_Ico_le_sub_p1 {a g : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k, m ≤ k → k < n → a k ≤ g (k + 1) - g k) : ∑ k ∈ Ico m n, a k ≤ g n - g m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [sum_Ico_succ_top hmn]
    linarith [ih fun k hk hkn => h k hk (by omega), h n hmn (by omega)]

private lemma exists_abs_sub_le_p1 {u ρ : ℕ → ℝ} {N : ℕ} (hρ : Tendsto ρ atTop (𝓝 0))
    (h : ∀ n, N ≤ n → ∀ m, n ≤ m → |u m - u n| ≤ ρ n) :
    ∃ a, ∀ n, N ≤ n → |u n - a| ≤ ρ n := by
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn, hnN⟩ := ((hρ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
    exact ⟨n, fun m hm => (h n hnN m hm).trans_lt hn⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨a, fun n hn => ?_⟩
  rw [abs_sub_comm]
  exact le_of_tendsto ((ha.sub_const _).abs) (eventually_atTop.2 ⟨n, fun m hm => h n hn m hm⟩)

/-- **Mertens' Second Theorem** on `(y, z]` via one-line discrete telescoping (zero external deps!). -/
private lemma mertens_second : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
    |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤
      E / Real.log y := by
  let S : ℕ → ℝ := fun n => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log p / p
  let H : ℕ → ℝ := fun n => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1 : ℝ) / p
  let C₁ : ℝ := Real.log 4 + 3
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  let u : ℕ → ℝ := fun n => H n - S n / Real.log n - Real.log (Real.log n)
  have hstep : ∀ k : ℕ, 2 ≤ k →
      |u (k + 1) - u k| ≤ (C₁ + 1) * (1 / Real.log k - 1 / Real.log (k + 1)) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlk : 0 < Real.log k := Real.log_pos (by linarith)
    have hlk1 : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hlk_le : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
    have hd_inv_nonneg : 0 ≤ 1 / Real.log k - 1 / Real.log ((k : ℝ) + 1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlk hlk_le)
    -- Step increments of H and S
    have hH_succ : H (k + 1) - H k = if (k + 1).Prime then (1 : ℝ) / (k + 1) else 0 := by
      dsimp [H]; simp only [sum_filter]; rw [sum_Ioc_succ_top (by omega)]; push_cast; ring
    have hS_succ : S (k + 1) - S k =
        if (k + 1).Prime then Real.log ((k : ℝ) + 1) / (k + 1) else 0 := by
      dsimp [S]; simp only [sum_filter]; rw [sum_Ioc_succ_top (by omega)]; push_cast; ring
    have hHS_rel : H (k + 1) - H k = (S (k + 1) - S k) / Real.log ((k : ℝ) + 1) := by
      rw [hH_succ, hS_succ]
      split_ifs
      · field_simp
      · simp
    -- Algebraic cancellation: (H(k+1) - S(k+1)/log(k+1)) - (H k - S k / log k) = S k * (1/log k - 1/log(k+1))
    have htele : (H (k + 1) - S (k + 1) / Real.log ((k : ℝ) + 1)) - (H k - S k / Real.log k) =
        S k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
      have h1 := hHS_rel
      field_simp at h1 ⊢
      nlinarith [h1]
    let Rk := S k - Real.log k
    have hRk : |Rk| ≤ C₁ := mertens_first_nat (by omega)
    have hS_split : S k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
        (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1) +
          Rk * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
      have : S k = Real.log k + Rk := by dsimp [Rk]; ring
      rw [this]; field_simp
    -- Bound on δ_k = log(log(k+1)/log k) - (log(k+1) - log k)/log(k+1):
    have hlog_diff_le_one : Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      calc Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        _ = 1 / k := by field_simp; ring
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) hk_pos.le
    have hll_lo : (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1) ≤
        Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) := by
      rw [← Real.log_div hlk1.ne' hlk.ne']
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hlk1 hlk)
      have he : 1 - (Real.log ((k : ℝ) + 1) / Real.log k)⁻¹ =
          (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1) := by
        field_simp
      linarith
    have hll_hi : Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) -
        (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1) ≤
        1 / Real.log k - 1 / Real.log ((k : ℝ) + 1) := by
      have hup : Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) ≤
          (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log k := by
        rw [← Real.log_div hlk1.ne' hlk.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hlk1 hlk)
        have he : Real.log ((k : ℝ) + 1) / Real.log k - 1 =
            (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log k := by field_simp
        linarith
      have hdiff_eq : (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log k -
          (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1) =
          (Real.log ((k : ℝ) + 1) - Real.log k) *
            (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by ring
      have hprod_le : (Real.log ((k : ℝ) + 1) - Real.log k) *
          (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
          1 * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hlog_diff_le_one hd_inv_nonneg
      linarith
    have hu_diff : u (k + 1) - u k =
        Rk * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) -
          ((Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) -
            (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1)) := by
      dsimp [u]
      push_cast
      linarith [htele, hS_split]
    rw [hu_diff]
    have hR_abs : |Rk * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1))| ≤
        C₁ * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
      rw [abs_mul, abs_of_nonneg hd_inv_nonneg]
      exact mul_le_mul_of_nonneg_right hRk hd_inv_nonneg
    have hδ_abs : |(Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) -
        (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log ((k : ℝ) + 1)| ≤
        1 / Real.log k - 1 / Real.log ((k : ℝ) + 1) := by
      rw [abs_of_nonneg (by linarith)]
      exact hll_hi
    exact (abs_sub _ _).trans ((add_le_add hR_abs hδ_abs).trans_eq (by ring))
  -- Cauchy convergence of u n at rate (C₁ + 1) / log n!
  have hcauchy : ∀ n, 2 ≤ n → ∀ m, n ≤ m → |u m - u n| ≤ (C₁ + 1) / Real.log n := by
    intro n hn m hnm
    have hsum : u m - u n = ∑ k ∈ Ico n m, (u (k + 1) - u k) := by
      induction m, hnm using Nat.le_induction with
      | base => simp
      | succ m hnm ihm => rw [sum_Ico_succ_top hnm, ← ihm]; ring
    rw [hsum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hdom := sum_Ico_le_sub_p1 (a := fun k => |u (k + 1) - u k|)
      (g := fun k : ℕ => -((C₁ + 1) / Real.log k)) hnm fun k hnk _ => by
        have hs := hstep k (hn.trans hnk)
        push_cast at hs ⊢
        have heq_r : (C₁ + 1) * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
            -((C₁ + 1) / Real.log ((k : ℝ) + 1)) - -((C₁ + 1) / Real.log k) := by ring
        linarith
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hn.trans hnm
    have hlm_pos : 0 < Real.log m := Real.log_pos (by linarith)
    have hnonneg : 0 ≤ (C₁ + 1) / Real.log m := div_nonneg (by linarith) hlm_pos.le
    linarith
  have hρ0 : Tendsto (fun n : ℕ => (C₁ + 1) / Real.log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (C₁ + 1)
  obtain ⟨u_inf, hu_inf⟩ := exists_abs_sub_le_p1 hρ0 hcauchy
  let M₀ : ℝ := u_inf + 1
  -- Real prefix bound for x ≥ 2:
  have hprefix_real : ∀ x : ℝ, 2 ≤ x →
      |H ⌊x⌋₊ - Real.log (Real.log x) - M₀| ≤ (4 * C₁ + 6) / Real.log x := by
    intro x hx
    let N := ⌊x⌋₊
    have hN2 : 2 ≤ N := Nat.le_floor hx
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hlN_pos : 0 < Real.log N := Real.log_pos (by linarith)
    have hlx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlN_le_lx : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    have hlx_le_2lN : Real.log x ≤ 2 * Real.log N := by
      have hx_lt : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      have hsq : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by nlinarith
      calc Real.log x ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) (hx_lt.trans hsq)
        _ = 2 * Real.log N := by rw [Real.log_pow]; ring
    have huN := hu_inf N hN2
    have hSN : |S N - Real.log N| ≤ C₁ := mertens_first_nat (by omega)
    have hSN_div : |S N / Real.log N - 1| ≤ C₁ / Real.log N := by
      rw [show S N / Real.log N - 1 = (S N - Real.log N) / Real.log N by field_simp,
        abs_div, abs_of_pos hlN_pos]
      exact div_le_div_of_nonneg_right hSN hlN_pos.le
    have hN_bound : |H N - Real.log (Real.log N) - M₀| ≤ (2 * C₁ + 1) / Real.log N := by
      have hid : H N - Real.log (Real.log N) - M₀ =
          (u N - u_inf) + (S N / Real.log N - 1) := by dsimp [u, M₀]; ring
      rw [hid]
      exact (abs_add_le _ _).trans ((add_le_add huN hSN_div).trans_eq (by ring))
    have hll_diff : |Real.log (Real.log x) - Real.log (Real.log N)| ≤ 1 / Real.log N := by
      have hnonneg : 0 ≤ Real.log (Real.log x) - Real.log (Real.log N) :=
        sub_nonneg.mpr (Real.log_le_log hlN_pos hlN_le_lx)
      rw [abs_of_nonneg hnonneg, ← Real.log_div hlx_pos.ne' hlN_pos.ne']
      have hldiff : Real.log x - Real.log N ≤ 1 := by
        rw [← Real.log_div (by linarith) (by linarith : (N : ℝ) ≠ 0)]
        have hx_lt : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
        calc Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
          _ ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; linarith
      calc Real.log (Real.log x / Real.log N) ≤ Real.log x / Real.log N - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hlx_pos hlN_pos)
        _ = (Real.log x - Real.log N) / Real.log N := by field_simp
        _ ≤ 1 / Real.log N := div_le_div_of_nonneg_right hldiff hlN_pos.le
    have hcomb : |H N - Real.log (Real.log x) - M₀| ≤ (2 * C₁ + 2) / Real.log N := by
      have hid : H N - Real.log (Real.log x) - M₀ =
          (H N - Real.log (Real.log N) - M₀) - (Real.log (Real.log x) - Real.log (Real.log N)) := by ring
      rw [hid]
      exact (abs_sub _ _).trans ((add_le_add hN_bound hll_diff).trans_eq (by ring))
    calc |H N - Real.log (Real.log x) - M₀| ≤ (2 * C₁ + 2) / Real.log N := hcomb
      _ = (4 * C₁ + 4) / (2 * Real.log N) := by ring
      _ ≤ (4 * C₁ + 4) / Real.log x :=
          div_le_div_of_nonneg_left (by linarith) hlx_pos hlx_le_2lN
      _ ≤ (4 * C₁ + 6) / Real.log x :=
          div_le_div_of_nonneg_right (by linarith) hlx_pos.le
  -- Subtract prefixes at z and y!
  refine ⟨2 * (4 * C₁ + 6), by linarith, fun y z hy hyz => ?_⟩
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlyz : Real.log y ≤ Real.log z := Real.log_le_log (by linarith) hyz
  rw [sum_primesIoc_eq _ hyz, Real.log_div (by linarith) hly.ne']
  have hy' := hprefix_real y hy
  have hz' := (hprefix_real z (hy.trans hyz)).trans
    (div_le_div_of_nonneg_left (by linarith) hly hlyz)
  have hid : (H ⌊z⌋₊ - H ⌊y⌋₊) - (Real.log (Real.log z) - Real.log (Real.log y)) =
      (H ⌊z⌋₊ - Real.log (Real.log z) - M₀) - (H ⌊y⌋₊ - Real.log (Real.log y) - M₀) := by ring
  change |(H ⌊z⌋₊ - H ⌊y⌋₊) - (Real.log (Real.log z) - Real.log (Real.log y))| ≤ _
  rw [hid, mul_div_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add hz' hy')

/- ### 3. Chebyshev Prime-Counting & Log-Sum Bounds -/

private lemma card_primesIoc_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    (((Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K * x / Real.log x := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨2 * Real.log 4 + 2, by linarith, fun x hx => ?_⟩
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hcard : ((Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, primesIoc_one]
    congr 1
    ext p
    simp only [mem_filter, mem_Ioc, Nat.primesLE, Nat.primesBelow, mem_range]
    exact ⟨fun ⟨⟨_, h⟩, hp⟩ => ⟨by omega, hp⟩, fun ⟨h, hp⟩ => ⟨⟨hp.pos, by omega⟩, hp⟩⟩
  have hpi := Chebyshev.pi_le_log4_mul_div (x := x) (by linarith)
  rw [Real.log_sqrt (by linarith)] at hpi
  have hsx : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log x ≤ 2 * √x := by
    have h := Real.log_le_sub_one_of_pos hsx
    rw [Real.log_sqrt (by linarith)] at h
    linarith
  have hsqrt : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlx]
    have := Real.mul_self_sqrt (show 0 ≤ x by linarith)
    nlinarith
  rw [hcard]
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / (Real.log x / 2) + √x := hpi
    _ ≤ Real.log 4 * x / (Real.log x / 2) + 2 * x / Real.log x := by gcongr
    _ = _ := by field_simp

private lemma sum_log_primesIoc_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ (Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ Real.log 4 * x := by
  rw [primesIoc_one]
  exact Chebyshev.theta_le_log4_mul_x hx

private lemma mem_primesIoc_one' {x : ℝ} {p : ℕ} :
    p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime ↔ p.Prime ∧ p ≤ ⌊x⌋₊ :=
  mem_primesIoc_one.trans (and_congr_right fun hp => (Nat.le_floor_iff' hp.ne_zero).symm)


/- ### 1. Integer Moments of the Additive Companion -/

private lemma sum_F_Icc {F : ℕ → ℕ} (hF1 : F 1 = 0)
    (hF_mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → F (m * n) = F m + F n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, F n = F N.factorial := by
  induction N with
  | zero => simp [hF1]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      hF_mul N.succ_ne_zero N.factorial_ne_zero, add_comm]

private lemma F_factorial {F : ℕ → ℕ}
    (hF_fac : ∀ {n : ℕ}, n ≠ 0 → F n = ∑ q ∈ n.primeFactors, n.factorization q * F q)
    (x : ℝ) :
    F ⌊x⌋₊.factorial =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, ⌊x⌋₊.factorial.factorization q * F q := by
  rw [hF_fac (Nat.factorial_ne_zero _)]
  refine sum_subset (fun q hq => ?_) (fun q _ hq => ?_)
  · have hp := Nat.prime_of_mem_primeFactors hq
    exact mem_primesIoc_one'.2 ⟨hp, hp.dvd_factorial.1 (Nat.dvd_of_mem_primeFactors hq)⟩
  · rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]), zero_mul]

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (by omega : Nat.log p N < Nat.log p N + 2)]
  simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp)

private lemma factorization_factorial_le {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) :
    (⌊x⌋₊.factorial.factorization p : ℝ) ≤ x / p + x / (p * (p - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  have h : ((⌊x⌋₊ / (p - 1) : ℕ) : ℝ) ≤ x / (p - 1) := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    exact div_le_div_of_nonneg_right (Nat.floor_le hx) (by linarith)
  calc _ ≤ x / (p - 1) := (Nat.cast_le.2 (Nat.factorization_factorial_le_div_pred hp _)).trans h
    _ = _ := by field_simp; ring

private lemma abs_floor_div_sub_le {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    |((⌊x⌋₊ / d : ℕ) : ℝ) - x / d| ≤ 1 := by
  rw [← Nat.floor_div_natCast]
  have h0 : 0 ≤ x / d := div_nonneg hx d.cast_nonneg
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le h0, Nat.lt_floor_add_one (x / d)]

private lemma sum_F_div_mul_pred_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2) (x : ℝ) :
    ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / (q * (q - 1)) ≤
      2 / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc _ ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        Real.log q / (q * (q - 1)) / Real.log 2 := by
        refine sum_le_sum fun q hq => ?_
        have hp := (mem_primesIoc_one'.1 hq).1
        have : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right (hF_le hp.ne_zero) (by nlinarith)
    _ = (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        Real.log q / (q * (q - 1))) / Real.log 2 := by rw [sum_div]
    _ ≤ (∑ n ∈ Icc 2 ⌊x⌋₊, Real.log n / (n * (n - 1))) / Real.log 2 := by
        refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ ?_) h2.le
        · intro q hq
          have := mem_primesIoc_one'.1 hq
          exact mem_Icc.2 ⟨this.1.two_le, this.2⟩
        · intro n hn _
          have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
          exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right (sum_log_div_mul_pred_le _) h2.le

private lemma sum_F_primesIoc_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2)
    (hθ : ∀ {x : ℝ}, 0 ≤ x →
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ Real.log 4 * x)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ≤
      Real.log 4 * x / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc _ ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log q / Real.log 2 :=
        sum_le_sum fun q hq => hF_le (mem_primesIoc_one'.1 hq).1.ne_zero
    _ = (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log q) / Real.log 2 := by
        rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (hθ hx) h2.le

private lemma sum_F_error_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2)
    (hθ : ∀ {x : ℝ}, 0 ≤ x →
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ Real.log 4 * x)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) * (x / (q * (q - 1)) + 1) ≤
      (2 + Real.log 4) / Real.log 2 * x := by
  calc _ = x * ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / (q * (q - 1)) +
        ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ x * (2 / Real.log 2) + Real.log 4 * x / Real.log 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_F_div_mul_pred_le hF_le x) hx)
          (sum_F_primesIoc_le hF_le hθ hx)
    _ = _ := by ring

private lemma integer_first_moment {F : ℕ → ℕ}
    (hF1 : F 1 = 0)
    (hF_mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → F (m * n) = F m + F n)
    (hF_fac : ∀ {n : ℕ}, n ≠ 0 → F n = ∑ q ∈ n.primeFactors, n.factorization q * F q)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2)
    (hθ : ∀ {x : ℝ}, 0 ≤ x →
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ Real.log 4 * x) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) -
        x * ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q| ≤ K * x := by
  refine ⟨(2 + Real.log 4) / Real.log 2, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h : ∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) -
        x * ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        (F q : ℝ) * (⌊x⌋₊.factorial.factorization q - x / q) := by
    rw [← Nat.cast_sum, sum_F_Icc hF1 hF_mul, F_factorial hF_fac, mul_sum, Nat.cast_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by push_cast; ring
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun q hq => ?_).trans (sum_F_error_le hF_le hθ hx0))
  have hp := (mem_primesIoc_one'.1 hq).1
  rw [abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 := factorization_factorial_le hx0 hp
  have h2 : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ ⌊x⌋₊.factorial.factorization q := by
    exact_mod_cast div_le_factorization_factorial hp _
  have h3 := abs_floor_div_sub_le hx0 q
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
  have h4 : 0 ≤ x / (q * (q - 1)) := div_nonneg hx0 (by nlinarith)
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

private lemma distinctF_le_F {F : ℕ → ℕ}
    (hF_fac : ∀ {n : ℕ}, n ≠ 0 → F n = ∑ q ∈ n.primeFactors, n.factorization q * F q)
    {n : ℕ} (hn : n ≠ 0) : ∑ q ∈ n.primeFactors, F q ≤ F n := by
  rw [hF_fac hn]
  refine sum_le_sum fun q hq => Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ?_)
  exact Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])

private lemma primeFactors_eq_filter {x : ℝ} {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) :
    n.primeFactors =
      ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter (fun q => q ∣ n) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hn
  ext q
  rw [Nat.mem_primeFactors, iff_comm, mem_filter, mem_primesIoc_one', iff_comm]
  constructor
  · rintro ⟨hp, hq, -⟩
    exact ⟨⟨hp, (Nat.le_of_dvd h1 hq).trans h2⟩, hq⟩
  · rintro ⟨⟨hp, -⟩, hq⟩
    exact ⟨hp, hq, by omega⟩

private lemma card_filter_dvd_Icc (N d : ℕ) :
    ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div N d]
  rfl

private lemma sum_distinctF (F : ℕ → ℕ) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ q ∈ n.primeFactors, F q =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, F q * (⌊x⌋₊ / q) := by
  rw [sum_congr rfl fun n hn => by rw [primeFactors_eq_filter hn, sum_filter], sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, card_filter_dvd_Icc, smul_eq_mul, mul_comm]

private lemma sum_distinctF_sq (F : ℕ → ℕ) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ n.primeFactors, F q) ^ 2 =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ∑ r ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          F q * F r * (⌊x⌋₊ / Nat.lcm q r) := by
  have h : ∀ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ n.primeFactors, F q) ^ 2 =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ∑ r ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          if Nat.lcm q r ∣ n then F q * F r else 0 := by
    intro n hn
    rw [primeFactors_eq_filter hn, sq, sum_mul_sum, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [sum_filter]
      exact sum_congr rfl fun r _ => by simp [Nat.lcm_dvd_iff, hq]
    · simp [Nat.lcm_dvd_iff, hq]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter, sum_const, card_filter_dvd_Icc, smul_eq_mul, mul_comm]

private lemma sum_distinctF_sq_eq (F : ℕ → ℕ) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((∑ q ∈ n.primeFactors, F q : ℕ) : ℝ) ^ 2 =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ((F q : ℝ) ^ 2 * (⌊x⌋₊ / q : ℕ) +
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r * (⌊x⌋₊ / (q * r) : ℕ)) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_distinctF_sq F x)
  push_cast at h ⊢
  rw [h]
  refine sum_congr rfl fun q hq => ?_
  have hp := (mem_primesIoc_one'.1 hq).1
  rw [← add_sum_erase _ _ hq, Nat.lcm_self, ← filter_ne', sq]
  congr 1
  rw [sum_congr rfl fun r hr => by
    rw [Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes hp (mem_primesIoc_one'.1
      (mem_filter.1 hr).1).1).2 (mem_filter.1 hr).2.symm)]]
  refine (sum_subset (fun r hr => ?_) fun r hr hr' => ?_).symm
  · obtain ⟨hr, hrq⟩ := mem_filter.1 hr
    obtain ⟨hr, hrx⟩ := mem_primesIoc_one'.1 hr
    rw [Nat.floor_div_natCast] at hrx
    exact mem_filter.2 ⟨mem_primesIoc_one'.2 ⟨hr, hrx.trans (Nat.div_le_self _ _)⟩, hrq⟩
  · obtain ⟨hr, hrq⟩ := mem_filter.1 hr
    have hrx : ⌊x⌋₊ / q < r := by
      by_contra hle
      refine hr' (mem_filter.2 ⟨mem_primesIoc_one'.2 ⟨(mem_primesIoc_one'.1 hr).1, ?_⟩, hrq⟩)
      rw [Nat.floor_div_natCast]
      omega
    rw [← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hrx, Nat.cast_zero, mul_zero]

private lemma integer_second_moment {F : ℕ → ℕ}
    (hF1 : F 1 = 0)
    (hF_mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → F (m * n) = F m + F n)
    (hF_fac : ∀ {n : ℕ}, n ≠ 0 → F n = ∑ q ∈ n.primeFactors, n.factorization q * F q)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ Real.log n / Real.log 2)
    (hθ : ∀ {x : ℝ}, 0 ≤ x →
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ Real.log 4 * x)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p - Real.log (z / y)| ≤ E) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 -
        x * ((∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
          ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
            ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
              (F q : ℝ) * F r / (q * r))| ≤
        K * x * Real.log x := by
  obtain ⟨E, hE0, hE⟩ := hmertens1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K₁ := (2 + Real.log 4) / Real.log 2 with hK₁
  refine ⟨(2 * K₁ + 2 * Real.log 4 / Real.log 2 + Real.log 4 * E / Real.log 2 ^ 2) /
    Real.log 2, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  set L := Real.log x / Real.log 2 with hL
  have hL1 : 1 ≤ L := (one_le_div h2).2 hlogx
  set dF : ℕ → ℕ := fun n => ∑ q ∈ n.primeFactors, F q with hdF
  have hFL : ∀ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ≤ L := by
    intro n hn
    obtain ⟨hn1, hnx⟩ := mem_Icc.1 hn
    refine (hF_le (by omega)).trans (div_le_div_of_nonneg_right ?_ h2.le)
    exact Real.log_le_log (by exact_mod_cast hn1) ((Nat.cast_le.2 hnx).trans (Nat.floor_le hx0))
  have hdiff : ∑ n ∈ Icc 1 ⌊x⌋₊, ((F n : ℝ) - dF n) ≤ K₁ * x := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_F_Icc hF1 hF_mul,
      F_factorial hF_fac]
    simp only [hdF]
    rw [sum_distinctF, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine (sum_le_sum fun q hq => ?_).trans (sum_F_error_le hF_le hθ hx0)
    have hp := (mem_primesIoc_one'.1 hq).1
    have h1 := factorization_factorial_le hx0 hp
    have h3 := (abs_le.1 (abs_floor_div_sub_le hx0 q)).1
    push_cast
    rw [mul_comm _ (F q : ℝ), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hsq : |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 - ∑ n ∈ Icc 1 ⌊x⌋₊, (dF n : ℝ) ^ 2| ≤
      2 * L * (K₁ * x) := by
    have hle : ∀ n ∈ Icc 1 ⌊x⌋₊, (dF n : ℝ) ≤ F n := fun n hn =>
      Nat.cast_le.2 (distinctF_le_F hF_fac (by have := (mem_Icc.1 hn).1; omega))
    have h0 : 0 ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ((F n : ℝ) ^ 2 - (dF n : ℝ) ^ 2) := by
      refine sum_nonneg fun n hn => ?_
      have := hle n hn
      have : (0 : ℝ) ≤ dF n := Nat.cast_nonneg _
      nlinarith
    rw [← sum_sub_distrib, abs_of_nonneg h0]
    refine (sum_le_sum fun n hn => ?_).trans
      ((mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left hdiff (by linarith)))
    have := hle n hn
    have := hFL n hn
    have : (0 : ℝ) ≤ dF n := Nat.cast_nonneg _
    nlinarith
  have hdiag : ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 ≤
      L * (Real.log 4 * x / Real.log 2) := by
    refine (sum_le_sum fun q hq => ?_).trans ((mul_sum ..).symm.le.trans
      (mul_le_mul_of_nonneg_left (sum_F_primesIoc_le hF_le hθ hx0) (by linarith)))
    have hq' := mem_primesIoc_one'.1 hq
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hFL q (mem_Icc.2 ⟨hq'.1.one_lt.le, hq'.2⟩))
      (Nat.cast_nonneg _)
  have hcross : ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ∑ r ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime, (F q : ℝ) * F r ≤
      Real.log 4 * x / Real.log 2 ^ 2 * (Real.log x + E) := by
    have hM := (abs_le.1 (hE 1 x le_rfl (by linarith))).2
    rw [div_one] at hM
    calc _ ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          Real.log 4 * x / Real.log 2 ^ 2 * (Real.log q / q) := by
          refine sum_le_sum fun q hq => ?_
          have hp := (mem_primesIoc_one'.1 hq).1
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
          rw [← mul_sum]
          calc _ ≤ Real.log q / Real.log 2 * (Real.log 4 * (x / q) / Real.log 2) :=
                mul_le_mul (hF_le hp.ne_zero)
                  (sum_F_primesIoc_le hF_le hθ (div_nonneg hx0 hq0.le))
                  (sum_nonneg fun _ _ => Nat.cast_nonneg _)
                  (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) h2.le)
            _ = _ := by ring
      _ = Real.log 4 * x / Real.log 2 ^ 2 *
          ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log q / q := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfloor : |∑ n ∈ Icc 1 ⌊x⌋₊, (dF n : ℝ) ^ 2 -
      x * ((∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
        ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r))| ≤
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 +
        ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          ∑ r ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime, (F q : ℝ) * F r := by
    simp only [hdF]
    rw [sum_distinctF_sq_eq, ← sum_add_distrib, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    have e : (F q : ℝ) ^ 2 * (⌊x⌋₊ / q : ℕ) +
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r * (⌊x⌋₊ / (q * r) : ℕ) -
        x * ((F q : ℝ) ^ 2 / q +
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r)) =
        (F q : ℝ) ^ 2 * ((⌊x⌋₊ / q : ℕ) - x / q) +
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r * ((⌊x⌋₊ / (q * r) : ℕ) - x / (q * r : ℕ)) := by
      rw [mul_add, mul_sum, add_sub_add_comm, ← sum_sub_distrib]
      congr 1
      · ring
      · exact sum_congr rfl fun r _ => by push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_floor_div_sub_le hx0 q)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_floor_div_sub_le hx0 (q * r))
  calc _ ≤ |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 - ∑ n ∈ Icc 1 ⌊x⌋₊, (dF n : ℝ) ^ 2| +
        |∑ n ∈ Icc 1 ⌊x⌋₊, (dF n : ℝ) ^ 2 -
          x * ((∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
            ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
              ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
                (F q : ℝ) * F r / (q * r))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * L * (K₁ * x) + (L * (Real.log 4 * x / Real.log 2) +
        Real.log 4 * x / Real.log 2 ^ 2 * (Real.log x + E)) :=
        add_le_add hsq (hfloor.trans (add_le_add hdiag hcross))
    _ ≤ _ := by
        have e : (2 * K₁ + 2 * Real.log 4 / Real.log 2 + Real.log 4 * E / Real.log 2 ^ 2) /
            Real.log 2 * x * Real.log x - (2 * L * (K₁ * x) + (L * (Real.log 4 * x /
              Real.log 2) + Real.log 4 * x / Real.log 2 ^ 2 * (Real.log x + E))) =
            Real.log 4 * E * x / Real.log 2 ^ 2 * (L - 1) := by
          rw [hL]
          field_simp
          ring
        have : 0 ≤ Real.log 4 * E * x / Real.log 2 ^ 2 * (L - 1) :=
          mul_nonneg (by positivity) (by linarith)
        linarith

/- ### 2. From Dyadic to Cumulative Prime Moments -/

private lemma sum_primesIoc_dyadic (g : ℕ → ℝ) {t : ℝ} (n : ℕ) (h : 1 ≤ t / 2 ^ n) :
    ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, g p =
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t / 2 ^ n⌋₊).filter Nat.Prime, g p +
        ∑ i ∈ range n,
          ∑ p ∈ (Ioc ⌊t / 2 ^ (i + 1)⌋₊ ⌊2 * (t / 2 ^ (i + 1))⌋₊).filter Nat.Prime, g p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 < t := by
      have := lt_of_lt_of_le one_pos h
      rwa [div_pos_iff_of_pos_right (by positivity)] at this
    have h2 : t / 2 ^ (n + 1) ≤ t / 2 ^ n := by gcongr <;> norm_num
    have hd : 2 * (t / 2 ^ (n + 1)) = t / 2 ^ n := by rw [pow_succ]; ring
    rw [ih (h.trans h2), sum_range_succ, hd, ← sum_primesIoc_add g h h2]
    ring

private lemma sum_range_div_two_pow_le (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 2) / 2 ^ (i + 1) ≤ 3 := by
  have key : ∀ n : ℕ, ∑ i ∈ range n, ((i : ℝ) + 2) / 2 ^ (i + 1) +
      ((n : ℝ) + 3) / 2 ^ n = 3 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have : ((n : ℝ) + 2) / 2 ^ (n + 1) + ((n : ℝ) + 1 + 3) / 2 ^ (n + 1) =
          ((n : ℝ) + 3) / 2 ^ n := by
        field_simp
        ring
      rw [sum_range_succ]
      push_cast
      linarith
  linarith [key n, (by positivity : 0 ≤ ((n : ℝ) + 3) / 2 ^ n)]

private lemma card_primesIoc_one_le {s : ℝ} (hs : 0 ≤ s) :
    (((Ioc ⌊(1 : ℝ)⌋₊ ⌊s⌋₊).filter Nat.Prime).card : ℝ) ≤ s := by
  have h : ((Ioc ⌊(1 : ℝ)⌋₊ ⌊s⌋₊).filter Nat.Prime).card ≤ ⌊s⌋₊ :=
    (card_filter_le _ _).trans (by simp)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hs)

private lemma sum_F_div_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2) {E : ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q ≤ (log (z / y) + E) / log 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  calc ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q
      ≤ ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log q / q / log 2 := by
        refine sum_le_sum fun q hq => ?_
        have hq0 := (mem_primesIoc.1 hq).1.pos
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right (hF_le hq0.ne') (by positivity)
    _ = (∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log q / q) / log 2 := by rw [sum_div]
    _ ≤ _ := by
        gcongr
        linarith [(abs_le.mp (hE y z hy hyz)).2]

private lemma harmonicF_sub {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2) {E : ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    0 ≤ (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q) -
          (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q) ∧
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q) -
          (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q) ≤
        (log (z / y) + E) / log 2 := by
  have h : (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q) -
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q) =
      ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q := by
    rw [← sum_primesIoc_add _ hy hyz]
    ring
  rw [h]
  exact ⟨sum_nonneg fun _ _ => by positivity, sum_F_div_le hF_le hE hy hyz⟩

private lemma harmonicFSq_sub {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2) {E : ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    0 ≤ (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) -
          (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) ∧
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) -
          (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) ≤
        log z * (log (z / y) + E) / log 2 ^ 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h : (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) -
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) =
      ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q := by
    rw [← sum_primesIoc_add _ hy hyz]
    ring
  rw [h]
  refine ⟨sum_nonneg fun _ _ => by positivity, ?_⟩
  calc ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q
      ≤ ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log z / log 2 * ((F q : ℝ) / q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, -, hqz⟩ := mem_primesIoc.1 hq
        have hlq : log q ≤ log z := log_le_log (by exact_mod_cast hq.pos) hqz
        have : (F q : ℝ) ≤ log z / log 2 := (hF_le hq.ne_zero).trans (by gcongr)
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = log z / log 2 * ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q := by rw [mul_sum]
    _ ≤ log z / log 2 * ((log (z / y) + E) / log 2) := by
        gcongr
        · exact div_nonneg (log_nonneg (by linarith)) hl2.le
        · exact sum_F_div_le hF_le hE hy hyz
    _ = _ := by ring

private lemma sum_pair_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2) {E : ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (q : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
        (F q : ℝ) * F r / (q * r) ≤
      F q / q * ((log (b / a) + E) / log 2) := by
  calc ∑ r ∈ ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
        (F q : ℝ) * F r / (q * r)
      ≤ ∑ r ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (F q : ℝ) * F r / (q * r) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = F q / q * ∑ r ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (F r : ℝ) / r := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => mul_div_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_F_div_le hF_le hE ha hab) (by positivity)

private lemma harmonicFPair_sub {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2) {E : ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hE0 : 0 ≤ E) {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    0 ≤ (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime,
            ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
              (F q : ℝ) * F r / (q * r)) -
          (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
            ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
              (F q : ℝ) * F r / (q * r)) ∧
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime,
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r)) -
        (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r)) ≤
        2 * (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hzy : 0 ≤ log (z / y) + E :=
    add_nonneg (log_nonneg ((one_le_div (by linarith)).mpr hyz)) hE0
  have hz : 0 ≤ log z + E := add_nonneg (log_nonneg (by linarith)) hE0
  have h : (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)) -
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)) =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊y / q⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r) +
        ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime,
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r) := by
    rw [← sum_primesIoc_add _ hy hyz]
    have hin : ∀ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r) =
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
              (F q : ℝ) * F r / (q * r) +
            ∑ r ∈ ((Ioc ⌊y / q⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
              (F q : ℝ) * F r / (q * r) := by
      intro q hq
      obtain ⟨hq, -, hqy⟩ := mem_primesIoc.1 hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
      simp only [sum_filter]
      exact (sum_Ioc_consecutive _ (Nat.floor_le_floor ((one_le_div hq0).mpr hqy))
        (Nat.floor_le_floor (by gcongr))).symm
    rw [sum_congr rfl hin, sum_add_distrib]
    ring
  have hw : ∀ (q : ℕ) (s : Finset ℕ), 0 ≤ ∑ r ∈ s.filter (fun r => r ≠ q),
      (F q : ℝ) * F r / (q * r) :=
    fun _ _ => sum_nonneg fun _ _ => by positivity
  rw [h]
  refine ⟨add_nonneg (sum_nonneg fun _ _ => hw _ _) (sum_nonneg fun _ _ => hw _ _), ?_⟩
  have h1 : ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
      ∑ r ∈ ((Ioc ⌊y / q⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
        (F q : ℝ) * F r / (q * r) ≤ (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by
    calc _ ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (F q : ℝ) / q * ((log (z / y) + E) / log 2) := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hq, -, hqy⟩ := mem_primesIoc.1 hq
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
          have := sum_pair_le hF_le hE q ((one_le_div hq0).mpr hqy)
            (div_le_div_of_nonneg_right hyz hq0.le)
          rwa [div_div_div_cancel_right₀ hq0.ne'] at this
      _ = (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q) *
          ((log (z / y) + E) / log 2) := by rw [sum_mul]
      _ ≤ (log (y / 1) + E) / log 2 * ((log (z / y) + E) / log 2) :=
          mul_le_mul_of_nonneg_right (sum_F_div_le hF_le hE le_rfl hy) (by positivity)
      _ ≤ (log z + E) / log 2 * ((log (z / y) + E) / log 2) := by
          rw [div_one]
          gcongr
      _ = _ := by ring
  have h2 : ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime,
      ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊z / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
        (F q : ℝ) * F r / (q * r) ≤ (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by
    calc _ ≤ ∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime,
          (F q : ℝ) / q * ((log z + E) / log 2) := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hq, hyq, hqz⟩ := mem_primesIoc.1 hq
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
          refine (sum_pair_le hF_le hE q le_rfl ((one_le_div hq0).mpr hqz)).trans ?_
          rw [div_one]
          gcongr
          · exact div_pos (by linarith) hq0
          · exact div_le_self (by linarith) (by linarith)
      _ = (∑ q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (F q : ℝ) / q) *
          ((log z + E) / log 2) := by rw [sum_mul]
      _ ≤ (log (z / y) + E) / log 2 * ((log z + E) / log 2) :=
          mul_le_mul_of_nonneg_right (sum_F_div_le hF_le hE hy hyz) (by positivity)
      _ = _ := by ring
  have : 2 * (log z + E) * (log (z / y) + E) / log 2 ^ 2 =
      (log z + E) * (log (z / y) + E) / log 2 ^ 2 +
        (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by ring
  linarith

private lemma cumulative_of_dyadic (g : ℕ → ℝ) (H : ℝ → ℝ) (k : ℕ) {K M c K₀ : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK₀ : 0 ≤ K₀)
    (hπ : ∀ x : ℝ, 2 ≤ x → (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    (hg : ∀ p : ℕ, p.Prime → |g p| ≤ c * log p ^ (k + 1)) (hH : H 1 = 0)
    (hvar : ∀ y t : ℝ, 1 ≤ y → y ≤ t → 3 ≤ t →
      |H t - H y| ≤ M * log t ^ k * (log (t / y) + 1))
    (hdy : ∀ᶠ y : ℝ in atTop,
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime, g p -
        ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card * H y| ≤
        K * ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card * log y ^ (k + 1) / log (log y) ^ 6) :
    ∃ K' : ℝ, ∀ᶠ t : ℝ in atTop,
      |∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, g p -
        ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * H t| ≤
        K' * t * log t ^ k / log (log t) ^ 6 := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hdy
  refine ⟨32 * (c + 2 * M) + 64 * K * K₀ + 12 * K₀ * M, ?_⟩
  have hT6 : ∀ᶠ t : ℝ in atTop, log (log t) ^ 6 ≤ log t := by
    filter_upwards [((isLittleO_pow_log_id_atTop (n := 6)).comp_tendsto
      tendsto_log_atTop).bound one_pos, eventually_ge_atTop 1] with t ht ht1
    simp only [Function.comp, id, one_mul, Real.norm_eq_abs] at ht
    exact (le_abs_self _).trans (ht.trans_eq (abs_of_nonneg (log_nonneg ht1)))
  have hL4 : ∀ᶠ t : ℝ in atTop, log t ^ 4 ≤ 16 * √t := by
    filter_upwards [((isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto
      tendsto_sqrt_atTop).bound one_pos, eventually_ge_atTop 0] with t ht ht0
    simp only [Function.comp, id, one_mul, Real.norm_eq_abs, log_sqrt ht0] at ht
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sqrt_nonneg _), div_pow] at ht
    linarith
  filter_upwards [hT6, hL4, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually_ge_atTop (max y₀ 3)] with t hT6 hL4 hT hL hst
  simp only [Function.comp] at hT
  set L := log t with hLdef
  set T := log L with hTdef
  have hst3 : 3 ≤ √t := (le_max_right _ _).trans hst
  have hsq : √t * √t = t := mul_self_sqrt (by
    by_contra h
    rw [sqrt_eq_zero_of_nonpos (by linarith)] at hst3
    linarith)
  have ht9 : 9 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hT60 : 0 < T ^ 6 := pow_pos hT0 6
  have hl2 : log 2 < 1 := log_two_lt_d9.trans (by norm_num)
  have hfl : ⌊√t⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
  set I := Nat.log 2 ⌊√t⌋₊ with hIdef
  have hI1 : (2 : ℝ) ^ I ≤ √t := by
    calc (2 : ℝ) ^ I = ((2 ^ I : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ⌊√t⌋₊ := Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl)
      _ ≤ √t := Nat.floor_le (sqrt_nonneg _)
  have hI2 : √t ≤ 2 * 2 ^ I := by
    have h' : ((⌊√t⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (I + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) _)
    push_cast at h'
    linarith [Nat.lt_floor_add_one √t, pow_succ (2 : ℝ) I]
  have hs1 : √t ≤ t / 2 ^ I := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg t]
  have hs2 : t / 2 ^ I ≤ 2 * √t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg t]
  have hs : 1 ≤ t / 2 ^ I := by linarith
  have hy : ∀ i ∈ range I, √t ≤ t / 2 ^ (i + 1) ∧ t / 2 ^ (i + 1) ≤ t := by
    intro i hi
    refine ⟨hs1.trans (div_le_div_of_nonneg_left ht0.le (by positivity)
      (pow_le_pow_right₀ one_le_two (mem_range.mp hi))), ?_⟩
    exact div_le_self ht0.le (one_le_pow₀ one_le_two)
  have hlog : ∀ y : ℝ, √t ≤ y → L / 2 ≤ log y := fun y hy => by
    rw [← log_sqrt ht0.le]
    exact log_le_log (by linarith) hy
  set dP : ℝ → Finset ℕ := fun y => (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime with hdP
  set cP : ℝ → Finset ℕ := fun y => (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime with hcP
  have hA : ∑ p ∈ cP t, g p = ∑ p ∈ cP (t / 2 ^ I), g p +
      ∑ i ∈ range I, ∑ p ∈ dP (t / 2 ^ (i + 1)), g p := sum_primesIoc_dyadic g I hs
  have hN : ((cP t).card : ℝ) = (cP (t / 2 ^ I)).card +
      ∑ i ∈ range I, ((dP (t / 2 ^ (i + 1))).card : ℝ) := by
    simp only [cast_card]
    exact sum_primesIoc_dyadic (fun _ => 1) I hs
  have hsplit : ∑ p ∈ cP t, g p - (cP t).card * H t =
      (∑ p ∈ cP (t / 2 ^ I), g p - (cP (t / 2 ^ I)).card * H t) +
        ∑ i ∈ range I, (∑ p ∈ dP (t / 2 ^ (i + 1)), g p -
          (dP (t / 2 ^ (i + 1))).card * H (t / 2 ^ (i + 1))) +
        ∑ i ∈ range I, (dP (t / 2 ^ (i + 1))).card *
          (H (t / 2 ^ (i + 1)) - H t) := by
    rw [hA, hN]
    simp only [sum_sub_distrib, mul_sub, add_mul, sum_mul]
    ring
  have hhead : |∑ p ∈ cP (t / 2 ^ I), g p - (cP (t / 2 ^ I)).card * H t| ≤
      32 * (c + 2 * M) * (t * L ^ k / T ^ 6) := by
    have hHt : |H t| ≤ 2 * M * L ^ (k + 1) := by
      have := hvar 1 t le_rfl (by linarith) (by linarith)
      rw [hH, sub_zero, div_one] at this
      calc |H t| ≤ M * L ^ k * (L + 1) := this
        _ ≤ M * L ^ k * (2 * L) := by gcongr; linarith
        _ = 2 * M * L ^ (k + 1) := by ring
    have hsum : |∑ p ∈ cP (t / 2 ^ I), g p| ≤
        (cP (t / 2 ^ I)).card * (c * L ^ (k + 1)) := by
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_card_nsmul _ _ _ fun p hp => ?_).trans_eq (nsmul_eq_mul _ _))
      obtain ⟨hp, -, hps⟩ := mem_primesIoc.1 hp
      refine (hg p hp).trans ?_
      gcongr
      exact log_le_log (by exact_mod_cast hp.pos)
        (hps.trans (div_le_self ht0.le (one_le_pow₀ one_le_two)))
    have key : 2 * √t * L ≤ 32 * t / T ^ 6 := by
      rw [le_div_iff₀ hT60]
      have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
      calc 2 * √t * L * T ^ 6 ≤ 2 * √t * L * L := by gcongr
        _ = 2 * √t * L ^ 2 := by ring
        _ ≤ 2 * √t * (16 * √t) := by gcongr; linarith
        _ = 32 * t := by linear_combination 32 * hsq
    calc _ ≤ |∑ p ∈ cP (t / 2 ^ I), g p| + |((cP (t / 2 ^ I)).card : ℝ) * H t| := abs_sub _ _
      _ ≤ (cP (t / 2 ^ I)).card * (c * L ^ (k + 1)) +
          (cP (t / 2 ^ I)).card * (2 * M * L ^ (k + 1)) := by
        rw [abs_mul, Nat.abs_cast]
        gcongr
      _ = (cP (t / 2 ^ I)).card * ((c + 2 * M) * L ^ (k + 1)) := by ring
      _ ≤ 2 * √t * ((c + 2 * M) * L ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right ((card_primesIoc_one_le (by positivity)).trans hs2)
          (mul_nonneg (by linarith) (by positivity))
      _ = 2 * √t * L * ((c + 2 * M) * L ^ k) := by ring
      _ ≤ 32 * t / T ^ 6 * ((c + 2 * M) * L ^ k) :=
        mul_le_mul_of_nonneg_right key (mul_nonneg (by linarith) (by positivity))
      _ = _ := by ring
  have hmid : |∑ i ∈ range I, (∑ p ∈ dP (t / 2 ^ (i + 1)), g p -
      (dP (t / 2 ^ (i + 1))).card * H (t / 2 ^ (i + 1)))| ≤
      64 * K * K₀ * (t * L ^ k / T ^ 6) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hK' : 0 ≤ 64 * K * L ^ (k + 1) / T ^ 6 := by
      have := mul_nonneg hK (pow_nonneg hL0.le (k + 1))
      positivity
    calc _ ≤ ∑ i ∈ range I, 64 * K * L ^ (k + 1) / T ^ 6 *
          (dP (t / 2 ^ (i + 1))).card := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hy1, hy2⟩ := hy i hi
          set y := t / 2 ^ (i + 1)
          have hly := hlog y hy1
          have hly' : log y ≤ L := log_le_log (by linarith) hy2
          have hTy : T / 2 ≤ log (log y) := by
            have : log (L / 2) ≤ log (log y) := log_le_log (by linarith) hly
            rw [log_div hL0.ne' two_ne_zero] at this
            linarith
          refine (hy₀ y ((le_max_left _ _).trans (hst.trans hy1))).trans ?_
          calc K * (dP y).card * log y ^ (k + 1) / log (log y) ^ 6 =
              K * (dP y).card * (log y ^ (k + 1) / log (log y) ^ 6) := by ring
            _ ≤ K * (dP y).card * (L ^ (k + 1) / (T / 2) ^ 6) := by
              refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
                (pow_le_pow_left₀ (by linarith) hly' _) (by positivity)
                (pow_le_pow_left₀ (by linarith) hTy _)) (mul_nonneg hK (by positivity))
            _ = _ := by ring
      _ = 64 * K * L ^ (k + 1) / T ^ 6 *
          ∑ i ∈ range I, ((dP (t / 2 ^ (i + 1))).card : ℝ) := by rw [mul_sum]
      _ ≤ 64 * K * L ^ (k + 1) / T ^ 6 * (K₀ * t / L) := by
          refine mul_le_mul_of_nonneg_left ?_ hK'
          refine le_trans ?_ (show ((cP t).card : ℝ) ≤ K₀ * t / L from hπ t (by linarith))
          linarith [hN, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (cP (t / 2 ^ I)).card)]
      _ = _ := by field_simp; ring
  have hvar' : |∑ i ∈ range I, (dP (t / 2 ^ (i + 1))).card *
      (H (t / 2 ^ (i + 1)) - H t)| ≤ 12 * K₀ * M * (t * L ^ k / T ^ 6) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ range I, K₀ * M * (4 * t * L ^ k / L) *
          (((i : ℝ) + 2) / 2 ^ (i + 1)) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hy1, hy2⟩ := hy i hi
          have hty : t / (t / 2 ^ (i + 1)) = 2 ^ (i + 1) := div_div_cancel₀ ht0.ne'
          set y := t / 2 ^ (i + 1) with hydef
          have hsub : dP y ⊆ cP (2 * y) :=
            filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.floor_le_floor (by linarith)))
          have hNy : ((dP y).card : ℝ) ≤ K₀ * (2 * y) / (L / 2) := by
            refine (Nat.cast_le.mpr (card_le_card hsub)).trans
              ((hπ _ (by linarith)).trans ?_)
            refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
            exact (hlog y hy1).trans (log_le_log (by linarith) (by linarith))
          have hHy : |H t - H y| ≤ M * L ^ k * ((i : ℝ) + 2) := by
            refine (hvar y t (by linarith) hy2 (by linarith)).trans ?_
            rw [hty, log_pow]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM (by positivity))
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left hl2.le (by positivity : (0 : ℝ) ≤ i + 1)]
          rw [abs_mul, Nat.abs_cast, abs_sub_comm]
          calc ((dP y).card : ℝ) * |H t - H y| ≤
              K₀ * (2 * y) / (L / 2) * (M * L ^ k * ((i : ℝ) + 2)) :=
                mul_le_mul hNy hHy (abs_nonneg _) (by positivity)
            _ = _ := by rw [hydef]; field_simp; ring
      _ = K₀ * M * (4 * t * L ^ k / L) *
          ∑ i ∈ range I, ((i : ℝ) + 2) / 2 ^ (i + 1) := by rw [mul_sum]
      _ ≤ K₀ * M * (4 * t * L ^ k / L) * 3 :=
          mul_le_mul_of_nonneg_left (sum_range_div_two_pow_le I)
            (mul_nonneg (mul_nonneg hK₀ hM) (by positivity))
      _ = K₀ * M * (12 * (t * L ^ k) / L) := by ring
      _ ≤ K₀ * M * (12 * (t * L ^ k) / T ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hT60 hT6)
            (mul_nonneg hK₀ hM)
      _ = _ := by ring
  show |∑ p ∈ cP t, g p - (cP t).card * H t| ≤ _
  rw [hsplit]
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ _ := add_le_add_three hhead hmid hvar'
    _ = _ := by ring

private lemma cumulative_moments {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {K : ℝ}
    (h : ∀ᶠ y : ℝ in atTop,
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime, (F p : ℝ) -
          ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card *
            (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q)| ≤
        K * ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card * log y / log (log y) ^ 6 ∧
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2 -
          ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card *
            ((∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
              ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
                ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
                  (F q : ℝ) * F r / (q * r))| ≤
        K * ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card * log y ^ 2 / log (log y) ^ 6) :
    ∃ K' : ℝ, ∀ᶠ t : ℝ in atTop,
      |∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F p : ℝ) -
          ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
            (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q)| ≤
        K' * t / log (log t) ^ 6 ∧
      |∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2 -
          ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
            ((∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
              ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime,
                ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
                  (F q : ℝ) * F r / (q * r))| ≤
        K' * t * log t / log (log t) ^ 6 := by
  obtain ⟨E, hE0, hE⟩ := hmertens1
  obtain ⟨K₀, hK₀, hπ⟩ := hcard_pi
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h3 : 1 ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_one_lt_d9.trans (by norm_num)).le
  have hK : ∀ y : ℝ, 1 ≤ y → ∀ n : ℕ, ∀ N : ℕ,
      K * N * log y ^ n / log (log y) ^ 6 ≤ max K 0 * N * log y ^ n / log (log y) ^ 6 :=
    fun y hy n N => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (pow_nonneg (log_nonneg hy) _)) (by positivity)
  obtain ⟨K₁, hK₁⟩ := cumulative_of_dyadic (fun p => (F p : ℝ))
    (fun x => ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q) 0
    (K := max K 0) (M := (1 + E) / log 2) (c := 1 / log 2) (le_max_right _ _)
    (by positivity) (by positivity) hK₀ hπ
    (fun p hp => by
      rw [abs_of_nonneg (by positivity), zero_add, pow_one, one_div, ← div_eq_inv_mul]
      exact hF_le hp.ne_zero)
    (by simp)
    (fun y t hy hyt _ => by
      obtain ⟨h0, h1⟩ := harmonicF_sub hF_le hE hy hyt
      have hb : 0 ≤ log (t / y) := log_nonneg ((one_le_div (by linarith)).mpr hyt)
      rw [abs_of_nonneg h0, pow_zero, mul_one, div_mul_eq_mul_div]
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hE0 hb]) hl2.le))
    (by
      filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
      exact hy.1.trans (by simpa using hK y hy1 1 ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card))
  obtain ⟨K₂, hK₂⟩ := cumulative_of_dyadic (fun p => (F p : ℝ) ^ 2)
    (fun x => (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)) 1
    (K := max K 0) (M := 3 * (1 + E) ^ 2 / log 2 ^ 2) (c := 1 / log 2 ^ 2) (le_max_right _ _)
    (by positivity) (by positivity) hK₀ hπ
    (fun p hp => by
      rw [abs_of_nonneg (by positivity), one_div, ← div_eq_inv_mul, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) (hF_le hp.ne_zero) _)
    (by simp)
    (fun y t hy hyt ht => by
      obtain ⟨c0, c1⟩ := harmonicFSq_sub hF_le hE hy hyt
      obtain ⟨d0, d1⟩ := harmonicFPair_sub hF_le hE hE0 hy hyt
      have ha : 1 ≤ log t := h3.trans (log_le_log (by norm_num) ht)
      have hb : 0 ≤ log (t / y) := log_nonneg ((one_le_div (by linarith)).mpr hyt)
      set Ct := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q
      set Cy := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q
      set Dt := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)
      set Dy := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)
      have hsplit : Ct + Dt - (Cy + Dy) = (Ct - Cy) + (Dt - Dy) := by ring
      rw [hsplit, abs_of_nonneg (by linarith), pow_one]
      calc _ ≤ log t * (log (t / y) + E) / log 2 ^ 2 +
            2 * (log t + E) * (log (t / y) + E) / log 2 ^ 2 := add_le_add c1 d1
        _ = (log t * (log (t / y) + E) + 2 * (log t + E) * (log (t / y) + E)) /
            log 2 ^ 2 := by ring
        _ ≤ 3 * (1 + E) ^ 2 * log t * (log (t / y) + 1) / log 2 ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg (mul_nonneg hE0 hb) (sub_nonneg.mpr ha),
            mul_nonneg (mul_nonneg hE0 hE0) (sub_nonneg.mpr ha), mul_nonneg hE0 hb,
            mul_nonneg (mul_nonneg (mul_nonneg hE0 hE0) hb) (by linarith : (0 : ℝ) ≤ log t),
            mul_nonneg hE0 (by linarith : (0 : ℝ) ≤ log t)]
        _ = _ := by ring)
    (by
      filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
      exact hy.2.trans (hK y hy1 2 ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card))
  refine ⟨max K₁ K₂, ?_⟩
  filter_upwards [hK₁, hK₂, eventually_ge_atTop 1] with t h₁ h₂ ht
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · rw [pow_zero, mul_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith)) (by positivity)
  · rw [pow_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by linarith)) (log_nonneg ht)) (by positivity)

/- ### 3. The Harmonic Cross Term -/

private lemma harmonicF_monotone (F : ℕ → ℕ) :
    Monotone (fun x : ℝ => ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q) :=
  fun _ _ hab => sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono hab)))
    fun _ _ _ => by positivity

private lemma exists_harmonicF_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : ℝ, 1 ≤ x →
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q ≤ (log x + E) / log 2 := by
  obtain ⟨E, hE, hM⟩ := hmertens1
  refine ⟨E, hE, fun x hx => ?_⟩
  have h := (abs_le.1 (hM 1 x le_rfl hx)).2
  rw [div_one] at h
  calc ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q
      ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q / log 2 := by
        refine sum_le_sum fun q hq => ?_
        rw [div_right_comm]
        gcongr
        exact hF_le (mem_filter.1 hq).2.ne_zero
    _ = (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q) / log 2 := (sum_div ..).symm
    _ ≤ (log x + E) / log 2 := by gcongr; linarith

private lemma harmonicFPair_eq_sum_harmonicF (F : ℕ → ℕ) (x : ℝ) :
    (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)) =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        (F q : ℝ) / q * (∑ r ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime, (F r : ℝ) / r) -
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q *
        if q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime then (F q : ℝ) / q else 0 := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sub, filter_ne']
  simp_rw [mul_div_mul_comm _ _ (q : ℝ), ← mul_sum]
  congr 1
  split_ifs with h
  · exact sum_erase_eq_sub h
  · rw [erase_eq_of_notMem h, sub_zero]

private lemma intervalIntegrable_div_of_monotone {u : ℝ → ℝ} (hu : Monotone u) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun t => u t / t) volume a b := by
  simp_rw [div_eq_mul_inv]
  refine hu.intervalIntegrable.mul_continuousOn (continuousOn_inv₀.mono fun t ht => ?_)
  exact (lt_of_lt_of_le (lt_min ha hb) ht.1).ne'

private lemma monotone_step (q : ℝ) : Monotone fun t : ℝ => if q ≤ t then (1 : ℝ) else 0 :=
  fun s t hst => by
    dsimp only
    split_ifs with h1 h2 h2 <;> first | exact absurd (h1.trans hst) h2 | norm_num

private lemma integral_step_div {q x : ℝ} (hq : 1 ≤ q) (hqx : q ≤ x) :
    ∫ t in (1 : ℝ)..x, (if q ≤ t then (1 : ℝ) else 0) / t = log (x / q) := by
  have hq0 : 0 < q := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_of_monotone (monotone_step q) one_pos hq0)
    (intervalIntegrable_div_of_monotone (monotone_step q) hq0 (by linarith)),
    ← integral_one_div_of_pos hq0 (by linarith : 0 < x)]
  have h1 : ∫ t in (1 : ℝ)..q, (if q ≤ t then (1 : ℝ) else 0) / t = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := q) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton q)] with t ht ht'
    rw [Set.uIoc_of_le hq] at ht'
    simp [not_le.2 (lt_of_le_of_ne ht'.2 ht)]
  rw [h1, zero_add]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hqx] at ht
  simp [ht.1]

private lemma integral_harmonicF_div (F : ℕ → ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x,
        (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q) / t =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q * log (x / q) := by
  have hstep : ∀ t ∈ Set.uIcc 1 x,
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q) / t =
        ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (F q : ℝ) / q * ((if (q : ℝ) ≤ t then (1 : ℝ) else 0) / t) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have hP : (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime =
        ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).filter fun q : ℕ => (q : ℝ) ≤ t := by
      ext q
      rw [iff_comm, mem_filter, mem_primesIoc_one, mem_primesIoc_one]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hP, sum_filter, sum_div]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [intervalIntegral.integral_congr hstep, intervalIntegral.integral_finsetSum
    (f := fun q t => (F q : ℝ) / q * ((if (q : ℝ) ≤ t then (1 : ℝ) else 0) / t))
    fun q _ => (intervalIntegrable_div_of_monotone (monotone_step q) one_pos
      (by linarith)).const_mul _]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_primesIoc_one] at hq
  rw [intervalIntegral.integral_const_mul,
    integral_step_div (by exact_mod_cast hq.1.one_lt.le) hq.2]

private lemma intervalIntegrable_log_div {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t => log t / t) volume 1 x := by
  have hpos : ∀ t ∈ Set.uIcc 1 x, t ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  exact ((continuousOn_log.mono hpos).div continuousOn_id hpos).intervalIntegrable

private lemma integral_log_div {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, log t / t = log x ^ 2 / 2 := by
  have hpos : ∀ t ∈ Set.uIcc 1 x, 0 < t := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log t ^ 2 / 2)]
  · simp
  · intro t ht
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_log (hpos t ht).ne').pow 2).div_const 2
  · exact intervalIntegrable_log_div hx

private lemma eventually_log_pow_le_sqrt : ∀ᶠ L : ℝ in atTop, log L ^ 5 ≤ √L := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    one_pos, eventually_ge_atTop 1] with L hL hL1
  rwa [one_mul, norm_of_nonneg (rpow_nonneg (log_nonneg hL1) _),
    norm_of_nonneg (by positivity), ← sqrt_eq_rpow, rpow_ofNat] at hL

private lemma abs_harmonicFPair_sub_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    {α M x : ℝ} (hx : 1 ≤ x)
    (hErr : ∀ t : ℝ, 1 ≤ t → t ≤ x →
      |(∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q) - α * log t| ≤ M) :
    |(∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
          (F q : ℝ) * F r / (q * r)) - α ^ 2 / 2 * log x ^ 2| ≤
      |α| * (M * log x) +
        M * (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q) +
        (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q) / log 2 := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  set hF : ℝ → ℝ := fun t => ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q
  have hI : |∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q * log (x / q) -
      α * (log x ^ 2 / 2)| ≤ M * log x := by
    have hMint : ∫ t in (1 : ℝ)..x, M / t = M * log x := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
        integral_inv_of_pos one_pos hx0, inv_one, mul_one]
    rw [← integral_harmonicF_div F hx, ← integral_log_div hx,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (intervalIntegrable_div_of_monotone (harmonicF_monotone F) one_pos hx0)
        ((intervalIntegrable_log_div hx).const_mul α), ← hMint, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx
      (Eventually.of_forall fun t ht => ?_)
      (intervalIntegrable_div_of_monotone (u := fun _ => M) monotone_const one_pos hx0)
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show hF t / t - α * (log t / t) = (hF t - α * log t) / t by ring,
      norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos ht0]
    exact div_le_div_of_nonneg_right (hErr t ht.1.le ht.2) ht0.le
  have hS : |∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
      (F q : ℝ) / q * (hF (x / q) - α * log (x / q))| ≤ M * hF x := by
    simp only [hF]
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    rw [mem_primesIoc_one] at hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1.one_lt.le
    rw [abs_mul, abs_of_nonneg (by positivity), mul_comm M]
    gcongr
    exact hErr _ ((one_le_div (by linarith)).2 hq.2) (div_le_self hx0.le hq1)
  have hdiag : ∀ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
      0 ≤ (F q : ℝ) / q * (if q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime then
          (F q : ℝ) / q else 0) ∧
      (F q : ℝ) / q * (if q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime then
          (F q : ℝ) / q else 0) ≤ (F q : ℝ) / q / log 2 := by
    intro q hq
    have hqp := (mem_filter.1 hq).2
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hFq : (F q : ℝ) / q ≤ 1 / log 2 :=
      calc (F q : ℝ) / q ≤ q / log 2 / q := by
            gcongr
            exact (hF_le hqp.ne_zero).trans (by gcongr; exact log_le_self hq0.le)
        _ = 1 / log 2 := by field_simp
    split_ifs
    · exact ⟨by positivity, by rw [div_eq_mul_one_div ((F q : ℝ) / q)]; gcongr⟩
    · simp only [mul_zero, le_refl, true_and]
      positivity
  have hD0 := sum_nonneg fun q hq => (hdiag q hq).1
  have hD1 : _ ≤ hF x / log 2 :=
    (sum_le_sum fun q hq => (hdiag q hq).2).trans_eq (sum_div ..).symm
  have hsplit : ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q * hF (x / q) =
      α * ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q * log (x / q) +
        ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (F q : ℝ) / q * (hF (x / q) - α * log (x / q)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [harmonicFPair_eq_sum_harmonicF]
  change |∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q * hF (x / q) -
    ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q *
      (if q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime then (F q : ℝ) / q else 0) -
    α ^ 2 / 2 * log x ^ 2| ≤ |α| * (M * log x) + M * hF x + hF x / log 2
  rw [hsplit]
  set I := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q * log (x / q)
  set S := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
    (F q : ℝ) / q * (hF (x / q) - α * log (x / q))
  set Δ := ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q *
    if q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime then (F q : ℝ) / q else 0
  have hαI := (abs_mul α _).trans_le (mul_le_mul_of_nonneg_left hI (abs_nonneg α))
  rw [show α * I + S - Δ - α ^ 2 / 2 * log x ^ 2 =
      α * (I - α * (log x ^ 2 / 2)) + S - Δ by ring, abs_le]
  constructor <;> linarith [abs_le.1 hαI, abs_le.1 hS]

private lemma cross_term {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    {α K : ℝ}
    (h : ∀ᶠ x : ℝ in atTop,
      |(∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q) - α * log x| ≤
        K * log x / log (log x) ^ 5) :
    ∃ K' : ℝ, ∀ᶠ x : ℝ in atTop,
      |(∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime,
          ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊x / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
            (F q : ℝ) * F r / (q * r)) - α ^ 2 / 2 * log x ^ 2| ≤
        K' * log x ^ 2 / log (log x) ^ 5 := by
  obtain ⟨E, hE, hB⟩ := exists_harmonicF_le hF_le hmertens1
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 h
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  set hF : ℝ → ℝ := fun t => ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q
  set c₁ := |α| + 1 / log 2
  set c₂ := E / log 2
  set C := c₁ + c₂ + 32 * |K| with hC
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hglob : ∀ t : ℝ, 1 ≤ t → |hF t - α * log t| ≤ c₁ * log t + c₂ := by
    intro t ht
    have hBt : hF t ≤ (log t + E) / log 2 := hB t ht
    have hB0 : 0 ≤ hF t := sum_nonneg fun _ _ => by positivity
    have hlt := log_nonneg ht
    calc |hF t - α * log t| ≤ |hF t| + |α * log t| := abs_sub _ _
      _ = hF t + |α| * log t := by rw [abs_of_nonneg hB0, abs_mul, abs_of_nonneg hlt]
      _ ≤ (log t + E) / log 2 + |α| * log t := by linarith
      _ = c₁ * log t + c₂ := by ring
  have hL : ∀ᶠ L : ℝ in atTop, 1 < √L ∧ y₀ ≤ exp √L ∧ log L ^ 5 ≤ √L ∧ E ≤ L := by
    filter_upwards [eventually_gt_atTop 1,
      (tendsto_exp_atTop.comp tendsto_sqrt_atTop).eventually (eventually_ge_atTop y₀),
      eventually_log_pow_le_sqrt, eventually_ge_atTop E] with L h1 hy hT hEL
    exact ⟨(lt_sqrt zero_le_one).2 (by linarith), hy, hT, hEL⟩
  refine ⟨(|α| + 2 / log 2) * C + 2 / log 2 ^ 2, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually hL, eventually_ge_atTop 1]
    with x ⟨hs1, hy, hT, hEL⟩ hx
  set L := log x
  set T := log L
  have hL1 : 1 < L := by simpa using (lt_sqrt zero_le_one).1 hs1
  have hsL : √L * √L = L := mul_self_sqrt (by linarith)
  have hT2 : log √L = T / 2 := log_sqrt (by linarith)
  have hT0 : 0 < T := by linarith [log_pos hs1]
  set M := c₁ * √L + c₂ + 32 * |K| * L / T ^ 5 with hM
  have hM0 : 0 ≤ M := add_nonneg (add_nonneg (mul_nonneg hc₁ (sqrt_nonneg L)) hc₂) (by positivity)
  have hErr : ∀ t : ℝ, 1 ≤ t → t ≤ x → |hF t - α * log t| ≤ M := by
    intro t ht1 htx
    have hlx : log t ≤ L := log_le_log (by linarith) htx
    have hK0 : 0 ≤ 32 * |K| * L / T ^ 5 := by positivity
    rcases le_or_gt t (exp √L) with hte | hte
    · have : log t ≤ √L := by simpa using log_le_log (by linarith) hte
      have := hglob t ht1
      nlinarith
    · have hlt : √L < log t := by simpa using log_lt_log (exp_pos _) hte
      have hTt : T / 2 ≤ log (log t) := hT2 ▸ log_le_log (by linarith) hlt.le
      calc |hF t - α * log t| ≤ K * log t / log (log t) ^ 5 := hy₀ t (hy.trans hte.le)
        _ ≤ |K| * L / (T / 2) ^ 5 := by
          rw [mul_div_assoc, mul_div_assoc]
          refine (mul_le_mul_of_nonneg_right (le_abs_self K)
            (div_nonneg (by linarith) (pow_nonneg (by linarith) 5))).trans ?_
          gcongr
        _ = 32 * |K| * L / T ^ 5 := by ring
        _ ≤ M := by linarith [mul_nonneg hc₁ (sqrt_nonneg L)]
  have hBx : hF x ≤ 2 / log 2 * L :=
    calc hF x ≤ (L + E) / log 2 := hB x hx
      _ ≤ (L + L) / log 2 := by gcongr
      _ = 2 / log 2 * L := by ring
  have hsu : √L ≤ L / T ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    calc √L * T ^ 5 ≤ √L * √L := mul_le_mul_of_nonneg_left hT (sqrt_nonneg L)
      _ = L := hsL
  have hu : L * √L ≤ L ^ 2 / T ^ 5 := by
    rw [sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsu (by linarith)
  have hLu : L ≤ L ^ 2 / T ^ 5 := (le_mul_of_one_le_right (by linarith) hs1.le).trans hu
  have hML : M * L ≤ C * (L ^ 2 / T ^ 5) :=
    calc M * L = c₁ * (L * √L) + c₂ * L + 32 * |K| * (L ^ 2 / T ^ 5) := by rw [hM]; ring
      _ ≤ c₁ * (L ^ 2 / T ^ 5) + c₂ * (L ^ 2 / T ^ 5) + 32 * |K| * (L ^ 2 / T ^ 5) := by
        gcongr
      _ = C * (L ^ 2 / T ^ 5) := by rw [hC]; ring
  calc _ ≤ |α| * (M * L) + M * hF x + hF x / log 2 :=
        abs_harmonicFPair_sub_le hF_le hx hErr
    _ ≤ |α| * (M * L) + M * (2 / log 2 * L) + 2 / log 2 * L / log 2 := by gcongr
    _ = (|α| + 2 / log 2) * (M * L) + 2 / log 2 ^ 2 * L := by ring
    _ ≤ (|α| + 2 / log 2) * (C * (L ^ 2 / T ^ 5)) + 2 / log 2 ^ 2 * (L ^ 2 / T ^ 5) := by
      gcongr
    _ = ((|α| + 2 / log 2) * C + 2 / log 2 ^ 2) * L ^ 2 / T ^ 5 := by ring

private lemma primesIoc_natCast (m n : ℕ) :
    (Ioc ⌊(m : ℝ)⌋₊ ⌊(n : ℝ)⌋₊).filter Nat.Prime = (Ioc m n).filter Nat.Prime := by
  simp

/- ### 1. Prime Sums Over Intervals -/

private lemma exists_sum_F_div_le {F : ℕ → ℕ}
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ y t : ℝ, 1 ≤ y → y ≤ t → t ≤ 2 * y →
      ∑ q ∈ (Ioc ⌊y⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q ≤ V := by
  obtain ⟨E, hE0, hE⟩ := hmertens1
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(log 2 + E) / log 2, by positivity, fun y t hy hyt ht => ?_⟩
  calc ∑ q ∈ (Ioc ⌊y⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q
      ≤ ∑ q ∈ (Ioc ⌊y⌋₊ ⌊t⌋₊).filter Nat.Prime, log q / q / log 2 := by
        refine sum_le_sum fun q hq => ?_
        have hq := (mem_primesIoc.1 hq).1
        rw [div_right_comm]
        gcongr
        exact hF_le hq.ne_zero
    _ = (∑ q ∈ (Ioc ⌊y⌋₊ ⌊t⌋₊).filter Nat.Prime, log q / q) / log 2 := by rw [sum_div]
    _ ≤ (log 2 + E) / log 2 := by
        gcongr
        have h1 := (abs_le.1 (hE y t hy hyt)).2
        have h2 : log (t / y) ≤ log 2 :=
          log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).2 ht)
        linarith

private lemma exists_harmonicF_bounds {F : ℕ → ℕ} {harmonicF : ℝ → ℝ}
    (hharmonicF : ∀ x, harmonicF x = ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q)
    (hF_ge : ∀ {n : ℕ}, n ≠ 0 → log n / log 3 ≤ (F n : ℝ))
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E) :
    ∃ E : ℝ, ∀ x : ℝ, 1 ≤ x →
      (log x - E) / log 3 ≤ harmonicF x ∧ harmonicF x ≤ (log x + E) / log 2 := by
  obtain ⟨E, hE0, hE⟩ := hmertens1
  refine ⟨E, fun x hx => ?_⟩
  have h := abs_le.1 (hE 1 x le_rfl hx)
  rw [div_one] at h
  have hsum : ∀ c : ℝ, ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q / c =
      (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q) / c := fun c => by rw [sum_div]
  rw [hharmonicF]
  constructor
  · calc (log x - E) / log 3
        ≤ (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q) / log 3 := by
          gcongr; linarith
      _ = ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q / log 3 := (hsum _).symm
      _ ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q := by
          refine sum_le_sum fun q hq => ?_
          have hq := (mem_primesIoc.1 hq).1
          rw [div_right_comm]
          gcongr
          exact hF_ge hq.ne_zero
  · calc ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q
        ≤ ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q / log 2 := by
          refine sum_le_sum fun q hq => ?_
          have hq := (mem_primesIoc.1 hq).1
          rw [div_right_comm]
          gcongr
          exact hF_le hq.ne_zero
      _ = (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, log q / q) / log 2 := hsum _
      _ ≤ (log x + E) / log 2 := by gcongr; linarith

/- ### 2. Elementary Estimates -/

private lemma sum_Ico_le_sub {a g : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k, m ≤ k → k < n → a k ≤ g (k + 1) - g k) : ∑ k ∈ Ico m n, a k ≤ g n - g m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [sum_Ico_succ_top hmn]
    have h1 := ih fun k hk hkn => h k hk (by omega)
    have h2 := h n hmn (by omega)
    linarith

private lemma exists_abs_sub_le {u ρ : ℕ → ℝ} {N : ℕ} (hρ : Tendsto ρ atTop (nhds 0))
    (h : ∀ n, N ≤ n → ∀ m, n ≤ m → |u m - u n| ≤ ρ n) :
    ∃ a, ∀ n, N ≤ n → |u n - a| ≤ ρ n := by
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn, hnN⟩ := ((hρ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
    exact ⟨n, fun m hm => (h n hnN m hm).trans_lt hn⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨a, fun n hn => ?_⟩
  rw [abs_sub_comm]
  exact le_of_tendsto ((ha.sub_const _).abs) (eventually_atTop.2 ⟨n, fun m hm => h n hn m hm⟩)

private lemma eventually_log_pow_le (n : ℕ) : ∀ᶠ x : ℝ in atTop, log x ^ n ≤ x := by
  filter_upwards [isLittleO_pow_log_id_atTop.bound one_pos, eventually_ge_atTop 1] with x hx hx1
  rwa [norm_of_nonneg (pow_nonneg (log_nonneg hx1) _), id, norm_of_nonneg (by linarith),
    one_mul] at hx

private lemma eventually_log_pow_le_nat (n : ℕ) : ∀ᶠ k : ℕ in atTop, log k ^ n ≤ k :=
  tendsto_natCast_atTop_atTop.eventually (eventually_log_pow_le n)

private lemma tendsto_log_nat : Tendsto (fun k : ℕ => log k) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_pow (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun x : ℝ => log (log x) ^ n) atTop atTop :=
  (tendsto_pow_atTop hn).comp (tendsto_log_atTop.comp tendsto_log_atTop)

private lemma pow_five_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    5 * x ^ 4 * (y - x) ≤ y ^ 5 - x ^ 5 ∧ y ^ 5 - x ^ 5 ≤ 5 * y ^ 4 * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  have e : y ^ 5 - x ^ 5 = (y - x) * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) := by
    ring
  have h1 := pow_le_pow_left₀ hx hxy 2
  have h2 := pow_le_pow_left₀ hx hxy 3
  have h3 := pow_le_pow_left₀ hx hxy 4
  have hs1 : 5 * x ^ 4 ≤ y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hx, mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right hxy (pow_nonneg hx 3)]
  have hs2 : y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 ≤ 5 * y ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hxy (pow_nonneg hy 3),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg y), mul_le_mul_of_nonneg_left h2 hy]
  have hyx : 0 ≤ y - x := by linarith
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hs1 hyx]
  · nlinarith [mul_le_mul_of_nonneg_left hs2 hyx]

private lemma log_succ_bounds {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ log k ∧ log k ≤ log (k + 1) ∧ log (k + 1) ≤ 2 * log k ∧
      1 / (2 * k) ≤ log (k + 1) - log k ∧ log (k + 1) - log k ≤ 1 / k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  refine ⟨?_, log_le_log hk0 (by linarith), ?_, ?_, ?_⟩
  · rw [le_log_iff_exp_le hk0]
    linarith [exp_one_lt_d9]
  · rw [← log_rpow hk0, show ((k : ℝ) ^ (2 : ℝ)) = k * k by rw [rpow_two, sq]]
    exact log_le_log (by linarith) (by nlinarith)
  · rw [← log_div (by linarith) hk0.ne']
    have := one_sub_inv_le_log_of_pos (x := (k + 1) / k) (by positivity)
    have e : 1 - ((k + 1) / k : ℝ)⁻¹ = 1 / (k + 1) := by field_simp; ring
    rw [e] at this
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans this
  · rw [← log_div (by linarith) hk0.ne']
    have := log_le_sub_one_of_pos (x := (k + 1) / k) (by positivity)
    rw [add_div, div_self hk0.ne'] at this ⊢
    linarith

private lemma one_div_mul_log_pow_six_le {k : ℕ} (hk : 3 ≤ k) :
    1 / (k * log k ^ 6) ≤ 13 / log k ^ 5 - 13 / log (k + 1) ^ 5 := by
  obtain ⟨hx1, hxy, hy2, hd1, -⟩ := log_succ_bounds hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set x := log k
  set y := log (k + 1)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h5 := (pow_five_sub_bounds hx0.le hxy).1
  have hy5 : y ^ 5 ≤ 32 * x ^ 5 := by
    calc y ^ 5 ≤ (2 * x) ^ 5 := pow_le_pow_left₀ hy0.le hy2 5
      _ = 32 * x ^ 5 := by ring
  have hkd : 1 ≤ (y - x) * (2 * k) := (div_le_iff₀ (by positivity)).1 hd1
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ k * x ^ 6),
    mul_le_mul_of_nonneg_left hy5 (by positivity : (0 : ℝ) ≤ x ^ 5),
    mul_le_mul_of_nonneg_left hkd (by positivity : (0 : ℝ) ≤ x ^ 10),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ x ^ 10) (by linarith : 0 ≤ y - x))
      hk0.le]

private lemma one_div_log_pow_five_le {k : ℕ} (hk : 3 ≤ k) (hlog : 160 ≤ log k) :
    1 / log k ^ 5 ≤ 64 * (k + 1) / log (k + 1) ^ 5 - 64 * k / log k ^ 5 := by
  obtain ⟨hx1, hxy, hy2, -, hd2⟩ := log_succ_bounds hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set x := log k
  set y := log (k + 1)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h5 := (pow_five_sub_bounds hx0.le hxy).2
  have hy4 : y ^ 4 ≤ 16 * x ^ 4 := by
    calc y ^ 4 ≤ (2 * x) ^ 4 := pow_le_pow_left₀ hy0.le hy2 4
      _ = 16 * x ^ 4 := by ring
  have hy5 : y ^ 5 ≤ 32 * x ^ 5 := by
    calc y ^ 5 ≤ (2 * x) ^ 5 := pow_le_pow_left₀ hy0.le hy2 5
      _ = 32 * x ^ 5 := by ring
  have hkd : (y - x) * k ≤ 1 := (le_div_iff₀ hk0).1 (by simpa using hd2)
  have hA : k * (y ^ 5 - x ^ 5) ≤ 80 * x ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h5 hk0.le,
      mul_le_mul_of_nonneg_left hkd (by positivity : (0 : ℝ) ≤ 5 * y ^ 4)]
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ x ^ 5),
    mul_le_mul_of_nonneg_left hy5 (by positivity : (0 : ℝ) ≤ x ^ 5),
    mul_nonneg (by positivity : (0 : ℝ) ≤ x ^ 9) (by linarith : (0 : ℝ) ≤ x - 160)]

private lemma dyad_log_bounds {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 2 ^ k ≤ t)
    (ht' : t ≤ 2 ^ (k + 1)) :
    k * log 2 ≤ log t ∧ log t ≤ (k + 1) * log 2 ∧ log k / 2 ≤ log (log t) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 := log_two_gt_d9
  have hk0 : (0 : ℝ) < k := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hkl : 0 < k * log 2 := mul_pos hk0 (log_pos one_lt_two)
  have h1 : k * log 2 ≤ log t := by
    rw [← log_pow]
    exact log_le_log (by positivity) ht
  refine ⟨h1, ?_, ?_⟩
  · rw [← Nat.cast_succ, ← log_pow]
    exact log_le_log ht0 ht'
  · have h22 : (1 : ℝ) / 3 ≤ log 2 ^ 2 := by nlinarith
    have h2 : log k ≤ log ((k * log 2) ^ 2) := by
      refine log_le_log hk0 ?_
      calc (k : ℝ) = k * (3 * (1 / 3)) := by ring
        _ ≤ k * (k * log 2 ^ 2) := by gcongr
        _ = (k * log 2) ^ 2 := by ring
    rw [log_pow, Nat.cast_ofNat] at h2
    have h3 : log (k * log 2) ≤ log (log t) := log_le_log hkl h1
    linarith

/- ### 3. The Renewal Product -/

private lemma dyadH_nonneg {dyadH : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (k : ℕ) : 0 ≤ dyadH k := by
  rw [hdyadH]
  exact sum_nonneg fun _ _ => by positivity

private lemma dyadP_pos {dyadH dyadP : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hdyadP : ∀ K, dyadP K = ∏ j ∈ range K, (1 + dyadH j)) (K : ℕ) : 0 < dyadP K := by
  rw [hdyadP]
  exact prod_pos fun j _ => by linarith [dyadH_nonneg hdyadH j]

private lemma dyadP_succ {dyadH dyadP : ℕ → ℝ}
    (hdyadP : ∀ K, dyadP K = ∏ j ∈ range K, (1 + dyadH j)) (K : ℕ) :
    dyadP (K + 1) = dyadP K * (1 + dyadH K) := by
  rw [hdyadP, hdyadP, prod_range_succ]

private lemma sum_Ico_dyad (g : ℕ → ℝ) {K K' : ℕ} (hKK' : K ≤ K') :
    ∑ j ∈ Ico K K', ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ j⌋₊ ⌊(2 : ℝ) ^ (j + 1)⌋₊).filter Nat.Prime, g p =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ K⌋₊ ⌊(2 : ℝ) ^ K'⌋₊).filter Nat.Prime, g p := by
  induction K', hKK' using Nat.le_induction with
  | base => simp
  | succ K' hKK' ih =>
    rw [sum_Ico_succ_top hKK', ih, sum_primesIoc_add _ (pow_le_pow_right₀ one_le_two hKK')
      (pow_le_pow_right₀ one_le_two K'.le_succ)]

private lemma exists_abs_sum_Ico_dyadH_sub_le {dyadH : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ K K' : ℕ, 1 ≤ K → K ≤ K' →
      |∑ j ∈ Ico K K', dyadH j - (log K' - log K)| ≤ E / K := by
  obtain ⟨E, hE0, hE⟩ := hmertens2
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨E / log 2, by positivity, fun K K' hK hKK' => ?_⟩
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hK'0 : (0 : ℝ) < K' := Nat.cast_pos.2 (by omega)
  have h := hE (2 ^ K) (2 ^ K') (by simpa using pow_le_pow_right₀ one_le_two hK)
    (pow_le_pow_right₀ one_le_two hKK')
  rw [log_pow, log_pow, mul_div_mul_right _ _ hl2.ne', log_div hK'0.ne' hK0.ne'] at h
  simp_rw [hdyadH]
  rw [sum_Ico_dyad _ hKK', div_div, mul_comm]
  exact h

private lemma exists_dyadH_le {dyadH : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, 1 ≤ k → dyadH k ≤ c / k := by
  obtain ⟨E, hE0, hE⟩ := exists_abs_sum_Ico_dyadH_sub_le hdyadH hmertens2
  refine ⟨1 + E, by positivity, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h := (abs_le.1 (hE k (k + 1) hk k.le_succ)).2
  rw [Nat.Ico_succ_singleton, sum_singleton, Nat.cast_succ, ← log_div (by positivity) hk0.ne']
    at h
  rw [add_div, div_self hk0.ne'] at h
  have hlog := log_le_sub_one_of_pos (x := (k + 1) / k) (by positivity)
  rw [add_div, div_self hk0.ne', add_sub_cancel_left] at hlog
  rw [add_div]
  linarith

private lemma exists_dyadP_sub {dyadH dyadP : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hdyadP : ∀ K, dyadP K = ∏ j ∈ range K, (1 + dyadH j))
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y) :
    ∃ c E : ℝ, 0 < c ∧ 0 ≤ E ∧
      ∀ᶠ K : ℕ in atTop, |dyadP K - c * K| ≤ E ∧ c * K / 2 ≤ dyadP K := by
  obtain ⟨E, hE0, hE⟩ := exists_abs_sum_Ico_dyadH_sub_le hdyadH hmertens2
  obtain ⟨ch, hch0, hch⟩ := exists_dyadH_le hdyadH hmertens2
  set Ev := E + 2 * ch ^ 2
  have hlogP (K : ℕ) : log (dyadP K) = ∑ j ∈ range K, log (1 + dyadH j) := by
    rw [hdyadP]
    exact log_prod fun j _ => by linarith [dyadH_nonneg hdyadH j]
  set v : ℕ → ℝ := fun K => log (dyadP K) - log K
  have hv : ∀ K, 1 ≤ K → ∀ K', K ≤ K' → |v K' - v K| ≤ Ev / K := by
    intro K hK K' hKK'
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hsplit : v K' - v K = (∑ j ∈ Ico K K', dyadH j - (log K' - log K)) -
        ∑ j ∈ Ico K K', (dyadH j - log (1 + dyadH j)) := by
      simp only [v, hlogP, sum_sub_distrib, sum_Ico_eq_sub _ hKK']
      ring
    have h2 : ∑ j ∈ Ico K K', (dyadH j - log (1 + dyadH j)) ≤ 2 * ch ^ 2 / K := by
      have := sum_Ico_le_sub (a := fun j => dyadH j - log (1 + dyadH j))
          (g := fun j : ℕ => -(2 * ch ^ 2 / j)) hKK' fun j hj _ => by
        have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
        have hh0 := dyadH_nonneg hdyadH j
        have hhj := hch j (by omega)
        have hlog := one_sub_inv_le_log_of_pos (x := 1 + dyadH j) (by linarith)
        have e : 1 - (1 + dyadH j)⁻¹ = dyadH j - dyadH j ^ 2 / (1 + dyadH j) := by
          field_simp; ring
        have h1 : dyadH j ^ 2 / (1 + dyadH j) ≤ dyadH j ^ 2 :=
          div_le_self (sq_nonneg _) (by linarith)
        have h3 : dyadH j ^ 2 ≤ (ch / j) ^ 2 := pow_le_pow_left₀ hh0 hhj 2
        have h4 : (ch / j) ^ 2 ≤ 2 * ch ^ 2 / j - 2 * ch ^ 2 / (j + 1) := by
          rw [div_pow, div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ch) hj0.le) (by linarith : (0 : ℝ) ≤ j - 1)]
        push_cast
        linarith
      have hK'0 : (0 : ℝ) ≤ 2 * ch ^ 2 / K' := by positivity
      linarith
    have h3 : 0 ≤ ∑ j ∈ Ico K K', (dyadH j - log (1 + dyadH j)) :=
      sum_nonneg fun j _ => by
        have := log_le_sub_one_of_pos (x := 1 + dyadH j) (by linarith [dyadH_nonneg hdyadH j])
        linarith
    have h1 := hE K K' hK hKK'
    rw [hsplit, show Ev / K = E / K + 2 * ch ^ 2 / K by rw [add_div]]
    exact (abs_sub _ _).trans (add_le_add h1 (by rw [abs_of_nonneg h3]; exact h2))
  obtain ⟨c₀, hc₀⟩ := exists_abs_sub_le (tendsto_const_div_atTop_nhds_zero_nat Ev) hv
  have hEv : 0 ≤ Ev := by positivity
  refine ⟨exp c₀, 2 * exp c₀ * Ev, exp_pos _, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * Ev)] with K hK hKE
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hδ := hc₀ K hK
  have hδ1 : |v K - c₀| ≤ 1 := hδ.trans ((div_le_one hK0).2 (by linarith))
  have hPK : dyadP K - exp c₀ * K = K * exp c₀ * (exp (v K - c₀) - 1) := by
    simp only [v]
    rw [exp_sub, exp_sub, exp_log (dyadP_pos hdyadH hdyadP K), exp_log hK0]
    field_simp
  have hbound : |dyadP K - exp c₀ * K| ≤ 2 * exp c₀ * Ev := by
    rw [hPK, abs_mul, abs_of_pos (by positivity)]
    calc K * exp c₀ * |exp (v K - c₀) - 1| ≤ K * exp c₀ * (2 * (Ev / K)) := by
          gcongr
          exact (abs_exp_sub_one_le hδ1).trans (by linarith)
      _ = 2 * exp c₀ * Ev := by field_simp
  refine ⟨hbound, ?_⟩
  have := (abs_le.1 hbound).1
  nlinarith [exp_pos c₀]

private lemma exists_sum_dyadH_le {dyadH : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ range K, dyadH k ≤ log K + E ∧ |∑ k ∈ range K, k * dyadH k - K| ≤ log K + E := by
  obtain ⟨E₁, hE₁0, hE₁⟩ := hmertens1
  obtain ⟨E₂, hE₂0, hE₂⟩ := exists_abs_sum_Ico_dyadH_sub_le hdyadH hmertens2
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨dyadH 0 + E₂ + E₁ / log 2, by linarith [dyadH_nonneg hdyadH 0, div_nonneg hE₁0 hl2.le],
    fun K hK => ?_⟩
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hlogK : 0 ≤ log K := log_nonneg (Nat.one_le_cast.2 hK)
  have hS : ∑ k ∈ range K, dyadH k ≤ log K + (dyadH 0 + E₂) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hK]
    have := (abs_le.1 (hE₂ 1 K le_rfl hK)).2
    simp only [Nat.cast_one, log_one, sub_zero, div_one] at this
    linarith
  set L : ℕ → ℝ := fun k => ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime,
    log p / p
  have hL (k : ℕ) : k * dyadH k ≤ L k / log 2 ∧ L k / log 2 ≤ k * dyadH k + dyadH k := by
    simp only [L, hdyadH, mul_sum, sum_div, ← sum_add_distrib]
    constructor <;> refine sum_le_sum fun p hp => ?_ <;>
      obtain ⟨hp, hlo, hhi⟩ := mem_primesIoc.1 hp <;>
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    · have : k * log 2 ≤ log p := by rw [← log_pow]; exact log_le_log (by positivity) hlo.le
      rw [mul_one_div, div_right_comm]
      gcongr
      rwa [le_div_iff₀ hl2]
    · have : log p ≤ (k + 1) * log 2 := by
        rw [← Nat.cast_succ, ← log_pow]; exact log_le_log hp0 hhi
      rw [mul_one_div, div_right_comm, ← add_div]
      gcongr
      rwa [div_le_iff₀ hl2]
  have hsumL : |∑ k ∈ range K, L k / log 2 - K| ≤ E₁ / log 2 := by
    have h := hE₁ 1 (2 ^ K) le_rfl (one_le_pow₀ one_le_two)
    rw [div_one, log_pow] at h
    rw [← sum_div, range_eq_Ico]
    simp only [L]
    rw [sum_Ico_dyad _ (Nat.zero_le K), pow_zero, show (K : ℝ) = K * log 2 / log 2 by
      field_simp, ← sub_div, abs_div, abs_of_pos hl2]
    gcongr
  have h1 := sum_le_sum fun k (_ : k ∈ range K) => (hL k).1
  have h2 := sum_le_sum fun k (_ : k ∈ range K) => (hL k).2
  rw [sum_add_distrib] at h2
  have h3 := abs_le.1 hsumL
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith [dyadH_nonneg hdyadH 0]⟩⟩

private lemma div_dyadP_eq {dyadH dyadP : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hdyadP : ∀ K, dyadP K = ∏ j ∈ range K, (1 + dyadH j))
    {X f : ℕ → ℝ} {k₀ : ℕ}
    (hX : ∀ k, k₀ ≤ k → X (k + 1) = X k * (1 + dyadH k) + f k) {K : ℕ} (hK : k₀ ≤ K) :
    X K / dyadP K = X k₀ / dyadP k₀ + ∑ k ∈ Ico k₀ K, f k / dyadP (k + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    have h1 : 0 < 1 + dyadH K := by linarith [dyadH_nonneg hdyadH K]
    have h2 := dyadP_pos hdyadH hdyadP K
    rw [sum_Ico_succ_top hK, ← add_assoc, ← ih, hX K hK, dyadP_succ hdyadP]
    field_simp

/- ### 4. Abel Summation on a Dyad -/

private lemma abs_sum_Ioc_mul_le {a w : ℕ → ℝ} {m n : ℕ} {M : ℝ} (hmn : m ≤ n)
    (hw : ∀ i, m < i → w (i + 1) ≤ w i) (hw0 : 0 ≤ w (n + 1))
    (hS : ∀ j, m ≤ j → j ≤ n → |∑ i ∈ Ioc m j, a i| ≤ M) :
    |∑ i ∈ Ioc m n, a i * w i| ≤ M * w (m + 1) := by
  have key : ∀ j, m ≤ j → j ≤ n →
      |∑ i ∈ Ioc m j, a i * w i - (∑ i ∈ Ioc m j, a i) * w (j + 1)| ≤
        M * (w (m + 1) - w (j + 1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hjn
      have e : ∑ i ∈ Ioc m (j + 1), a i * w i - (∑ i ∈ Ioc m (j + 1), a i) * w (j + 1 + 1) =
          (∑ i ∈ Ioc m j, a i * w i - (∑ i ∈ Ioc m j, a i) * w (j + 1)) +
            (∑ i ∈ Ioc m (j + 1), a i) * (w (j + 1) - w (j + 1 + 1)) := by
        rw [sum_Ioc_succ_top hj, sum_Ioc_succ_top hj]
        ring
      have hwj : 0 ≤ w (j + 1) - w (j + 1 + 1) := by linarith [hw (j + 1) (by omega)]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hwj]
      have := mul_le_mul_of_nonneg_right (hS (j + 1) (by omega) hjn) hwj
      linarith [ih (by omega)]
  have h1 := key n hmn le_rfl
  have h2 := mul_le_mul_of_nonneg_right (hS n hmn le_rfl) hw0
  rw [← abs_of_nonneg hw0, ← abs_mul] at h2
  calc |∑ i ∈ Ioc m n, a i * w i|
      ≤ |∑ i ∈ Ioc m n, a i * w i - (∑ i ∈ Ioc m n, a i) * w (n + 1)| +
        |(∑ i ∈ Ioc m n, a i) * w (n + 1)| := by
          have := abs_add_le (∑ i ∈ Ioc m n, a i * w i - (∑ i ∈ Ioc m n, a i) * w (n + 1))
            ((∑ i ∈ Ioc m n, a i) * w (n + 1))
          rwa [sub_add_cancel] at this
    _ ≤ M * w (m + 1) := by rw [abs_of_nonneg hw0] at h2; linarith

private lemma abs_sum_dyad_sub_le {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hπ : ∀ x : ℝ, 2 ≤ x → (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {g : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {ε V : ℝ}
    (hA : ∀ t : ℝ, 2 ^ k ≤ t → t ≤ 2 ^ (k + 1) →
      |∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, g p -
        ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * Φ t| ≤ 2 ^ k * ε)
    (hV : ∀ t : ℝ, 2 ^ k ≤ t → t ≤ 2 ^ (k + 1) → |Φ t - Φ (2 ^ k)| ≤ V) :
    |∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime,
        (g p - Φ (2 ^ k)) / p| ≤
      2 * ε + 4 * K₀ * V / (k * log 2) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hV0 : 0 ≤ V := by
    have := hV (2 ^ k) le_rfl (by rw [pow_succ]; linarith)
    rwa [sub_self, abs_zero] at this
  set φ := Φ (2 ^ k)
  set M := 2 ^ k * ε + K₀ * 2 ^ (k + 1) * V / (k * log 2)
  have hM : ∀ t : ℝ, 2 ^ k ≤ t → t ≤ 2 ^ (k + 1) →
      |∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, (g p - φ)| ≤ M := by
    intro t ht ht'
    have hlog : k * log 2 ≤ log t := by
      rw [← log_pow]; exact log_le_log h2k ht
    have hπt : (((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) ≤
        K₀ * 2 ^ (k + 1) / (k * log 2) :=
      (hπ t (le_trans (by simpa using pow_le_pow_right₀ one_le_two hk) ht)).trans
        (div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
      show ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, g p -
          ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * φ =
        (∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime, g p -
          ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * Φ t) +
          ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * (Φ t - φ) by ring]
    refine (abs_add_le _ _).trans (add_le_add (hA t ht ht') ?_)
    rw [abs_mul, Nat.abs_cast, mul_div_right_comm]
    exact mul_le_mul hπt (hV t ht ht') (abs_nonneg _) (by positivity)
  set N := 2 ^ k
  have hN : ((2 : ℝ) ^ k) = (N : ℝ) := by simp [N]
  have hN' : ((2 : ℝ) ^ (k + 1)) = ((2 * N : ℕ) : ℝ) := by simp [N, pow_succ, mul_comm]
  set a : ℕ → ℝ := fun i => if i.Prime then g i - φ else 0
  have hsum : ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (g p - φ) / p =
      ∑ i ∈ Ioc N (2 * N), a i * (1 / (i : ℝ)) := by
    rw [hN, hN', primesIoc_natCast, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [a]
    split_ifs <;> simp [div_eq_mul_inv]
  have hpartial : ∀ j, N ≤ j → j ≤ 2 * N → |∑ i ∈ Ioc N j, a i| ≤ 2 * M := by
    intro j hj hj'
    have hjr : (2 : ℝ) ^ k ≤ j := by rw [hN]; exact_mod_cast hj
    have hjr' : (j : ℝ) ≤ 2 ^ (k + 1) := by rw [hN']; exact_mod_cast hj'
    have e : ∑ i ∈ Ioc N j, a i =
        ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊(j : ℝ)⌋₊).filter Nat.Prime, (g p - φ) -
          ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊(2 : ℝ) ^ k⌋₊).filter Nat.Prime, (g p - φ) := by
      rw [← sum_primesIoc_add _ (one_le_pow₀ one_le_two) hjr, add_sub_cancel_left, hN,
        primesIoc_natCast, sum_filter]
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [hM j hjr hjr', hM (2 ^ k) le_rfl (by rw [pow_succ]; linarith)]
  rw [hsum]
  have hNpos : (0 : ℝ) < N := by rw [← hN]; exact h2k
  have hN2 : N ≤ 2 * N := by rw [two_mul]; exact Nat.le_add_left N N
  refine (abs_sum_Ioc_mul_le hN2 (fun i hi => ?_) (by positivity) hpartial).trans ?_
  · have : (0 : ℝ) < i := Nat.cast_pos.2 (Nat.zero_lt_of_lt hi)
    push_cast
    gcongr
    linarith
  · have hM0 : 0 ≤ 2 * M := (abs_nonneg _).trans (hpartial N le_rfl hN2)
    calc 2 * M * (1 / ((N + 1 : ℕ) : ℝ)) ≤ 2 * M * (1 / N) := by
          gcongr; linarith
      _ = 2 * ε + 4 * K₀ * V / (k * log 2) := by
          rw [← hN]; simp only [M, pow_succ]; field_simp; ring

/- ### 5. From Dyads to Reals -/

private lemma eventually_dyad {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in atTop, P t) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, 2 ^ k ≤ t → P t := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop t₀]
    with k hk t ht using ht₀ t (hk.trans ht)

private lemma exists_of_dyadic {G : ℝ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ᶠ K : ℕ in atTop, ∀ x : ℝ, 2 ^ K ≤ x → x < 2 ^ (K + 1) →
      |G x| ≤ C * K ^ n / log K ^ 5) :
    ∃ K' : ℝ, ∀ᶠ x : ℝ in atTop, |G x| ≤ K' * log x ^ n / log (log x) ^ 5 := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 h
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  refine ⟨32 * |C| / log 2 ^ n, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ max K₁ 3)] with x hx
  have hx8 : (2 : ℝ) ^ 3 ≤ x := le_trans (pow_le_pow_right₀ one_le_two (le_max_right _ _)) hx
  have hfl0 : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.2 (by linarith)).ne'
  set K := Nat.log 2 ⌊x⌋₊
  have hKK : max K₁ 3 ≤ K :=
    Nat.le_log_of_pow_le one_lt_two (Nat.le_floor (by exact_mod_cast hx))
  have hlo : (2 : ℝ) ^ K ≤ x :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl0) (Nat.floor_le (by linarith))
  have hhi : x < 2 ^ (K + 1) := by
    have h' : (⌊x⌋₊ : ℝ) + 1 ≤ 2 ^ (K + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
    linarith [Nat.lt_floor_add_one x]
  have hK3 : 3 ≤ K := le_of_max_le_right hKK
  have hK3' : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hG := hK₁ K (le_of_max_le_left hKK) x hlo hhi
  obtain ⟨hlx, hlx', hT⟩ := dyad_log_bounds hK3 hlo hhi.le
  have hlogK := (log_succ_bounds hK3).1
  have hT0 : 0 < log (log x) := by linarith
  have hT2 : log (log x) / 2 ≤ log K := by
    have : log (log x) ≤ log ((K : ℝ) ^ 2) :=
      log_le_log (by nlinarith) (by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith
  have hKx : (K : ℝ) ≤ log x / log 2 := (le_div_iff₀ (by linarith)).2 hlx
  have hlx0 : 0 < log x := by nlinarith
  calc |G x| ≤ C * K ^ n / log K ^ 5 := hG
    _ ≤ |C| * K ^ n / log K ^ 5 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (pow_pos (by linarith) 5).le
    _ ≤ |C| * (log x / log 2) ^ n / (log (log x) / 2) ^ 5 :=
        div_le_div₀ (mul_nonneg (abs_nonneg C) (pow_nonneg (div_nonneg hlx0.le (by linarith)) n))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K) hKx n) (abs_nonneg C))
          (pow_pos (by linarith) 5) (pow_le_pow_left₀ (by linarith) hT2 5)
    _ = 32 * |C| / log 2 ^ n * log x ^ n / log (log x) ^ 5 := by
        rw [div_pow, div_pow]
        field_simp
        ring

/- ### 6. The First Renewal -/

private lemma abs_harmonicF_sub_le {F : ℕ → ℕ} {harmonicF : ℝ → ℝ}
    (hharmonicF : ∀ x, harmonicF x = ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q)
    {V : ℝ}
    (hV : ∀ y t : ℝ, 1 ≤ y → y ≤ t → t ≤ 2 * y →
      ∑ q ∈ (Ioc ⌊y⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q ≤ V)
    {k : ℕ} {t : ℝ} (ht : 2 ^ k ≤ t) (ht' : t ≤ 2 ^ (k + 1)) :
    |harmonicF t - harmonicF (2 ^ k)| ≤ V := by
  have hsplit := sum_primesIoc_add (fun q => (F q : ℝ) / q) (one_le_pow₀ one_le_two) ht
  have hpos : 0 ≤ ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q :=
    sum_nonneg fun _ _ => by positivity
  rw [hharmonicF, hharmonicF, ← hsplit, add_sub_cancel_left, abs_of_nonneg hpos]
  exact hV _ t (one_le_pow₀ one_le_two) ht (by rw [← pow_succ']; exact ht')

private lemma exists_harmonicF_step {F : ℕ → ℕ} {harmonicF primeF : ℝ → ℝ} {dyadH : ℕ → ℝ}
    (hharmonicF : ∀ x, harmonicF x = ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q)
    (hprimeF : ∀ x, primeF x = ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ))
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {K : ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeF t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * harmonicF t| ≤
        K * t / log (log t) ^ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |harmonicF (2 ^ (k + 1)) - harmonicF (2 ^ k) * (1 + dyadH k)| ≤ C / log k ^ 6 := by
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le hF_le hmertens1
  obtain ⟨K₀, hK₀, hπ⟩ := hcard_pi
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨256 * |K| + 4 * K₀ * V / log 2, by positivity, ?_⟩
  filter_upwards [eventually_dyad h, eventually_ge_atTop 3, eventually_log_pow_le_nat 6]
    with k hk hk3 hlog6
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hlogk := (log_succ_bounds hk3).1
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2k' : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two k.le_succ
  have e : harmonicF (2 ^ (k + 1)) - harmonicF (2 ^ k) * (1 + dyadH k) =
      ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime,
        ((F q : ℝ) - harmonicF (2 ^ k)) / q := by
    have hsplit : harmonicF (2 ^ (k + 1)) = harmonicF (2 ^ k) +
        ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (F q : ℝ) / q := by
      rw [hharmonicF, hharmonicF]
      exact (sum_primesIoc_add _ h2k h2k').symm
    rw [hsplit, hdyadH, mul_add, mul_one, mul_sum, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [e]
  refine (abs_sum_dyad_sub_le hK₀ hπ (g := fun q => (F q : ℝ)) (by omega)
    (ε := 128 * |K| / log k ^ 6) (V := V) (fun t ht ht' => ?_) (fun t ht ht' => ?_)).trans ?_
  · obtain ⟨-, -, hT⟩ := dyad_log_bounds hk3 ht ht'
    rw [← hprimeF]
    calc _ ≤ K * t / log (log t) ^ 6 := hk t ht
      _ ≤ |K| * 2 ^ (k + 1) / (log k / 2) ^ 6 :=
          div_le_div₀ (by positivity) (mul_le_mul (le_abs_self K) ht' (by linarith)
            (abs_nonneg K)) (by positivity) (pow_le_pow_left₀ (by positivity) hT 6)
      _ = 2 ^ k * (128 * |K| / log k ^ 6) := by
          rw [pow_succ, div_pow]
          field_simp
          ring
  · exact abs_harmonicF_sub_le hharmonicF hV ht ht'
  · have h1 : 1 / (k : ℝ) ≤ 1 / log k ^ 6 :=
      one_div_le_one_div_of_le (by positivity) hlog6
    have h2 : 4 * K₀ * V / (k * log 2) = 4 * K₀ * V / log 2 * (1 / k) := by
      field_simp
    have h3 : 0 ≤ 4 * K₀ * V / log 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    rw [h2, add_div]
    simp only [mul_one_div] at h4 ⊢
    linarith [show 2 * (128 * |K| / log k ^ 6) = 256 * |K| / log k ^ 6 by ring]

private lemma first_renewal {F : ℕ → ℕ} {harmonicF primeF : ℝ → ℝ}
    (hharmonicF : ∀ x, harmonicF x = ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q)
    (hprimeF : ∀ x, primeF x = ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ))
    (hF_ge : ∀ {n : ℕ}, n ≠ 0 → log n / log 3 ≤ (F n : ℝ))
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {K : ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeF t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * harmonicF t| ≤
        K * t / log (log t) ^ 6) :
    ∃ α K' : ℝ, 1 / log 3 ≤ α ∧ α ≤ 1 / log 2 ∧ ∀ᶠ x : ℝ in atTop,
      |harmonicF x - α * log x| ≤ K' * log x / log (log x) ^ 5 := by
  set dyadH : ℕ → ℝ := fun k =>
    ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p
  set dyadP : ℕ → ℝ := fun K => ∏ j ∈ range K, (1 + dyadH j)
  have hdyadH : ∀ k, dyadH k = _ := fun _ => rfl
  have hdyadP : ∀ K, dyadP K = _ := fun _ => rfl
  obtain ⟨c, EP, hc, hEP, hP⟩ := exists_dyadP_sub hdyadH hdyadP hmertens2
  obtain ⟨C, hC0, hC⟩ :=
    exists_harmonicF_step hharmonicF hprimeF hdyadH hF_le hmertens1 hcard_pi h
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le hF_le hmertens1
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set B : ℕ → ℝ := fun k => harmonicF (2 ^ k)
  set e : ℕ → ℝ := fun k => B (k + 1) - B k * (1 + dyadH k)
  set C₃ := 2 * C / c
  have hC₃ : 0 ≤ C₃ := by positivity
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    (hC.and ((tendsto_add_atTop_nat 1).eventually hP)))
  have hterm : ∀ k, k₁ ≤ k →
      |e k| / dyadP (k + 1) ≤ C₃ * (13 / log k ^ 5 - 13 / log (k + 1) ^ 5) := by
    intro k hk
    obtain ⟨hk3, hek, -, hPk⟩ := hk₁ k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hlk : 0 < log k := by linarith [(log_succ_bounds hk3).1]
    push_cast at hPk
    calc |e k| / dyadP (k + 1) ≤ C / log k ^ 6 / (c * k / 2) :=
          div_le_div₀ (by positivity) hek (by positivity) (by nlinarith)
      _ = C₃ * (1 / (k * log k ^ 6)) := by simp only [C₃]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_mul_log_pow_six_le hk3) hC₃
  have hw : ∀ N, k₁ ≤ N → ∀ N', N ≤ N' →
      |B N' / dyadP N' - B N / dyadP N| ≤ 13 * C₃ / log N ^ 5 := by
    intro N hN N' hNN'
    rw [div_dyadP_eq hdyadH hdyadP (f := e) (fun k _ => by simp only [e]; ring) hNN',
      add_sub_cancel_left]
    have hsum := sum_Ico_le_sub (a := fun k => |e k| / dyadP (k + 1))
      (g := fun k : ℕ => -(13 * C₃ / log k ^ 5)) hNN' fun k hk _ => by
        have := hterm k (hN.trans hk)
        push_cast
        linarith [show C₃ * (13 / log k ^ 5 - 13 / log (k + 1) ^ 5) =
          13 * C₃ / log k ^ 5 - 13 * C₃ / log (k + 1) ^ 5 by ring]
    have hN'0 : 0 ≤ 13 * C₃ / log N' ^ 5 := by
      have := log_nonneg (Nat.one_le_cast.2 (show 1 ≤ N' by have := (hk₁ N hN).1; omega))
      positivity
    calc |∑ k ∈ Ico N N', e k / dyadP (k + 1)| ≤ ∑ k ∈ Ico N N', |e k| / dyadP (k + 1) := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
          rw [abs_div, abs_of_pos (dyadP_pos hdyadH hdyadP _)]
      _ ≤ 13 * C₃ / log N ^ 5 := by linarith
  have hρ : Tendsto (fun N : ℕ => 13 * C₃ / log N ^ 5) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_log_nat)
  obtain ⟨β, hβ⟩ := exists_abs_sub_le hρ hw
  set α := c * β / log 2
  set C₅ := V + 13 * C₃ * (c + EP) + |β| * EP + |α| * log 2
  have hdy : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 2 ^ N ≤ x → x < 2 ^ (N + 1) →
      |harmonicF x - α * log x| ≤ C₅ * N ^ 1 / log N ^ 5 := by
    filter_upwards [eventually_ge_atTop k₁, hP, eventually_log_pow_le_nat 6] with N hN hPN hlog6
    intro x hx hx'
    have hN3 := (hk₁ N hN).1
    have hlN := (log_succ_bounds hN3).1
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    set u := (N : ℝ) / log N ^ 5
    have hl5 : 1 ≤ log N ^ 5 := one_le_pow₀ hlN
    have hu : log N ≤ u := by
      rw [le_div_iff₀ (by positivity), ← pow_succ']
      exact hlog6
    have hu1 : 1 ≤ u := hlN.trans hu
    have hinv : 1 / log N ^ 5 ≤ u := ((div_le_one (by positivity)).2 hl5).trans hu1
    obtain ⟨hlx, hlx', -⟩ := dyad_log_bounds hN3 hx hx'.le
    have h1 := abs_harmonicF_sub_le hharmonicF hV hx hx'.le
    have h2 : |B N - c * β * N| ≤ (c * N + EP) * (13 * C₃ / log N ^ 5) + |β| * EP := by
      have hPpos := dyadP_pos hdyadH hdyadP N
      have e2 : B N - c * β * N = dyadP N * (B N / dyadP N - β) + β * (dyadP N - c * N) := by
        field_simp
        ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hPpos]
        exact mul_le_mul (by linarith [(abs_le.1 hPN.1).2]) (hβ N hN) (abs_nonneg _)
          (by positivity)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hPN.1 (abs_nonneg _)
    have h3 : |c * β * N - α * log x| ≤ |α| * log 2 := by
      rw [show c * β * N - α * log x = α * (N * log 2 - log x) by simp only [α]; field_simp,
        abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have e3 : (c * N + EP) * (13 * C₃ / log N ^ 5) =
        13 * C₃ * c * u + 13 * C₃ * EP * (1 / log N ^ 5) := by
      simp only [u]; ring
    have h4 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 13 * C₃ * EP)
    have h5 := le_mul_of_one_le_right hV0 hu1
    have h6 := le_mul_of_one_le_right (by positivity : 0 ≤ |β| * EP) hu1
    have h7 := le_mul_of_one_le_right (by positivity : 0 ≤ |α| * log 2) hu1
    have e4 : C₅ * N ^ 1 / log N ^ 5 = C₅ * u := by simp only [u]; ring
    rw [e4]
    calc |harmonicF x - α * log x|
        ≤ |harmonicF x - B N| + |B N - c * β * N| + |c * β * N - α * log x| := by
          have := abs_add_three (harmonicF x - B N) (B N - c * β * N) (c * β * N - α * log x)
          ring_nf at this ⊢
          linarith
      _ ≤ C₅ * u := by simp only [C₅]; nlinarith
  obtain ⟨K', hK'⟩ := exists_of_dyadic hdy
  obtain ⟨E, hE⟩ := exists_harmonicF_bounds hharmonicF hF_ge hF_le hmertens1
  have hK'' : ∀ᶠ x : ℝ in atTop,
      |harmonicF x - α * log x| ≤ K' * log x / log (log x) ^ 5 := by
    simpa only [pow_one] using hK'
  have hf (a : ℝ) : Tendsto (fun x => a / log x + K' / log (log x) ^ 5) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_log_atTop).add
      (tendsto_const_nhds.div_atTop (tendsto_log_log_pow 5 (by norm_num)))
  refine ⟨α, K', ?_, ?_, hK''⟩
  · have := ge_of_tendsto (hf (E / log 3)) (b := 1 / log 3 - α) ?_
    · linarith
    filter_upwards [hK'', eventually_ge_atTop (exp 1)] with x hx hx1
    have hlx : 1 ≤ log x := (le_log_iff_exp_le (by linarith [exp_pos 1])).2 hx1
    have hb := (hE x (by linarith [add_one_le_exp 1])).1
    have hx' := (abs_le.1 hx).2
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < log x)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), div_mul_eq_mul_div]
    have : (log x - E) / log 3 = log x / log 3 - E / log 3 := sub_div _ _ _
    rw [sub_mul, one_div_mul_eq_div]
    linarith
  · have := ge_of_tendsto (hf (E / log 2)) (b := α - 1 / log 2) ?_
    · linarith
    filter_upwards [hK'', eventually_ge_atTop (exp 1)] with x hx hx1
    have hlx : 1 ≤ log x := (le_log_iff_exp_le (by linarith [exp_pos 1])).2 hx1
    have hb := (hE x (by linarith [add_one_le_exp 1])).2
    have hx' := (abs_le.1 hx).1
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < log x)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), div_mul_eq_mul_div]
    have : (log x + E) / log 2 = log x / log 2 + E / log 2 := add_div _ _ _
    rw [sub_mul, one_div_mul_eq_div]
    linarith

/- ### 7. The Second Renewal -/

private lemma abs_harmonicFSq_sub_le {F : ℕ → ℕ} {harmonicFSq : ℝ → ℝ}
    (hharmonicFSq : ∀ x, harmonicFSq x =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    {V : ℝ}
    (hV : ∀ y t : ℝ, 1 ≤ y → y ≤ t → t ≤ 2 * y →
      ∑ q ∈ (Ioc ⌊y⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q ≤ V)
    {k : ℕ} {t : ℝ} (ht : 2 ^ k ≤ t) (ht' : t ≤ 2 ^ (k + 1)) :
    |harmonicFSq t - harmonicFSq (2 ^ k)| ≤ (k + 1) * V := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hsplit := sum_primesIoc_add (fun q => (F q : ℝ) ^ 2 / q) (one_le_pow₀ one_le_two) ht
  have hpos : 0 ≤ ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q :=
    sum_nonneg fun _ _ => by positivity
  rw [hharmonicFSq, hharmonicFSq, ← hsplit, add_sub_cancel_left, abs_of_nonneg hpos]
  calc ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q
      ≤ ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊t⌋₊).filter Nat.Prime, (k + 1) * ((F q : ℝ) / q) :=
        sum_le_sum fun q hq => by
          obtain ⟨hq, -, hqt⟩ := mem_primesIoc.1 hq
          have hlq : log q ≤ (k + 1) * log 2 := by
            rw [← Nat.cast_succ, ← log_pow]
            exact log_le_log (by exact_mod_cast hq.pos) (hqt.trans ht')
          have hF : (F q : ℝ) ≤ k + 1 :=
            (hF_le hq.ne_zero).trans ((div_le_iff₀ hl2).2 hlq)
          rw [sq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hF (by positivity)
    _ = (k + 1) * ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊t⌋₊).filter Nat.Prime, (F q : ℝ) / q :=
        (mul_sum _ _ _).symm
    _ ≤ (k + 1) * V :=
        mul_le_mul_of_nonneg_left (hV _ t (one_le_pow₀ one_le_two) ht
          (by rw [← pow_succ']; exact ht')) (by positivity)

private lemma exists_harmonicFSq_step {F : ℕ → ℕ}
    {harmonicFSq harmonicFPair primeFSq : ℝ → ℝ} {dyadH : ℕ → ℝ}
    (hharmonicFSq : ∀ x, harmonicFSq x =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q)
    (hprimeFSq : ∀ x, primeFSq x =
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2)
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {α K : ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
        (harmonicFSq t + harmonicFPair t)| ≤ K * t * log t / log (log t) ^ 6)
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |harmonicFSq (2 ^ (k + 1)) - harmonicFSq (2 ^ k) * (1 + dyadH k) -
        harmonicFPair (2 ^ k) * dyadH k| ≤ C * k / log k ^ 5 := by
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le hF_le hmertens1
  obtain ⟨K₀, hK₀, hπ⟩ := hcard_pi
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set a := α ^ 2 / 2
  have ha : 0 ≤ a := by positivity
  set W := 2 * V + 256 * |K| * log 2 ^ 2 + 3 * a * log 2 ^ 2
  refine ⟨512 * |K| * log 2 + 4 * K₀ * W / log 2, by positivity, ?_⟩
  filter_upwards [eventually_dyad h, eventually_dyad hD, eventually_ge_atTop 3,
    eventually_log_pow_le_nat 6] with k hk hDk hk3 hlog6
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hlogk := (log_succ_bounds hk3).1
  have hL0 : 0 < log k := by linarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2k' : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two k.le_succ
  set u := (k : ℝ) / log k ^ 5
  have hu : log k ≤ u := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hlog6
  have hu1 : 1 ≤ u := hlogk.trans hu
  have e : harmonicFSq (2 ^ (k + 1)) - harmonicFSq (2 ^ k) * (1 + dyadH k) -
        harmonicFPair (2 ^ k) * dyadH k =
      ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime,
        ((F q : ℝ) ^ 2 - (harmonicFSq (2 ^ k) + harmonicFPair (2 ^ k))) / q := by
    have hsplit : harmonicFSq (2 ^ (k + 1)) = harmonicFSq (2 ^ k) +
        ∑ q ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q := by
      rw [hharmonicFSq, hharmonicFSq]
      exact (sum_primesIoc_add _ h2k h2k').symm
    rw [hsplit, hdyadH, mul_add, mul_one, mul_sum, mul_sum, add_sub_add_left_eq_sub,
      ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  have hDb : ∀ s : ℝ, 2 ^ k ≤ s → s ≤ 2 ^ (k + 1) →
      |harmonicFPair s - a * log s ^ 2| ≤ 128 * |K| * log 2 ^ 2 * k * u := by
    intro s hs hs'
    obtain ⟨hls, hls', hT⟩ := dyad_log_bounds hk3 hs hs'
    have hk1 : ((k : ℝ) + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    calc _ ≤ K * log s ^ 2 / log (log s) ^ 5 := hDk s hs
      _ ≤ |K| * ((k + 1) * log 2) ^ 2 / (log k / 2) ^ 5 :=
          div_le_div₀ (by positivity) (mul_le_mul (le_abs_self K)
            (pow_le_pow_left₀ (le_trans (by positivity) hls) hls' 2) (sq_nonneg _)
            (abs_nonneg K))
            (by positivity) (pow_le_pow_left₀ (by positivity) hT 5)
      _ = 32 * |K| * log 2 ^ 2 * ((k + 1) ^ 2 / log k ^ 5) := by
          rw [div_pow]; field_simp; ring
      _ ≤ 32 * |K| * log 2 ^ 2 * (4 * k ^ 2 / log k ^ 5) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk1 (by positivity))
            (by positivity)
      _ = 128 * |K| * log 2 ^ 2 * k * u := by simp only [u]; ring
  have hkL : ((k : ℝ) + 1) / log k ^ 6 ≤ 2 * u :=
    calc ((k : ℝ) + 1) / log k ^ 6 ≤ 2 * k / log k ^ 6 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * k / log k ^ 5 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hlogk (by norm_num))
      _ = 2 * u := by simp only [u]; ring
  rw [e]
  refine (abs_sum_dyad_sub_le hK₀ hπ (g := fun q => (F q : ℝ) ^ 2)
    (Φ := fun t => harmonicFSq t + harmonicFPair t) (by omega)
    (ε := 256 * |K| * log 2 * u) (V := W * k * u) (fun t ht ht' => ?_)
    (fun t ht ht' => ?_)).trans ?_
  · obtain ⟨hlt, hlt', hT⟩ := dyad_log_bounds hk3 ht ht'
    rw [← hprimeFSq]
    calc _ ≤ K * t * log t / log (log t) ^ 6 := hk t ht
      _ ≤ |K| * 2 ^ (k + 1) * ((k + 1) * log 2) / (log k / 2) ^ 6 :=
          div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul (le_abs_self K) ht'
            (by linarith) (abs_nonneg K)) hlt' (le_trans (by positivity) hlt) (by positivity))
            (by positivity) (pow_le_pow_left₀ (by positivity) hT 6)
      _ = 2 ^ k * (128 * |K| * log 2) * (((k : ℝ) + 1) / log k ^ 6) := by
          rw [div_pow, pow_succ]; field_simp; ring
      _ ≤ 2 ^ k * (128 * |K| * log 2) * (2 * u) :=
          mul_le_mul_of_nonneg_left hkL (by positivity)
      _ = 2 ^ k * (256 * |K| * log 2 * u) := by ring
  · obtain ⟨hlt, hlt', -⟩ := dyad_log_bounds hk3 ht ht'
    have hC := abs_harmonicFSq_sub_le hharmonicFSq hF_le hV ht ht'
    have hD1 := hDb t ht ht'
    have hD2 := hDb (2 ^ k) le_rfl h2k'
    rw [log_pow] at hD2
    have hlt0 : 0 ≤ log t := le_trans (by positivity) hlt
    have hsq : a * log t ^ 2 - a * (k * log 2) ^ 2 ≤ 3 * a * log 2 ^ 2 * k := by
      have h1 := pow_le_pow_left₀ hlt0 hlt' 2
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (k : ℝ) + 1 ≤ 3 * k)
        (sq_nonneg (log 2))
      have : log t ^ 2 - (k * log 2) ^ 2 ≤ 3 * log 2 ^ 2 * k := by nlinarith
      calc a * log t ^ 2 - a * (k * log 2) ^ 2 = a * (log t ^ 2 - (k * log 2) ^ 2) := by ring
        _ ≤ a * (3 * log 2 ^ 2 * k) := mul_le_mul_of_nonneg_left this ha
        _ = 3 * a * log 2 ^ 2 * k := by ring
    have hsq0 : 0 ≤ a * log t ^ 2 - a * (k * log 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlt 2
      rw [← mul_sub]
      exact mul_nonneg ha (by linarith)
    have hCu : ((k : ℝ) + 1) * V ≤ 2 * V * k * u := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * k) hV0
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * V * k) hu1
      linarith
    have h3u : 3 * a * log 2 ^ 2 * k ≤ 3 * a * log 2 ^ 2 * k * u :=
      le_mul_of_one_le_right (by positivity) hu1
    show |harmonicFSq t + harmonicFPair t - (harmonicFSq (2 ^ k) + harmonicFPair (2 ^ k))| ≤
      W * k * u
    rw [show harmonicFSq t + harmonicFPair t - (harmonicFSq (2 ^ k) + harmonicFPair (2 ^ k)) =
      (harmonicFSq t - harmonicFSq (2 ^ k)) + ((harmonicFPair t - a * log t ^ 2) -
        (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2) +
          (a * log t ^ 2 - a * (k * log 2) ^ 2)) by ring]
    have t1 := abs_add_le (harmonicFSq t - harmonicFSq (2 ^ k))
      ((harmonicFPair t - a * log t ^ 2) - (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2) +
        (a * log t ^ 2 - a * (k * log 2) ^ 2))
    have t2 := abs_add_le ((harmonicFPair t - a * log t ^ 2) -
      (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2)) (a * log t ^ 2 - a * (k * log 2) ^ 2)
    have t3 := abs_sub (harmonicFPair t - a * log t ^ 2)
      (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2)
    rw [abs_of_nonneg hsq0] at t2
    simp only [W]
    linarith
  · have e2 : 4 * K₀ * (W * k * u) / (k * log 2) = 4 * K₀ * W / log 2 * u := by
      field_simp
    rw [e2, show (512 * |K| * log 2 + 4 * K₀ * W / log 2) * k / log k ^ 5 =
      (512 * |K| * log 2 + 4 * K₀ * W / log 2) * u by simp only [u]; ring]
    linarith

private lemma eventually_abs_harmonicFPair_sub_le {harmonicFPair : ℝ → ℝ} {α K : ℝ}
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∀ᶠ k : ℕ in atTop, |harmonicFPair (2 ^ k) - α ^ 2 / 2 * log 2 ^ 2 * k ^ 2| ≤
      32 * |K| * log 2 ^ 2 * (k ^ 2 / log k ^ 5) := by
  filter_upwards [eventually_dyad hD, eventually_ge_atTop 3] with k hk hk3
  obtain ⟨-, -, hT⟩ := dyad_log_bounds hk3 le_rfl (pow_le_pow_right₀ one_le_two k.le_succ)
  have hL0 : 0 < log k := by linarith [(log_succ_bounds hk3).1]
  have hl2k : log ((2 : ℝ) ^ k) = k * log 2 := log_pow _ _
  rw [show α ^ 2 / 2 * log 2 ^ 2 * k ^ 2 = α ^ 2 / 2 * log ((2 : ℝ) ^ k) ^ 2 by
    rw [hl2k]; ring]
  calc _ ≤ K * log ((2 : ℝ) ^ k) ^ 2 / log (log ((2 : ℝ) ^ k)) ^ 5 := hk _ le_rfl
    _ ≤ |K| * log ((2 : ℝ) ^ k) ^ 2 / (log k / 2) ^ 5 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_abs_self K)
          (sq_nonneg _)) (by positivity) (pow_le_pow_left₀ (by positivity) hT 5)
    _ = 32 * |K| * log 2 ^ 2 * (k ^ 2 / log k ^ 5) := by
        rw [hl2k, div_pow]; field_simp; ring

private lemma abs_renewal_term_le {dyadH dyadP : ℕ → ℝ}
    (hdyadH : ∀ k, dyadH k =
      ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p)
    (hdyadP : ∀ K, dyadP K = ∏ j ∈ range K, (1 + dyadH j))
    {a c EP ch C₂ K₃ D e : ℝ} {k : ℕ} (ha : 0 ≤ a) (hc : 0 < c)
    (hEP : 0 ≤ EP) (hch0 : 0 ≤ ch) (hC₂0 : 0 ≤ C₂) (hK₃ : 0 ≤ K₃) (hk : 1 ≤ k)
    (hL0 : 0 < log k) (hhk : dyadH k ≤ ch / k) (hek : |e| ≤ C₂ * k / log k ^ 5)
    (hDkk : |D - a * k ^ 2| ≤ K₃ * (k ^ 2 / log k ^ 5))
    (hPk : |dyadP (k + 1) - c * (k + 1)| ≤ EP) (hPk' : c * (k + 1) / 2 ≤ dyadP (k + 1)) :
    |(D * dyadH k + e) / dyadP (k + 1) - a / c * (k * dyadH k)| ≤
      (2 * ch * K₃ / c + 2 * C₂ / c) / log k ^ 5 + 2 * a * (c + EP) / c ^ 2 * dyadH k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hP0 := dyadP_pos hdyadH hdyadP (k + 1)
  have hPk'' : c * k / 2 ≤ dyadP (k + 1) := by nlinarith
  have hh0 := dyadH_nonneg hdyadH k
  have e1 : (D * dyadH k + e) / dyadP (k + 1) - a / c * (k * dyadH k) =
      dyadH k * ((D - a * k ^ 2) / dyadP (k + 1)) +
        a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1)) +
          e / dyadP (k + 1) := by
    field_simp
    ring
  have b1 : |dyadH k * ((D - a * k ^ 2) / dyadP (k + 1))| ≤ 2 * ch * K₃ / c / log k ^ 5 := by
    rw [abs_mul, abs_div, abs_of_nonneg hh0, abs_of_pos hP0]
    calc dyadH k * (|D - a * k ^ 2| / dyadP (k + 1))
        ≤ ch / k * (K₃ * (k ^ 2 / log k ^ 5) / (c * k / 2)) :=
          mul_le_mul hhk (div_le_div₀ (by positivity) hDkk (by positivity) hPk'')
            (by positivity) (by positivity)
      _ = 2 * ch * K₃ / c / log k ^ 5 := by field_simp
  have b2 : |a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1))| ≤
      2 * a * (c + EP) / c ^ 2 * dyadH k := by
    have hck : |c * k - dyadP (k + 1)| ≤ c + EP := by
      have := abs_le.1 hPk
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / c), abs_of_nonneg hh0,
      abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hk0]
    calc a / c * dyadH k * (k * |c * k - dyadP (k + 1)| / dyadP (k + 1))
        ≤ a / c * dyadH k * (k * (c + EP) / (c * k / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hck hk0.le) (by positivity) hPk'') (by positivity)
      _ = 2 * a * (c + EP) / c ^ 2 * dyadH k := by field_simp
  have b3 : |e / dyadP (k + 1)| ≤ 2 * C₂ / c / log k ^ 5 := by
    rw [abs_div, abs_of_pos hP0]
    calc |e| / dyadP (k + 1) ≤ C₂ * k / log k ^ 5 / (c * k / 2) :=
          div_le_div₀ (by positivity) hek (by positivity) hPk''
      _ = 2 * C₂ / c / log k ^ 5 := by field_simp
  rw [e1, add_div]
  have t1 := abs_add_le (dyadH k * ((D - a * k ^ 2) / dyadP (k + 1)) +
    a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1))) (e / dyadP (k + 1))
  have t2 := abs_add_le (dyadH k * ((D - a * k ^ 2) / dyadP (k + 1)))
    (a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1)))
  linarith

private lemma exists_harmonicFSq_dyad {F : ℕ → ℕ}
    {harmonicFSq harmonicFPair primeFSq : ℝ → ℝ}
    (hharmonicFSq : ∀ x, harmonicFSq x =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q)
    (hprimeFSq : ∀ x, primeFSq x =
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {α K : ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
        (harmonicFSq t + harmonicFPair t)| ≤ K * t * log t / log (log t) ^ 6)
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |harmonicFSq (2 ^ N) - α ^ 2 / 2 * log 2 ^ 2 * N ^ 2| ≤ C * (N * (N / log N ^ 5)) := by
  set dyadH : ℕ → ℝ := fun k =>
    ∑ p ∈ (Ioc ⌊(2 : ℝ) ^ k⌋₊ ⌊(2 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p
  set dyadP : ℕ → ℝ := fun K => ∏ j ∈ range K, (1 + dyadH j)
  have hdyadH : ∀ k, dyadH k = _ := fun _ => rfl
  have hdyadP : ∀ K, dyadP K = _ := fun _ => rfl
  obtain ⟨c, EP, hc, hEP, hP⟩ := exists_dyadP_sub hdyadH hdyadP hmertens2
  obtain ⟨ch, hch0, hch⟩ := exists_dyadH_le hdyadH hmertens2
  obtain ⟨Es, hEs0, hEs⟩ := exists_sum_dyadH_le hdyadH hmertens1 hmertens2
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_harmonicFSq_step hharmonicFSq hprimeFSq hdyadH hF_le hmertens1 hcard_pi h hD
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set a := α ^ 2 / 2 * log 2 ^ 2
  have ha : 0 ≤ a := by positivity
  set X : ℕ → ℝ := fun k => harmonicFSq (2 ^ k)
  set Dk : ℕ → ℝ := fun k => harmonicFPair (2 ^ k)
  set e : ℕ → ℝ := fun k => X (k + 1) - X k * (1 + dyadH k) - Dk k * dyadH k
  set K₃ := 32 * |K| * log 2 ^ 2
  have hDk : ∀ᶠ k : ℕ in atTop, |Dk k - a * k ^ 2| ≤ K₃ * (k ^ 2 / log k ^ 5) :=
    eventually_abs_harmonicFPair_sub_le hD
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    ((tendsto_log_nat.eventually_ge_atTop 160).and (hC₂.and (hDk.and
      ((tendsto_add_atTop_nat 1).eventually hP)))))
  set C₅ := 2 * ch * K₃ / c + 2 * C₂ / c
  set C₆ := 2 * a * (c + EP) / c ^ 2
  have hr : ∀ k, k₁ ≤ k →
      |(Dk k * dyadH k + e k) / dyadP (k + 1) - a / c * (k * dyadH k)| ≤
        C₅ / log k ^ 5 + C₆ * dyadH k := by
    intro k hk
    obtain ⟨hk3, hlk, hek, hDkk, hPk, hPk'⟩ := hk₁ k hk
    push_cast at hPk hPk'
    exact abs_renewal_term_le hdyadH hdyadP ha hc hEP hch0 hC₂0 (by positivity) (by omega)
      (by linarith) (hch k (by omega)) hek hDkk hPk hPk'
  set S₀ := ∑ k ∈ range k₁, k * dyadH k
  set R₀ := |X k₁ / dyadP k₁ - a / c * S₀|
  set C₇ := R₀ + a / c * (1 + Es) + 64 * C₅ + C₆ * (1 + Es)
  refine ⟨(c + EP) * C₇ + a / c * EP, ?_⟩
  filter_upwards [eventually_ge_atTop k₁, hP, eventually_log_pow_le_nat 6] with N hN hPN hlog6
  have hN3 := (hk₁ N hN).1
  have hlN := (log_succ_bounds hN3).1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
  set u := (N : ℝ) / log N ^ 5
  have hu : log N ≤ u := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hlog6
  have hu1 : 1 ≤ u := hlN.trans hu
  have hsum5 : ∑ k ∈ Ico k₁ N, 1 / log k ^ 5 ≤ 64 * u := by
    have := sum_Ico_le_sub (a := fun k => 1 / log k ^ 5) (g := fun k : ℕ => 64 * k / log k ^ 5)
      hN fun k hk _ => by
        obtain ⟨hk3, hlk, -⟩ := hk₁ k hk
        push_cast
        exact one_div_log_pow_five_le hk3 hlk
    have h0 : 0 ≤ 64 * (k₁ : ℝ) / log k₁ ^ 5 := by
      have := (log_succ_bounds (hk₁ k₁ le_rfl).1).1
      positivity
    have e2 : 64 * (N : ℝ) / log N ^ 5 = 64 * u := by simp only [u]; ring
    linarith
  have hsumh : ∑ k ∈ Ico k₁ N, dyadH k ≤ log N + Es := by
    have := sum_range_add_sum_Ico dyadH hN
    have := sum_nonneg fun k (_ : k ∈ range k₁) => dyadH_nonneg hdyadH k
    linarith [(hEs N (by omega)).1]
  have hmain : |X N / dyadP N - a / c * N| ≤ C₇ * u := by
    rw [div_dyadP_eq hdyadH hdyadP (f := fun k => Dk k * dyadH k + e k)
      (fun k _ => by simp only [e]; ring) hN]
    have e2 : X k₁ / dyadP k₁ + ∑ k ∈ Ico k₁ N, (Dk k * dyadH k + e k) / dyadP (k + 1) -
        a / c * N = (X k₁ / dyadP k₁ - a / c * S₀) +
          a / c * (∑ k ∈ range N, k * dyadH k - N) +
            ∑ k ∈ Ico k₁ N, ((Dk k * dyadH k + e k) / dyadP (k + 1) -
              a / c * (k * dyadH k)) := by
      have hS : ∑ k ∈ Ico k₁ N, (k : ℝ) * dyadH k = ∑ k ∈ range N, k * dyadH k - S₀ :=
        sum_Ico_eq_sub _ hN
      rw [sum_sub_distrib, ← mul_sum, hS]
      ring
    rw [e2]
    have hR := abs_sum_le_sum_abs (fun k => (Dk k * dyadH k + e k) / dyadP (k + 1) -
      a / c * (k * dyadH k)) (Ico k₁ N)
    have hR' := sum_le_sum fun k (hk : k ∈ Ico k₁ N) => hr k (mem_Ico.1 hk).1
    have e5 : ∑ k ∈ Ico k₁ N, C₅ / log k ^ 5 = C₅ * ∑ k ∈ Ico k₁ N, 1 / log k ^ 5 := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_add_distrib, e5, ← mul_sum] at hR'
    have h5 := mul_le_mul_of_nonneg_left hsum5 (by positivity : 0 ≤ C₅)
    have h6 := mul_le_mul_of_nonneg_left hsumh (by positivity : 0 ≤ C₆)
    have hK := hEs N (by omega)
    have h7 : |a / c * (∑ k ∈ range N, k * dyadH k - N)| ≤ a / c * (log N + Es) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hK.2 (by positivity)
    have t1 := abs_add_le (X k₁ / dyadP k₁ - a / c * S₀ +
      a / c * (∑ k ∈ range N, k * dyadH k - N))
      (∑ k ∈ Ico k₁ N, ((Dk k * dyadH k + e k) / dyadP (k + 1) - a / c * (k * dyadH k)))
    have t2 := abs_add_le (X k₁ / dyadP k₁ - a / c * S₀)
      (a / c * (∑ k ∈ range N, k * dyadH k - N))
    have h8 : a / c * (log N + Es) ≤ a / c * (1 + Es) * u := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a / c)
      have := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ a / c * Es)
      linarith
    have h9 : C₆ * (log N + Es) ≤ C₆ * (1 + Es) * u := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C₆)
      have := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ C₆ * Es)
      linarith
    have h10 : R₀ ≤ R₀ * u := le_mul_of_one_le_right (abs_nonneg _) hu1
    simp only [C₇]
    linarith
  have hPpos := dyadP_pos hdyadH hdyadP N
  have e3 : X N - a * N ^ 2 = dyadP N * (X N / dyadP N - a / c * N) +
      a / c * N * (dyadP N - c * N) := by
    field_simp
    ring
  show |X N - a * N ^ 2| ≤ _
  rw [e3]
  have t1 := abs_add_le (dyadP N * (X N / dyadP N - a / c * N)) (a / c * N * (dyadP N - c * N))
  have hC₇ : 0 ≤ C₇ * u := (abs_nonneg _).trans hmain
  have b1 : |dyadP N * (X N / dyadP N - a / c * N)| ≤ (c + EP) * C₇ * (N * u) := by
    rw [abs_mul, abs_of_pos hPpos]
    have hPN' : dyadP N ≤ (c + EP) * N := by
      have := le_mul_of_one_le_right hEP hN1
      linarith [(abs_le.1 hPN.1).2]
    calc dyadP N * |X N / dyadP N - a / c * N| ≤ ((c + EP) * N) * (C₇ * u) :=
          mul_le_mul hPN' hmain (abs_nonneg _) (by positivity)
      _ = (c + EP) * C₇ * (N * u) := by ring
  have b2 : |a / c * N * (dyadP N - c * N)| ≤ a / c * EP * (N * u) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc a / c * N * |dyadP N - c * N| ≤ a / c * N * EP :=
          mul_le_mul_of_nonneg_left hPN.1 (by positivity)
      _ ≤ a / c * N * EP * u := le_mul_of_one_le_right (by positivity) hu1
      _ = a / c * EP * (N * u) := by ring
  linarith

private lemma second_renewal {F : ℕ → ℕ}
    {harmonicFSq harmonicFPair primeFSq : ℝ → ℝ}
    (hharmonicFSq : ∀ x, harmonicFSq x =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q)
    (hprimeFSq : ∀ x, primeFSq x =
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2)
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    {α K : ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
        (harmonicFSq t + harmonicFPair t)| ≤ K * t * log t / log (log t) ^ 6)
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∃ K' : ℝ, ∀ᶠ x : ℝ in atTop,
      |harmonicFSq x - α ^ 2 / 2 * log x ^ 2| ≤ K' * log x ^ 2 / log (log x) ^ 5 := by
  obtain ⟨C, hC⟩ :=
    exists_harmonicFSq_dyad hharmonicFSq hprimeFSq hF_le hmertens1 hmertens2 hcard_pi h hD
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le hF_le hmertens1
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set a := α ^ 2 / 2 * log 2 ^ 2
  have ha : 0 ≤ a := by positivity
  refine exists_of_dyadic (C := C + 2 * V + 3 * a) ?_
  filter_upwards [hC, eventually_ge_atTop 3, eventually_log_pow_le_nat 6] with N hN hN3 hlog6
  intro x hx hx'
  have hlN := (log_succ_bounds hN3).1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  set u := (N : ℝ) / log N ^ 5
  have hu : log N ≤ u := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hlog6
  have hu1 : 1 ≤ u := hlN.trans hu
  obtain ⟨hlx, hlx', -⟩ := dyad_log_bounds hN3 hx hx'.le
  have h1 := abs_harmonicFSq_sub_le hharmonicFSq hF_le hV hx hx'.le
  have h3 : |a * N ^ 2 - α ^ 2 / 2 * log x ^ 2| ≤ 3 * a * N := by
    have hlx0 : 0 ≤ N * log 2 := by positivity
    have hsq := pow_le_pow_left₀ hlx0 hlx 2
    have hsq' := pow_le_pow_left₀ (hlx0.trans hlx) hlx' 2
    have e1 : a * N ^ 2 - α ^ 2 / 2 * log x ^ 2 =
        -(α ^ 2 / 2 * (log x ^ 2 - (N * log 2) ^ 2)) := by simp only [a]; ring
    rw [e1, abs_neg, abs_of_nonneg (by have := sq_nonneg α; nlinarith)]
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (N : ℝ) + 1 ≤ 3 * N)
      (sq_nonneg (log 2))
    calc α ^ 2 / 2 * (log x ^ 2 - (N * log 2) ^ 2) ≤
          α ^ 2 / 2 * (((N + 1) * log 2) ^ 2 - (N * log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = α ^ 2 / 2 * ((2 * N + 1) * log 2 ^ 2) := by ring
      _ ≤ α ^ 2 / 2 * (3 * N * log 2 ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * a * N := by simp only [a]; ring
  have t1 := abs_add_three (harmonicFSq x - harmonicFSq (2 ^ N))
    (harmonicFSq (2 ^ N) - a * N ^ 2) (a * N ^ 2 - α ^ 2 / 2 * log x ^ 2)
  have h4 : ((N : ℝ) + 1) * V ≤ 2 * V * (N * u) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) + 1 ≤ 2 * N) hV0
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * V * N) hu1
    nlinarith
  have h5 : 3 * a * N ≤ 3 * a * (N * u) := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 3 * a * N) hu1
    linarith
  rw [show (C + 2 * V + 3 * a) * N ^ 2 / log N ^ 5 =
    C * (N * u) + 2 * V * (N * u) + 3 * a * (N * u) by simp only [u]; ring]
  have e4 : harmonicFSq x - α ^ 2 / 2 * log x ^ 2 = harmonicFSq x - harmonicFSq (2 ^ N) +
      (harmonicFSq (2 ^ N) - a * N ^ 2) + (a * N ^ 2 - α ^ 2 / 2 * log x ^ 2) := by ring
  rw [e4]
  linarith

/- ### 8. Harmonic Moments & Variance Assembly (`FinalAssembly`) -/

private lemma variance_F_assembly {F : ℕ → ℕ}
    {harmonicF harmonicFSq harmonicFPair primeF primeFSq : ℝ → ℝ}
    (hharmonicF : ∀ x, harmonicF x = ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) / q)
    (hharmonicFSq : ∀ x, harmonicFSq x =
      ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q)
    (hprimeF : ∀ x, primeF x = ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ))
    (hprimeFSq : ∀ x, primeFSq x =
      ∑ p ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2)
    (hF_ge : ∀ {n : ℕ}, n ≠ 0 → log n / log 3 ≤ (F n : ℝ))
    (hF_le : ∀ {n : ℕ}, n ≠ 0 → (F n : ℝ) ≤ log n / log 2)
    (hmertens1 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, log p / p - log (z / y)| ≤ E)
    (hmertens2 : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p - log (log z / log y)| ≤ E / log y)
    (hcard_pi : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x : ℝ, 2 ≤ x →
      (((Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ K₀ * x / log x)
    (hint1 : ∃ K₁ : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) - x * harmonicF x| ≤ K₁ * x)
    (hint2 : ∃ K₂ : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 - x * (harmonicFSq x + harmonicFPair x)| ≤
        K₂ * x * log x)
    (hcum : ∃ K₁ : ℝ, ∀ᶠ t : ℝ in atTop,
      |primeF t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card * harmonicF t| ≤
        K₁ * t / log (log t) ^ 6 ∧
      |primeFSq t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
        (harmonicFSq t + harmonicFPair t)| ≤ K₁ * t * log t / log (log t) ^ 6)
    (hcross : ∀ {α K₂ : ℝ},
      (∀ᶠ x : ℝ in atTop, |harmonicF x - α * log x| ≤ K₂ * log x / log (log x) ^ 5) →
      ∃ K₃ : ℝ, ∀ᶠ x : ℝ in atTop,
        |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K₃ * log x ^ 2 / log (log x) ^ 5) :
    ∃ α K : ℝ, 1 / log 3 ≤ α ∧ α ≤ 1 / log 2 ∧ ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((F n : ℝ) - α * log x) ^ 2 ≤
        K * (x * log x ^ 2 / log (log x) ^ 5 + x * log x) := by
  obtain ⟨K₁_cum, h₁⟩ := hcum
  obtain ⟨α, K₂_ren, hα₃, hα₂, hB⟩ :=
    first_renewal hharmonicF hprimeF hF_ge hF_le hmertens1 hmertens2 hcard_pi
      (h₁.mono fun t ht => ht.1)
  obtain ⟨K₃, hD⟩ := hcross hB
  have hT_tendsto : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hT := hT_tendsto.eventually_ge_atTop 0
  have h₁' : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - ((Ioc ⌊(1 : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime).card *
        (harmonicFSq t + harmonicFPair t)| ≤
        max K₁_cum K₃ * t * log t / log (log t) ^ 6 := by
    filter_upwards [h₁, eventually_ge_atTop 1] with t ht ht₁
    have : 0 ≤ t * log t := mul_nonneg (by linarith) (log_nonneg ht₁)
    refine ht.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hD' : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤
        max K₁_cum K₃ * log x ^ 2 / log (log x) ^ 5 := by
    filter_upwards [hD, hT] with x hx hTx
    exact hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (pow_nonneg hTx 5))
  obtain ⟨K₄, hC⟩ :=
    second_renewal hharmonicFSq hprimeFSq hF_le hmertens1 hmertens2 hcard_pi h₁' hD'
  set K := max K₂_ren (K₄ + max K₁_cum K₃)
  have hBC : ∀ᶠ x : ℝ in atTop,
      |harmonicF x - α * log x| ≤ K * log x / log (log x) ^ 5 ∧
        |harmonicFSq x + harmonicFPair x - α ^ 2 * log x ^ 2| ≤
          K * log x ^ 2 / log (log x) ^ 5 := by
    filter_upwards [hB, hC, hD', hT, eventually_ge_atTop 1] with x hBx hCx hDx hTx hx₁
    have hL := log_nonneg hx₁
    refine ⟨hBx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (pow_nonneg hTx 5)), ?_⟩
    calc |harmonicFSq x + harmonicFPair x - α ^ 2 * log x ^ 2|
        = |(harmonicFSq x - α ^ 2 / 2 * log x ^ 2) +
            (harmonicFPair x - α ^ 2 / 2 * log x ^ 2)| := by ring_nf
      _ ≤ K₄ * log x ^ 2 / log (log x) ^ 5 +
            max K₁_cum K₃ * log x ^ 2 / log (log x) ^ 5 :=
          (abs_add_le _ _).trans (add_le_add hCx hDx)
      _ = (K₄ + max K₁_cum K₃) * log x ^ 2 / log (log x) ^ 5 := by ring
      _ ≤ K * log x ^ 2 / log (log x) ^ 5 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (pow_nonneg hTx 5)
  obtain ⟨K₁, hK₁⟩ := hint1
  obtain ⟨K₂, hK₂⟩ := hint2
  refine ⟨α, 5 * |K| + |K₂| + 4 * |K₁|, hα₃, hα₂, ?_⟩
  filter_upwards [hBC, hT, eventually_ge_atTop 2] with x ⟨hBx, hCD⟩ hTx hx
  set L := log x
  set T := log L
  set N := ⌊x⌋₊
  have hL : 0 ≤ L := log_nonneg (by linarith)
  have hT5 : 0 ≤ T ^ 5 := pow_nonneg hTx 5
  have hα₀ : 0 ≤ α := le_trans (by positivity) hα₃
  have hα : α ≤ 2 := by
    refine hα₂.trans ?_
    rw [div_le_iff₀ (log_pos one_lt_two)]
    linarith [log_two_gt_d9]
  have hN₁ : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hid : ∑ n ∈ Icc 1 N, ((F n : ℝ) - α * L) ^ 2 =
      ∑ n ∈ Icc 1 N, (F n : ℝ) ^ 2 - 2 * (α * L) * ∑ n ∈ Icc 1 N, (F n : ℝ) +
        (α * L) ^ 2 * N := by
    rw [sum_congr rfl fun n _ => show ((F n : ℝ) - α * L) ^ 2 =
        (F n : ℝ) ^ 2 - 2 * (α * L) * F n + (α * L) ^ 2 by ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    ring
  rw [hid]
  set S₁ := ∑ n ∈ Icc 1 N, (F n : ℝ)
  set S₂ := ∑ n ∈ Icc 1 N, (F n : ℝ) ^ 2
  set δ₁ := harmonicF x - α * L
  set δ₂ := harmonicFSq x + harmonicFPair x - α ^ 2 * L ^ 2
  have he₁ := abs_le.mp (hK₁ x hx)
  have he₂ := abs_le.mp (hK₂ x hx)
  have hδ₁ := abs_le.mp hBx
  have hδ₂ := abs_le.mp hCD
  have hexp : S₂ - 2 * (α * L) * S₁ + (α * L) ^ 2 * N =
      x * δ₂ - 2 * α * L * x * δ₁ + (S₂ - x * (harmonicFSq x + harmonicFPair x)) -
        2 * α * L * (S₁ - x * harmonicF x) - (α * L) ^ 2 * (x - N) := by
    ring
  rw [hexp]
  have hx₀ : 0 ≤ x := by linarith
  have h₁'' : x * δ₂ ≤ |K| * (x * L ^ 2 / T ^ 5) := by
    have : δ₂ ≤ |K| * (L ^ 2 / T ^ 5) := by
      refine hδ₂.2.trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg (sq_nonneg _) hT5)
    calc x * δ₂ ≤ x * (|K| * (L ^ 2 / T ^ 5)) := mul_le_mul_of_nonneg_left this hx₀
      _ = |K| * (x * L ^ 2 / T ^ 5) := by ring
  have h₂'' : -(2 * α * L * x * δ₁) ≤ 4 * |K| * (x * L ^ 2 / T ^ 5) := by
    have : -δ₁ ≤ |K| * (L / T ^ 5) := by
      have := hδ₁.1
      have : K * L / T ^ 5 ≤ |K| * (L / T ^ 5) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg hL hT5)
      linarith
    have h2αLx : 0 ≤ 2 * α * L * x := by positivity
    calc -(2 * α * L * x * δ₁) = 2 * α * L * x * -δ₁ := by ring
      _ ≤ 2 * α * L * x * (|K| * (L / T ^ 5)) := mul_le_mul_of_nonneg_left this h2αLx
      _ ≤ 2 * 2 * L * x * (|K| * (L / T ^ 5)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (div_nonneg hL hT5))
          nlinarith [mul_le_mul_of_nonneg_right hα (mul_nonneg hL hx₀)]
      _ = 4 * |K| * (x * L ^ 2 / T ^ 5) := by ring
  have h₃ : S₂ - x * (harmonicFSq x + harmonicFPair x) ≤ |K₂| * (x * L) := by
    refine he₂.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hx₀ hL)
  have h₄ : -(2 * α * L * (S₁ - x * harmonicF x)) ≤ 4 * |K₁| * (x * L) := by
    have : -(S₁ - x * harmonicF x) ≤ |K₁| * x := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self K₁) hx₀]
    calc -(2 * α * L * (S₁ - x * harmonicF x)) = 2 * α * L * -(S₁ - x * harmonicF x) := by ring
      _ ≤ 2 * α * L * (|K₁| * x) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 2 * 2 * L * (|K₁| * x) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) hx₀)
          nlinarith
      _ = 4 * |K₁| * (x * L) := by ring
  have h₅ : 0 ≤ (α * L) ^ 2 * (x - N) := mul_nonneg (sq_nonneg _) (by linarith)
  have ha : 0 ≤ x * L ^ 2 / T ^ 5 := div_nonneg (mul_nonneg hx₀ (sq_nonneg _)) hT5
  have hb : 0 ≤ x * L := mul_nonneg hx₀ hL
  nlinarith [mul_nonneg (abs_nonneg K) hb, mul_nonneg (abs_nonneg K₂) ha,
    mul_nonneg (abs_nonneg K₁) ha]

end Proofs

theorem main : H1 → H2 → OMA.R_Erdos408_erdos_408_parts_ii_R1.H2 := by
  rintro ⟨K₁, hH1⟩ ⟨K₂, hH2⟩
  change let F := fun n : ℕ =>
      ∑ p ∈ n.primeFactors, n.factorization p * (if p = 2 then 1 else f p - 1)
    ∃ α K : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((F n : ℝ) - α * Real.log x) ^ 2 ≤
        K * (x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 + x * Real.log x)
  intro F
  obtain ⟨hF1, hF_mul, hF_fac, hF_ge, hF_le⟩ := additive_height_props
  have hdy : ∀ᶠ y : ℝ in atTop,
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime, (F p : ℝ) -
          ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card *
            (∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) / q)| ≤
        max K₁ K₂ * ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card *
          Real.log y / Real.log (Real.log y) ^ 6 ∧
      |∑ p ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime, (F p : ℝ) ^ 2 -
          ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card *
            ((∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (F q : ℝ) ^ 2 / q) +
              ∑ q ∈ (Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime,
                ∑ r ∈ ((Ioc ⌊(1 : ℝ)⌋₊ ⌊y / q⌋₊).filter Nat.Prime).filter (fun r => r ≠ q),
                  (F q : ℝ) * F r / (q * r))| ≤
        max K₁ K₂ * ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card *
          Real.log y ^ 2 / Real.log (Real.log y) ^ 6 := by
    rw [Nat.floor_one]
    filter_upwards [hH1, hH2, eventually_ge_atTop 1] with y hy1 hy2 hy
    have hly : 0 ≤ Real.log y := Real.log_nonneg hy
    refine ⟨hy1.trans ?_, hy2.trans ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hly)
        (by positivity)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (sq_nonneg _))
        (by positivity)
  exact variance_F_assembly
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hF_ge hF_le mertens_first mertens_second card_primesIoc_le
    (integer_first_moment hF1 hF_mul hF_fac hF_le fun hx => sum_log_primesIoc_le hx)
    (integer_second_moment hF1 hF_mul hF_fac hF_le (fun hx => sum_log_primesIoc_le hx)
      mertens_first)
    (cumulative_moments hF_le mertens_first card_primesIoc_le hdy)
    (fun hB => cross_term hF_le mertens_first hB)

end OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R2
