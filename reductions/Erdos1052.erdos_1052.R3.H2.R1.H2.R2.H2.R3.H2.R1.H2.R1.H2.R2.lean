import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2
-- Credit: @rudygt

/-!
# Erdős 1052: Subbarao-Warren bounded-v2 finiteness and 3-divisibility split

This reduction eliminates the odd-part bound `n / 2 ^ v_2(n) ≤ B` in favor of bounding `v_2(n)`
alone, and splits into the `3 ∣ n` and `3 ∤ n` branches with all forced modular and parity
constraints discharged:

1. **Unitary Euler product & lower bound on `v_2(n)`**: `2 ∣ n`, `(n.primeFactors.erase 2).card ≤
   n.factorization 2 + 1`, and hence `8 ≤ padicValNat 2 n` whenever `10 ≤ n.primeFactors.card`.
2. **Subbarao-Warren bounded-`v_2` finiteness**: for every `A : ℕ`, any unitary perfect `n` with
   `padicValNat 2 n ≤ A` has odd part `n / 2 ^ padicValNat 2 n` bounded by a constant `B`
   depending only on `A`.
3. **The `3 ∤ n` structural theorem**: if `3 ∤ n` and `10 ≤ n.primeFactors.card`, then every
   prime-power component satisfies `p ^ v_p(n) ≡ 1 [MOD 3]`, forcing `n.primeFactors.card` to be
   odd (hence `≥ 11`), `2 ∣ padicValNat 2 n`, and `10 ≤ padicValNat 2 n`.
-/

namespace SubbaraoWarrenReduction

open Finset

lemma upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

lemma upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

lemma upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

lemma upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

lemma upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

lemma upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

lemma upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

lemma upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring

lemma odd_card_le_fact2_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hdvd_each : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp_mod : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp_prime).resolve_left hp_ne2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp_mod, one_pow]
    decide
  have hprod_dvd :
      2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    simpa only [Finset.prod_const] using Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
  have hsub_dvd :
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have h2n : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← upy_formula n hn]
    exact hprod_dvd.trans hsub_dvd
  have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by have := hn.2; omega)).mp h2n
  have hfact : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    omega
  omega

lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  by_contra h2
  have hz : n.factorization 2 = 0 := by
    rw [← Nat.support_factorization] at h2
    exact Finsupp.notMem_support_iff.mp h2
  have her : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2
  have hcard : n.primeFactors.card ≤ 1 := by
    have := odd_card_le_fact2_add_one hn
    rw [her, hz] at this
    exact this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
  · have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    have hn1 : n = 1 := by
      have := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
      rw [hpf, Finset.prod_empty] at this
      exact this.symm
    have heq := upy_formula n hn
    rw [hn1, Nat.primeFactors_one, Finset.prod_empty] at heq
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
      (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    rw [hp, Finset.prod_singleton] at hprod
    have heq := upy_formula n hn
    rw [hp, Finset.prod_singleton, hprod] at heq
    have hn1 : n = 1 := by omega
    rw [hn1, Nat.primeFactors_one] at hp
    exact absurd hp (by simp)

lemma eight_le_v2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : 10 ≤ n.primeFactors.card) :
    8 ≤ padicValNat 2 n := by
  have h2mem := two_mem_primeFactors hn
  have hodd := odd_card_le_fact2_add_one hn
  rw [Finset.card_erase_of_mem h2mem] at hodd
  rw [← Nat.factorization_def n Nat.prime_two]
  omega

lemma pow_succ_add_one_le : ∀ (m q : ℕ), 1 ≤ q →
    (q + 1) ^ (m + 1) ≤ q ^ (m + 1) + (2 ^ (m + 1) - 1) * q ^ m
  | 0, q, _ => by simp
  | m + 1, q, hq => by
    have ih := pow_succ_add_one_le m q hq
    have h2pow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hz : 2 ^ (m + 2) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 := by
      rw [pow_succ]
      omega
    have hqpow : q ^ m ≤ q ^ (m + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hq
    have hmul : (q + 1) ^ (m + 2) ≤ (q ^ (m + 1) + (2 ^ (m + 1) - 1) * q ^ m) * (q + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right (q + 1) ih
    have hexpand :
        (q ^ (m + 1) + (2 ^ (m + 1) - 1) * q ^ m) * (q + 1) =
          q ^ (m + 2) + ((2 ^ (m + 1) - 1) + 1) * q ^ (m + 1) + (2 ^ (m + 1) - 1) * q ^ m := by
      rw [pow_succ q (m + 1)]
      ring
    have hstep : (2 ^ (m + 1) - 1) * q ^ m ≤ (2 ^ (m + 1) - 1) * q ^ (m + 1) :=
      Nat.mul_le_mul_left _ hqpow
    rw [hz]
    calc
      (q + 1) ^ (m + 2) ≤ q ^ (m + 2) + ((2 ^ (m + 1) - 1) + 1) * q ^ (m + 1) + (2 ^ (m + 1) - 1) * q ^ m := by
        linarith
      _ ≤ q ^ (m + 2) + ((2 ^ (m + 1) - 1) + 1) * q ^ (m + 1) + (2 ^ (m + 1) - 1) * q ^ (m + 1) := by
        linarith
      _ = q ^ (m + 2) + (2 * (2 ^ (m + 1) - 1) + 1) * q ^ (m + 1) := by
        ring

lemma min_bound_of_prod_eq {S : Finset ℕ} (hS : S.Nonempty) (h2 : ∀ q ∈ S, 2 ≤ q)
    {u v : ℕ} (hv : 0 < v) (heq : v * ∏ q ∈ S, (q + 1) = u * ∏ q ∈ S, q) :
    S.min' hS ≤ v * (2 ^ S.card - 1) := by
  let q0 := S.min' hS
  have hq0_mem : q0 ∈ S := S.min'_mem hS
  have hq0_ge2 : 2 ≤ q0 := h2 q0 hq0_mem
  have hprod_pos : 0 < ∏ q ∈ S, q :=
    Finset.prod_pos fun q hq => by have := h2 q hq; omega
  have hlt_prod : ∏ q ∈ S, q < ∏ q ∈ S, (q + 1) := by
    rw [← Finset.mul_prod_erase S (fun q => q) hq0_mem,
      ← Finset.mul_prod_erase S (fun q => q + 1) hq0_mem]
    have hle_tail : ∏ q ∈ S.erase q0, q ≤ ∏ q ∈ S.erase q0, (q + 1) :=
      Finset.prod_le_prod' fun q _ => Nat.le_succ q
    have hpos_tail : 0 < ∏ q ∈ S.erase q0, q :=
      Finset.prod_pos fun q hq => by have := h2 q (Finset.mem_of_mem_erase hq); omega
    nlinarith
  have hv_lt_u : v + 1 ≤ u := by
    have : v * ∏ q ∈ S, q < u * ∏ q ∈ S, q := by
      calc
        v * ∏ q ∈ S, q < v * ∏ q ∈ S, (q + 1) := Nat.mul_lt_mul_of_pos_left hlt_prod hv
        _ = u * ∏ q ∈ S, q := heq
    have hvu : v < u := (Nat.mul_lt_mul_right hprod_pos).mp this
    omega
  have hcross_each : ∀ q ∈ S, (q + 1) * q0 ≤ q * (q0 + 1) := by
    intro q hq
    have hq_ge : q0 ≤ q := S.min'_le q hq
    nlinarith
  have hcross_prod :
      (∏ q ∈ S, (q + 1)) * q0 ^ S.card ≤ (∏ q ∈ S, q) * (q0 + 1) ^ S.card := by
    have hprod := Finset.prod_le_prod' hcross_each
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hprod
  have hvu_pow : u * q0 ^ S.card ≤ v * (q0 + 1) ^ S.card := by
    have hmul := Nat.mul_le_mul_left v hcross_prod
    have hrewrite :
        (∏ q ∈ S, q) * (u * q0 ^ S.card) ≤ (∏ q ∈ S, q) * (v * (q0 + 1) ^ S.card) := by
      calc
        (∏ q ∈ S, q) * (u * q0 ^ S.card) = (u * ∏ q ∈ S, q) * q0 ^ S.card := by ring
        _ = (v * ∏ q ∈ S, (q + 1)) * q0 ^ S.card := by rw [heq]
        _ = v * ((∏ q ∈ S, (q + 1)) * q0 ^ S.card) := by ring
        _ ≤ v * ((∏ q ∈ S, q) * (q0 + 1) ^ S.card) := hmul
        _ = (∏ q ∈ S, q) * (v * (q0 + 1) ^ S.card) := by ring
    exact Nat.le_of_mul_le_mul_left hrewrite hprod_pos
  have hv1_pow : (v + 1) * q0 ^ S.card ≤ v * (q0 + 1) ^ S.card := by
    calc
      (v + 1) * q0 ^ S.card ≤ u * q0 ^ S.card := Nat.mul_le_mul_right _ hv_lt_u
      _ ≤ v * (q0 + 1) ^ S.card := hvu_pow
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hS.card_pos.ne'
  have hpow_le := pow_succ_add_one_le m q0 (by omega)
  have hqm_pos : 0 < q0 ^ m := pow_pos (by omega) m
  rw [hm, Nat.succ_eq_add_one] at hv1_pow ⊢
  have hineq :
      v * q0 ^ (m + 1) + q0 ^ m * q0 ≤ v * q0 ^ (m + 1) + q0 ^ m * (v * (2 ^ (m + 1) - 1)) := by
    calc
      v * q0 ^ (m + 1) + q0 ^ m * q0 = v * q0 ^ (m + 1) + q0 ^ (m + 1) := by
        rw [pow_succ]
      _ = (v + 1) * q0 ^ (m + 1) := by ring
      _ ≤ v * (q0 + 1) ^ (m + 1) := hv1_pow
      _ ≤ v * (q0 ^ (m + 1) + (2 ^ (m + 1) - 1) * q0 ^ m) := Nat.mul_le_mul_left v hpow_le
      _ = v * q0 ^ (m + 1) + q0 ^ m * (v * (2 ^ (m + 1) - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hineq) hqm_pos

lemma exists_prod_bound_eq : ∀ k : ℕ, ∀ V : ℕ, 0 < V →
    ∃ B : ℕ, ∀ (S : Finset ℕ) (u v : ℕ), S.card = k → (∀ q ∈ S, 2 ≤ q) →
      0 < v → v ≤ V → v * ∏ q ∈ S, (q + 1) = u * ∏ q ∈ S, q → ∏ q ∈ S, q ≤ B
  | 0, V, _ => by
    refine ⟨1, fun S u v hcard _ _ _ _ => ?_⟩
    rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty]
  | k + 1, V, hV => by
    let Qmax := V * (2 ^ (k + 1) - 1)
    let V' := V * (Qmax + 1)
    have hV' : 0 < V' := Nat.mul_pos hV (Nat.succ_pos _)
    obtain ⟨B', hB'⟩ := exists_prod_bound_eq k V' hV'
    refine ⟨Qmax * B', fun S u v hcard h2 hv hvV heq => ?_⟩
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let q0 := S.min' hS
    have hq0_mem : q0 ∈ S := S.min'_mem hS
    have hq0_le : q0 ≤ Qmax := by
      have hm := min_bound_of_prod_eq hS h2 hv heq
      rw [hcard] at hm
      exact hm.trans (Nat.mul_le_mul_right _ hvV)
    let S' := S.erase q0
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hq0_mem, hcard]
      omega
    have h2' : ∀ q ∈ S', 2 ≤ q := fun q hq => h2 q (Finset.mem_of_mem_erase hq)
    have heq' : (v * (q0 + 1)) * ∏ q ∈ S', (q + 1) = (u * q0) * ∏ q ∈ S', q := by
      have hL := Finset.mul_prod_erase S (fun q => q + 1) hq0_mem
      have hR := Finset.mul_prod_erase S (fun q => q) hq0_mem
      calc
        (v * (q0 + 1)) * ∏ q ∈ S', (q + 1) = v * ((q0 + 1) * ∏ q ∈ S', (q + 1)) := by ring
        _ = v * ∏ q ∈ S, (q + 1) := by rw [hL]
        _ = u * ∏ q ∈ S, q := heq
        _ = u * (q0 * ∏ q ∈ S', q) := by rw [hR]
        _ = (u * q0) * ∏ q ∈ S', q := by ring
    have hv' : 0 < v * (q0 + 1) := Nat.mul_pos hv (Nat.succ_pos _)
    have hvV' : v * (q0 + 1) ≤ V' := Nat.mul_le_mul hvV (Nat.succ_le_succ hq0_le)
    have hprod' : ∏ q ∈ S', q ≤ B' := hB' S' (u * q0) (v * (q0 + 1)) hcard' h2' hv' hvV' heq'
    rw [← Finset.mul_prod_erase S (fun q => q) hq0_mem]
    exact Nat.mul_le_mul hq0_le hprod'

lemma exists_prod_bound_le : ∀ K V : ℕ, 0 < V →
    ∃ B : ℕ, ∀ (S : Finset ℕ) (u v : ℕ), S.card ≤ K → (∀ q ∈ S, 2 ≤ q) →
      0 < v → v ≤ V → v * ∏ q ∈ S, (q + 1) = u * ∏ q ∈ S, q → ∏ q ∈ S, q ≤ B
  | 0, V, _ => by
    refine ⟨1, fun S u v hcard _ _ _ _ => ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.prod_empty]
  | K + 1, V, hV => by
    obtain ⟨B0, hB0⟩ := exists_prod_bound_le K V hV
    obtain ⟨B1, hB1⟩ := exists_prod_bound_eq (K + 1) V hV
    refine ⟨max B0 B1, fun S u v hcard h2 hv hvV heq => ?_⟩
    rcases Nat.le_or_eq_of_le_succ hcard with hle | hEq
    · exact (hB0 S u v hle h2 hv hvV heq).trans (le_max_left B0 B1)
    · exact (hB1 S u v hEq h2 hv hvV heq).trans (le_max_right B0 B1)

lemma exists_odd_part_bound_of_v2_le (A : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ A →
      n / 2 ^ padicValNat 2 n ≤ B := by
  obtain ⟨B, hB⟩ := exists_prod_bound_le (A + 1) (2 ^ A + 1) (Nat.succ_pos _)
  refine ⟨B, fun n hn hv2 => ?_⟩
  let a := padicValNat 2 n
  have ha_fact : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  let T := n.primeFactors.erase 2
  have hT_card : T.card ≤ A + 1 := by
    have h1 := odd_card_le_fact2_add_one hn
    rw [ha_fact] at h1
    exact h1.trans (Nat.succ_le_succ hv2)
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hInj : Set.InjOn f T := by
    intro p hp q hq hpq
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hqP := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hp_nz : n.factorization p ≠ 0 := upy_fact_ne n p (Finset.mem_of_mem_erase hp)
    have hpdvd : p ∣ q ^ n.factorization q := by
      dsimp only [f] at hpq
      rw [← hpq]
      exact dvd_pow_self p hp_nz
    exact (Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow hpdvd)
  let S := T.image f
  have hS_card : S.card ≤ A + 1 := by
    rw [Finset.card_image_of_injOn hInj]
    exact hT_card
  have hS_ge2 : ∀ q ∈ S, 2 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp_pos : 1 ≤ n.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (upy_fact_ne n p (Finset.mem_of_mem_erase hp))
    calc
      2 ≤ p := hpP.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpP.pos hp_pos
  have h2mem := two_mem_primeFactors hn
  have hprod_n : 2 ^ a * ∏ p ∈ T, f p = n := by
    have h1 := (Finset.mul_prod_erase n.primeFactors f h2mem).trans
      (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    simpa [f, T, ha_fact] using h1
  have hprod_S : ∏ q ∈ S, q = ∏ p ∈ T, f p := Finset.prod_image (fun p hp q hq => hInj hp hq)
  have hprod_S1 : ∏ q ∈ S, (q + 1) = ∏ p ∈ T, (f p + 1) :=
    Finset.prod_image (fun p hp q hq => hInj hp hq)
  have heq_S : (2 ^ a + 1) * ∏ q ∈ S, (q + 1) = 2 ^ (a + 1) * ∏ q ∈ S, q := by
    have h1 := Finset.mul_prod_erase n.primeFactors (fun p => f p + 1) h2mem
    have hup : ∏ p ∈ n.primeFactors, (f p + 1) = 2 * n := by
      simpa only [add_comm] using upy_formula n hn
    rw [hup] at h1
    have h2 : (2 ^ a + 1) * ∏ p ∈ T, (f p + 1) = 2 ^ (a + 1) * ∏ p ∈ T, f p := by
      calc
        (2 ^ a + 1) * ∏ p ∈ T, (f p + 1) = (f 2 + 1) * ∏ p ∈ T, (f p + 1) := by
          simp [f, ha_fact]
        _ = 2 * n := h1
        _ = 2 * (2 ^ a * ∏ p ∈ T, f p) := by rw [hprod_n]
        _ = 2 ^ (a + 1) * ∏ p ∈ T, f p := by rw [pow_succ']; ring
    rw [hprod_S, hprod_S1]
    exact h2
  have hv_le : 2 ^ a + 1 ≤ 2 ^ A + 1 :=
    Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) hv2)
  have hbound : ∏ q ∈ S, q ≤ B :=
    hB S (2 ^ (a + 1)) (2 ^ a + 1) hS_card hS_ge2 (Nat.succ_pos _) hv_le heq_S
  have hdiv : n / 2 ^ a = ∏ q ∈ S, q := by
    rw [hprod_S]
    exact Nat.div_eq_of_eq_mul_right (pow_pos (by decide) a) hprod_n.symm
  rw [hdiv]
  exact hbound

lemma not_three_dvd_structure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : 10 ≤ n.primeFactors.card) (h3 : ¬ 3 ∣ n) :
    11 ≤ n.primeFactors.card ∧ 2 ∣ padicValNat 2 n ∧ 10 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
  have h3_2n : ¬ 3 ∣ 2 * n := fun h => h3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have hmod1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hdvd_n : p ^ n.factorization p ∣ n := by
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.2.ne']
      exact Finset.dvd_prod_of_mem _ hp
    have hndvd1 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans hdvd_n)
    have hdvd_2n : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← upy_formula n hn]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    have hndvd2 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h => h3_2n (h.trans hdvd_2n)
    omega
  have hn_mod : n ≡ 1 [MOD 3] := by
    have hprod := Nat.ModEq.prod_one (s := n.primeFactors)
      (f := fun p => p ^ n.factorization p) (fun p hp => hmod1 p hp)
    rwa [← Nat.prod_primeFactors_pow_factorization hn.2.ne'] at hprod
  have hpow_card : 2 ^ n.primeFactors.card ≡ 2 [MOD 3] := by
    have h_each : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≡ 2 [MOD 3] := by
      intro p hp
      change (1 + p ^ n.factorization p) % 3 = 2 % 3
      rw [Nat.add_mod, hmod1 p hp]
    have hprod := Nat.ModEq.prod h_each
    simp only [Finset.prod_const] at hprod
    rw [upy_formula n hn] at hprod
    exact hprod.symm.trans ((show 2 ≡ 2 [MOD 3] from rfl).mul hn_mod)
  have hcard_odd : n.primeFactors.card % 2 = 1 := by
    by_contra hev
    have hsplit : n.primeFactors.card = 2 * (n.primeFactors.card / 2) := by omega
    have h1 : 2 ^ n.primeFactors.card ≡ 1 [MOD 3] := by
      rw [hsplit, pow_mul]
      simpa only [one_pow] using (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow (n.primeFactors.card / 2)
    exact (by decide : ¬ (1 : ℕ) ≡ 2 [MOD 3]) (h1.symm.trans hpow_card)
  have hc11 : 11 ≤ n.primeFactors.card := by omega
  have h2mem := two_mem_primeFactors hn
  have hv2_mod : 2 ^ padicValNat 2 n ≡ 1 [MOD 3] := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact hmod1 2 h2mem
  have hv2_even : padicValNat 2 n % 2 = 0 := by
    by_contra hodd
    have hsplit : padicValNat 2 n = 2 * (padicValNat 2 n / 2) + 1 := by omega
    have h2 : 2 ^ padicValNat 2 n ≡ 2 [MOD 3] := by
      rw [hsplit, pow_add, pow_one, pow_mul]
      have hsq : (2 ^ 2) ^ (padicValNat 2 n / 2) ≡ 1 [MOD 3] := by
        simpa only [one_pow] using
          (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow (padicValNat 2 n / 2)
      exact hsq.mul (show 2 ≡ 2 [MOD 3] from rfl)
    exact (by decide : ¬ (1 : ℕ) ≡ 2 [MOD 3]) (hv2_mod.symm.trans h2)
  have h2_dvd_v2 : 2 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero hv2_even
  have hv2_ge9 : 9 ≤ padicValNat 2 n := by
    have hodd := odd_card_le_fact2_add_one hn
    rw [Finset.card_erase_of_mem h2mem, Nat.factorization_def n Nat.prime_two] at hodd
    omega
  have hv2_ge10 : 10 ≤ padicValNat 2 n := by omega
  exact ⟨hc11, h2_dvd_v2, hv2_ge10, hmod1⟩

end SubbaraoWarrenReduction

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2

/-- Bounded 2-adic valuation for unitary perfect numbers with at least 10 prime factors and `3 ∣ n`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    10 ≤ n.primeFactors.card → 3 ∣ n → 8 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

/-- Bounded 2-adic valuation for unitary perfect numbers with `3 ∤ n` and forced modular/parity structure. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    11 ≤ n.primeFactors.card → ¬ 3 ∣ n →
    2 ∣ padicValNat 2 n → 10 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨B, hB⟩ := SubbaraoWarrenReduction.exists_odd_part_bound_of_v2_le (max A1 A2)
  refine ⟨B, fun n hn hc => hB n hn ?_⟩
  by_cases h3 : 3 ∣ n
  · exact le_trans (hA1 n hn hc h3 (SubbaraoWarrenReduction.eight_le_v2 hn hc)) (le_max_left A1 A2)
  · obtain ⟨hc11, h2v, hv10, hmod⟩ := SubbaraoWarrenReduction.not_three_dvd_structure hn hc h3
    exact le_trans (hA2 n hn hc11 h3 h2v hv10 hmod) (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2
