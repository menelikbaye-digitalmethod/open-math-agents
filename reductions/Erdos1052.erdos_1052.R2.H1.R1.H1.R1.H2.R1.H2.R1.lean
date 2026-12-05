import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2
-- Credit: @ChristFollower873461

/-!
# Cyclotomic Order Obstructions and Closed `2 ^ k * 3 ^ e` / Prime-Power Families for `gcd(a, 2 ^ a + 1)`

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2` (uniformly bounding
`Nat.gcd (n.factorization 2) (2 ^ n.factorization 2 + 1)` across unitary perfect numbers `n`
with at least four simple odd primes) into three independent statements:

1. `H1` (proved unconditionally in Lean below as `seed_exponent_gcd_structure`):
   - **Minimum 2-adic threshold:** any unitary perfect number `n` with at least four simple odd
     primes satisfies `5 <= n.factorization 2` (ruling out `6, 60, 90`).
   - **Odd-part GCD reduction:** for all `a >= 1`, `gcd(a, 2 ^ a + 1) = gcd(ordCompl[2] a, 2 ^ a + 1)`.
   - **Dyadic multiplicative-order obstruction:** for every `a >= 1` and every prime
     `p | 2 ^ a + 1`, `2 ^ (a.factorization 2 + 1) | p - 1` (in particular, `p % 4 = 1` whenever
     `Even a`).
   - **Closed `2 ^ k * 3 ^ e` family (including all `2 ^ k` and Wall's `a = 18`):** whenever
     `Even a` and `ordCompl[2] a = 3 ^ e`, `gcd(a, 2 ^ a + 1) = 1` unconditionally.
   - **Closed odd prime-power family (`r != 3`):** whenever `Odd a` and `a = r ^ e` for a prime
     `r != 3`, `gcd(a, 2 ^ a + 1) = 1` unconditionally (via `ZMod.pow_card_pow`).
2. `H2` (open odd-exponent GCD bound): uniform bound on `gcd(a, 2 ^ a + 1)` for `Odd a`, `5 <= a`,
   excluding all prime powers `r ^ e` (`r != 3`).
3. `H3` (open even-exponent GCD bound): uniform bound on `gcd(ordCompl[2] a, 2 ^ a + 1)` for
   `Even a`, `6 <= a`, where `ordCompl[2] a` is not a power of `3` (in particular `5 <= ordCompl[2] a`)
   and every prime `p | gcd(ordCompl[2] a, 2 ^ a + 1)` satisfies
   `2 ^ (a.factorization 2 + 1) | p - 1` and `p % 4 = 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

/-- Unconditional 2-adic threshold, cyclotomic order divisibility `2 ^ (v_2(a) + 1) | p - 1`,
and exact vanishing `gcd(a, 2 ^ a + 1) = 1` on `2 ^ k * 3 ^ e` and odd prime powers `r ^ e` (`r != 3`). -/
def H1 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    5 ≤ n.factorization 2) ∧
  (∀ a : ℕ, 1 ≤ a →
    Nat.gcd a (2 ^ a + 1) = Nat.gcd (ordCompl[2] a) (2 ^ a + 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ p - 1) ∧
    (Even a → ∀ e : ℕ, ordCompl[2] a = 3 ^ e → Nat.gcd a (2 ^ a + 1) = 1) ∧
    (Odd a → ∀ r e : ℕ, r.Prime → r ≠ 3 → a = r ^ e → Nat.gcd a (2 ^ a + 1) = 1))

/-- Uniform bound on `gcd(a, 2 ^ a + 1)` for unitary perfect numbers with odd `a >= 5`
outside the unconditionally closed prime-power family `a = r ^ e` (`r != 3`). -/
def H2 : Prop :=
  ∃ G₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    5 ≤ a → Odd a →
    (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    Nat.gcd a (2 ^ a + 1) ≤ G₁

/-- Uniform bound on `gcd(ordCompl[2] a, 2 ^ a + 1)` for unitary perfect numbers with even `a >= 6`
outside the unconditionally closed `2 ^ k * 3 ^ e` family, under `2 ^ (v_2(a) + 1) | p - 1`. -/
def H3 : Prop :=
  ∃ G₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    6 ≤ a → Even a →
    (¬ ∃ e : ℕ, ordCompl[2] a = 3 ^ e) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd (ordCompl[2] a) (2 ^ a + 1) →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p % 4 = 1) →
    Nat.gcd (ordCompl[2] a) (2 ^ a + 1) ≤ G₂

section UnconditionalProofOfH1

private lemma odd_primes_of_small_n {n : ℕ} (hcases : n = 6 ∨ n = 60 ∨ n = 90) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) ⊆ ({3, 5} : Finset ℕ) := by
  intro p hp
  obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
  have hnot2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_two.dvd_iff_eq hpp.ne_one).mp h).symm
  have hnot4 : ¬ p ∣ 4 := fun h => hnot2 (hpp.dvd_of_dvd_pow (by simpa using h : p ∣ 2 ^ 2))
  rcases hcases with rfl | rfl | rfl
  · have hd3 : p ∣ 3 := (hpp.dvd_mul.mp (show p ∣ 2 * 3 from hpd)).resolve_left hnot2
    have hp3 : p = 3 := ((Nat.prime_three.dvd_iff_eq hpp.ne_one).mp hd3).symm
    simp [hp3]
  · have hd15 : p ∣ 3 * 5 := (hpp.dvd_mul.mp (show p ∣ 4 * (3 * 5) from hpd)).resolve_left hnot4
    rcases hpp.dvd_mul.mp hd15 with hd3 | hd5
    · have hp3 : p = 3 := ((Nat.prime_three.dvd_iff_eq hpp.ne_one).mp hd3).symm
      simp [hp3]
    · have hp5 : p = 5 := (((by decide : Nat.Prime 5).dvd_iff_eq hpp.ne_one).mp hd5).symm
      simp [hp5]
  · have hd45 : p ∣ 3 ^ 2 * 5 :=
      (hpp.dvd_mul.mp (show p ∣ 2 * (3 ^ 2 * 5) from hpd)).resolve_left hnot2
    rcases hpp.dvd_mul.mp hd45 with hd9 | hd5
    · have hd3 : p ∣ 3 := hpp.dvd_of_dvd_pow hd9
      have hp3 : p = 3 := ((Nat.prime_three.dvd_iff_eq hpp.ne_one).mp hd3).symm
      simp [hp3]
    · have hp5 : p = 5 := (((by decide : Nat.Prime 5).dvd_iff_eq hpp.ne_one).mp hd5).symm
      simp [hp5]

private theorem two_pow_succ_dvd_pred_of_dvd_seed {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hseed : p ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hseed
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have : Fact p.Prime := ⟨hp⟩
  let m := orderOf (2 : ZMod p)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd2).symm
  have hm_dvd_pred : m ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hz : (2 : ZMod p) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hseed
    push_cast at h0
    linear_combination h0
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2ne0
    linear_combination -h
  have hnot_m_a : ¬ m ∣ a := fun hma =>
    hneg1_ne1 (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hma))
  have hm_2a : m ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm 2 a, pow_mul, hz]
    norm_num
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_2a (by omega)
  let k := a.factorization 2
  let u := ordCompl[2] a
  have ha_split : 2 ^ k * u = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have h2a_split : 2 * a = 2 ^ (k + 1) * u := by
    calc 2 * a = 2 * (2 ^ k * u) := by rw [ha_split]
      _ = 2 ^ (k + 1) * u := by rw [pow_succ']; ring
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    have hnd2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
    omega
  have hpow_dvd_m : 2 ^ (k + 1) ∣ m := by
    by_contra hnot
    have hval_le : m.factorization 2 ≤ k := by
      by_contra hgt
      have hk1 : k + 1 ≤ m.factorization 2 := by omega
      exact hnot ((Nat.pow_dvd_pow 2 hk1).trans (Nat.ordProj_dvd m 2))
    have hm_split : 2 ^ m.factorization 2 * ordCompl[2] m = m :=
      Nat.ordProj_mul_ordCompl_eq_self m 2
    have h2m_dvd_a : 2 ^ m.factorization 2 ∣ a := by
      rw [← ha_split]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hval_le) u
    have hordm_odd : Odd (ordCompl[2] m) := by
      rw [Nat.odd_iff]
      have hnd2 : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne'
      omega
    have hordm_2a : ordCompl[2] m ∣ 2 ^ (k + 1) * u := by
      rw [← h2a_split]
      exact (Nat.ordCompl_dvd m 2).trans hm_2a
    have hcop_ordm : Nat.Coprime (ordCompl[2] m) (2 ^ (k + 1)) :=
      (Nat.coprime_two_right.mpr hordm_odd).pow_right (k + 1)
    have hordm_u : ordCompl[2] m ∣ u := hcop_ordm.dvd_of_dvd_mul_left hordm_2a
    have hordm_a : ordCompl[2] m ∣ a := by
      rw [← ha_split]
      exact dvd_mul_of_dvd_right hordm_u _
    have hcop_parts : Nat.Coprime (2 ^ m.factorization 2) (ordCompl[2] m) :=
      (Nat.coprime_two_left.mpr hordm_odd).pow_left _
    have hm_a : m ∣ a := by
      rw [← hm_split]
      exact hcop_parts.mul_dvd_of_dvd_of_dvd h2m_dvd_a hordm_a
    exact hnot_m_a hm_a
  exact hpow_dvd_m.trans hm_dvd_pred

/-- Unconditional proof of `H1`. -/
theorem seed_exponent_gcd_structure : H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn hS4
    by_contra hlt5
    have hsmall := small_two_exponent hn (Nat.lt_of_not_ge hlt5)
    have hsub := odd_primes_of_small_n hsmall
    have hle2 : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide)
    omega
  · intro a ha1
    have hodd_seed : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
    have hgcd_eq : Nat.gcd a (2 ^ a + 1) = Nat.gcd (ordCompl[2] a) (2 ^ a + 1) := by
      have ha_split : a = 2 ^ a.factorization 2 * ordCompl[2] a :=
        (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
      have hcop : (2 ^ a.factorization 2).Coprime (2 ^ a + 1) :=
        (Nat.coprime_two_left.mpr hodd_seed).pow_left _
      calc Nat.gcd a (2 ^ a + 1)
          = Nat.gcd (2 ^ a.factorization 2 * ordCompl[2] a) (2 ^ a + 1) :=
            congrArg (fun x => Nat.gcd x (2 ^ a + 1)) ha_split
        _ = Nat.gcd (ordCompl[2] a) (2 ^ a + 1) := hcop.gcd_mul_left_cancel (ordCompl[2] a)
    refine ⟨hgcd_eq, fun p hp hs => two_pow_succ_dvd_pred_of_dvd_seed ha1 hp hs, ?_, ?_⟩
    · intro ha_even e hu3
      rw [hgcd_eq, hu3, ← Nat.coprime_iff_gcd_eq_one]
      by_contra hnot_cop
      rw [Nat.coprime_iff_gcd_eq_one] at hnot_cop
      let p := (Nat.gcd (3 ^ e) (2 ^ a + 1)).minFac
      have hp : p.Prime := Nat.minFac_prime hnot_cop
      have hpg : p ∣ Nat.gcd (3 ^ e) (2 ^ a + 1) := Nat.minFac_dvd _
      have hp3e : p ∣ 3 ^ e := hpg.trans (Nat.gcd_dvd_left _ _)
      have hp_seed : p ∣ 2 ^ a + 1 := hpg.trans (Nat.gcd_dvd_right _ _)
      have hp_eq3 : p = 3 :=
        ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp3e)).symm
      have h2_a : 2 ∣ a := even_iff_two_dvd.mp ha_even
      have hk1 : 1 ≤ a.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2_a
      have hdiv_pred := two_pow_succ_dvd_pred_of_dvd_seed ha1 hp hp_seed
      have h4_pred : 4 ∣ p - 1 :=
        (show 4 ∣ 2 ^ (a.factorization 2 + 1) from
          Nat.pow_dvd_pow 2 (by omega : 2 ≤ a.factorization 2 + 1)).trans hdiv_pred
      rw [hp_eq3] at h4_pred
      exact absurd h4_pred (by decide)
    · intro _ha_odd r e hr hr3 ha_re
      rw [ha_re, ← Nat.coprime_iff_gcd_eq_one]
      by_contra hnot_cop
      rw [Nat.coprime_iff_gcd_eq_one] at hnot_cop
      let p := (Nat.gcd (r ^ e) (2 ^ (r ^ e) + 1)).minFac
      have hp : p.Prime := Nat.minFac_prime hnot_cop
      have hpg : p ∣ Nat.gcd (r ^ e) (2 ^ (r ^ e) + 1) := Nat.minFac_dvd _
      have hpre : p ∣ r ^ e := hpg.trans (Nat.gcd_dvd_left _ _)
      have hp_seed : p ∣ 2 ^ (r ^ e) + 1 := hpg.trans (Nat.gcd_dvd_right _ _)
      have hp_eq_r : p = r := ((hr.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpre)).symm
      rw [hp_eq_r] at hp_seed
      have : Fact r.Prime := ⟨hr⟩
      have hz0 : ((2 ^ (r ^ e) + 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ r).mpr hp_seed
      push_cast at hz0
      rw [ZMod.pow_card_pow] at hz0
      have h3z : ((3 : ℕ) : ZMod r) = 0 := by
        push_cast
        linear_combination hz0
      have hr_dvd_3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3z
      exact hr3 ((Nat.prime_three.dvd_iff_eq hr.ne_one).mp hr_dvd_3).symm

end UnconditionalProofOfH1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨h1_ge5, h1_gcd⟩ ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨max 1 (max G₁ G₂), fun n hn hS4 => ?_⟩
  let a := n.factorization 2
  have ha5 : 5 ≤ a := h1_ge5 n hn hS4
  obtain ⟨hgcd_ord, hpred_dvd, heven_3pow, hodd_ppow⟩ := h1_gcd a (by omega)
  change Nat.gcd a (2 ^ a + 1) ≤ max 1 (max G₁ G₂)
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · by_cases h3pow : ∃ e : ℕ, ordCompl[2] a = 3 ^ e
    · obtain ⟨e, he⟩ := h3pow
      rw [heven_3pow ha_even e he]
      exact le_max_left 1 _
    · have ha6 : 6 ≤ a := by
        obtain ⟨k, hk⟩ := ha_even
        omega
      rw [hgcd_ord]
      have hmod4_info : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (ordCompl[2] a) (2 ^ a + 1) →
          2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p % 4 = 1 := by
        intro p hp hpg
        have hp_seed : p ∣ 2 ^ a + 1 := hpg.trans (Nat.gcd_dvd_right _ _)
        have hdiv := hpred_dvd p hp hp_seed
        have h2_a : 2 ∣ a := even_iff_two_dvd.mp ha_even
        have hk1 : 1 ≤ a.factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2_a
        have h4_pred : 4 ∣ p - 1 :=
          (Nat.pow_dvd_pow 2 (by omega : 2 ≤ a.factorization 2 + 1)).trans hdiv
        have hp_ge2 : 2 ≤ p := hp.two_le
        refine ⟨hdiv, by omega⟩
      exact (hG₂ n hn hS4 ha6 ha_even h3pow hmod4_info).trans
        ((le_max_right G₁ G₂).trans (le_max_right 1 _))
  · by_cases hppow : ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e
    · obtain ⟨r, e, hr, hr3, hre⟩ := hppow
      rw [hodd_ppow ha_odd r e hr hr3 hre]
      exact le_max_left 1 _
    · exact (hG₁ n hn hS4 ha5 ha_odd hppow).trans
        ((le_max_left G₁ G₂).trans (le_max_right 1 _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1
