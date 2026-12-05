import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2
-- Credit: @ChristFollower873461
-- uses note #221997
-- uses note #225002

/-!
# Exact Transfer Factorization and Euler-Product Abundancy Cap for Mixed Shifts

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2` (uniformly bounding the mixed-shift
core contribution `gcd(c, prod_{p in T} ordCompl[2](p + 1))` where
`T = {p in S : exists r in S, r | p + 1}`) into three clean, independent statements,
building on the transfer factorization and weighted-abundancy ideas of @tctx
(notes #221997 and #225002):

1. `H1` (proved unconditionally in Lean below as `abundancy_transfer_bound`):
   - Exact untruncated transfer identity: for every unitary perfect number `n`,
     `gcd(c, prod_{p in T} ordCompl[2](p + 1)) = prod_{p in A} w(p)`, where
     `A = {p in T : exists q in R, q | p + 1}` is the set of mixed simple-prime donors
     and `w(p) = prod_{q in R} q ^ (p + 1).factorization q` is the repeated-core part of `p + 1`.
   - Unconditional low-slack donor cap: for every slack threshold `M : Nat`, at most `M / 2`
     mixed donors `p in A` satisfy `p + 1 <= M * w(p)`. We prove this via an injective
     simple-child map `child : A -> S` with `2 * child(p) * w(p) | p + 1`, combined with the
     rational Euler-product unitary abundancy bound `sum_{r in S} 1 / r < 1`, which forces
     `sum_{p in A} w(p) / (p + 1) < 1 / 2`.
2. `H2` (open high-slack donor count): existence of `M, L : Nat` uniformly bounding only the
   high-slack mixed donors `{p in A : M * w(p) < p + 1}.card <= L` (since `H1` unconditionally
   bounds `{p in A : p + 1 <= M * w(p)}.card <= M / 2` for any chosen `M`).
3. `H3` (open single-donor repeated-core factor bound): existence of `K : Nat` uniformly
   bounding the repeated-core divisor `w(p) <= K` of any single mixed donor `p in A`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

/-- Exact mixed-shift core transfer formula and unconditional rational-abundancy bound
on bounded-slack mixed donors `{p in A : p + 1 <= M * w(p)}`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) = ∏ p ∈ A, w p ∧
    ∀ M : ℕ, (A.filter (fun p => p + 1 ≤ M * w p)).card ≤ M / 2

/-- Uniform count bound on high-slack mixed simple-prime donors `M * w(p) < p + 1`
for some chosen slack multiplier `M`. -/
def H2 : Prop :=
  ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (A.filter (fun p => M * w p < p + 1)).card ≤ L

/-- Uniform bound on the repeated-core divisor `w(p)` of a single mixed simple-prime shift. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ∀ p ∈ A, w p ≤ K

section UnconditionalProofOfH1

/-- Every unitary perfect number is even (`2 in n.primeFactors`). -/
theorem two_mem_primeFactors_of_unitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n.factorization 2 := by
    by_contra h0
    have hlt : n.factorization 2 < 5 := by omega
    rcases small_two_exponent hn hlt with rfl | rfl | rfl
    · have h6 := Nat.prime_two.factorization_pos_of_dvd (by decide : (6 : ℕ) ≠ 0) (by decide : 2 ∣ 6)
      omega
    · have h60 := Nat.prime_two.factorization_pos_of_dvd (by decide : (60 : ℕ) ≠ 0) (by decide : 2 ∣ 60)
      omega
    · have h90 := Nat.prime_two.factorization_pos_of_dvd (by decide : (90 : ℕ) ≠ 0) (by decide : 2 ∣ 90)
      omega
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

/-- Elementary Bernoulli-type lower bound for nonnegative rational products. -/
theorem one_add_sum_le_prod {U : Finset ℕ} {g : ℕ → ℚ} (hg : ∀ x ∈ U, 0 ≤ g x) :
    1 + ∑ x ∈ U, g x ≤ ∏ x ∈ U, (1 + g x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hgU : ∀ x ∈ U, 0 ≤ g x := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a U)
    have hsum_nonneg : 0 ≤ ∑ x ∈ U, g x := Finset.sum_nonneg hgU
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hstep : 1 + (g a + ∑ x ∈ U, g x) ≤ (1 + g a) * (1 + ∑ x ∈ U, g x) := by
      nlinarith [mul_nonneg hga hsum_nonneg]
    exact hstep.trans (mul_le_mul_of_nonneg_left (ih hgU) (by linarith))

/-- Unconditional reciprocal sum bound `sum_{r in S} 1/r < 1` over the simple odd primes of `n`. -/
theorem simple_reciprocal_sum_lt_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (∑ r ∈ S, ((r : ℚ))⁻¹) < 1 := by
  classical
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change (∑ r ∈ S, ((r : ℚ))⁻¹) < 1
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors_of_unitaryPerfect hn
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hnpos.ne'
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem] at hratio
  let O := n.primeFactors.erase 2
  have hS_sub_O : S ⊆ O := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2, hpf⟩
  have hO_ge1 : (1 : ℚ) ≤ ∏ p ∈ O, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  have h2_gt1 : (1 : ℚ) < 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by
    have : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
    linarith
  have hO_lt2 : (∏ p ∈ O, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 := by
    nlinarith [hratio, mul_lt_mul_of_pos_right h2_gt1 (lt_of_lt_of_le zero_lt_one hO_ge1)]
  have hS_le_O : (∏ r ∈ S, (1 + ((r : ℚ) ^ n.factorization r)⁻¹)) ≤
      ∏ p ∈ O, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_le_prod_of_subset_of_one_le hS_sub_O (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have hS_simp : (∏ r ∈ S, (1 + ((r : ℚ) ^ n.factorization r)⁻¹)) =
      ∏ r ∈ S, (1 + ((r : ℚ))⁻¹) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [(Finset.mem_filter.mp hr).2.2, pow_one]
  have hbern : 1 + ∑ r ∈ S, ((r : ℚ))⁻¹ ≤ ∏ r ∈ S, (1 + ((r : ℚ))⁻¹) :=
    one_add_sum_le_prod fun r _ => by positivity
  linarith [hS_simp ▸ hS_le_O, hO_lt2, hbern]

/-- Exact untruncated transfer formula for any subset `U` of the simple odd primes `S`
(adapting note #225002 by @tctx). -/
theorem transfer_product_subset {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (U : Finset ℕ)
    (hU : U ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    Nat.gcd c (∏ p ∈ U, ordCompl[2] (p + 1)) =
      ∏ p ∈ U, ∏ q ∈ R, q ^ (p + 1).factorization q := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  let D := ∏ p ∈ U, (p + 1)
  have hR : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  obtain ⟨hnpos, hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbalance
  have hd : D ∣ 2 * n := by
    rw [← hbalance]
    have he : D = ∏ p ∈ U, (1 + p ^ n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp (hU hp)).2.2, pow_one, add_comm]
    rw [he]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (hU.trans (Finset.filter_subset _ _))
  have hvals (q : ℕ) (hq : q ∈ R) : D.factorization q ≤ n.factorization q := by
    have h := (Nat.factorization_le_iff_dvd hD (mul_ne_zero (by decide) hnpos.ne')).mpr hd q
    have hne : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
    rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg hne.symm, zero_add] at h
    exact h
  have hc : c ≠ 0 := ppart_ne_zero hR
  have hproj : Nat.gcd c D = ∏ q ∈ R, q ^ D.factorization q := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
      (Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hR hq)).ne_zero)
    intro q
    rw [Nat.factorization_gcd hc hD, Finsupp.inf_apply]
    change min (c.factorization q) (D.factorization q) = _
    have hcq : c.factorization q = if q ∈ R then n.factorization q else 0 :=
      factorization_ppart hR q
    rw [hcq, Nat.factorization_prod (fun r hr =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hR hr)).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun r hr => by
      rw [(Nat.prime_of_mem_primeFactors (hR hr)).factorization_pow, Finsupp.single_apply])]
    rw [Finset.sum_ite_eq']
    split_ifs with hq
    · exact min_eq_right (hvals q hq)
    · exact Nat.zero_min _
  change Nat.gcd c (∏ p ∈ U, ordCompl[2] (p + 1)) = _
  rw [← gcd_core_shifts_eq_ordCompl (n := n) (S := U)]
  change Nat.gcd c D = _
  rw [hproj, Finset.prod_comm (s := U) (t := R)]
  apply Finset.prod_congr rfl
  intro q _
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finsetSum_apply]

/-- Distinct simple primes `p1, p2 in S` cannot share a simple odd prime divisor `r in S`
of `p1 + 1` and `p2 + 1`. -/
theorem disjoint_simple_children {n p₁ p₂ r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp₁ : p₁ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hp₂ : p₂ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hr : r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd₁ : r ∣ p₁ + 1) (hd₂ : r ∣ p₂ + 1) : p₁ = p₂ := by
  by_contra hne
  obtain ⟨hnpos, hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbalance
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hpair_sub : ({p₁, p₂} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hp₁
    · rw [Finset.mem_singleton.mp hx2]; exact hp₂
  have hprod_pair : (∏ p ∈ ({p₁, p₂} : Finset ℕ), (1 + p ^ n.factorization p)) =
      (p₁ + 1) * (p₂ + 1) := by
    rw [Finset.prod_pair hne, (Finset.mem_filter.mp hp₁).2.2, (Finset.mem_filter.mp hp₂).2.2,
      pow_one, pow_one, add_comm 1 p₁, add_comm 1 p₂]
  have hdvd_2n : (p₁ + 1) * (p₂ + 1) ∣ 2 * n := by
    rw [← hprod_pair, ← hbalance]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (hpair_sub.trans (Finset.filter_subset _ _))
  have hr2_dvd_2n : r ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hd₁ hd₂).trans hdvd_2n
  obtain ⟨hrf, hrne2, hrval1⟩ := Finset.mem_filter.mp hr
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrf
  have hcop : (r ^ 2).Coprime 2 :=
    ((hr_prime.coprime_iff_not_dvd.mpr fun h => hrne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hr_prime.two_le))).pow_left 2
  have hr2_dvd_n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2_dvd_2n
  have hval2 : 2 ≤ n.factorization r := (hr_prime.pow_dvd_iff_le_factorization hnpos.ne').mp hr2_dvd_n
  omega

/-- For each mixed donor `p`, `2 * r * w(p)` divides `p + 1` whenever `r in S` divides `p + 1`. -/
theorem two_mul_child_mul_core_dvd_shift {n p r : ℕ}
    (hp : p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1))
    (hr : r ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1))
    (hdr : r ∣ p + 1) :
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    2 * r * (∏ q ∈ R, q ^ (p + 1).factorization q) ∣ p + 1 := by
  classical
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
  let w := ∏ q ∈ R, q ^ (p + 1).factorization q
  change 2 * r * w ∣ p + 1
  obtain ⟨hpf, hpne2, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hrf, hrne2, hrval1⟩ := Finset.mem_filter.mp hr
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrf
  have h2_dvd : 2 ∣ p + 1 := ((hp_prime.odd_of_ne_two hpne2).add_odd odd_one).two_dvd
  have hcop2r : Nat.Coprime 2 r :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hrne2 ((hr_prime.dvd_iff_eq (by decide)).mp h)
  have h2r_dvd : 2 * r ∣ p + 1 := hcop2r.mul_dvd_of_dvd_of_dvd h2_dvd hdr
  have hw_ne0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hw_dvd : w ∣ p + 1 := by
    rw [← Nat.factorization_le_iff_dvd hw_ne0 (by omega : p + 1 ≠ 0)]
    intro q
    rw [Nat.factorization_prod (fun x hx =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).ne_zero),
      Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).factorization_pow,
        Finsupp.single_apply])]
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have hcop_2r_w : Nat.Coprime (2 * r) w := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.pow_right
    obtain ⟨hqf, hqne2, hqval⟩ := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqf
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hqne2 ((hq_prime.dvd_iff_eq (by decide)).mp h)
    have hrneq : r ≠ q := fun heq => hqval (heq ▸ hrval1)
    have hcoprq : Nat.Coprime r q :=
      hr_prime.coprime_iff_not_dvd.mpr fun h =>
        hrneq ((hq_prime.dvd_iff_eq hr_prime.ne_one).mp h).symm
    exact hcop2q.mul_left hcoprq
  exact hcop_2r_w.mul_dvd_of_dvd_of_dvd h2r_dvd hw_dvd

/-- Weighted rational transfer sum bound `sum_{p in A} w(p)/(p+1) < 1/2` (formalizing #221997). -/
theorem weighted_transfer_sum_lt_half {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    (∑ p ∈ A, (w p : ℚ) / ((p : ℚ) + 1)) < 1 / 2 := by
  classical
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
  change (∑ p ∈ A, (w p : ℚ) / ((p : ℚ) + 1)) < 1 / 2
  have hex : ∀ p ∈ A, ∃ r ∈ S, r ∣ p + 1 := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  let child : ℕ → ℕ := fun p => if hp : p ∈ A then Classical.choose (hex p hp) else 0
  have hchild_mem : ∀ p ∈ A, child p ∈ S := by
    intro p hp; simp only [child, dif_pos hp]; exact (Classical.choose_spec (hex p hp)).1
  have hchild_dvd : ∀ p ∈ A, child p ∣ p + 1 := by
    intro p hp; simp only [child, dif_pos hp]; exact (Classical.choose_spec (hex p hp)).2
  have hchild_inj : Set.InjOn child (A : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁S : p₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
    have hp₂S : p₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
    exact disjoint_simple_children hn hp₁S hp₂S (hchild_mem p₁ hp₁)
      (hchild_dvd p₁ hp₁) (heq ▸ hchild_dvd p₂ hp₂)
  have hterm_le : ∀ p ∈ A, (w p : ℚ) / ((p : ℚ) + 1) ≤ (1 / 2 : ℚ) * ((child p : ℚ))⁻¹ := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hrS : child p ∈ S := hchild_mem p hp
    have hdvd := two_mul_child_mul_core_dvd_shift hpS hrS (hchild_dvd p hp)
    have hle_nat : 2 * child p * w p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
    have hle_q : (2 : ℚ) * (child p : ℚ) * (w p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hle_nat
    have hr_pos : (0 : ℚ) < (child p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1).pos
    have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
    rw [div_le_iff₀ hp1_pos]
    have hrew : (1 / 2 : ℚ) * ((child p : ℚ))⁻¹ * ((p : ℚ) + 1) =
        ((p : ℚ) + 1) / (2 * (child p : ℚ)) := by ring
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  have himg_sub : A.image child ⊆ S := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact hchild_mem p hp
  have hsum_child : (∑ p ∈ A, ((child p : ℚ))⁻¹) ≤ ∑ r ∈ S, ((r : ℚ))⁻¹ := by
    rw [← Finset.sum_image (f := fun r : ℕ => ((r : ℚ))⁻¹)
      (fun x hx y hy h => hchild_inj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  calc (∑ p ∈ A, (w p : ℚ) / ((p : ℚ) + 1))
      ≤ ∑ p ∈ A, (1 / 2 : ℚ) * ((child p : ℚ))⁻¹ := Finset.sum_le_sum hterm_le
    _ = (1 / 2 : ℚ) * ∑ p ∈ A, ((child p : ℚ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℚ) * ∑ r ∈ S, ((r : ℚ))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_child (by norm_num)
    _ < (1 / 2 : ℚ) * 1 :=
        mul_lt_mul_of_pos_left (simple_reciprocal_sum_lt_one hn) (by norm_num)
    _ = 1 / 2 := by ring

/-- Unconditional proof of `H1`. -/
theorem abundancy_transfer_bound : H1 := by
  classical
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
  refine ⟨?_, ?_⟩
  · change Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) = ∏ p ∈ A, w p
    rw [transfer_product_subset hn T (Finset.filter_subset _ _)]
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hpT hpNotA
    apply Finset.prod_eq_one
    intro q hqR
    have hndvd : ¬ q ∣ p + 1 := fun hd => hpNotA (Finset.mem_filter.mpr ⟨hpT, q, hqR, hd⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  · intro M
    let A_low := A.filter (fun p => p + 1 ≤ M * w p)
    change A_low.card ≤ M / 2
    by_cases hM : M = 0
    · subst hM
      have hemp : A_low = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        omega
      simp [hemp]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hlow_term : ∀ p ∈ A_low, ((M : ℚ))⁻¹ ≤ (w p : ℚ) / ((p : ℚ) + 1) := by
        intro p hp
        have hle_nat : p + 1 ≤ M * w p := (Finset.mem_filter.mp hp).2
        have hle_q : (p : ℚ) + 1 ≤ (M : ℚ) * (w p : ℚ) := by exact_mod_cast hle_nat
        have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
        rw [inv_eq_one_div, div_le_div_iff₀ hMQ hp1_pos]
        linarith
      have hsum_low : (A_low.card : ℚ) * ((M : ℚ))⁻¹ ≤
          ∑ p ∈ A, (w p : ℚ) / ((p : ℚ) + 1) := by
        calc (A_low.card : ℚ) * ((M : ℚ))⁻¹
            = ∑ _p ∈ A_low, ((M : ℚ))⁻¹ := by simp
          _ ≤ ∑ p ∈ A_low, (w p : ℚ) / ((p : ℚ) + 1) := Finset.sum_le_sum hlow_term
          _ ≤ ∑ p ∈ A, (w p : ℚ) / ((p : ℚ) + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                positivity
      have hlt_half : (A_low.card : ℚ) * ((M : ℚ))⁻¹ < 1 / 2 :=
        hsum_low.trans_lt (weighted_transfer_sum_lt_half hn)
      have h2lt : (2 : ℚ) * (A_low.card : ℚ) < (M : ℚ) := by
        have hmul := mul_lt_mul_of_pos_right hlt_half (show (0 : ℚ) < 2 * (M : ℚ) by positivity)
        have hcancel : (A_low.card : ℚ) * ((M : ℚ))⁻¹ * (2 * (M : ℚ)) =
            2 * (A_low.card : ℚ) := by
          field_simp [hMQ.ne']
        linarith
      have hnat : 2 * A_low.card < M := by exact_mod_cast h2lt
      omega

end UnconditionalProofOfH1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  obtain ⟨M, L, hML⟩ := h2
  obtain ⟨K, hK⟩ := h3
  refine ⟨(max 1 K) ^ (M / 2 + L), fun n hn hS4 hRne ha4 => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
  obtain ⟨hgcd, hlow_cap⟩ := h1 n hn
  change Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) ≤ (max 1 K) ^ (M / 2 + L)
  rw [hgcd]
  let A_low := A.filter (fun p => p + 1 ≤ M * w p)
  let A_high := A.filter (fun p => M * w p < p + 1)
  have hcover : A ⊆ A_low ∪ A_high := by
    intro p hp
    by_cases hle : p + 1 ≤ M * w p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hle⟩)
  have hcard_A : A.card ≤ M / 2 + L := by
    calc A.card
        ≤ (A_low ∪ A_high).card := Finset.card_le_card hcover
      _ ≤ A_low.card + A_high.card := Finset.card_union_le _ _
      _ ≤ M / 2 + L := Nat.add_le_add (hlow_cap M) (hML n hn hS4 hRne ha4)
  calc (∏ p ∈ A, w p)
      ≤ ∏ _p ∈ A, max 1 K := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hpA
        exact (hK n hn hS4 hRne ha4 p hpA).trans (le_max_right 1 K)
    _ = (max 1 K) ^ A.card := Finset.prod_const _
    _ ≤ (max 1 K) ^ (M / 2 + L) := Nat.pow_le_pow_right (le_max_left 1 K) hcard_A

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1
