import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R4
import Mathlib

/-!
# Parity and Mod-4 Decomposition of Repeated Odd Prime Factors (`R4.H2.R4.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R4_H2_R4.H2` by partitioning the repeated odd prime factors
`R₂(n) = {q ∈ n.primeFactors | q ≠ 2 ∧ 2 ≤ n.factorization q}` into three disjoint regimes:

1. **`R_even(n)` (`Even (v_q(n))`)**: every `q ∈ R_even(n)` satisfies `q ^ v_q(n) % 4 = 1`, hence
   `(1 + q ^ v_q(n)).factorization 2 = 1` and `(1 + q ^ v_q(n)) / 2 ≥ 5` is odd and divides
   `n / 2 ^ n.factorization 2`.
2. **`R_odd1(n)` (`Odd (v_q(n)) ∧ q % 4 = 1`)**: every `q ∈ R_odd1(n)` has `3 ≤ v_q(n)`,
   `(1 + q ^ v_q(n)).factorization 2 = 1`, and `1 + q ∣ 1 + q ^ v_q(n)` with odd quotient `w ≥ 7`.
3. **`R_odd3(n)` (`Odd (v_q(n)) ∧ q % 4 = 3`)**: every `q ∈ R_odd3(n)` has `3 ≤ v_q(n)`,
   `4 ∣ 1 + q ^ v_q(n)` (`2 ≤ (1 + q ^ v_q(n)).factorization 2`), and `1 + q ∣ 1 + q ^ v_q(n)`
   with odd quotient `w ≥ 7`.

Unconditionally proved inside this reduction:
- Exact disjoint partition `R₂.card = R_even.card + R_odd1.card + R_odd3.card`;
- Strengthened 2-adic conservation from `balance_eq`:
  `S₁.card + R_even.card + R_odd1.card + 2 * R_odd3.card ≤ n.factorization 2 + 1`.

This splits `R4.H2.R4.H2` cleanly into uniform bounds on `R_even.card` (`H1`), `R_odd1.card` (`H2`),
and `R_odd3.card` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)
open OMA.R_Erdos1052_erdos_1052_R4_H2_R4 (mod4_pow_eq1 odd_pow_add_one_factor)

/-- Uniform bound on even-exponent repeated odd prime factors `R_even(n)`, equipped with
exact 2-adic valuation `1`, odd-half divisibility `(1 + q^e)/2 ∣ n / 2^{v_2(n)}`, and the
strengthened 2-adic conservation budget. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd1 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 1)
    let R_odd3 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 3)
    1 ≤ n.factorization 2 → S₁.Nonempty →
    (∀ q ∈ R_even, (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      5 ≤ (1 + q ^ n.factorization q) / 2 ∧
      (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ n.factorization 2) →
    S₁.card + R_even.card + R_odd1.card + 2 * R_odd3.card ≤ n.factorization 2 + 1 →
    R_even.card ≤ K₁

/-- Uniform bound on odd-exponent repeated odd prime factors `q ≡ 1 (mod 4)`, equipped with
`3 ≤ v_q(n)`, exact 2-adic valuation `1`, algebraic shift factorization `1 + q ∣ 1 + q^e` with
odd cofactor `≥ 7`, and the strengthened 2-adic budget. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd1 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 1)
    let R_odd3 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 3)
    1 ≤ n.factorization 2 → S₁.Nonempty →
    (∀ q ∈ R_odd1, 3 ≤ n.factorization q ∧ (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      ∃ w : ℕ, (1 + q) * w = 1 + q ^ n.factorization q ∧ w % 2 = 1 ∧ 7 ≤ w) →
    S₁.card + R_even.card + R_odd1.card + 2 * R_odd3.card ≤ n.factorization 2 + 1 →
    R_odd1.card ≤ K₂

/-- Uniform bound on odd-exponent repeated odd prime factors `q ≡ 3 (mod 4)`, equipped with
`3 ≤ v_q(n)`, `2 ≤ v₂(1 + q^e)`, algebraic shift factorization `1 + q ∣ 1 + q^e` with odd
cofactor `≥ 7`, and the strengthened 2-adic budget. -/
def H3 : Prop :=
  ∃ K₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd1 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 1)
    let R_odd3 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 3)
    1 ≤ n.factorization 2 → S₁.Nonempty →
    (∀ q ∈ R_odd3, 3 ≤ n.factorization q ∧ 2 ≤ (1 + q ^ n.factorization q).factorization 2 ∧
      ∃ w : ℕ, (1 + q) * w = 1 + q ^ n.factorization q ∧ w % 2 = 1 ∧ 7 ≤ w) →
    S₁.card + R_even.card + R_odd1.card + 2 * R_odd3.card ≤ n.factorization 2 + 1 →
    R_odd3.card ≤ K₃

lemma val2_eq_one_of_mod4_eq_two {x : ℕ} (hx : x % 4 = 2) : x.factorization 2 = 1 := by
  have hd2 : 2 ∣ x := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ x := by omega
  have hge1 : 1 ≤ x.factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) hd2
  have hlt2 : ¬ 2 ≤ x.factorization 2 := fun h2 =>
    hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2)
  omega

lemma even_pow_mod4 {q e : ℕ} (hq : q % 2 = 1) (he : Even e) : (1 + q ^ e) % 4 = 2 := by
  obtain ⟨m, rfl⟩ := he
  have hq2 : q ^ 2 % 4 = 1 := by
    rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h | h <;> rw [sq, Nat.mul_mod, h]
  have hpow : q ^ (m + m) % 4 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod, hq2, one_pow]; decide
  omega

lemma odd_pow_mod4_eq3 {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) : 2 ^ 2 ∣ 1 + q ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hq2 : q ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hq]
  have hpow : q ^ (2 * m + 1) % 4 = 3 := by
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hq2, one_pow, hq]; decide
  omega

lemma strengthened_two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd1 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 1)
    let R_odd3 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 3)
    S₁.card + R_even.card + R_odd1.card + 2 * R_odd3.card ≤ n.factorization 2 + 1 := by
  intro S₁ R_even R_odd1 R_odd3
  have hprod := balance_eq hn
  have hv2_total : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have h1 := congrArg (fun x => x.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm] at h1
    exact h1
  have hd_S_ev : Disjoint S₁ R_even := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, hf⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, hge, _⟩ := Finset.mem_filter.mp h2; omega
  have hd_S_o1 : Disjoint S₁ R_odd1 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, hf⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, hge, _, _⟩ := Finset.mem_filter.mp h2; omega
  have hd_S_o3 : Disjoint S₁ R_odd3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, hf⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, hge, _, _⟩ := Finset.mem_filter.mp h2; omega
  have hd_ev_o1 : Disjoint R_even R_odd1 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, _, hev⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, _, hodd, _⟩ := Finset.mem_filter.mp h2
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hd_ev_o3 : Disjoint R_even R_odd3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, _, hev⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, _, hodd, _⟩ := Finset.mem_filter.mp h2
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hd_o1_o3 : Disjoint R_odd1 R_odd3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, _, _, h41⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, _, _, h43⟩ := Finset.mem_filter.mp h2; omega
  have hsub : S₁ ∪ R_even ∪ R_odd1 ∪ R_odd3 ⊆ n.primeFactors := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_ <;>
      exact Finset.filter_subset _ _
  have hsum_sub := Finset.sum_le_sum_of_subset
    (f := fun p => (1 + p ^ n.factorization p).factorization 2) hsub
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_S_o3, hd_ev_o3⟩, hd_o1_o3⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_S_o1, hd_ev_o1⟩),
      Finset.sum_union hd_S_ev, hv2_total] at hsum_sub
  have hone_le (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ p ≠ 2) :
      T.card ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 := by
    calc T.card = ∑ _p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => by
          obtain ⟨hpm, hp2⟩ := hT p hp
          obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2).pow (n := n.factorization p)
          exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
  have hS := hone_le S₁ fun p hp => ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hE := hone_le R_even fun p hp => ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hO1 := hone_le R_odd1 fun p hp => ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hO3 : 2 * R_odd3.card ≤ ∑ p ∈ R_odd3, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * R_odd3.card = ∑ _p ∈ R_odd3, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ R_odd3, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => by
          obtain ⟨_, _, _, hodd, h4⟩ := Finset.mem_filter.mp hp
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
            (odd_pow_mod4_eq3 h4 hodd)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R4.H2 := by
  rintro ⟨K₁, h1⟩ ⟨K₂, h2⟩ ⟨K₃, h3⟩
  refine ⟨K₁ + K₂ + K₃, fun n hn hv2 _ _ hS1ne _ _ hRprod _ hRdesc => ?_⟩
  let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
  let R_even := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  let R_odd1 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 1)
  let R_odd3 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 3)
  have hbud := strengthened_two_adic_budget hn
  have hpart : R₂ = R_even ∪ R_odd1 ∪ R_odd3 := by
    ext q; simp only [R₂, R_even, R_odd1, R_odd3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hq, hq2, hge2⟩
      rcases Nat.even_or_odd (n.factorization q) with hev | hodd
      · exact Or.inl (Or.inl ⟨hq, hq2, hge2, hev⟩)
      · have hqodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2)
        rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h4 | h4
        · exact Or.inl (Or.inr ⟨hq, hq2, hge2, hodd, h4⟩)
        · exact Or.inr ⟨hq, hq2, hge2, hodd, h4⟩
    · rintro ((⟨hq, hq2, hge2, _⟩ | ⟨hq, hq2, hge2, _, _⟩) | ⟨hq, hq2, hge2, _, _⟩) <;>
        exact ⟨hq, hq2, hge2⟩
  have hd_ev_o1 : Disjoint R_even R_odd1 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, _, hev⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, _, hodd, _⟩ := Finset.mem_filter.mp h2
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hd_ev_o3 : Disjoint R_even R_odd3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, _, hev⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, _, hodd, _⟩ := Finset.mem_filter.mp h2
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hd_o1_o3 : Disjoint R_odd1 R_odd3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨_, _, _, _, h41⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, _, _, h43⟩ := Finset.mem_filter.mp h2; omega
  have hcard_eq : R₂.card = R_even.card + R_odd1.card + R_odd3.card := by
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_ev_o3, hd_o1_o3⟩),
      Finset.card_union_of_disjoint hd_ev_o1]
  have hb1 : R_even.card ≤ K₁ := by
    refine h1 n hn hv2 hS1ne (fun q hq => ?_) hbud
    obtain ⟨hqm, hq2, hge2, hev⟩ := Finset.mem_filter.mp hq
    have hqR : q ∈ R₂ := Finset.mem_filter.mpr ⟨hqm, hq2, hge2⟩
    have hqodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hqm).odd_of_ne_two hq2)
    have hv1 := val2_eq_one_of_mod4_eq_two (even_pow_mod4 hqodd hev)
    have hge5 := (hRdesc q hqR).1
    rw [hv1, pow_one] at hge5
    have hdvd := Finset.dvd_prod_of_mem
      (fun r => (1 + r ^ n.factorization r) / 2 ^ (1 + r ^ n.factorization r).factorization 2) hqR
    rw [hv1, pow_one] at hdvd
    exact ⟨hv1, hge5, hdvd.trans hRprod⟩
  have hb2 : R_odd1.card ≤ K₂ := by
    refine h2 n hn hv2 hS1ne (fun q hq => ?_) hbud
    obtain ⟨hqm, hq2, hge2, hodd, h4⟩ := Finset.mem_filter.mp hq
    obtain ⟨m, hm⟩ := hodd
    have hm1 : 1 ≤ m := by omega
    have hq3 : 3 ≤ q := by have := (Nat.prime_of_mem_primeFactors hqm).two_le; omega
    have hqodd : q % 2 = 1 := by omega
    have hv1 : (1 + q ^ n.factorization q).factorization 2 = 1 :=
      val2_eq_one_of_mod4_eq_two (by have := mod4_pow_eq1 q h4 (n.factorization q); omega)
    obtain ⟨w, hw_eq, hw_odd, hw7⟩ := odd_pow_add_one_factor q hqodd hq3 m
    exact ⟨by omega, hv1, w, hm.symm ▸ hw_eq, hw_odd, hw7 hm1⟩
  have hb3 : R_odd3.card ≤ K₃ := by
    refine h3 n hn hv2 hS1ne (fun q hq => ?_) hbud
    obtain ⟨hqm, hq2, hge2, hodd, h4⟩ := Finset.mem_filter.mp hq
    obtain ⟨m, hm⟩ := hodd
    have hm1 : 1 ≤ m := by omega
    have hq3 : 3 ≤ q := by have := (Nat.prime_of_mem_primeFactors hqm).two_le; omega
    have hqodd : q % 2 = 1 := by omega
    have hv2' : 2 ≤ (1 + q ^ n.factorization q).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (odd_pow_mod4_eq3 h4 ⟨m, hm⟩)
    obtain ⟨w, hw_eq, hw_odd, hw7⟩ := odd_pow_add_one_factor q hqodd hq3 m
    exact ⟨by omega, hv2', w, hm.symm ▸ hw_eq, hw_odd, hw7 hm1⟩
  change R₂.card ≤ K₁ + K₂ + K₃
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1
