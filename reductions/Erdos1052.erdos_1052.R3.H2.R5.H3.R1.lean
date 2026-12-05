import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5
import Mathlib

/-!
# 3-Adic Conservation Elimination of the Simple `2 (mod 3)` Reciprocal Tail (`R3.H2.R5.H3.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R3_H2_R5.H3` (uniform smallness `≤ 1 / 25` of the reciprocal
sum over exceptional odd prime factors `p > B` satisfying `2 ≤ v_p(n) ∨ p % 3 = 2`) by proving
unconditionally:

1. **Unitary product formula (`prod_eq_two_mul`)**: for every unitary perfect number `n`,
   `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
2. **Exact 3-adic cardinality cap on simple `2 (mod 3)` primes (`card_simple_mod3_le_val3`)**:
   every simple odd prime `p ∈ n.primeFactors` (`n.factorization p = 1`) with `p % 3 = 2` satisfies
   `3 ∣ 1 + p`, contributing at least `1` to `(2 * n).factorization 3 = n.factorization 3`.
   Consequently, the cardinality of all such primes is at most `n.factorization 3`.
3. **Explicit reciprocal tail bound (`sum_simple_mod3_tail_le`)**:
   summing `(p : ℝ)⁻¹` over simple `p ≡ 2 (mod 3)` exceeding `B` (`1 ≤ B`) yields at most
   `(n.factorization 3 : ℝ) / (B : ℝ)`. In particular, once `n.factorization 3 ≤ V₃` (`H1`),
   taking `B ≥ 50 * V₃ + 1` forces the entire simple `2 (mod 3)` tail to be at most `1 / 50`.

This decouples `R3.H2.R5.H3` cleanly into:
- `H1`: uniform upper bound `n.factorization 3 ≤ V₃` for unitary perfect numbers with `7 ≤ v₂(n)`;
- `H2`: uniform smallness `≤ 1 / 50` of the reciprocal tail over *repeated* odd primes `p > B₁`
  (`2 ≤ n.factorization p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1

open Finset
open scoped BigOperators

/-- Uniform upper bound on the 3-adic valuation `n.factorization 3` over unitary perfect numbers
with `7 ≤ padicValNat 2 n`. -/
def H1 : Prop :=
  ∃ V₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ padicValNat 2 n →
    n.factorization 3 ≤ V₃

/-- Uniform `≤ 1 / 50` reciprocal tail bound restricted purely to repeated odd prime factors
`p > B₁` (`2 ≤ n.factorization p`). -/
def H2 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ padicValNat 2 n →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 3).filter (fun p => 2 ≤ n.factorization p)).filter
      (fun p => B₁ < p), (p : ℝ)⁻¹ ≤ 1 / 50

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  set U := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors
  have hsum_U : ∑ d ∈ U, d = 2 * n := by
    have hmem_n : n ∈ U := by
      rw [mem_udiv, Nat.div_self hn.2]
      exact ⟨dvd_rfl, hn0, Nat.coprime_one_right n⟩
    have hprop : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hlt⟩, hd, hc⟩; exact ⟨hlt.ne, ⟨hd, hn0⟩, hc⟩
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by rw [h, zero_dvd_iff] at hd; exact hd)
        exact ⟨⟨hd0, lt_of_le_of_ne (Nat.le_of_dvd hn.2 hd) hne⟩, hd, hc⟩
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hprop, hn.1] at h1
    omega
  rw [← hsum_U, Finset.prod_one_add]
  symm
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0)
  · intro S hS
    exact ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS)
  · intro d hd
    obtain ⟨hdvd, _, hcop⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := fun h => hn0 (by rw [h, zero_dvd_iff] at hdvd; exact hdvd)
    have hsub := Nat.primeFactors_mono hdvd hn0
    refine Nat.eq_of_factorization_eq (ppart_ne_zero hsub) hd0 fun q => ?_
    rw [factorization_ppart hsub]
    split_ifs with hq
    · have hqP := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h =>
        hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqd h)
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.2 hdvd) (Nat.pos_of_ne_zero hd0)).ne'
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra hne
      exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr (Ne.symm hne))
  · intro S hS
    exact primeFactors_ppart (Finset.mem_powerset.mp hS)
  · intro d hd
    obtain ⟨hdvd, _, hcop⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := fun h => hn0 (by rw [h, zero_dvd_iff] at hdvd; exact hdvd)
    have hsub := Nat.primeFactors_mono hdvd hn0
    refine (Nat.eq_of_factorization_eq (ppart_ne_zero hsub) hd0 fun q => ?_).symm
    rw [factorization_ppart hsub]
    split_ifs with hq
    · have hqP := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h =>
        hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqd h)
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.2 hdvd) (Nat.pos_of_ne_zero hd0)).ne'
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra hne
      exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr (Ne.symm hne))

lemma card_simple_mod3_le_val3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ) :
    ((((n.primeFactors.erase 2).erase 3).filter
        (fun p => n.factorization p = 1 ∧ p % 3 = 2)).filter (fun p => B < p)).card ≤
      n.factorization 3 := by
  set S := (((n.primeFactors.erase 2).erase 3).filter
    (fun p => n.factorization p = 1 ∧ p % 3 = 2)).filter (fun p => B < p)
  have hsub : S ⊆ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hsum3 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 = n.factorization 3 := by
    have h1 := congrArg (fun m => m.factorization 3) (prod_eq_two_mul hn)
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h1
    exact h1
  calc
    S.card = ∑ _p ∈ S, 1 := by simp
    _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 3 := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpfac, hpmod⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [hpfac, pow_one]
          exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
    _ = n.factorization 3 := hsum3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5.H3 := by
  rintro ⟨V₃, hV₃⟩ ⟨B₁, hB₁⟩
  refine ⟨max B₁ (50 * V₃ + 1), fun n hn ha7 => ?_⟩
  set B := max B₁ (50 * V₃ + 1)
  set U := (n.primeFactors.erase 2).erase 3
  set E := (U.filter (fun p => 2 ≤ n.factorization p ∨ p % 3 = 2)).filter (fun p => B < p)
  set R := (U.filter (fun p => 2 ≤ n.factorization p)).filter (fun p => B < p)
  set S := (U.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)).filter (fun p => B < p)
  have hE_sub : E ⊆ R ∪ S := by
    intro p hp
    obtain ⟨hp1, hpB⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpU, hcond⟩ := Finset.mem_filter.mp hp1
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpU)
    have hpos : 1 ≤ n.factorization p :=
      (Nat.prime_of_mem_primeFactors hp_mem).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hp_mem)
    rcases hcond with hge2 | hmod2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpU, hge2⟩, hpB⟩)
    · by_cases hge2 : 2 ≤ n.factorization p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpU, hge2⟩, hpB⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpU, by omega, hmod2⟩, hpB⟩)
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    have hge2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
    have heq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2.1
    omega
  have hsum_le : ∑ p ∈ E, (p : ℝ)⁻¹ ≤ ∑ p ∈ R, (p : ℝ)⁻¹ + ∑ p ∈ S, (p : ℝ)⁻¹ := by
    calc ∑ p ∈ E, (p : ℝ)⁻¹
        ≤ ∑ p ∈ R ∪ S, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => by positivity)
      _ = ∑ p ∈ R, (p : ℝ)⁻¹ + ∑ p ∈ S, (p : ℝ)⁻¹ := Finset.sum_union hdisj
  have hR_le : ∑ p ∈ R, (p : ℝ)⁻¹ ≤ 1 / 50 := by
    have hRsub : R ⊆ (U.filter (fun p => 2 ≤ n.factorization p)).filter (fun p => B₁ < p) := by
      intro p hp
      obtain ⟨h1, hB⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h1, lt_of_le_of_lt (le_max_left _ _) hB⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hRsub (fun _ _ _ => by positivity)).trans (hB₁ n hn ha7)
  have hS_le : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1 / 50 := by
    have hB_ge : 50 * V₃ + 1 ≤ B := le_max_right _ _
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hcard_le : S.card ≤ V₃ := (card_simple_mod3_le_val3 hn B).trans (hV₃ n hn ha7)
    have hterm : ∀ p ∈ S, (p : ℝ)⁻¹ ≤ (B : ℝ)⁻¹ := by
      intro p hp
      have hpB : B < p := (Finset.mem_filter.mp hp).2
      have hle : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpB.le
      exact inv_anti₀ hB_pos hle
    calc ∑ p ∈ S, (p : ℝ)⁻¹
        ≤ ∑ _p ∈ S, (B : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (B : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V₃ : ℝ) * (B : ℝ)⁻¹ := by
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ ≤ 1 / 50 := by
            rw [mul_inv_le_iff₀ hB_pos]
            have h50 : (50 * V₃ + 1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
            linarith
  change ∑ p ∈ E, (p : ℝ)⁻¹ ≤ 1 / 25
  linarith

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1
