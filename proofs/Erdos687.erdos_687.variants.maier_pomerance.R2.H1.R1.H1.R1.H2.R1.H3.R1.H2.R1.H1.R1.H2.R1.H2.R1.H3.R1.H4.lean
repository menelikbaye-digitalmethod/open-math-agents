import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.ZMod

open scoped BigOperators

namespace PZ1Sieve

lemma residue_class_card_le (J m j : ℕ) (hm : 0 < m) :
    ((Finset.range J).filter fun k => k % m = j % m).card ≤ J / m + 1 := by
  have h := Nat.count_modEq_card J hm j
  rw [Nat.count_eq_card_filter_range] at h
  change ((Finset.range J).filter fun k => k % m = j % m).card = _ at h
  rw [h]
  split_ifs <;> omega

lemma offDiagonal_residue_card_le (J m j : ℕ) (hm : 0 < m) (hj : j < J) :
    ((Finset.range J).filter fun k => j ≠ k ∧ j % m = k % m).card ≤ J / m := by
  let s := (Finset.range J).filter fun k => k % m = j % m
  have hjmem : j ∈ s := by simp only [s, Finset.mem_filter, Finset.mem_range, and_true]; exact hj
  have hcard := Finset.card_erase_add_one hjmem
  have hbound := residue_class_card_le J m j hm
  have hset : ((Finset.range J).filter fun k => j ≠ k ∧ j % m = k % m) = s.erase j := by
    ext k
    simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hk, hne, heq⟩
      exact ⟨Ne.symm hne, hk, heq.symm⟩
    · rintro ⟨hne, hk, heq⟩
      exact ⟨hk, Ne.symm hne, heq.symm⟩
  rw [hset]
  change s.card ≤ J / m + 1 at hbound
  omega

lemma pairCongruence_card_le_div (J m : ℕ) (hm : 0 < m) :
    (((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ v.1 % m = v.2 % m).card ≤ J * (J / m) := by
  have hcard : (((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ v.1 % m = v.2 % m).card =
      ∑ j ∈ Finset.range J,
        ((Finset.range J).filter fun k => j ≠ k ∧ j % m = k % m).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hcard]
  calc
    _ ≤ ∑ _j ∈ Finset.range J, J / m := by
      apply Finset.sum_le_sum
      intro j hj
      exact offDiagonal_residue_card_le J m j hm (Finset.mem_range.mp hj)
    _ = J * (J / m) := by simp

lemma pairCongruence_card_mul_le (J m : ℕ) (hm : 0 < m) :
    m * (((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ v.1 % m = v.2 % m).card ≤ J ^ 2 := by
  calc
    _ ≤ m * (J * (J / m)) := Nat.mul_le_mul_left m (pairCongruence_card_le_div J m hm)
    _ = J * ((J / m) * m) := by ac_rfl
    _ ≤ J * J := Nat.mul_le_mul_left J (Nat.div_mul_le_self J m)
    _ = J ^ 2 := by rw [pow_two]

lemma pairCongruence_card_real_le (J m : ℕ) (hm : 0 < m) :
    ((((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ v.1 % m = v.2 % m).card : ℝ) ≤ (J : ℝ) ^ 2 / m := by
  have h := pairCongruence_card_mul_le J m hm
  have hcast : (m : ℝ) * ((((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ v.1 % m = v.2 % m).card : ℝ) ≤ (J : ℝ) ^ 2 := by
    exact_mod_cast h
  apply (le_div_iff₀ (show (0 : ℝ) < m by exact_mod_cast hm)).mpr
  simpa only [mul_comm] using hcast

end PZ1Sieve

open scoped BigOperators

namespace PZ1Sieve

lemma prime_prod_modEq_iff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j k : ℕ) :
    j % (∏ p ∈ P, p) = k % (∏ p ∈ P, p) ↔ ∀ p ∈ P, j % p = k % p := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | @insert p P hp ih =>
    have hprime : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ P, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.coprime_primes hprime (hP' q hq)).mpr
      intro heq
      exact hp (heq.symm ▸ hq)
    rw [Finset.prod_insert hp]
    constructor
    · intro h
      have hh : Nat.ModEq p j k ∧ Nat.ModEq (∏ q ∈ P, q) j k :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr h
      intro q hq
      rcases Finset.mem_insert.mp hq with hq | hq
      · subst q
        exact hh.1
      · exact (ih hP').mp hh.2 q hq
    · intro h
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      exact ⟨h p (Finset.mem_insert_self p P),
        (ih hP').mpr (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

lemma prime_prod_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < ∏ p ∈ P, p := by
  apply Finset.prod_pos
  intro p hp
  exact (hP p hp).pos

lemma pairPrimeCongruence_card_mul_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (J : ℕ) :
    (∏ p ∈ P, p) * (((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ ∀ p ∈ P, v.1 % p = v.2 % p).card ≤ J ^ 2 := by
  simpa only [prime_prod_modEq_iff P hP] using
    pairCongruence_card_mul_le J (∏ p ∈ P, p) (prime_prod_pos P hP)

lemma pairPrimeCongruence_card_real_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (J : ℕ) :
    ((((Finset.range J) ×ˢ (Finset.range J)).filter
      fun v => v.1 ≠ v.2 ∧ ∀ p ∈ P, v.1 % p = v.2 % p).card : ℝ) ≤
      (J : ℝ) ^ 2 / (∏ p ∈ P, p : ℕ) := by
  simpa only [prime_prod_modEq_iff P hP] using
    pairCongruence_card_real_le J (∏ p ∈ P, p) (prime_prod_pos P hP)

end PZ1Sieve

open Finset

namespace PZ1Sieve

noncomputable def sieveDensity (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

noncomputable def pairDensity (P : Finset ℕ) (j k : ℕ) : ℝ :=
  ∏ p ∈ P, (((p : ℝ) - 2) / (p : ℝ) +
    if j % p = k % p then (p : ℝ)⁻¹ else 0)

lemma sieveDensity_pos (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    0 < sieveDensity P := by
  apply Finset.prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (hP p hp)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

lemma sieveDensity_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    sieveDensity P ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    have h : (1 : ℝ) < p := by exact_mod_cast (hP p hp)
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).le
  · intro p hp
    exact sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg p))

lemma pairDensity_self (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    pairDensity P j j = sieveDensity P := by
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hP p hp))
  simp only [ite_true]
  field_simp
  <;> ring

lemma pairDensity_nonneg (P : Finset ℕ) (j k : ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    0 ≤ pairDensity P j k := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
  apply add_nonneg (div_nonneg (sub_nonneg.mpr hp2) (Nat.cast_nonneg p))
  split_ifs <;> positivity

lemma finite_centered_square_sum {α : Type*} (F : Finset α) (C : α → ℝ) (μ : ℝ) :
    (∑ v ∈ F, (C v - μ) ^ 2) =
      (∑ v ∈ F, (C v) ^ 2) - 2 * μ * (∑ v ∈ F, C v) + (F.card : ℝ) * μ ^ 2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h : (∑ v ∈ F, 2 * C v * μ) = 2 * μ * ∑ v ∈ F, C v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [h]

lemma finite_variance_of_moments {α : Type*} (F : Finset α) (C : α → ℝ) (μ : ℝ)
    (hfirst : (∑ v ∈ F, C v) = (F.card : ℝ) * μ)
    (hsecond : (∑ v ∈ F, (C v) ^ 2) ≤ (F.card : ℝ) * (μ ^ 2 + μ)) :
    (∑ v ∈ F, (C v - μ) ^ 2) ≤ (F.card : ℝ) * μ := by
  rw [finite_centered_square_sum, hfirst]
  calc
    (∑ v ∈ F, C v ^ 2) - 2 * μ * ((F.card : ℝ) * μ) + (F.card : ℝ) * μ ^ 2 ≤
        (F.card : ℝ) * (μ ^ 2 + μ) - 2 * μ * ((F.card : ℝ) * μ) +
          (F.card : ℝ) * μ ^ 2 := by gcongr
    _ = (F.card : ℝ) * μ := by ring

lemma finite_chebyshev_mean {α : Type*} (F : Finset α) (C : α → ℝ) (μ η : ℝ)
    (hF : 0 < F.card) (hμ : 0 < μ) (hη : 0 < η)
    (hvariance : (∑ v ∈ F, (C v - μ) ^ 2) ≤ (F.card : ℝ) * μ) :
    letI : DecidablePred (fun v => η * μ ≤ |C v - μ|) := Classical.decPred _
    ((F.filter fun v => η * μ ≤ |C v - μ|).card : ℝ) / (F.card : ℝ) ≤
      1 / (η ^ 2 * μ) := by
  classical
  let B := F.filter fun v => η * μ ≤ |C v - μ|
  have hthreshold : 0 ≤ η * μ := (mul_pos hη hμ).le
  have hbad : (B.card : ℝ) * (η * μ) ^ 2 ≤ (F.card : ℝ) * μ := by
    calc
      (B.card : ℝ) * (η * μ) ^ 2 = ∑ v ∈ B, (η * μ) ^ 2 := by simp
      _ ≤ ∑ v ∈ B, (C v - μ) ^ 2 := by
        apply Finset.sum_le_sum
        intro v hv
        have habs := (Finset.mem_filter.mp hv).2
        have hs := (sq_le_sq₀ hthreshold (abs_nonneg (C v - μ))).mpr habs
        simpa only [sq_abs] using hs
      _ ≤ ∑ v ∈ F, (C v - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro v hv hvB
          exact sq_nonneg _)
      _ ≤ (F.card : ℝ) * μ := hvariance
  have hFreal : (0 : ℝ) < F.card := by exact_mod_cast hF
  have hdenom : 0 < η ^ 2 * μ := mul_pos (sq_pos_of_pos hη) hμ
  rw [div_le_div_iff₀ hFreal hdenom, one_mul]
  change (B.card : ℝ) * (η ^ 2 * μ) ≤ (F.card : ℝ)
  apply (mul_le_mul_iff_right₀ hμ).mp
  calc
    μ * ((B.card : ℝ) * (η ^ 2 * μ)) = (B.card : ℝ) * (η * μ) ^ 2 := by ring
    _ ≤ (F.card : ℝ) * μ := hbad
    _ = μ * (F.card : ℝ) := mul_comm _ _

end PZ1Sieve

open Finset

namespace PZ1Sieve

noncomputable def pairWeight (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ P \ S, ((p : ℝ) - 2) / (p : ℝ)

lemma congruence_indicator_product (S : Finset ℕ) (j k : ℕ) :
    (∏ p ∈ S, if j % p = k % p then (p : ℝ)⁻¹ else 0) =
      if ∀ p ∈ S, j % p = k % p then ∏ p ∈ S, (p : ℝ)⁻¹ else 0 := by
  classical
  by_cases h : ∀ p ∈ S, j % p = k % p
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_pos (h p hp)]
  · rw [if_neg h]
    push Not at h
    obtain ⟨p, hp, hne⟩ := h
    apply Finset.prod_eq_zero hp
    rw [if_neg hne]

lemma pairDensity_powerset (P : Finset ℕ) (j k : ℕ) :
    pairDensity P j k =
      ∑ S ∈ P.powerset, if ∀ p ∈ S, j % p = k % p then pairWeight P S else 0 := by
  classical
  calc
    pairDensity P j k =
        ∏ p ∈ P, ((if j % p = k % p then (p : ℝ)⁻¹ else 0) +
          ((p : ℝ) - 2) / (p : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact add_comm _ _
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S, if j % p = k % p then (p : ℝ)⁻¹ else 0) *
          ∏ p ∈ P \ S, ((p : ℝ) - 2) / (p : ℝ) := Finset.prod_add _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [congruence_indicator_product]
      split_ifs <;> simp only [pairWeight, zero_mul]

lemma pairWeight_nonneg (P S : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    0 ≤ pairWeight P S := by
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    exact inv_nonneg.mpr (Nat.cast_nonneg p)
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p (Finset.mem_sdiff.mp hp).1
    exact div_nonneg (sub_nonneg.mpr hp2) (Nat.cast_nonneg p)

lemma pairWeight_div_product (P S : Finset ℕ) :
    pairWeight P S / (∏ p ∈ S, p : ℕ) =
      (∏ p ∈ S, ((p : ℝ)⁻¹) ^ 2) * ∏ p ∈ P \ S, ((p : ℝ) - 2) / (p : ℝ) := by
  unfold pairWeight
  rw [Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  rw [Finset.prod_pow]
  ring

lemma pairWeight_sum_div_product (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    (∑ S ∈ P.powerset, pairWeight P S / (∏ p ∈ S, p : ℕ)) =
      (sieveDensity P) ^ 2 := by
  simp_rw [pairWeight_div_product]
  unfold sieveDensity
  rw [← Finset.prod_add, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hP p hp))
  field_simp
  <;> ring

lemma pairDensity_sum_powerset (P : Finset ℕ) (J : ℕ) :
    (∑ v ∈ ((range J) ×ˢ (range J)).filter (fun v => v.1 ≠ v.2),
      pairDensity P v.1 v.2) =
      ∑ S ∈ P.powerset, pairWeight P S *
        ((((range J) ×ˢ (range J)).filter
          fun v => v.1 ≠ v.2 ∧ ∀ p ∈ S, v.1 % p = v.2 % p).card : ℝ) := by
  classical
  simp_rw [pairDensity_powerset]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← Finset.sum_filter]
  simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma pairDensity_offDiagonal_sum_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (J : ℕ) :
    (∑ v ∈ ((range J) ×ˢ (range J)).filter (fun v => v.1 ≠ v.2),
      pairDensity P v.1 v.2) ≤ (J : ℝ) ^ 2 * (sieveDensity P) ^ 2 := by
  rw [pairDensity_sum_powerset]
  calc
    (∑ S ∈ P.powerset, pairWeight P S *
        ((((range J) ×ˢ (range J)).filter
          fun v => v.1 ≠ v.2 ∧ ∀ p ∈ S, v.1 % p = v.2 % p).card : ℝ)) ≤
        ∑ S ∈ P.powerset, pairWeight P S * ((J : ℝ) ^ 2 / (∏ p ∈ S, p : ℕ)) := by
      apply Finset.sum_le_sum
      intro S hS
      have hsub := Finset.mem_powerset.mp hS
      exact mul_le_mul_of_nonneg_left
        (pairPrimeCongruence_card_real_le S (fun p hp => hP p (hsub hp)) J)
        (pairWeight_nonneg P S (fun p hp => (hP p hp).two_le))
    _ = (J : ℝ) ^ 2 * ∑ S ∈ P.powerset, pairWeight P S / (∏ p ∈ S, p : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = (J : ℝ) ^ 2 * (sieveDensity P) ^ 2 := by
      rw [pairWeight_sum_div_product P (fun p hp => (hP p hp).pos)]

end PZ1Sieve

open Finset
open scoped Classical

namespace PZ1Sieve

noncomputable def survivorCount {α : Type*} (J : ℕ) (surv : ℕ → α → Prop) (v : α) : ℝ := by
  classical
  exact (((range J).filter fun j => surv j v).card : ℝ)

lemma survivorCount_eq_sum {α : Type*} (J : ℕ) (surv : ℕ → α → Prop) (v : α) :
    survivorCount J surv v = ∑ j ∈ range J, if surv j v then (1 : ℝ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [survivorCount]

lemma survivorCount_sum {α : Type*} (F : Finset α) (J : ℕ) (surv : ℕ → α → Prop) :
    (∑ v ∈ F, survivorCount J surv v) =
      ∑ j ∈ range J, (by classical exact ((F.filter fun v => surv j v).card : ℝ)) := by
  classical
  simp_rw [survivorCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  simp

lemma sieve_indicator_mul (A B : Prop) [Decidable A] [Decidable B] :
    (if A then (1 : ℝ) else 0) * (if B then (1 : ℝ) else 0) =
      if A ∧ B then (1 : ℝ) else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

lemma survivorCount_sq_eq_sum {α : Type*} (J : ℕ) (surv : ℕ → α → Prop) (v : α) :
    (survivorCount J surv v) ^ 2 =
      ∑ jk ∈ ((range J) ×ˢ (range J)),
        if surv jk.1 v ∧ surv jk.2 v then (1 : ℝ) else 0 := by
  classical
  rw [survivorCount_eq_sum, pow_two, Finset.sum_mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  exact sieve_indicator_mul _ _

lemma survivorCount_square_sum {α : Type*} (F : Finset α) (J : ℕ)
    (surv : ℕ → α → Prop) :
    (∑ v ∈ F, (survivorCount J surv v) ^ 2) =
      ∑ jk ∈ ((range J) ×ˢ (range J)),
        (by classical exact ((F.filter fun v => surv jk.1 v ∧ surv jk.2 v).card : ℝ)) := by
  classical
  simp_rw [survivorCount_sq_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jk hjk
  rw [← Finset.sum_filter]
  simp

lemma pairDensity_diagonal_sum (P : Finset ℕ) (J : ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    (∑ v ∈ ((range J) ×ˢ (range J)).filter (fun v => v.1 = v.2),
      pairDensity P v.1 v.2) = (J : ℝ) * sieveDensity P := by
  classical
  rw [Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ j ∈ range J,
      (∑ k ∈ range J, if j = k then pairDensity P j k else 0) = sieveDensity P := by
    intro j hj
    rw [Finset.sum_eq_single j]
    · simpa using pairDensity_self P j hP
    · intro k hk hkj
      exact if_neg (Ne.symm hkj)
    · intro hnot
      exact (hnot hj).elim
  calc
    (∑ j ∈ range J, ∑ k ∈ range J,
        if j = k then pairDensity P j k else 0) =
        ∑ _j ∈ range J, sieveDensity P := Finset.sum_congr rfl hinner
    _ = (J : ℝ) * sieveDensity P := by simp

lemma pairDensity_total_sum_le (P : Finset ℕ) (J : ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ v ∈ ((range J) ×ˢ (range J)), pairDensity P v.1 v.2) ≤
      ((J : ℝ) * sieveDensity P) ^ 2 + (J : ℝ) * sieveDensity P := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((range J) ×ˢ (range J)) (fun v : ℕ × ℕ => v.1 = v.2)
    (fun v : ℕ × ℕ => pairDensity P v.1 v.2)
  rw [← hsplit, pairDensity_diagonal_sum P J (fun p hp => (hP p hp).pos)]
  have h := pairDensity_offDiagonal_sum_le P hP J
  calc
    (J : ℝ) * sieveDensity P +
        (∑ v ∈ ((range J) ×ˢ (range J)).filter (fun v => ¬v.1 = v.2),
          pairDensity P v.1 v.2) ≤
        (J : ℝ) * sieveDensity P + (J : ℝ) ^ 2 * sieveDensity P ^ 2 := add_le_add le_rfl h
    _ = ((J : ℝ) * sieveDensity P) ^ 2 + (J : ℝ) * sieveDensity P := by ring

lemma survivorCount_variance_bound {α : Type*} (F : Finset α) (J : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (surv : ℕ → α → Prop)
    (hfirst : ∀ j : ℕ, (by classical exact ((F.filter fun v => surv j v).card : ℝ)) =
      (F.card : ℝ) * sieveDensity P)
    (hpair : ∀ j k : ℕ,
      (by classical exact ((F.filter fun v => surv j v ∧ surv k v).card : ℝ)) =
        (F.card : ℝ) * pairDensity P j k) :
    (∑ v ∈ F, (survivorCount J surv v - (J : ℝ) * sieveDensity P) ^ 2) ≤
      (F.card : ℝ) * ((J : ℝ) * sieveDensity P) := by
  apply finite_variance_of_moments
  · rw [survivorCount_sum]
    simp_rw [hfirst]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · rw [survivorCount_square_sum]
    simp_rw [hpair]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pairDensity_total_sum_le P J hP) (Nat.cast_nonneg F.card)

end PZ1Sieve

open Filter Finset
open scoped Topology

namespace PZ1Sieve

noncomputable def primeProduct (w : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊w⌋₊, (1 - (p : ℝ)⁻¹)

lemma primeProduct_pos (w : ℝ) : 0 < primeProduct w := by
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hp1)

lemma primeProduct_nonneg (w : ℝ) : 0 ≤ primeProduct w :=
  (primeProduct_pos w).le

lemma nat_div_le_factorization_factorial {p n : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
  simpa only [pow_one] using
    (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i))
      (show 1 ∈ Finset.Ico 1 (Nat.log p n + 2) by simp))

lemma real_div_le_twice_nat_div {p n : ℕ} (hp : 0 < p) (hpn : p ≤ n) :
    (n : ℝ) / p ≤ 2 * (n / p : ℕ) := by
  have hq : 1 ≤ n / p := Nat.div_pos hpn hp
  have hm := Nat.mod_lt n hp
  have he := Nat.div_add_mod n p
  have hpq : p ≤ p * (n / p) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hq
  have hn : n ≤ 2 * p * (n / p) := by nlinarith [hpq]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  apply (div_le_iff₀ hpr).mpr
  exact_mod_cast (by nlinarith [hn] : n ≤ 2 * (n / p) * p)

lemma primeFactors_factorial_eq (n : ℕ) : n.factorial.primeFactors = Nat.primesLE n := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hdiv, _⟩
    exact ⟨hp.dvd_factorial.mp hdiv, hp⟩
  · rintro ⟨hpn, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hpn, Nat.factorial_ne_zero n⟩

lemma sum_prime_log_div_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log p / p) ≤ 2 * Real.log n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hsum :
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) ≤
        2 * Real.log (n.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      primeFactors_factorial_eq, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hval : (n : ℝ) / p ≤ 2 * (n.factorial.factorization p : ℝ) := by
      refine (real_div_le_twice_nat_div hprime.pos hpn).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast nat_div_le_factorization_factorial hprime)
        (by norm_num)
    convert mul_le_mul_of_nonneg_right hval hlog using 1 <;> ring
  have hfac : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    calc
      Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
          (by exact_mod_cast Nat.factorial_le_pow n)
      _ = _ := Real.log_pow _ _
  apply (mul_le_mul_iff_right₀ hnpos).mp
  calc
    (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) ≤
        2 * Real.log (n.factorial : ℝ) := hsum
    _ ≤ 2 * ((n : ℝ) * Real.log n) := mul_le_mul_of_nonneg_left hfac (by norm_num)
    _ = (n : ℝ) * (2 * Real.log n) := by ring

end PZ1Sieve

open Filter Finset
open scoped Topology

namespace PZ1Sieve

lemma neg_twice_le_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - (1 - x)⁻¹ = -x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  rw [heq] at hlog
  apply le_trans _ hlog
  apply (le_div_iff₀ hpos).mpr
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxhalf)]

lemma one_sub_mul_exp_neg_le {x u : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2)
    (hu : 0 ≤ u) :
    1 - x * Real.exp (-u) ≤ (1 - x) * Real.exp (2 * x * u) := by
  have hpos : 0 ≤ 1 - x := by linarith
  have hxexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) hx
  have hsmall : 0 ≤ 1 - 2 * x := by linarith
  have hprod := mul_nonneg (mul_nonneg hx hu) hsmall
  calc
    1 - x * Real.exp (-u) ≤ (1 - x) + x * u := by nlinarith [hxexp]
    _ ≤ (1 - x) * (1 + 2 * x * u) := by nlinarith [hprod]
    _ ≤ (1 - x) * Real.exp (2 * x * u) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [add_comm] using (Real.add_one_le_exp (2 * x * u))) hpos

lemma log_prime_factor_lower {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    -2 * (p : ℝ) ^ (-1 - δ) - 2 * δ * (Real.log p / p) ≤
      Real.log (1 - (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hinv0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
  have hinvhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hpow0 : 0 ≤ (p : ℝ) ^ (-1 - δ) := Real.rpow_nonneg hp0.le _
  have hpowhalf : (p : ℝ) ^ (-1 - δ) ≤ 1 / 2 := by
    apply le_trans _ hinvhalf
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hpow : (p : ℝ) ^ (-1 - δ) =
      (p : ℝ)⁻¹ * Real.exp (-(δ * Real.log p)) := by
    rw [Real.rpow_def_of_pos hp0]
    rw [show Real.log p * (-1 - δ) = -Real.log p + -(δ * Real.log p) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hp0]
  have hcmp := one_sub_mul_exp_neg_le hinv0 hinvhalf (mul_nonneg hδ.le hlogp)
  rw [← hpow] at hcmp
  have hsmallpos : 0 < 1 - (p : ℝ) ^ (-1 - δ) := by linarith
  have hfactorpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hlogcmp := Real.log_le_log hsmallpos hcmp
  rw [Real.log_mul hfactorpos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlogcmp
  have hlower := neg_twice_le_log_one_sub hpow0 hpowhalf
  rw [div_eq_mul_inv]
  nlinarith [hlower, hlogcmp]

lemma primeProduct_log_lower (w δ : ℝ) (hw : 2 ≤ w) (hδ : 0 < δ) :
    -2 * (∑' m : ℕ, (m : ℝ) ^ (-1 - δ)) - 4 * δ * Real.log w ≤
      Real.log (primeProduct w) := by
  have hw0 : 0 ≤ w := by linarith
  have hn : 2 ≤ ⌊w⌋₊ := by exact (Nat.le_floor_iff hw0).mpr (by exact_mod_cast hw)
  have hn0 : (0 : ℝ) < (⌊w⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊w⌋₊ by omega)
  have hsum := sum_prime_log_div_le ⌊w⌋₊ hn
  have hlogmono : Real.log (⌊w⌋₊ : ℝ) ≤ Real.log w :=
    Real.log_le_log hn0 (Nat.floor_le hw0)
  have hweighted : (∑ p ∈ Nat.primesLE ⌊w⌋₊, Real.log p / p) ≤ 2 * Real.log w :=
    hsum.trans (mul_le_mul_of_nonneg_left hlogmono (by norm_num))
  have hsummable : Summable (fun m : ℕ => (m : ℝ) ^ (-1 - δ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hseries : (∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ) ^ (-1 - δ)) ≤
      ∑' m : ℕ, (m : ℝ) ^ (-1 - δ) :=
    hsummable.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hlocal := Finset.sum_le_sum (s := Nat.primesLE ⌊w⌋₊)
    (fun p hp => log_prime_factor_lower (Nat.mem_primesLE.mp hp).2 hδ)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlocal
  have hprodlog : Real.log (primeProduct w) =
      ∑ p ∈ Nat.primesLE ⌊w⌋₊, Real.log (1 - (p : ℝ)⁻¹) := by
    unfold primeProduct
    apply Real.log_prod
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact (sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hp1)).ne'
  rw [hprodlog]
  have hδweighted := mul_le_mul_of_nonneg_left hweighted (show 0 ≤ 2 * δ by positivity)
  linarith

lemma primeProduct_power_lower_bound (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 2 ≤ w →
      C * w ^ (a / 2) ≤ w ^ a * primeProduct w := by
  let δ : ℝ := a / 8
  let Z : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-1 - δ)
  refine ⟨Real.exp (-2 * Z), Real.exp_pos _, ?_⟩
  intro w hw
  have hwpos : 0 < w := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog := primeProduct_log_lower w δ hw hδ
  have hexp : Real.exp (-2 * Z - 4 * δ * Real.log w) ≤ primeProduct w := by
    rw [← Real.exp_log (primeProduct_pos w)]
    exact Real.exp_le_exp.mpr hlog
  calc
    Real.exp (-2 * Z) * w ^ (a / 2) =
        w ^ a * Real.exp (-2 * Z - 4 * δ * Real.log w) := by
      rw [Real.rpow_def_of_pos hwpos, Real.rpow_def_of_pos hwpos,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [δ]
      ring
    _ ≤ w ^ a * primeProduct w :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hwpos.le _)

theorem primeProduct_power_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun w : ℝ => w ^ a * primeProduct w) atTop atTop := by
  obtain ⟨C, hC, hbound⟩ := primeProduct_power_lower_bound a ha
  apply tendsto_atTop_mono' atTop ((eventually_ge_atTop (2 : ℝ)).mono fun w hw => hbound w hw)
  exact (tendsto_rpow_atTop (show 0 < a / 2 by positivity)).const_mul_atTop hC

end PZ1Sieve

open Filter Finset
open scoped Topology

namespace PZ1Sieve

lemma survivorCount_prime_chebyshev {α : Type*} (F : Finset α) (J : ℕ)
    (w η : ℝ) (surv : ℕ → α → Prop) (hF : 0 < F.card) (hJ : 0 < J)
    (hη : 0 < η)
    (hfirst : ∀ j : ℕ, (by classical exact ((F.filter fun v => surv j v).card : ℝ)) =
      (F.card : ℝ) * primeProduct w)
    (hpair : ∀ j k : ℕ,
      (by classical exact ((F.filter fun v => surv j v ∧ surv k v).card : ℝ)) =
        (F.card : ℝ) * pairDensity (Nat.primesLE ⌊w⌋₊) j k) :
    letI : DecidablePred (fun v => η * ((J : ℝ) * primeProduct w) ≤
      |survivorCount J surv v - (J : ℝ) * primeProduct w|) := Classical.decPred _
    ((F.filter fun v => η * ((J : ℝ) * primeProduct w) ≤
      |survivorCount J surv v - (J : ℝ) * primeProduct w|).card : ℝ) /
        (F.card : ℝ) ≤ 1 / (η ^ 2 * ((J : ℝ) * primeProduct w)) := by
  classical
  have hvariance :
      (∑ v ∈ F, (survivorCount J surv v - (J : ℝ) * primeProduct w) ^ 2) ≤
        (F.card : ℝ) * ((J : ℝ) * primeProduct w) :=
    survivorCount_variance_bound F J (Nat.primesLE ⌊w⌋₊)
      (fun p hp => (Nat.mem_primesLE.mp hp).2) surv hfirst hpair
  have hμ : 0 < (J : ℝ) * primeProduct w :=
    mul_pos (by exact_mod_cast hJ) (primeProduct_pos w)
  exact finite_chebyshev_mean F (survivorCount J surv)
    ((J : ℝ) * primeProduct w) η hF hμ hη hvariance

lemma eventually_primeProduct_chebyshev (a η τ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧ ∀ J : ℕ, w ^ a ≤ (J : ℝ) →
      0 < J ∧ 1 / (η ^ 2 * ((J : ℝ) * primeProduct w)) ≤ τ := by
  have hlarge : ∀ᶠ w : ℝ in atTop,
      1 / τ ≤ η ^ 2 * (w ^ a * primeProduct w) :=
    ((primeProduct_power_tendsto a ha).const_mul_atTop (sq_pos_of_pos hη)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlarge] with w hw hlarge
  refine ⟨hw, ?_⟩
  intro J hJ
  have hwpos : 0 < w := by linarith
  have hJreal : (0 : ℝ) < J := (Real.rpow_pos_of_pos hwpos a).trans_le hJ
  have hJnat : 0 < J := by exact_mod_cast hJreal
  have hμ : 0 < (J : ℝ) * primeProduct w := mul_pos hJreal (primeProduct_pos w)
  have hdenom : 0 < η ^ 2 * ((J : ℝ) * primeProduct w) :=
    mul_pos (sq_pos_of_pos hη) hμ
  have hlargeJ : 1 / τ ≤ η ^ 2 * ((J : ℝ) * primeProduct w) :=
    hlarge.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hJ (primeProduct_nonneg w)) (sq_nonneg η))
  refine ⟨hJnat, (div_le_iff₀ hdenom).mpr ?_⟩
  calc
    1 ≤ (η ^ 2 * ((J : ℝ) * primeProduct w)) * τ :=
      (div_le_iff₀ hτ).mp hlargeJ
    _ = τ * (η ^ 2 * ((J : ℝ) * primeProduct w)) := mul_comm _ _

theorem eventually_survivorCount_concentration (a η τ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧ ∀ {α : Type*} (F : Finset α)
      (surv : ℕ → α → Prop),
      (∀ j : ℕ, (by classical exact ((F.filter fun v => surv j v).card : ℝ)) =
        (F.card : ℝ) * primeProduct w) →
      (∀ j k : ℕ,
        (by classical exact ((F.filter fun v => surv j v ∧ surv k v).card : ℝ)) =
          (F.card : ℝ) * pairDensity (Nat.primesLE ⌊w⌋₊) j k) →
      ∀ J : ℕ, w ^ a ≤ (J : ℝ) →
      letI : DecidablePred (fun v => η * ((J : ℝ) * primeProduct w) ≤
        |survivorCount J surv v - (J : ℝ) * primeProduct w|) := Classical.decPred _
      ((F.filter fun v => η * ((J : ℝ) * primeProduct w) ≤
        |survivorCount J surv v - (J : ℝ) * primeProduct w|).card : ℝ) /
          (F.card : ℝ) ≤ τ := by
  classical
  filter_upwards [eventually_primeProduct_chebyshev a η τ ha hη hτ] with w hw
  refine ⟨hw.1, ?_⟩
  intro α F surv hfirst hpair J hJ
  obtain ⟨hJpos, hbound⟩ := hw.2 J hJ
  by_cases hF : F.card = 0
  · have hFe : F = ∅ := Finset.card_eq_zero.mp hF
    simp only [hFe, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hτ.le
  · exact (survivorCount_prime_chebyshev F J w η surv (Nat.pos_of_ne_zero hF)
      hJpos hη hfirst hpair).trans hbound

end PZ1Sieve

open Finset

namespace PZ1Sieve

lemma modEq_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {a b : ℕ} (h : ∀ p ∈ P, Nat.ModEq p a b) :
    Nat.ModEq (∏ p ∈ P, p) a b := by
  induction P using Finset.induction_on with
  | empty => exact Nat.modEq_one
  | @insert p P hp ih =>
      have hprime : p.Prime := hP p (by simp)
      have hprest : ∀ q ∈ P, q.Prime := fun q hq => hP q (by simp [hq])
      have hcop : p.Coprime (∏ q ∈ P, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hprime (hprest q hq)).mpr (by
          intro heq
          exact hp (heq ▸ hq))
      rw [Finset.prod_insert hp]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨h p (by simp), ih hprest (fun q hq => h q (by simp [hq]))⟩

lemma card_residue_constraints (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ P, B p ⊆ Finset.range p) :
    ((Finset.range (∏ p ∈ P, p)).filter
      (fun n => ∀ p ∈ P, n % p ∈ B p)).card = ∏ p ∈ P, (B p).card := by
  classical
  rw [← Finset.prod_coe_sort P (fun p => (B p).card), ← Fintype.card_piFinset]
  apply Finset.card_bij (fun n _ (p : P) => n % p.1)
  · intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    exact (Finset.mem_filter.mp hn).2 p.1 p.2
  · intro n hn m hm hnm
    have heq : Nat.ModEq (∏ p ∈ P, p) n m := by
      apply modEq_prime_product P hP
      intro p hp
      exact congrFun hnm ⟨p, hp⟩
    exact heq.eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  · intro f hf
    have hf' : ∀ p : P, f p ∈ B p.1 := Fintype.mem_piFinset.mp hf
    have hpos : ∀ p ∈ (Finset.univ : Finset P), (p : ℕ) ≠ 0 := by
      intro p hp
      exact (hP p.1 p.2).ne_zero
    have hcop : Set.Pairwise (↑(Finset.univ : Finset P) : Set P)
        (fun (p q : P) => (p : ℕ).Coprime (q : ℕ)) := by
      intro p hp q hq hpq
      apply (Nat.coprime_primes (hP p.1 p.2) (hP q.1 q.2)).mpr
      intro heq
      exact hpq (Subtype.ext heq)
    let n := Nat.chineseRemainderOfFinset f (fun p : P => p.1) Finset.univ hpos hcop
    have hnlt : (n : ℕ) < ∏ p ∈ P, p := by
      have hnlt' := Nat.chineseRemainderOfFinset_lt_prod f (fun p : P => p.1) hpos hcop
      rw [← Finset.prod_coe_sort P (fun p : ℕ => p)]
      exact hnlt'
    have hnf : ∀ p : P, (n : ℕ) % p.1 = f p := by
      intro p
      have hmod := n.property p (Finset.mem_univ p)
      have hflt : f p < p.1 := Finset.mem_range.mp (hB p.1 p.2 (hf' p))
      change (n : ℕ) % p.1 = f p % p.1 at hmod
      exact hmod.trans (Nat.mod_eq_of_lt hflt)
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnlt, ?_⟩, ?_⟩
    · intro p hp
      rw [hnf ⟨p, hp⟩]
      exact hf' ⟨p, hp⟩
    · funext p
      exact hnf p

noncomputable def residueSet (P : Finset ℕ) (g : ∀ p : ℕ, ZMod p → Prop) : Finset ℕ := by
  classical
  exact (Finset.range (∏ p ∈ P, p)).filter fun n => ∀ p ∈ P, g p (n : ZMod p)

noncomputable def localResidueSet (p : ℕ) (g : ZMod p → Prop) : Finset ℕ := by
  classical
  exact (Finset.range p).filter fun n => g (n : ZMod p)

lemma card_residueSet (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (g : ∀ p : ℕ, ZMod p → Prop) :
    (residueSet P g).card = ∏ p ∈ P, (localResidueSet p (g p)).card := by
  classical
  convert card_residue_constraints P hP (fun p => localResidueSet p (g p))
    (fun p hp => Finset.filter_subset _ _) using 1
  congr 1
  ext n
  simp only [residueSet, localResidueSet, Finset.mem_filter, Finset.mem_range]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  have hlt := Nat.mod_lt n (hP p hp).pos
  have hcast : (n % p : ZMod p) = (n : ZMod p) := ZMod.natCast_mod n p
  simp only [hlt, true_and, hcast]

lemma localResidueSet_ne (p : ℕ) (hp : 0 < p) (b : ZMod p) :
    (localResidueSet p (fun z => z ≠ b)).card = p - 1 := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have heq : localResidueSet p (fun z => z ≠ b) = (Finset.range p).erase b.val := by
    ext n
    simp only [localResidueSet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hn, hne⟩
      refine ⟨?_, hn⟩
      intro he
      exact hne (he ▸ ZMod.natCast_zmod_val b)
    · rintro ⟨hne, hn⟩
      refine ⟨hn, ?_⟩
      intro he
      exact hne (by simpa only [ZMod.val_natCast_of_lt hn] using congrArg ZMod.val he)
  rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr (ZMod.val_lt b)), Finset.card_range]

lemma localResidueSet_ne_ne (p : ℕ) (hp : 0 < p) (b c : ZMod p) :
    (localResidueSet p (fun z => z ≠ b ∧ z ≠ c)).card =
      p - (if b = c then 1 else 2) := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  by_cases hbc : b = c
  · subst c
    simpa [localResidueSet] using localResidueSet_ne p hp b
  · have heq : localResidueSet p (fun z => z ≠ b ∧ z ≠ c) =
        (localResidueSet p (fun z => z ≠ b)).erase c.val := by
      ext n
      simp only [localResidueSet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hn, hnb, hnc⟩
        exact ⟨fun he => hnc (he ▸ ZMod.natCast_zmod_val c), hn, hnb⟩
      · rintro ⟨hnc, hn, hnb⟩
        refine ⟨hn, hnb, ?_⟩
        intro he
        exact hnc (by simpa only [ZMod.val_natCast_of_lt hn] using congrArg ZMod.val he)
    have hc : c.val ∈ localResidueSet p (fun z => z ≠ b) := by
      simp only [localResidueSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt c, by simpa only [ZMod.natCast_zmod_val] using Ne.symm hbc⟩
    rw [heq, Finset.card_erase_of_mem hc, localResidueSet_ne p hp b, if_neg hbc]
    omega

end PZ1Sieve

open Finset

namespace PZ1Sieve

lemma card_residueSet_avoid (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : ∀ p : ℕ, ZMod p) :
    (residueSet P (fun p z => z ≠ b p)).card = ∏ p ∈ P, (p - 1) := by
  rw [card_residueSet P hP]
  apply Finset.prod_congr rfl
  intro p hp
  exact localResidueSet_ne p (hP p hp).pos (b p)

lemma card_residueSet_avoid_pair (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b c : ∀ p : ℕ, ZMod p) (j k : ℕ)
    (hbc : ∀ p ∈ P, b p = c p ↔ j % p = k % p) :
    (residueSet P (fun p z => z ≠ b p ∧ z ≠ c p)).card =
      ∏ p ∈ P, (p - if j % p = k % p then 1 else 2) := by
  rw [card_residueSet P hP]
  apply Finset.prod_congr rfl
  intro p hp
  rw [localResidueSet_ne_ne p (hP p hp).pos]
  simp only [hbc p hp]

lemma card_product_filter_uniform (A B : Finset ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (r : ℕ) (hR : ∀ a ∈ A, (B.filter (R a)).card = r) :
    ((A ×ˢ B).filter fun v => R v.1 v.2).card = A.card * r := by
  have hsum : ((A ×ˢ B).filter fun v => R v.1 v.2).card =
      ∑ a ∈ A, (B.filter (R a)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hsum]
  calc
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ _a ∈ A, r :=
      Finset.sum_congr rfl hR
    _ = _ := by simp

lemma card_four_product_filter (A B C D : Finset ℕ)
    (R S : ℕ → ℕ → Prop) [DecidableRel R] [DecidableRel S] :
    ((A ×ˢ B ×ˢ C ×ˢ D).filter
      fun v => R v.1 v.2.1 ∧ S v.2.2.1 v.2.2.2).card =
      ((A ×ˢ B).filter fun v => R v.1 v.2).card *
      ((C ×ˢ D).filter fun v => S v.1 v.2).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun v _ => ((v.1, v.2.1), v.2.2))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_product] at hv ⊢
    exact ⟨⟨⟨hv.1.1, hv.1.2.1⟩, hv.2.1⟩,
      ⟨⟨hv.1.2.2.1, hv.1.2.2.2⟩, hv.2.2⟩⟩
  · rintro ⟨a, b, c, d⟩ hv ⟨a', b', c', d'⟩ hv' heq
    cases heq
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hv
    simp only [Finset.mem_product, Finset.mem_filter] at hv
    refine ⟨(a, b, c, d), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hv.1.1.1, hv.1.1.2, hv.2.1.1, hv.2.1.2⟩, hv.1.2, hv.2.2⟩

def modelPrimes0 (P : Finset ℕ) (H : ℕ) : Finset ℕ := P.filter (· ∣ H)

def modelPrimes1 (P : Finset ℕ) (H : ℕ) : Finset ℕ := P.filter (fun p => ¬ p ∣ H)

def modelModulus0 (P : Finset ℕ) (H : ℕ) : ℕ := ∏ p ∈ modelPrimes0 P H, p

def modelModulus1 (P : Finset ℕ) (H : ℕ) : ℕ := ∏ p ∈ modelPrimes1 P H, p

def reducedResidues (d : ℕ) : Finset ℕ := (Finset.range d).filter fun a => a.Coprime d

def modelSet (P : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  reducedResidues (modelModulus0 P H) ×ˢ Finset.range (modelModulus0 P H) ×ˢ
  reducedResidues (modelModulus1 P H) ×ˢ Finset.range (modelModulus1 P H)

def modelSurvives (P : Finset ℕ) (H qA : ℕ) (β δ : ∀ p : ℕ, ZMod p)
    (j : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (∀ p ∈ modelPrimes0 P H,
    (v.2.1 : ZMod p) + (v.1 : ZMod p) * (j : ZMod p) ≠ β p) ∧
  (∀ p ∈ modelPrimes1 P H,
    (v.2.2.1 : ZMod p) * (qA : ZMod p) *
      ((v.2.2.2 : ZMod p) + (H : ZMod p) * (j : ZMod p)) ≠ δ p)

noncomputable def modelSurvivorSet (P : Finset ℕ) (H qA : ℕ)
    (β δ : ∀ p : ℕ, ZMod p) (j : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (modelSet P H).filter (modelSurvives P H qA β δ j)

noncomputable def modelPairSurvivorSet (P : Finset ℕ) (H qA : ℕ)
    (β δ : ∀ p : ℕ, ZMod p) (j k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (modelSet P H).filter fun v =>
    modelSurvives P H qA β δ j v ∧ modelSurvives P H qA β δ k v

lemma card_reducedResidues (d : ℕ) : (reducedResidues d).card = d.totient := by
  rw [Nat.totient_eq_card_coprime]
  simp only [reducedResidues, Nat.coprime_comm]

lemma card_modelSet (P : Finset ℕ) (H : ℕ) :
    (modelSet P H).card = (modelModulus0 P H).totient * modelModulus0 P H *
      (modelModulus1 P H).totient * modelModulus1 P H := by
  simp only [modelSet, Finset.card_product, Finset.card_range, card_reducedResidues]
  ac_rfl

lemma natCast_ne_zero_of_coprime {p n : ℕ} (hp : p.Prime) (hc : n.Coprime p) :
    (n : ZMod p) ≠ 0 := by
  intro hn
  exact (hp.coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff n p).mp hn)

lemma sub_mul_natCast_eq_iff {p : ℕ} (hp : p.Prime) (a b : ZMod p)
    (ha : a ≠ 0) (j k : ℕ) :
    b - a * (j : ZMod p) = b - a * (k : ZMod p) ↔ j % p = k % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [sub_right_inj, mul_right_inj' ha, ZMod.natCast_eq_natCast_iff']

lemma left_survival_iff (p a b j : ℕ) (β : ZMod p) :
    (b : ZMod p) + (a : ZMod p) * (j : ZMod p) ≠ β ↔
      (b : ZMod p) ≠ β - (a : ZMod p) * (j : ZMod p) := by
  exact not_congr (eq_sub_iff_add_eq.symm)

lemma right_survival_iff {p : ℕ} (hp : p.Prime) (c qA H d j : ℕ)
    (δ : ZMod p) (hc : (c : ZMod p) ≠ 0) (hq : (qA : ZMod p) ≠ 0) :
    (c : ZMod p) * (qA : ZMod p) * ((d : ZMod p) + (H : ZMod p) * (j : ZMod p)) ≠ δ ↔
      (d : ZMod p) ≠ δ * ((c : ZMod p) * (qA : ZMod p))⁻¹ -
        (H : ZMod p) * (j : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply not_congr
  rw [← div_eq_mul_inv, eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero hc hq)]
  constructor <;> intro h <;> simpa only [mul_comm] using h

def leftSurvives (P : Finset ℕ) (β : ∀ p : ℕ, ZMod p) (a j b : ℕ) : Prop :=
  ∀ p ∈ P, (b : ZMod p) + (a : ZMod p) * (j : ZMod p) ≠ β p

def rightSurvives (P : Finset ℕ) (δ : ∀ p : ℕ, ZMod p) (qA H c j d : ℕ) : Prop :=
  ∀ p ∈ P, (c : ZMod p) * (qA : ZMod p) *
    ((d : ZMod p) + (H : ZMod p) * (j : ZMod p)) ≠ δ p

lemma rightSurvives_iff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (δ : ∀ p : ℕ, ZMod p) (qA H c j d : ℕ)
    (hc : c.Coprime (∏ p ∈ P, p)) (hq : ∀ p ∈ P, qA.Coprime p) :
    rightSurvives P δ qA H c j d ↔
      ∀ p ∈ P, (d : ZMod p) ≠
        δ p * ((c : ZMod p) * (qA : ZMod p))⁻¹ - (H : ZMod p) * (j : ZMod p) := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact right_survival_iff (hP p hp) c qA H d j (δ p)
    (natCast_ne_zero_of_coprime (hP p hp) (Nat.coprime_prod_right_iff.mp hc p hp))
    (natCast_ne_zero_of_coprime (hP p hp) (hq p hp))

lemma card_leftSurvives (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (β : ∀ p : ℕ, ZMod p) (a j : ℕ) [DecidablePred (leftSurvives P β a j)] :
    ((Finset.range (∏ p ∈ P, p)).filter (leftSurvives P β a j)).card =
      ∏ p ∈ P, (p - 1) := by
  classical
  convert card_residueSet_avoid P hP (fun p => β p - (a : ZMod p) * (j : ZMod p)) using 1
  congr 1
  ext b
  simp only [Finset.mem_filter, residueSet, leftSurvives, left_survival_iff]

lemma card_leftSurvives_pair (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (β : ∀ p : ℕ, ZMod p) (a j k : ℕ) (ha : a.Coprime (∏ p ∈ P, p))
    [DecidablePred (fun b => leftSurvives P β a j b ∧ leftSurvives P β a k b)] :
    ((Finset.range (∏ p ∈ P, p)).filter
      (fun b => leftSurvives P β a j b ∧ leftSurvives P β a k b)).card =
      ∏ p ∈ P, (p - if j % p = k % p then 1 else 2) := by
  classical
  have hbc : ∀ p ∈ P,
      β p - (a : ZMod p) * (j : ZMod p) = β p - (a : ZMod p) * (k : ZMod p) ↔
      j % p = k % p := by
    intro p hp
    exact sub_mul_natCast_eq_iff (hP p hp) (a : ZMod p) (β p)
      (natCast_ne_zero_of_coprime (hP p hp) (Nat.coprime_prod_right_iff.mp ha p hp)) j k
  convert card_residueSet_avoid_pair P hP
    (fun p => β p - (a : ZMod p) * (j : ZMod p))
    (fun p => β p - (a : ZMod p) * (k : ZMod p)) j k hbc using 1
  congr 1
  ext b
  simp only [Finset.mem_filter, residueSet, leftSurvives, left_survival_iff, forall_and]

lemma card_rightSurvives (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (δ : ∀ p : ℕ, ZMod p) (qA H c j : ℕ)
    (hc : c.Coprime (∏ p ∈ P, p)) (hq : ∀ p ∈ P, qA.Coprime p)
    [DecidablePred (rightSurvives P δ qA H c j)] :
    ((Finset.range (∏ p ∈ P, p)).filter (rightSurvives P δ qA H c j)).card =
      ∏ p ∈ P, (p - 1) := by
  classical
  convert card_residueSet_avoid P hP
    (fun p => δ p * ((c : ZMod p) * (qA : ZMod p))⁻¹ - (H : ZMod p) * (j : ZMod p)) using 1
  congr 1
  ext d
  simp only [Finset.mem_filter, residueSet, rightSurvives_iff P hP δ qA H c j d hc hq]

lemma card_rightSurvives_pair (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (δ : ∀ p : ℕ, ZMod p) (qA H c j k : ℕ)
    (hc : c.Coprime (∏ p ∈ P, p)) (hq : ∀ p ∈ P, qA.Coprime p)
    (hH : ∀ p ∈ P, ¬p ∣ H)
    [DecidablePred (fun d => rightSurvives P δ qA H c j d ∧ rightSurvives P δ qA H c k d)] :
    ((Finset.range (∏ p ∈ P, p)).filter
      (fun d => rightSurvives P δ qA H c j d ∧ rightSurvives P δ qA H c k d)).card =
      ∏ p ∈ P, (p - if j % p = k % p then 1 else 2) := by
  classical
  have hbc : ∀ p ∈ P,
      δ p * ((c : ZMod p) * (qA : ZMod p))⁻¹ - (H : ZMod p) * (j : ZMod p) =
        δ p * ((c : ZMod p) * (qA : ZMod p))⁻¹ - (H : ZMod p) * (k : ZMod p) ↔
      j % p = k % p := by
    intro p hp
    exact sub_mul_natCast_eq_iff (hP p hp) (H : ZMod p) _
      (fun heq => hH p hp ((ZMod.natCast_eq_zero_iff H p).mp heq)) j k
  convert card_residueSet_avoid_pair P hP
    (fun p => δ p * ((c : ZMod p) * (qA : ZMod p))⁻¹ - (H : ZMod p) * (j : ZMod p))
    (fun p => δ p * ((c : ZMod p) * (qA : ZMod p))⁻¹ - (H : ZMod p) * (k : ZMod p))
    j k hbc using 1
  congr 1
  ext d
  simp only [Finset.mem_filter, residueSet,
    rightSurvives_iff P hP δ qA H c j d hc hq,
    rightSurvives_iff P hP δ qA H c k d hc hq, forall_and]

lemma card_modelSurvivorSet_nat (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H qA : ℕ) (β δ : ∀ p : ℕ, ZMod p) (j : ℕ)
    (hq : ∀ p ∈ modelPrimes1 P H, qA.Coprime p) :
    (modelSurvivorSet P H qA β δ j).card =
      (modelModulus0 P H).totient * (modelModulus1 P H).totient *
        ∏ p ∈ P, (p - 1) := by
  classical
  have hP0 : ∀ p ∈ modelPrimes0 P H, p.Prime := by
    intro p hp
    exact hP p (Finset.mem_filter.mp hp).1
  have hP1 : ∀ p ∈ modelPrimes1 P H, p.Prime := by
    intro p hp
    exact hP p (Finset.mem_filter.mp hp).1
  have hset : modelSurvivorSet P H qA β δ j =
    (reducedResidues (modelModulus0 P H) ×ˢ Finset.range (modelModulus0 P H) ×ˢ
      reducedResidues (modelModulus1 P H) ×ˢ Finset.range (modelModulus1 P H)).filter
      (fun v => leftSurvives (modelPrimes0 P H) β v.1 j v.2.1 ∧
        rightSurvives (modelPrimes1 P H) δ qA H v.2.2.1 j v.2.2.2) := by
    unfold modelSurvivorSet modelSet
    apply Finset.filter_congr
    intro v hv
    rfl
  rw [hset, card_four_product_filter _ _ _ _
    (fun a b => leftSurvives (modelPrimes0 P H) β a j b)
    (fun c d => rightSurvives (modelPrimes1 P H) δ qA H c j d)]
  rw [card_product_filter_uniform
    (reducedResidues (modelModulus0 P H)) (Finset.range (modelModulus0 P H))
    (fun a b => leftSurvives (modelPrimes0 P H) β a j b)
    (∏ p ∈ modelPrimes0 P H, (p - 1)) (by
      intro a ha
      simpa only [modelModulus0] using card_leftSurvives (modelPrimes0 P H) hP0 β a j)]
  rw [card_product_filter_uniform
    (reducedResidues (modelModulus1 P H)) (Finset.range (modelModulus1 P H))
    (fun c d => rightSurvives (modelPrimes1 P H) δ qA H c j d)
    (∏ p ∈ modelPrimes1 P H, (p - 1)) (by
      intro c hc
      simpa only [modelModulus1] using card_rightSurvives (modelPrimes1 P H) hP1 δ qA H c j
        (show c.Coprime (modelModulus1 P H) from (Finset.mem_filter.mp hc).2) hq)]
  rw [card_reducedResidues, card_reducedResidues]
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ H) (fun p => p - 1)
  change (modelModulus0 P H).totient * (∏ p ∈ modelPrimes0 P H, (p - 1)) *
      ((modelModulus1 P H).totient * (∏ p ∈ modelPrimes1 P H, (p - 1))) = _
  calc
    _ = (modelModulus0 P H).totient * (modelModulus1 P H).totient *
        ((∏ p ∈ modelPrimes0 P H, (p - 1)) * (∏ p ∈ modelPrimes1 P H, (p - 1))) := by ac_rfl
    _ = _ := congrArg (fun n : ℕ =>
      (modelModulus0 P H).totient * (modelModulus1 P H).totient * n) hprod

lemma card_modelPairSurvivorSet_nat (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H qA : ℕ) (β δ : ∀ p : ℕ, ZMod p) (j k : ℕ)
    (hq : ∀ p ∈ modelPrimes1 P H, qA.Coprime p) :
    (modelPairSurvivorSet P H qA β δ j k).card =
      (modelModulus0 P H).totient * (modelModulus1 P H).totient *
        ∏ p ∈ P, (p - if j % p = k % p then 1 else 2) := by
  classical
  have hP0 : ∀ p ∈ modelPrimes0 P H, p.Prime := by
    intro p hp
    exact hP p (Finset.mem_filter.mp hp).1
  have hP1 : ∀ p ∈ modelPrimes1 P H, p.Prime := by
    intro p hp
    exact hP p (Finset.mem_filter.mp hp).1
  have hH : ∀ p ∈ modelPrimes1 P H, ¬p ∣ H := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hset : modelPairSurvivorSet P H qA β δ j k =
      (reducedResidues (modelModulus0 P H) ×ˢ Finset.range (modelModulus0 P H) ×ˢ
        reducedResidues (modelModulus1 P H) ×ˢ Finset.range (modelModulus1 P H)).filter
      (fun v => (leftSurvives (modelPrimes0 P H) β v.1 j v.2.1 ∧
          leftSurvives (modelPrimes0 P H) β v.1 k v.2.1) ∧
        (rightSurvives (modelPrimes1 P H) δ qA H v.2.2.1 j v.2.2.2 ∧
          rightSurvives (modelPrimes1 P H) δ qA H v.2.2.1 k v.2.2.2)) := by
    ext v
    simp only [modelPairSurvivorSet, modelSet, modelSurvives, leftSurvives, rightSurvives,
      Finset.mem_filter, and_assoc, and_left_comm, and_comm]
  rw [hset, card_four_product_filter _ _ _ _
    (fun a b => leftSurvives (modelPrimes0 P H) β a j b ∧ leftSurvives (modelPrimes0 P H) β a k b)
    (fun c d => rightSurvives (modelPrimes1 P H) δ qA H c j d ∧
      rightSurvives (modelPrimes1 P H) δ qA H c k d)]
  rw [card_product_filter_uniform
    (reducedResidues (modelModulus0 P H)) (Finset.range (modelModulus0 P H))
    (fun a b => leftSurvives (modelPrimes0 P H) β a j b ∧ leftSurvives (modelPrimes0 P H) β a k b)
    (∏ p ∈ modelPrimes0 P H, (p - if j % p = k % p then 1 else 2)) (by
      intro a ha
      simpa only [modelModulus0] using card_leftSurvives_pair (modelPrimes0 P H) hP0 β a j k
        (show a.Coprime (modelModulus0 P H) from (Finset.mem_filter.mp ha).2))]
  rw [card_product_filter_uniform
    (reducedResidues (modelModulus1 P H)) (Finset.range (modelModulus1 P H))
    (fun c d => rightSurvives (modelPrimes1 P H) δ qA H c j d ∧
      rightSurvives (modelPrimes1 P H) δ qA H c k d)
    (∏ p ∈ modelPrimes1 P H, (p - if j % p = k % p then 1 else 2)) (by
      intro c hc
      simpa only [modelModulus1] using card_rightSurvives_pair (modelPrimes1 P H) hP1 δ qA H c j k
        (show c.Coprime (modelModulus1 P H) from (Finset.mem_filter.mp hc).2) hq hH)]
  rw [card_reducedResidues, card_reducedResidues]
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ H)
    (fun p => p - if j % p = k % p then 1 else 2)
  calc
    _ = (modelModulus0 P H).totient * (modelModulus1 P H).totient *
        ((∏ p ∈ modelPrimes0 P H, (p - if j % p = k % p then 1 else 2)) *
         (∏ p ∈ modelPrimes1 P H, (p - if j % p = k % p then 1 else 2))) := by ac_rfl
    _ = _ := congrArg (fun n : ℕ =>
      (modelModulus0 P H).totient * (modelModulus1 P H).totient * n) hprod

lemma modelModulus_mul (P : Finset ℕ) (H : ℕ) :
    modelModulus0 P H * modelModulus1 P H = ∏ p ∈ P, p := by
  exact Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ H) (fun p => p)

lemma prime_prod_mul_density (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, p : ℕ) : ℝ) * (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) =
      ((∏ p ∈ P, (p - 1) : ℕ) : ℝ) := by
  simp only [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one, mul_sub, mul_one, mul_inv_cancel₀ hp0]

lemma prime_prod_mul_pair_density (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j k : ℕ) :
    ((∏ p ∈ P, p : ℕ) : ℝ) *
        (∏ p ∈ P, (((p : ℝ) - 2) / (p : ℝ) +
          if j % p = k % p then (p : ℝ)⁻¹ else 0)) =
      ((∏ p ∈ P, (p - if j % p = k % p then 1 else 2) : ℕ) : ℝ) := by
  simp only [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  by_cases heq : j % p = k % p
  · rw [if_pos heq, if_pos heq, Nat.cast_sub (hP p hp).one_le, Nat.cast_one]
    field_simp
    <;> ring
  · rw [if_neg heq, if_neg heq, Nat.cast_sub (hP p hp).two_le, Nat.cast_ofNat]
    field_simp
    <;> ring

lemma card_modelSurvives (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H qA : ℕ) (β δ : ∀ p : ℕ, ZMod p) (j : ℕ)
    (hq : ∀ p ∈ modelPrimes1 P H, qA.Coprime p) :
    ((modelSurvivorSet P H qA β δ j).card : ℝ) =
      ((modelSet P H).card : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  rw [card_modelSurvivorSet_nat P hP H qA β δ j hq, card_modelSet]
  simp only [Nat.cast_mul]
  rw [← prime_prod_mul_density P hP, ← modelModulus_mul P H]
  simp only [Nat.cast_mul]
  ring

lemma card_modelSurvives_pair (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H qA : ℕ) (β δ : ∀ p : ℕ, ZMod p) (j k : ℕ)
    (hq : ∀ p ∈ modelPrimes1 P H, qA.Coprime p) :
    ((modelPairSurvivorSet P H qA β δ j k).card : ℝ) =
      ((modelSet P H).card : ℝ) *
        ∏ p ∈ P, (((p : ℝ) - 2) / (p : ℝ) +
          if j % p = k % p then (p : ℝ)⁻¹ else 0) := by
  rw [card_modelPairSurvivorSet_nat P hP H qA β δ j k hq, card_modelSet]
  simp only [Nat.cast_mul]
  rw [← prime_prod_mul_pair_density P hP j k, ← modelModulus_mul P H]
  simp only [Nat.cast_mul]
  ring

lemma modelModulus0_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (H : ℕ) :
    0 < modelModulus0 P H := by
  apply Finset.prod_pos
  intro p hp
  exact (hP p (Finset.mem_filter.mp hp).1).pos

lemma modelModulus1_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (H : ℕ) :
    0 < modelModulus1 P H := by
  apply Finset.prod_pos
  intro p hp
  exact (hP p (Finset.mem_filter.mp hp).1).pos

lemma card_modelSet_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (H : ℕ) :
    0 < (modelSet P H).card := by
  rw [card_modelSet]
  have h0 := modelModulus0_pos P hP H
  have h1 := modelModulus1_pos P hP H
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.totient_pos.mpr h0) h0)
    (Nat.totient_pos.mpr h1)) h1

end PZ1Sieve

open Filter Finset
open scoped Classical

namespace PZ1Sieve

theorem model_concentration (a η τ : ℝ) (ha : 0 < a) (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧
      ∀ (H qA : ℕ) (β δ : ∀ p : ℕ, ZMod p),
        (∀ p ∈ modelPrimes1 (Nat.primesLE ⌊w⌋₊) H, qA.Coprime p) →
        ∀ J : ℕ, w ^ a ≤ (J : ℝ) →
          (((modelSet (Nat.primesLE ⌊w⌋₊) H).filter fun v =>
            η * ((J : ℝ) * primeProduct w) ≤
              |survivorCount J (modelSurvives (Nat.primesLE ⌊w⌋₊) H qA β δ) v -
                (J : ℝ) * primeProduct w|).card : ℝ) /
              ((modelSet (Nat.primesLE ⌊w⌋₊) H).card : ℝ) ≤ τ := by
  filter_upwards [eventually_survivorCount_concentration a η τ ha hη hτ] with w hw
  refine ⟨hw.1, ?_⟩
  intro H qA β δ hq J hJ
  have hP : ∀ p ∈ Nat.primesLE ⌊w⌋₊, p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp hp).2
  apply hw.2 (modelSet (Nat.primesLE ⌊w⌋₊) H)
    (modelSurvives (Nat.primesLE ⌊w⌋₊) H qA β δ)
  · intro j
    exact card_modelSurvives (Nat.primesLE ⌊w⌋₊) hP H qA β δ j hq
  · intro j k
    exact card_modelSurvives_pair (Nat.primesLE ⌊w⌋₊) hP H qA β δ j k hq
  · exact hJ

end PZ1Sieve

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  classical
  intro a η τ ha hη hτ
  filter_upwards [PZ1Sieve.model_concentration a η τ ha hη hτ] with w hw
  refine ⟨hw.1, ?_⟩
  intro H qA β δ
  dsimp only
  intro hq J hJ
  have h := hw.2 H qA β δ hq J hJ
  rw [PZ1Sieve.card_modelSet] at h
  simp only [Nat.cast_mul, PZ1Sieve.modelSet, PZ1Sieve.modelPrimes0,
    PZ1Sieve.modelPrimes1, PZ1Sieve.modelModulus0, PZ1Sieve.modelModulus1,
    PZ1Sieve.reducedResidues, PZ1Sieve.modelSurvives, PZ1Sieve.survivorCount,
    PZ1Sieve.primeProduct] at h ⊢
  convert h using 1 <;> congr!
  funext s
  apply Finset.filter_congr
  intro v hv
  congr!
  funext r
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter]
