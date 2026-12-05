import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
open Finset Filter
open scoped Topology
/-!
A fixed-length product gap below the limiting unitary balance, together with
two separate prime-generation budgets. The balance then bounds the exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2
open Finset


lemma uniformGap : ∀ K : ℕ, ∀ R : ℝ, 1 < R →
  ∃ ε : ℝ, 0 < ε ∧ ∀ S : Finset ℕ, S.card ≤ K →
    (∀ p ∈ S, 1 ≤ p) →
    (∏ p ∈ S, (1 + 1/(p : ℝ))) < R →
    (∏ p ∈ S, (1 + 1/(p : ℝ))) ≤ R-ε := by
  classical
  intro K
  induction K with
  | zero =>
    intro R hR
    refine ⟨R-1, by linarith, ?_⟩
    intro S hs _ _
    have he : S = ∅ := card_eq_zero.mp (by omega)
    simp [he]
  | succ K ih =>
    intro R hR
    let f : ℕ → ℝ := fun p => 1 + 1/(p : ℝ)
    have hf : ∀ p : ℕ, 1 ≤ f p := by
      intro p
      dsimp [f]
      exact le_add_of_nonneg_right (by positivity)
    have hfpos : ∀ p : ℕ, 0 < f p := fun p => zero_lt_one.trans_le (hf p)
    have hlim : Tendsto (fun L : ℕ => f L ^ (K+1)) atTop (𝓝 (1 : ℝ)) := by
      have hh : Tendsto f atTop (𝓝 (1 : ℝ)) := by
        simpa [f] using (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) :
          Tendsto (fun L : ℕ => (1 : ℝ) + 1/(L : ℝ)) atTop (𝓝 (1+0)))
      simpa using hh.pow (K+1)
    obtain ⟨L0,hL0⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hR))
    let L := max 1 L0
    have hL : 1 ≤ L := le_max_left _ _
    have htail : f L ^ (K+1) < R := hL0 L (le_max_right _ _)
    have localgap : ∀ p : ℕ, f p < R →
      ∃ ε : ℝ, 0 < ε ∧ ∀ S : Finset ℕ, S.card ≤ K →
      (∀ q ∈ S, 1 ≤ q) → (∏ q ∈ S, f q) < R/f p →
      (∏ q ∈ S, f q) ≤ R/f p-ε := by
      intro p hp
      exact ih (R/f p) ((one_lt_div (hfpos p)).mpr hp)
    have pick : ∀ p : ℕ, ∃ d : ℝ, 0 < d ∧
      ∀ S : Finset ℕ, S.card ≤ K →
      (∀ q ∈ S, 1 ≤ q) → f p * (∏ q ∈ S, f q) < R →
      f p * (∏ q ∈ S, f q) ≤ R-d := by
      intro p
      by_cases hp : f p < R
      · obtain ⟨ε,hε,hg⟩ := localgap p hp
        refine ⟨f p*ε, mul_pos (hfpos p) hε, ?_⟩
        intro S hs hS hlt
        have hlt' : (∏ q ∈ S, f q) < R/f p := (lt_div_iff₀ (hfpos p)).mpr (by rwa [mul_comm])
        have hb := mul_le_mul_of_nonneg_left (hg S hs hS hlt') (hfpos p).le
        have heq : f p*(R/f p-ε) = R-f p*ε := by field_simp [ne_of_gt (hfpos p)]
        rwa [heq] at hb
      · refine ⟨1,zero_lt_one,?_⟩
        intro S hs hS hlt
        have hge : 1 ≤ ∏ q ∈ S, f q := one_le_prod (fun q hq => hf q)
        have hb : f p ≤ f p * ∏ q ∈ S, f q := by
          simpa using mul_le_mul_of_nonneg_left hge (hfpos p).le
        linarith
    choose d hdpos hd using pick
    have hnon : (range L).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
    obtain ⟨p0,hp0,hmin⟩ := exists_min_image (range L) d hnon
    refine ⟨min (R-f L^(K+1)) (d p0), lt_min (sub_pos.mpr htail) (hdpos p0), ?_⟩
    intro S hs hS hlt
    change (∏ p ∈ S, f p) < R at hlt
    change (∏ p ∈ S, f p) ≤ _
    by_cases hsmall : ∃ p ∈ S, p < L
    · obtain ⟨p,hpS,hpL⟩ := hsmall
      have hcard : (S.erase p).card ≤ K := by rw [card_erase_of_mem hpS]; omega
      have hr : (∏ q ∈ S.erase p, f q) * f p = ∏ q ∈ S, f q := prod_erase_mul _ _ hpS
      have hlt' : f p * (∏ q ∈ S.erase p, f q) < R := by rwa [mul_comm,hr]
      have hb := hd p (S.erase p) hcard (fun q hq => hS q (mem_of_mem_erase hq)) hlt'
      rw [mul_comm,hr] at hb
      have hδ := (min_le_right (R-f L^(K+1)) (d p0)).trans (hmin p (mem_range.mpr hpL))
      linarith
    · push Not at hsmall
      have hbd : (∏ p ∈ S, f p) ≤ f L ^ S.card := by
        rw [← prod_const]
        apply prod_le_prod (fun p hp => (hfpos p).le)
        intro p hp
        dsimp [f]
        have hp0 : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
        have hle : (L:ℝ) ≤ p := by exact_mod_cast hsmall p hp
        exact add_le_add_right (one_div_le_one_div_of_le hp0 hle) _
      have hb := hbd.trans (pow_le_pow_right₀ (hf L) hs)
      have hδ := min_le_left (R-f L^(K+1)) (d p0)
      linarith


def H1 : Prop := ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (q % 3 = 2 → Even a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 1 + 2^a)).card ≤ K

def H2 : Prop := ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (q % 3 = 2 → Even a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ p ∣ 1 + 2^a)).card ≤ K

lemma balanceRatio (a q e : ℕ) (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (E : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (∏ p ∈ S, (1 + 1/(p : ℝ))) =
      (2 * (q : ℝ)^e / (1 + (q : ℝ)^e)) *
        ((2 : ℝ)^a / (1 + (2 : ℝ)^a)) := by
  let P := ∏ p ∈ S, (1 + 1/(p : ℝ))
  let D := ∏ p ∈ S, (p : ℝ)
  have hD : 0 < D := prod_pos (fun p hp => by exact_mod_cast hpos p hp)
  have hmul : P * D = ∏ p ∈ S, (1+(p : ℝ)) := by
    dsimp [P,D]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  have hE : (1 + (2 : ℝ)^a) * (1 + (q : ℝ)^e) * (∏ p ∈ S, (1+(p : ℝ))) =
      (2 : ℝ)^(a+1) * (q : ℝ)^e * D := by
    dsimp [D]
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) E
    push_cast at hcast
    exact hcast
  rw [← hmul, ← mul_assoc] at hE
  have hC := mul_right_cancel₀ hD.ne' hE
  have h1 : 0 < 1 + (2 : ℝ)^a := by positivity
  have h2 : 0 < 1 + (q : ℝ)^e := by positivity
  change P = _
  field_simp
  rw [pow_succ] at hC
  nlinarith only [hC]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H2 := by
  classical
  intro seed rest
  intro q e hq hq2 he heodd hdiv hsq
  obtain ⟨K1,b1⟩ := seed q e hq hq2 he heodd hdiv hsq
  obtain ⟨K2,b2⟩ := rest q e hq hq2 he heodd hdiv hsq
  let R : ℝ := 2 * (q : ℝ)^e / (1 + (q : ℝ)^e)
  have hqe : 1 < (q : ℝ)^e := one_lt_pow₀ (by exact_mod_cast hq.one_lt) (by omega)
  have hR : 1 < R := by
    dsimp [R]
    apply (lt_div_iff₀ (by positivity : 0 < 1 + (q : ℝ)^e)).mpr
    linarith only [hqe]
  obtain ⟨ε,hε,hgap⟩ := uniformGap (K1+K2) R hR
  obtain ⟨M,hM⟩ := exists_nat_gt (R/ε)
  apply (Set.finite_Iic M).subset
  intro a ha
  obtain ⟨ha5,hpar,hsqa,hdis,S,hcard,hsub,hSp,hf1,hf2,E⟩ := ha
  have hc1 := b1 a S ha5 hpar hsqa hdis hcard hsub hSp hf1 hf2 E
  have hc2 := b2 a S ha5 hpar hsqa hdis hcard hsub hSp hf1 hf2 E
  have hK : S.card ≤ K1+K2 := by
    rw [← card_filter_add_card_filter_not (fun p : ℕ => p ∣ 1+2^a)]
    exact Nat.add_le_add hc1 hc2
  have hp : ∀ p ∈ S, 1 ≤ p := fun p hp => (hSp p hp).1.one_lt.le
  let P := ∏ p ∈ S, (1 + 1/(p : ℝ))
  have hratio : P = R * ((2 : ℝ)^a / (1 + (2 : ℝ)^a)) :=
    balanceRatio a q e S (fun p hp => (hSp p hp).1.pos) E
  have hden : 0 < 1 + (2 : ℝ)^a := by positivity
  have hlt : P < R := by
    rw [hratio]
    calc
      _ < R*1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) (by linarith only [hR])
      _ = _ := mul_one _
  have hg : P ≤ R-ε := hgap S hK hp hlt
  have heps : ε ≤ R/(1+(2 : ℝ)^a) := by
    have hd : R-P = R/(1+(2 : ℝ)^a) := by rw [hratio]; field_simp; ring
    rw [← hd]
    linarith only [hg]
  have hm := (le_div_iff₀ hden).mp heps
  have hpow : (2 : ℝ)^a ≤ R/ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith only [hm,hε]
  have hA : (a : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast (show a < 2 ^ a from Nat.lt_two_pow_self).le
  exact_mod_cast (hA.trans (hpow.trans hM.le))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2

