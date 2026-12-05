import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1
import Mathlib

/-!
The lower bound in Blomer and Granville (2006), Corollary 2, uses the single-form
estimate (1.16) in the family from Blomer (2005), Section 5. The forms are
`u^2 + p^3 * v^2` with prime `p ≡ 3 mod 4` in a dyadic window.
The first moment uses primes for which the associated character has no
exceptional zero. The overlap upper bound can use the entire dyadic window.

Sources:
* https://doi.org/10.1215/S0012-7094-06-13522-6
* https://doi.org/10.1112/S0024610704006040
-/

namespace OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1

open Filter Finset
open scoped Classical

private lemma single_le_union_add_overlaps {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (P : Finset ι) (S : ι → Finset α) :
    (∑ p ∈ P, (S p).card) ≤
      (P.biUnion S).card + ∑ p ∈ P, ∑ q ∈ P.erase p, (S p ∩ S q).card := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [sum_insert hp, biUnion_insert, sum_insert hp, erase_insert hp]
    have hpart : (S p ∩ P.biUnion S).card ≤ ∑ q ∈ P, (S p ∩ S q).card := by
      rw [inter_biUnion]
      exact card_biUnion_le
    have hoverlaps :
        (∑ q ∈ P, ∑ r ∈ P.erase q, (S q ∩ S r).card) ≤
          ∑ q ∈ P, ∑ r ∈ (insert p P).erase q, (S q ∩ S r).card := by
      apply sum_le_sum
      intro q _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase q (subset_insert p P))
        (fun _ _ _ => Nat.zero_le _)
    have hcard := card_union_add_card_inter (S p) (P.biUnion S)
    omega

private lemma powerful_sq (u : ℕ) : (u ^ 2).Powerful := by
  intro p hp
  have hd := (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  exact pow_dvd_pow_of_dvd hd 2

private lemma powerful_cube_mul_sq (p v : ℕ) : (p ^ 3 * v ^ 2).Powerful := by
  intro q hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  rcases hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hp | hv
  · have hq₃ : q ^ 3 ∣ p ^ 3 := pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hp) 3
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2 ≤ 3) hq₃) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hv) 2) _

private lemma union_card_le (x : ℝ) (P : Finset ℕ) (S : ℕ → Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p)
    (hS : ∀ p n : ℕ, n ∈ S p → 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u ^ 2 + p ^ 3 * v ^ 2) :
    (P.biUnion S).card ≤ Erdos1081.A x := by
  unfold Erdos1081.A
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard
  · intro n hn
    obtain ⟨p, hp, hn⟩ := mem_biUnion.mp (mem_coe.mp hn)
    obtain ⟨hn0, hnX, u, v, hu, hv, heq⟩ := hS p n hn
    exact ⟨hn0, hnX, u ^ 2, p ^ 3 * v ^ 2, pow_pos hu _,
      mul_pos (pow_pos (hP p hp) _) (pow_pos hv _), powerful_sq u,
      powerful_cube_mul_sq p v, heq⟩
  · apply (Set.finite_Iic (Nat.floor x)).subset
    intro n hn
    exact Nat.le_floor hn.2.1

/-- A lower bound on the total single-form counts for a selected subset of primes. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    let y := Real.log x ^ ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 / 3)
    let S (p : ℕ) := (Icc 1 (Nat.floor x)).filter fun n =>
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u ^ 2 + p ^ 3 * v ^ 2
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p % 4 = 3 ∧ y ≤ p ∧ (p : ℝ) ≤ 2 * y) ∧
      x / Real.log x ^ Erdos1081.alpha / Real.log (Real.log x) ^ C ≤
        ∑ p ∈ P, ((S p).card : ℝ)

/-- The ordered sum of intersections has a power saving over the first moment.
The exponent gap from Blomer (2005), Theorem 2 and Section 5, can be taken below
`2^(2/3) * log 2 / 6`. The bound here uses only a saving of `1/100`. -/
def H2 : Prop :=
  ∀ᶠ x : ℝ in atTop,
    let y := Real.log x ^ ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 / 3)
    let S (p : ℕ) := (Icc 1 (Nat.floor x)).filter fun n =>
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u ^ 2 + p ^ 3 * v ^ 2
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 3 ∧ y ≤ p ∧ (p : ℝ) ≤ 2 * y) →
      (∑ p ∈ P, ∑ q ∈ P.erase p, (((S p) ∩ (S q)).card : ℝ)) ≤
        x / Real.log x ^ (Erdos1081.alpha + 1 / 100)

theorem main : H1 → H2 → OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1.H1 := by
  rintro ⟨C, hC, hfirst⟩ hoverlap
  refine ⟨C + 1, by linarith, ?_⟩
  unfold H2 at hoverlap
  have hlogs : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 2)
  have hpow := ((isLittleO_log_rpow_rpow_atTop C (by norm_num : (0 : ℝ) < 1 / 100)).comp_tendsto
    Real.tendsto_log_atTop).bound (show 0 < (1 / 2 : ℝ) by norm_num)
  filter_upwards [hfirst, hoverlap, hlogs, hpow, eventually_gt_atTop (1 : ℝ)] with x hfirst hoverlap hlogs hpow hx
  obtain ⟨P, hP, hsum⟩ := hfirst
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hll : 0 < Real.log (Real.log x) := by linarith
  let a := Real.log x ^ Erdos1081.alpha
  let b := Real.log (Real.log x) ^ C
  let d := Real.log x ^ (1 / 100 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hl _
  have hb : 0 < b := Real.rpow_pos_of_pos hll _
  have hd : 0 < d := Real.rpow_pos_of_pos hl _
  change ‖b‖ ≤ (1 / 2 : ℝ) * ‖d‖ at hpow
  rw [Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hd.le] at hpow
  let S (p : ℕ) := (Icc 1 (Nat.floor x)).filter fun n =>
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u ^ 2 + p ^ 3 * v ^ 2
  have hn : (P.biUnion S).card ≤ Erdos1081.A x := by
    refine union_card_le x P S (fun p hp => (hP p hp).1.pos) ?_
    intro p n hn
    obtain ⟨hnIcc, hnRep⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hnIcc
    exact ⟨by omega, (Nat.le_floor_iff hx0.le).1 hnX, hnRep⟩
  have hsum' : (∑ p ∈ P, ((S p).card : ℝ)) ≤
      (Erdos1081.A x : ℝ) + ∑ p ∈ P, ∑ q ∈ P.erase p, (((S p) ∩ (S q)).card : ℝ) := by
    exact_mod_cast (single_le_union_add_overlaps P S).trans (Nat.add_le_add_right hn _)
  specialize hoverlap P hP
  rw [Real.rpow_add hl] at hoverlap
  change (∑ p ∈ P, ∑ q ∈ P.erase p, (((S p) ∩ (S q)).card : ℝ)) ≤ x / (a * d) at hoverlap
  have hsmall : x / (a * d) ≤ x / a / b / 2 := by
    rw [div_div, div_div]
    exact (div_le_div_iff_of_pos_left hx0 (mul_pos ha hd) (by positivity)).2 (by gcongr; linarith)
  have hstep : x / a / (b * Real.log (Real.log x)) ≤ x / a / b / 2 := by
    rw [div_div, div_div, div_div]
    exact (div_le_div_iff_of_pos_left hx0 (by positivity) (by positivity)).2 (by gcongr)
  change x / a / Real.log (Real.log x) ^ (C + 1) ≤ (Erdos1081.A x : ℝ)
  rw [Real.rpow_add hll, Real.rpow_one]
  change x / a / b ≤ ∑ p ∈ P, ((S p).card : ℝ) at hsum
  linarith only [hstep, hsum, hsum', hoverlap, hsmall]

end OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1
