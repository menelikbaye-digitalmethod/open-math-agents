import OMAReductions.R_GoldbachConjecture_goldbach_R2
import Mathlib.Data.Nat.Totient

-- Reduction GoldbachConjecture.goldbach.R2.H2.R2 of step GoldbachConjecture.goldbach.R2.H2
-- Credit: @econman-aristotle

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R2

open Finset

/-- A divisor-only main term. Reserve the one-sided cost of deleting prime factors of n. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let S := (Icc 1 D).filter (fun d => Nat.Coprime d n)
    let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
    (n : ℝ) < ∑ d ∈ S, (-(w d) * ((n : ℝ) / (Nat.totient d : ℝ)) -
      max 0 (-(w d)) * Real.log (n : ℝ))

/-- One-sided dyadic discrepancies for ordinary prime progressions, with no coprimality
restriction on the prime being counted. Cancellation within each dyadic block is retained. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let S := (Icc 1 D).filter (fun d => Nat.Coprime d n)
    let θ := fun d : ℕ => ∑ x ∈ (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ x % d = n % d),
      Real.log (x : ℝ)
    (∑ j ∈ S.image (Nat.log 2), max 0
      (∑ d ∈ S.filter (fun d => Nat.log 2 d = j),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          (θ d - (n : ℝ) / (Nat.totient d : ℝ)))) ≤ (n : ℝ) / 5

lemma deleted_log_mass (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    0 ≤ (∑ p ∈ s.filter (fun p => ¬ Nat.Coprime p n), Real.log (p : ℝ)) ∧
    (∑ p ∈ s.filter (fun p => ¬ Nat.Coprime p n), Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  have hsub : s.filter (fun p => ¬ Nat.Coprime p n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hps, hcop⟩ := mem_filter.mp hp
    have hpr := hs p hps
    apply hpr.mem_primeFactors _ hn.ne'
    exact not_not.mp (fun h => hcop (hpr.coprime_iff_not_dvd.mpr h))
  have hpos : ∀ p ∈ n.primeFactors, 0 < p := fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hlog : ∀ p ∈ n.primeFactors, 0 ≤ Real.log (p : ℝ) := by
    intro p hp; apply Real.log_nonneg; exact_mod_cast hpos p hp
  refine ⟨sum_nonneg (fun i hi => hlog i (hsub hi)), ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hlog i hi)).trans ?_
  rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hpos p hp).ne'), ← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos hpos
  · exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma progression_loss (n d : ℕ) (hn : 0 < n) :
    let A := (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ x % d = n % d)
    let B := (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x)
    let Δ := (∑ x ∈ A, Real.log (x : ℝ)) - ∑ x ∈ B, Real.log (x : ℝ)
    0 ≤ Δ ∧ Δ ≤ Real.log (n : ℝ) := by
  dsimp only
  let A := (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ x % d = n % d)
  have hset : A.filter (fun x => Nat.Coprime x n) =
      (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x) := by
    ext x
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hi, hp, hr⟩, hc⟩
      exact ⟨hi, hp, hc, (Nat.modEq_iff_dvd' (by omega : x ≤ n)).mp hr⟩
    · rintro ⟨hi, hp, hc, hd⟩
      exact ⟨⟨hi, hp, (Nat.modEq_iff_dvd' (by omega : x ≤ n)).mpr hd⟩, hc⟩
  have hpart := Finset.sum_filter_add_sum_filter_not A (fun x => Nat.Coprime x n) (fun x => Real.log (x : ℝ))
  have hm := deleted_log_mass n hn A (fun p hp => (mem_filter.mp hp).2.1)
  rw [← hset]
  change 0 ≤ (∑ x ∈ A, Real.log (x : ℝ)) - _ ∧ (∑ x ∈ A, Real.log (x : ℝ)) - _ ≤ _
  constructor <;> linarith [hm.1, hm.2]

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2.H2 := by
  intro hM hE n hn he
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 1 D).filter (fun d => Nat.Coprime d n)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
  let m := fun d : ℕ => (n : ℝ) / (Nat.totient d : ℝ)
  let θ := fun d : ℕ => ∑ x ∈ (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ x % d = n % d), Real.log (x : ℝ)
  let t := fun d : ℕ => ∑ x ∈ (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x), Real.log (x : ℝ)
  let e := fun d => w d * (θ d - m d)
  let b := fun d => -(w d) * m d - max 0 (-(w d)) * Real.log (n : ℝ)
  have hmain : (n : ℝ) < ∑ d ∈ S, b d := hM n hn he
  have herr : (∑ j ∈ S.image (Nat.log 2), max 0 (∑ d ∈ S.filter (fun d => Nat.log 2 d = j), e d)) ≤ _ := hE n hn he
  have hf := Finset.sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem (Nat.log 2) hd : ∀ d ∈ S, Nat.log 2 d ∈ S.image (Nat.log 2)) e
  have htot : (∑ d ∈ S, e d) ≤ (n : ℝ) / 5 := by
    rw [← hf]; exact (sum_le_sum (fun j _ => le_max_right 0 _)).trans herr
  have ht : (∑ d ∈ S, b d) - (∑ d ∈ S, e d) ≤ -(∑ d ∈ S, w d * t d) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun d _ => ?_
    have hl : 0 ≤ θ d - t d ∧ θ d - t d ≤ Real.log (n : ℝ) := progression_loss n d (by omega)
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 (-(w d))) hl.1
    have h₂ := mul_le_mul_of_nonneg_left hl.2 (le_max_left 0 (-(w d)))
    dsimp only [b, e]; linarith only [h₁, h₂]
  change (4 : ℝ) / 5 * n < -(∑ d ∈ S, w d * t d)
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R2
