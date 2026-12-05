import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers inverse reduction (TestD4R1H2R3H1R2H1R2H2R3)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Gowers `U^5` non-uniformity of 6-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)

/-- Gowers `U^5` Parseval 3-fold derivative-spectrum extraction on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Stretched-exponential 6-AP from 3-fold derivative spectrum and `k = 5 ∨ 7 ≤ k` quasipolynomial bound. -/
def H3 : Prop :=
(  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      (q : ℝ) * exp (-c * log (q : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
(  ∀ k : ℕ, (k = 5 ∨ 7 ≤ k) → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε))

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma exp_stretched_dense {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      (2 : ℝ) < (p : ℝ) ∧ 2 ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε)).comp hlog_top
  let K : ℝ := (m : ℝ) * c
  filter_upwards [hpow_top.eventually_ge_atTop (2 * K),
    hlog_top.eventually_ge_atTop (max 2 (2 * Real.log 2)), eventually_gt_atTop 16] with p hpow hlog hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith [le_max_left 2 (2 * Real.log 2)]
  refine ⟨hp_gt2, ?_⟩
  have hsplit : Real.log (p : ℝ) ^ ε * Real.log (p : ℝ) ^ (1 - ε) = Real.log (p : ℝ) := by
    rw [← Real.rpow_add hlog_pos]
    have : ε + (1 - ε) = 1 := by ring
    rw [this, Real.rpow_one]
  have h1_le : K * Real.log (p : ℝ) ^ ε ≤ (1 / 2) * Real.log (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hlog_pos.le ε)
    linarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.log (p : ℝ) := by
    have := le_trans (le_max_right 2 (2 * Real.log 2)) hlog; linarith
  have hsum : K * Real.log (p : ℝ) ^ ε + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * Real.log (p : ℝ) ^ ε + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * Real.log (p : ℝ) ^ ε + Real.log 2) = 2 * Real.exp (K * Real.log (p : ℝ) ^ ε) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * Real.exp (K * Real.log (p : ℝ) ^ ε) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * Real.log (p : ℝ) ^ ε) + K * Real.log (p : ℝ) ^ ε = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (2 * Real.exp (K * Real.log (p : ℝ) ^ ε)) := by
        have : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (2 * Real.exp (K * Real.log (p : ℝ) ^ ε)) =
            2 * (Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * Real.exp (K * Real.log (p : ℝ) ^ ε)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

lemma quasi_6_of_spec
    (hvn : ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅))
    (hpars : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    (hinv :   ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      (q : ℝ) * exp (-c * log (q : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
  obtain ⟨c, ε, hc, hε0, hε1, hP⟩ := hinv
  refine ⟨1, c, ε, one_pos, hc, hε0, hε1, ?_⟩
  filter_upwards [hP, exp_stretched_dense hε0 hε1 hc 5] with p hp_inv ⟨hp2, hdens⟩ hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  rw [one_mul] at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_gt : Real.exp (-c * Real.log (p : ℝ) ^ ε) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hp_pos, mul_comm]; exact hgt
  have hα5 : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ 5 ≤ α ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 5
  have hdense : 2 ≤ α ^ 5 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα5 hp_pos.le)
  have hu5 := hvn p E hfree hdense
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  obtain ⟨ξ, hξ⟩ := hpars p f (balanced_abs_le_one E)
  have hmul : (p : ℝ) * ((p : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, (((fun h₁ h₂ h₃ x =>
          ((fun h₁ h₂ x => (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) h₁ h₂ x *
           (fun h₁ h₂ x => (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁))) h₁ h₂ (x + h₃))) h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hpow : (p : ℝ) * ((p : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32) = (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 := by ring
    rw [hpow]; exact hu5.trans hξ
  exact hfree (hp_inv E hgt ⟨ξ, le_of_mul_le_mul_left hmul hp_pos⟩)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cyclic_embed_no_wrap {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < k), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega)
    have h1 := hxseq 1 (by omega)
    rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]
    exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < k), xs (k - 1 - i) (by omega) = xs (k - 1) (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (k - 1 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (k - 1 - (i + 1) + 1) (by omega) = xs (k - 1 - i) (by omega) := by
          congr 1; omega
        rw [hEq] at hs
        have : xs (k - 1 - (i + 1)) (by omega) = xs (k - 1 - i) (by omega) + δ := by omega
        rw [this, hprev]
        ring
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]
    exact hxsS (k - 1 - i) (by omega)

lemma int_stretched_ev_of_cyclic {k : ℕ} (hk : 1 < k)
    (hcyc : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ e) := by
  obtain ⟨C, c, ε, hC, hc, hε0, hε1, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  refine ⟨c / 2, ε, by positivity, hε0, ?_⟩
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε0).comp hlog_top
  have hdom := hpow_top.eventually_ge_atTop (Real.log (4 * C) / (c / 2))
  filter_upwards [hdom, eventually_ge_atTop (max P₀ 16)] with N hdomN hNge
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hNge
  have hNP0 : P₀ ≤ N := le_trans (le_max_left _ _) hNge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  obtain ⟨S, hSsub, hSfree_set, hScard⟩ := exists_maximizer hk N
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S :=
    (apFree_iff hk).mp hSfree_set
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hp_ge : P₀ ≤ p := by omega
  obtain ⟨E, hEcard, hEfree⟩ := cyclic_embed_no_wrap (by omega) hp_prime hp_gt hSsub hSfree
  have hEb := hP₀ p hp_ge hp_prime E hEfree
  have hEcard' : (E.card : ℝ) = (r k N : ℝ) := by exact_mod_cast (hEcard.trans hScard.symm)
  rw [hEcard'] at hEb
  have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hp_le4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN_pos hNp
  have hpow_le : Real.log (N : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε :=
    Real.rpow_le_rpow hlogN_nn hlog_le hε0.le
  have hexp_le : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h4C_le : 4 * C ≤ Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) := by
    have h1 : Real.log (4 * C) ≤ (c / 2) * Real.log (N : ℝ) ^ ε := by
      have h2 := (div_le_iff₀ (show 0 < c / 2 by positivity)).mp hdomN; linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mp h1
  have hprod_exp :
      Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) * Real.exp (-c * Real.log (N : ℝ) ^ ε) =
      Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (r k N : ℝ)
      ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hEb
    _ ≤ C * (4 * (N : ℝ)) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
        have h1 : C * (p : ℝ) ≤ C * (4 * (N : ℝ)) := mul_le_mul_of_nonneg_left hp_le4N hC.le
        exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = (N : ℝ) * ((4 * C) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) := by ring
    _ ≤ (N : ℝ) * (Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) := by
        apply mul_le_mul_of_nonneg_left _ hN_pos.le
        exact mul_le_mul_of_nonneg_right h4C_le (Real.exp_pos _).le
    _ = (N : ℝ) * Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) := by rw [hprod_exp]

lemma int_stretched_all_of_ev {k : ℕ} (hk : 1 < k)
    (hev : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
  obtain ⟨c, ε, hc, hε, hN⟩ := hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN
  let M : ℕ := max N₀ 2
  let C : ℝ := Real.exp (c * Real.log (M : ℝ) ^ ε)
  have hM2 : 2 ≤ M := le_max_right N₀ 2
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hC_pos : 0 < C := Real.exp_pos _
  have hC_ge1 : 1 ≤ C := Real.one_le_exp (mul_nonneg hc.le (Real.rpow_nonneg hlogM_nn ε))
  refine ⟨C, c, ε, hC_pos, hc, hε, ?_⟩
  intro N hN2
  by_cases hMN : M ≤ N
  · have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 2) hMN
    have hb := hN₀ N hN0
    have hmul : (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) ≤
        C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
      have : 1 * ((N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) ≤
          C * ((N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
      linarith
    exact hb.trans hmul
  · have hNM : N ≤ M := by omega
    obtain ⟨S, hSsub, _, hScard⟩ := exists_maximizer hk N
    have hr_le : (r k N : ℝ) ≤ (N : ℝ) := by
      rw [hScard]
      have h1 : S.card ≤ N := (Finset.card_le_card hSsub).trans_eq (by simp)
      exact_mod_cast h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast hNM)
    have hpow_le : Real.log (N : ℝ) ^ ε ≤ Real.log (M : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogN_nn hlog_le hε.le
    have hprod_ge1 : 1 ≤ C * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
      dsimp only [C]
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    calc (r k N : ℝ) ≤ (N : ℝ) := hr_le
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (C * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hprod_ge1 hN_pos.le
      _ = C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring

lemma pow_stretched_all_of_int {k b m₀ : ℕ} (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀)
    (hall : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ m : ℕ, m₀ ≤ m →
      (r k (b ^ m) : ℝ) ≤ C * (b : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
  obtain ⟨C, c, ε, hC, hc, hε, hN⟩ := hall
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  refine ⟨C, c * Real.log (b : ℝ) ^ ε, ε, hC, by positivity, hε, ?_⟩
  intro m hm
  have hbm2 : 2 ≤ b ^ m := le_trans hb (Nat.le_self_pow (by omega) b)
  have hb_bound := hN (b ^ m) hbm2
  rw [Nat.cast_pow, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg m) hlogb_pos.le] at hb_bound
  have harg : -(c * Real.log (b : ℝ) ^ ε) * (m : ℝ) ^ ε = -c * ((m : ℝ) ^ ε * Real.log (b : ℝ) ^ ε) := by ring
  rwa [harg]


lemma vdw_of_cyclic_stretched {k : ℕ} (hk : 0 < k)
    (hcyc : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) :
    ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
      ∀ p q : ℕ, p.Prime → ∀ g : ZMod p → ℕ, (∀ u : ZMod p, g u < q) →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a) →
        Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ B * (q : ℝ) := by
  obtain ⟨C, c, ε, hC, hc, hε0, hε1, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  let M : ℕ := max P₀ 2
  let B : ℝ := max C (Real.exp (c * Real.log (M : ℝ) ^ ε))
  have hB_pos : 0 < B := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨B, c, ε, hB_pos, hc, hε0, ?_⟩
  intro p q hp_prime g hg hmono
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun hq0 => by have := hg 0; omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  by_cases hpM : M ≤ p
  · have hpP0 : P₀ ≤ p := le_trans (le_max_left _ _) hpM
    have hsum : ∑ c₀ ∈ Finset.range q, ((Finset.univ : Finset (ZMod p)).filter (fun u => g u = c₀)).card = p := by
      rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2)))]
      have heq : (Finset.range q).biUnion (fun c₀ => (Finset.univ : Finset (ZMod p)).filter (fun u => g u = c₀)) = Finset.univ := by
        ext u; simp [hg u]
      rw [heq, Finset.card_univ, ZMod.card]
    have hex : ∃ c₀ ∈ Finset.range q, p ≤ q * ((Finset.univ : Finset (ZMod p)).filter (fun u => g u = c₀)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ c₀ ∈ Finset.range q, q * ((Finset.univ : Finset (ZMod p)).filter (fun u => g u = c₀)).card <
          ∑ _c₀ ∈ Finset.range q, p :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hq_pos.ne') hall
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨c₀, _, hbig⟩ := hex
    set E : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun u => g u = c₀)
    have hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
      rintro ⟨a, d, hd, hmem⟩
      refine hmono ⟨a, d, hd, fun i hi => ?_⟩
      have h0 : g a = c₀ := by
        have hm0 := hmem 0 hk
        simp only [Nat.cast_zero, zero_mul, add_zero, E, Finset.mem_filter, Finset.mem_univ, true_and] at hm0
        exact hm0
      have hmi := hmem i hi
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hmi
      exact hmi.trans h0.symm
    have hEb := hP₀ p hpP0 hp_prime E hEfree
    have hbigR : (p : ℝ) ≤ (q : ℝ) * (E.card : ℝ) := by exact_mod_cast hbig
    have h1 : (p : ℝ) ≤ (q : ℝ) * (C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) :=
      hbigR.trans (mul_le_mul_of_nonneg_left hEb (Nat.cast_nonneg q))
    have h2 : (p : ℝ) * 1 ≤ (p : ℝ) * (C * (q : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) := by linarith
    have h3 : 1 ≤ C * (q : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := le_of_mul_le_mul_left h2 hp_pos
    have hexp_pos : 0 < Real.exp (c * Real.log (p : ℝ) ^ ε) := Real.exp_pos _
    have h4 : Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ C * (q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 hexp_pos.le
      have hcancel : C * (q : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) * Real.exp (c * Real.log (p : ℝ) ^ ε) = C * (q : ℝ) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      linarith
    have hCB : C ≤ B := le_max_left _ _
    exact h4.trans (mul_le_mul_of_nonneg_right hCB (Nat.cast_nonneg q))
  · have hp_le_M : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show p ≤ M by omega)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hp_pos hp_le_M
    have hpow_le : Real.log (p : ℝ) ^ ε ≤ Real.log (M : ℝ) ^ ε := Real.rpow_le_rpow hlogp_nn hlog_le hε0.le
    have hexp_le : Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ B :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le hc.le)).trans (le_max_right _ _)
    calc Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ B := hexp_le
      _ = B * 1 := (mul_one _).symm
      _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_left hq_ge1 hB_pos.le

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2.H2 := by
  intro hvn5 hpars5 ⟨h6, hother⟩ k hk
  by_cases hk6 : k = 6
  · subst hk6; exact vdw_of_cyclic_stretched (by decide) (quasi_6_of_spec hvn5 hpars5 h6)
  · exact vdw_of_cyclic_stretched (by omega) (hother k (by omega))

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3
