import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Full Gowers U^3 + Parseval reduction to additive-quadruple energy for amplified 4-AP density increment

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R3.H1` past both `U^3` non-uniformity
and Parseval derivative-spectrum extraction (proved in-file) to:
1. `H1` (Gowers Cauchy-Schwarz additive-quadruple energy of `ξ`).
2. `H2` (Super-polylogarithmic 4-AP existence from derivative-spectrum correlation and additive energy).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R3

open Filter Real Finset
open scoped BigOperators

/-- Gowers Cauchy-Schwarz additive-quadruple energy of the derivative spectrum `ξ` on `ZMod p`. -/
def H1 : Prop :=
  ∃ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
      (∀ x, |f x| ≤ 1) → 0 < α →
      ∀ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
        c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)


/-- Super-polylogarithmic 4-AP existence from derivative-spectrum correlation and additive energy. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ ξ : ZMod q → ZMod q,
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun w => w.1 + w.2.1 = w.2.2.1 + w.2.2.2 ∧
                ξ w.1 + ξ w.2.1 = ξ w.2.2.1 + ξ w.2.2.2)).card : ℕ) : ℝ)) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

lemma cs_bounded {ι : Type*} [Fintype ι] (u v : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    (∑ i : ι, u i * v i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, v i ^ 2 := by
  have hcs : (∑ i : ι, u i * v i) ^ 2 ≤ (∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu2 : ∑ i : ι, u i ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, u i ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := abs_le.mp (hu i)
        nlinarith
      _ = (Fintype.card ι : ℝ) := by simp
  have hv_nn : 0 ≤ ∑ i : ι, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right hu2 hv_nn)

private lemma sum_sq_shift {G : Type*} [AddCommGroup G] [Fintype G] (φ : G → ℝ) :
    (∑ d : G, φ d) ^ 2 = ∑ d : G, ∑ h : G, φ d * φ (d + h) := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ => rfl).symm

private lemma mul_bij_sum {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (φ : ZMod p → ℝ) :
    ∑ h : ZMod p, φ (c * h) = ∑ a : ZMod p, φ a :=
  Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ => rfl

private lemma shift_add_sum {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (φ : G → ℝ) :
    ∑ x : G, φ (x + a) = ∑ y : G, φ y :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

private lemma shift_sub_sum {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (φ : G → ℝ) :
    ∑ y : G, φ (y - a) = ∑ x : G, φ x :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg b) zero_le_one
    _ = 1 := one_mul 1

private lemma gvn3 {p : ℕ} [Fact p.Prime] (f u₁ u₂ u₃ : ZMod p → ℝ)
    (hu₁ : ∀ x, |u₁ x| ≤ 1) (hu₂ : ∀ x, |u₂ x| ≤ 1) (hu₃ : ∀ x, |u₃ x| ≤ 1)
    (c₁ c₂ c₃ : ZMod p) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (∑ x : ZMod p, ∑ d : ZMod p,
        f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d)
  let F₁ : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + (-c₁) * h₁)
  let U₂ : ZMod p → ZMod p → ℝ := fun h₁ z => u₂ z * u₂ (z + (c₂ - c₁) * h₁)
  let U₃ : ZMod p → ZMod p → ℝ := fun h₁ z => u₃ z * u₃ (z + (c₃ - c₁) * h₁)
  let T₁ : ℝ := ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d)
  have hstep1 : S ^ 2 ≤ (p : ℝ) * T₁ := by
    have hS_rew : S = ∑ y : ZMod p, u₁ y *
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            u₁ y * (f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₁ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₁ * d + c₁ * d = y := by ring
        have e2 : y - c₁ * d + c₂ * d = y + (c₂ - c₁) * d := by ring
        have e3 : y - c₁ * d + c₃ * d = y + (c₃ - c₁) * d := by ring
        rw [e1, e2, e3]
        ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs1 : S ^ 2 ≤ (p : ℝ) * ∑ y : ZMod p,
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) ^ 2 := by
      rw [hS_rew]
      simpa [ZMod.card] using cs_bounded u₁
        (fun y => ∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) hu₁
    have hT1_eq : ∑ y : ZMod p,
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) ^ 2 = T₁ := by
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₁ : ZMod p,
            (f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) *
            (f (y - c₁ * (d + h₁)) * u₂ (y + (c₂ - c₁) * (d + h₁)) * u₃ (y + (c₃ - c₁) * (d + h₁))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₁ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
        have e1 : x + c₁ * d - c₁ * d = x := by ring
        have e2 : x + c₁ * d - c₁ * (d + h₁) = x + (-c₁) * h₁ := by ring
        have e3 : x + c₁ * d + (c₂ - c₁) * d = x + c₂ * d := by ring
        have e4 : x + c₁ * d + (c₂ - c₁) * (d + h₁) = x + c₂ * d + (c₂ - c₁) * h₁ := by ring
        have e5 : x + c₁ * d + (c₃ - c₁) * d = x + c₃ * d := by ring
        have e6 : x + c₁ * d + (c₃ - c₁) * (d + h₁) = x + c₃ * d + (c₃ - c₁) * h₁ := by ring
        rw [e1, e2, e3, e4, e5, e6]
        dsimp only [F₁, U₂, U₃]
        ring
      rw [hre]
      dsimp only [T₁]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₁ : ZMod p,
                F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) := Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p,
              F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) := Finset.sum_comm
    rwa [hT1_eq] at hcs1
  have hU2 : ∀ h₁ z, |U₂ h₁ z| ≤ 1 := fun h₁ z => abs_mul_le_one (hu₂ _) (hu₂ _)
  have hU3 : ∀ h₁ z, |U₃ h₁ z| ≤ 1 := fun h₁ z => abs_mul_le_one (hu₃ _) (hu₃ _)
  let F₂ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => F₁ h₁ x * F₁ h₁ (x + (-c₂) * h₂)
  let V₃ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ z => U₃ h₁ z * U₃ h₁ (z + (c₃ - c₂) * h₂)
  let T₂ : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d)
  have hstep2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * T₂ := by
    have hT1_rew : T₁ = ∑ q : ZMod p × ZMod p, U₂ q.1 q.2 *
        (∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d)) := by
      rw [Fintype.sum_prod_type]
      dsimp only [T₁]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            U₂ h₁ y * (F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₂ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₂ * d + c₂ * d = y := by ring
        have e2 : y - c₂ * d + c₃ * d = y + (c₃ - c₂) * d := by ring
        rw [e1, e2]
        ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * ∑ h₁ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) ^ 2 := by
      rw [hT1_rew]
      have h := cs_bounded (fun q : ZMod p × ZMod p => U₂ q.1 q.2)
        (fun q : ZMod p × ZMod p => ∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d))
        (fun q => hU2 q.1 q.2)
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h
      have hprod : ∑ q : ZMod p × ZMod p,
          (∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) ^ 2 :=
        Fintype.sum_prod_type _
      rwa [hprod] at h
    have hT2_eq : ∑ h₁ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) ^ 2 = T₂ := by
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
            (F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) *
            (F₁ h₁ (y - c₂ * (d + h₂)) * U₃ h₁ (y + (c₃ - c₂) * (d + h₂))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₂ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₂ _ => ?_
        have e1 : x + c₂ * d - c₂ * d = x := by ring
        have e2 : x + c₂ * d - c₂ * (d + h₂) = x + (-c₂) * h₂ := by ring
        have e3 : x + c₂ * d + (c₃ - c₂) * d = x + c₃ * d := by ring
        have e4 : x + c₂ * d + (c₃ - c₂) * (d + h₂) = x + c₃ * d + (c₃ - c₂) * h₂ := by ring
        rw [e1, e2, e3, e4]
        dsimp only [F₂, V₃]
        ring
      rw [hre]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₂ : ZMod p,
                F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) := Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ d : ZMod p,
              F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) := Finset.sum_comm
    rwa [hT2_eq] at hcs2
  have hV3 : ∀ h₁ h₂ z, |V₃ h₁ h₂ z| ≤ 1 := fun h₁ h₂ z => abs_mul_le_one (hU3 _ _) (hU3 _ _)
  let U : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
    F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (-c₃) * h₃)
  have hstep3 : T₂ ^ 2 ≤ (p : ℝ) ^ 4 * U := by
    have hT2_rew : T₂ = ∑ q : (ZMod p × ZMod p) × ZMod p, V₃ q.1.1 q.1.2 q.2 *
        (∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p, F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p, V₃ h₁ h₂ y * F₂ h₁ h₂ (y - c₃ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₃ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₃ * d + c₃ * d = y := by ring
        rw [e1]
        ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs3 : T₂ ^ 2 ≤ (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d)) ^ 2 := by
      rw [hT2_rew]
      have h := cs_bounded (fun q : (ZMod p × ZMod p) × ZMod p => V₃ q.1.1 q.1.2 q.2)
        (fun q : (ZMod p × ZMod p) × ZMod p => ∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d))
        (fun q => hV3 q.1.1 q.1.2 q.2)
      have hcard : (Fintype.card ((ZMod p × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul]
        ring
      have hprod : ∑ q : (ZMod p × ZMod p) × ZMod p,
          (∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d)) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rwa [hcard, hprod] at h
    have hU_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d)) ^ 2 = (p : ℝ) * U := by
      dsimp only [U]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₃ : ZMod p,
            F₂ h₁ h₂ (y - c₃ * d) * F₂ h₁ h₂ (y - c₃ * (d + h₃)) =
          ∑ _d : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
            F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (-c₃) * h₃) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₃ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₃ _ => ?_
        have e1 : x + c₃ * d - c₃ * d = x := by ring
        have e2 : x + c₃ * d - c₃ * (d + h₃) = x + (-c₃) * h₃ := by ring
        rw [e1, e2]
      rw [hre, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      congr 1
      exact Finset.sum_comm
    rw [hU_eq] at hcs3
    calc T₂ ^ 2 ≤ (p : ℝ) ^ 3 * ((p : ℝ) * U) := hcs3
      _ = (p : ℝ) ^ 4 * U := by ring
  have hS8 : S ^ 8 ≤ (p : ℝ) ^ 12 * U := by
    have hS4 : S ^ 4 ≤ (p : ℝ) ^ 4 * T₂ := by
      have h1 : (S ^ 2) ^ 2 ≤ ((p : ℝ) * T₁) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg S) hstep1 2
      have h2 : (p : ℝ) ^ 2 * T₁ ^ 2 ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * T₂) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg (p : ℝ))
      nlinarith
    have hS4_nn : 0 ≤ S ^ 4 := by positivity
    have h3 : (S ^ 4) ^ 2 ≤ ((p : ℝ) ^ 4 * T₂) ^ 2 := pow_le_pow_left₀ hS4_nn hS4 2
    have h4 : (p : ℝ) ^ 8 * T₂ ^ 2 ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * U) :=
      mul_le_mul_of_nonneg_left hstep3 (by positivity)
    calc S ^ 8 = (S ^ 4) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * T₂ ^ 2 := by nlinarith
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * U) := h4
      _ = (p : ℝ) ^ 12 * U := by ring
  have hU_cube : U =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    dsimp only [U, F₂, F₁]
    have h1 : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + (-c₁) * h₁) * (f (x + (-c₂) * h₂) * f (x + (-c₂) * h₂ + (-c₁) * h₁))) *
          (f (x + (-c₃) * h₃) * f (x + (-c₃) * h₃ + (-c₁) * h₁) *
            (f (x + (-c₃) * h₃ + (-c₂) * h₂) * f (x + (-c₃) * h₃ + (-c₂) * h₂ + (-c₁) * h₁))) =
        ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p, ∑ x : ZMod p,
          f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
          f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) := by
      rw [mul_bij_sum (neg_ne_zero.mpr hc₁) (fun a₁ =>
        ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + a₁) * (f (x + (-c₂) * h₂) * f (x + (-c₂) * h₂ + a₁))) *
          (f (x + (-c₃) * h₃) * f (x + (-c₃) * h₃ + a₁) *
            (f (x + (-c₃) * h₃ + (-c₂) * h₂) * f (x + (-c₃) * h₃ + (-c₂) * h₂ + a₁))))]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [mul_bij_sum (neg_ne_zero.mpr hc₂) (fun a₂ =>
        ∑ h₃ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + a₁) * (f (x + a₂) * f (x + a₂ + a₁))) *
          (f (x + (-c₃) * h₃) * f (x + (-c₃) * h₃ + a₁) *
            (f (x + (-c₃) * h₃ + a₂) * f (x + (-c₃) * h₃ + a₂ + a₁))))]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [mul_bij_sum (neg_ne_zero.mpr hc₃) (fun a₃ =>
        ∑ x : ZMod p,
          (f x * f (x + a₁) * (f (x + a₂) * f (x + a₂ + a₁))) *
          (f (x + a₃) * f (x + a₃ + a₁) * (f (x + a₃ + a₂) * f (x + a₃ + a₂ + a₁))))]
      refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun x _ => ?_
      have e1 : x + a₂ + a₁ = x + a₁ + a₂ := by ring
      have e2 : x + a₃ + a₁ = x + a₁ + a₃ := by ring
      have e3 : x + a₃ + a₂ = x + a₂ + a₃ := by ring
      have e4 : x + a₂ + a₃ + a₁ = x + a₁ + a₂ + a₃ := by ring
      rw [e1, e2, e3, e4]
      ring
    rw [h1]
    calc
      ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p, ∑ x : ZMod p,
          f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
          f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃)
          = ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ x : ZMod p, ∑ a₃ : ZMod p,
              f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
              f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁ : ZMod p, ∑ x : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p,
            f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
            f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p,
            f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
            f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) := Finset.sum_comm
  rwa [hU_cube] at hS8

private lemma natCast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  exact absurd (Nat.le_of_dvd hn0 hdvd) (by omega)

private lemma u3_nonuniformity :
    ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      2 ≤ α ^ 3 * (p : ℝ) →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  intro p hp E hfree α f hdense
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hE_lt : E.card < p := by
    by_contra hge
    push Not at hge
    have huniv : E = Finset.univ := Finset.eq_univ_of_card E (by
      have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hle ⊢
      omega)
    have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    exact hfree ⟨0, 1, h1ne0, fun i _ => by rw [huniv]; exact Finset.mem_univ _⟩
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    exact_mod_cast hE_lt.le
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hcases : p = 2 ∨ p = 3 := by
      have : p ≠ 4 := fun h => by subst h; norm_num at hp_prime
      omega
    rcases hcases with rfl | rfl
    · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hα_bd : α ≤ 1 / 2 := by dsimp only [α]; linarith
      have h3 : α ^ 3 * (2 : ℝ) ≤ (1 / 2 : ℝ) ^ 3 * 2 := by nlinarith [sq_nonneg α]
      norm_num at h3 hdense
      linarith
    · have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hα_bd : α ≤ 2 / 3 := by dsimp only [α]; linarith
      have h3 : α ^ 3 * (3 : ℝ) ≤ (2 / 3 : ℝ) ^ 3 * 3 := by nlinarith [sq_nonneg α]
      norm_num at h3 hdense
      linarith
  have hc1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hc2 : (2 : ZMod p) ≠ 0 := by
    have h := natCast_ne_zero_of_lt (p := p) 2 (by omega) (by omega)
    simpa using h
  have hc3 : (3 : ZMod p) ≠ 0 := by
    have h := natCast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
    simpa using h
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let cα : ZMod p → ℝ := fun _ => α
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by dsimp only [g]; split_ifs <;> norm_num
  have hcα_bd : ∀ x, |cα x| ≤ 1 := fun _ => by dsimp only [cα]; rw [abs_of_nonneg hα_nn]; exact hα_le1
  let Λ : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → ℝ :=
    fun u₀ u₁ u₂ u₃ => ∑ x : ZMod p, ∑ d : ZMod p,
      u₀ x * u₁ (x + d) * u₂ (x + 2 * d) * u₃ (x + 3 * d)
  have hΛg : Λ g g g g = (E.card : ℝ) := by
    dsimp only [Λ]
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [add_zero, mul_zero, g]
        split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra hm; simp [g, hm] at hne
        have h1 : x + d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h2 : x + 2 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h3 : x + 3 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner, g]
    simp
  have hΛα : Λ cα cα cα cα = (p : ℝ) ^ 2 * α ^ 4 := by
    dsimp only [Λ, cα]
    simp [ZMod.card]
    ring
  have htel : Λ g g g g - Λ cα cα cα cα =
      Λ f g g g + Λ cα f g g + Λ cα cα f g + Λ cα cα cα f := by
    dsimp only [Λ]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    have hf_eq : ∀ z, f z = g z - cα z := fun _ => rfl
    simp only [hf_eq]
    ring
  let U3 : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hB0 : (Λ f g g g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have h := gvn3 f g g g hg_bd hg_bd hg_bd 1 2 3 hc1 hc2 hc3
    simpa only [Λ, one_mul] using h
  have hB1 : (Λ cα f g g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have heq : Λ cα f g g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) * g (x + 2 * d) := by
      dsimp only [Λ]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * f (x + d) * g (x + 2 * d) * g (x + 3 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) * g (y + 2 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum d]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - d + d = y := by ring
        have e2 : y - d = y + (-1 : ZMod p) * d := by ring
        have e3 : y - d + 2 * d = y + 1 * d := by ring
        have e4 : y - d + 3 * d = y + 2 * d := by ring
        rw [e1, e3, e4, e2]
        ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn3 f cα g g hcα_bd hg_bd hg_bd (-1) 1 2 (neg_ne_zero.mpr hc1) hc1 hc2
  have hB2 : (Λ cα cα f g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have heq : Λ cα cα f g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) := by
      dsimp only [Λ]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * f (x + 2 * d) * g (x + 3 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (2 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - 2 * d = y + (-2 : ZMod p) * d := by ring
        have e2 : y - 2 * d + d = y + (-1 : ZMod p) * d := by ring
        have e3 : y - 2 * d + 2 * d = y := by ring
        have e4 : y - 2 * d + 3 * d = y + 1 * d := by ring
        rw [e2, e3, e4, e1]
        ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn3 f cα cα g hcα_bd hcα_bd hg_bd (-2) (-1) 1
      (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1) hc1
  have hB3 : (Λ cα cα cα f) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have heq : Λ cα cα cα f = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-3 : ZMod p) * d) * cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) := by
      dsimp only [Λ]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * cα (x + 2 * d) * f (x + 3 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-3 : ZMod p) * d) * cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (3 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - 3 * d = y + (-3 : ZMod p) * d := by ring
        have e2 : y - 3 * d + d = y + (-2 : ZMod p) * d := by ring
        have e3 : y - 3 * d + 2 * d = y + (-1 : ZMod p) * d := by ring
        have e4 : y - 3 * d + 3 * d = y := by ring
        rw [e2, e3, e4, e1]
        ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn3 f cα cα cα hcα_bd hcα_bd hcα_bd (-3) (-2) (-1)
      (neg_ne_zero.mpr hc3) (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1)
  have hdiff_ge : (p : ℝ) ^ 2 * (α ^ 4 / 2) ≤ Λ cα cα cα cα - Λ g g g g := by
    rw [hΛα, hΛg]
    have hE_eq : (E.card : ℝ) = α * (p : ℝ) := by
      dsimp only [α]
      exact (div_mul_cancel₀ _ hp_pos.ne').symm
    rw [hE_eq]
    have hαp : 2 * (α * (p : ℝ)) ≤ (p : ℝ) ^ 2 * α ^ 4 := by
      have h1 : 2 * (α * (p : ℝ)) ≤ (α ^ 3 * (p : ℝ)) * (α * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hdense (mul_nonneg hα_nn hp_pos.le)
      linarith
    linarith
  let M : ℝ := max (max |Λ f g g g| |Λ cα f g g|) (max |Λ cα cα f g| |Λ cα cα cα f|)
  have hM_ge : (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ M := by
    have htri : |Λ g g g g - Λ cα cα cα cα| ≤ 4 * M := by
      rw [htel]
      have h1 : |Λ f g g g + Λ cα f g g + Λ cα cα f g + Λ cα cα cα f| ≤
          |Λ f g g g| + |Λ cα f g g| + |Λ cα cα f g| + |Λ cα cα cα f| := by
        have a := abs_add_le (Λ f g g g + Λ cα f g g + Λ cα cα f g) (Λ cα cα cα f)
        have b := abs_add_le (Λ f g g g + Λ cα f g g) (Λ cα cα f g)
        have c := abs_add_le (Λ f g g g) (Λ cα f g g)
        linarith
      have hm0 : |Λ f g g g| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hm1 : |Λ cα f g g| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hm2 : |Λ cα cα f g| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hm3 : |Λ cα cα cα f| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have habs : Λ cα cα cα cα - Λ g g g g ≤ |Λ g g g g - Λ cα cα cα cα| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have hM8 : M ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have hpe : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      have : (8 : ℕ) = 2 * 4 := rfl
      rw [this, pow_mul, sq_abs, ← pow_mul]
    rcases max_choice (max |Λ f g g g| |Λ cα f g g|) (max |Λ cα cα f g| |Λ cα cα cα f|) with hA | hA <;>
    · dsimp only [M]; rw [hA]
      first
      | (rcases max_choice |Λ f g g g| |Λ cα f g g| with hB | hB <;> rw [hB, hpe] <;> assumption)
      | (rcases max_choice |Λ cα cα f g| |Λ cα cα cα f| with hB | hB <;> rw [hB, hpe] <;> assumption)
  have hpow : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ (p : ℝ) ^ 12 * U3 :=
    (pow_le_pow_left₀ (by positivity) hM_ge 8).trans hM8
  have hmul : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * U3 := by
    calc (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 := by ring
      _ ≤ (p : ℝ) ^ 12 * U3 := hpow
  exact le_of_mul_le_mul_left hmul (by positivity)


private noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] : eChar p 0 = 1 := by
  unfold eChar; simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar p a) = eChar p (-a) := by
  have hconj : starRingEnd ℂ (eChar p a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : eChar p (-a) * eChar p a = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * eChar p a = 1 := by
    unfold eChar
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar p (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [eChar_zero]
  · have hshift : eChar p y * ∑ ξ : ZMod p, eChar p (y * ξ) = ∑ ξ : ZMod p, eChar p (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_add]; congr 1; change y + y * ξ = y * (1 + ξ); ring
    have hne : eChar p y ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]; ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn_pos_z : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have hn1 : 1 ≤ n := by omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar p y - 1) * ∑ ξ : ZMod p, eChar p (y * ξ) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, eChar_neg]
      have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_neg]
        have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
          rw [← eChar_add]; congr 1; ring
        calc
          (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ) = eChar p ((x - y + u - v) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * eChar p ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y + u - v) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]; ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := fun h0 => hv (by linear_combination -h0)
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma u2_le_fourier_max {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 := parseval_fourth g
  have h2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hg x, sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

lemma u3_le_deriv_spectrum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 := by
  have hper : ∀ h : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ₀)‖ ^ 2 := by
    intro h
    apply u2_le_fourier_max (fun x => f x * f (x + h))
    intro x; rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
  choose ξ hξ using hper
  refine ⟨ξ, ?_⟩
  have hswap :
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := by
    have h1 : ∀ x : ZMod p,
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
      intro x
      calc
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
            = ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
                f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
                f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
              f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₁ _ =>
                Finset.sum_congr rfl fun h₂ _ => by ring
    simp_rw [h1]; exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => hξ h

lemma cyclic_embed_4ap_free {N p : ℕ} (hp : p.Prime) (hpN : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i : ℕ, i < 4 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 4), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega); have h1 := hxseq 1 (by omega); rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < 4), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 4), xs i hi = xs 0 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < 4), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 4), xs (3 - i) (by omega) = xs 3 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (3 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (3 - (i + 1) + 1) (by omega) = xs (3 - i) (by omega) := by congr 1; omega
        rw [hEq] at hs
        have : xs (3 - (i + 1)) (by omega) = xs (3 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 3 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (3 - i) (by omega)


lemma superpolylog_beats_rpow {A c β C_add K L : ℝ} (hA : 1 < A) (hc : 0 < c)
    (hβ0 : 0 < β) (hAβ : 1 < A * β) (hK : 0 < K) (hCadd : 0 ≤ C_add) (hL : 0 ≤ L) (Q₀ : ℕ) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      t ^ (1 / β) + C_add < c * t ^ A ∧
      K * t ^ (1 / β) + L ≤ Real.exp t ∧
      (Q₀ : ℝ) ≤ Real.exp (Real.exp t) := by
  have hlt : 1 / β < A := (div_lt_iff₀ hβ0).mpr (by linarith)
  have hdiff : 0 < A - 1 / β := by linarith
  have h1 : ∀ᶠ t : ℝ in atTop, 2 / c ≤ t ^ (A - 1 / β) :=
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (2 / c)
  have h2 : ∀ᶠ t : ℝ in atTop, (C_add + 1) / (c / 2) ≤ t ^ A :=
    (tendsto_rpow_atTop (by linarith : 0 < A)).eventually_ge_atTop ((C_add + 1) / (c / 2))
  let m : ℕ := ⌈1 / β⌉₊ + 1
  have hm_ge : 1 / β ≤ ((m - 1 : ℕ) : ℝ) := by
    have : m - 1 = ⌈1 / β⌉₊ := by omega
    rw [this]; exact Nat.le_ceil _
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp h1
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp h2
  let T₀ : ℝ := max (max (max 2 T1) (max T2 (2 * K * (Nat.factorial m : ℝ) + 2 * L + 2)))
    (Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) + 2)
  refine ⟨T₀, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT1t : 2 / c ≤ t ^ (A - 1 / β) :=
    hT1 t (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) ht)
  have hT2t : (C_add + 1) / (c / 2) ≤ t ^ A :=
    hT2 t (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) ht)
  have hT3t : 2 * K * (Nat.factorial m : ℝ) + 2 * L + 2 ≤ t :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) ht
  have hT4t : Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) + 2 ≤ t :=
    le_trans (le_max_right _ _) ht
  refine ⟨?_, ?_, ?_⟩
  · have hmul_A : t ^ A = t ^ (1 / β) * t ^ (A - 1 / β) := by
      rw [← Real.rpow_add htpos]; congr 1; ring
    have hpart1 : t ^ (1 / β) ≤ (c / 2) * t ^ A := by
      rw [hmul_A]
      have hrp : 0 ≤ t ^ (1 / β) := Real.rpow_nonneg htpos.le _
      have hmul := mul_le_mul_of_nonneg_left hT1t hrp
      have hdiv : (c / 2) * (t ^ (1 / β) * (2 / c)) = t ^ (1 / β) := by field_simp [hc.ne']
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ c / 2 by positivity)
      linarith
    have hpart2 : C_add + 1 ≤ (c / 2) * t ^ A := by
      rwa [div_le_iff₀ (show 0 < c / 2 by positivity), mul_comm] at hT2t
    linarith
  · have hpow_le : t ^ (1 / β) ≤ t ^ (m - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1 hm_ge
    have hm_pos : 1 ≤ m := by omega
    have htm : t ^ (m - 1) * t = t ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hfac : t ^ m / (Nat.factorial m : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t htpos.le m
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have htm_le : t ^ m ≤ (Nat.factorial m : ℝ) * Real.exp t := by
      rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
    have h1_le : K * t ^ (1 / β) ≤ (1 / 2) * Real.exp t := by
      have hKt : K * t ^ (1 / β) * t ≤ K * ((Nat.factorial m : ℝ) * Real.exp t) := by
        calc K * t ^ (1 / β) * t ≤ K * t ^ (m - 1) * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK.le) htpos.le
          _ = K * (t ^ (m - 1) * t) := by ring
          _ = K * t ^ m := by rw [htm]
          _ ≤ K * ((Nat.factorial m : ℝ) * Real.exp t) := by nlinarith
      have h2Kt : 2 * K * (Nat.factorial m : ℝ) ≤ t := by linarith
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      have : (2 * K * (Nat.factorial m : ℝ)) * Real.exp t ≤ t * Real.exp t :=
        mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
      nlinarith
    have h2_le : L ≤ (1 / 2) * Real.exp t := by
      have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have hKfac : 0 ≤ 2 * K * (Nat.factorial m : ℝ) := by positivity
      linarith
    linarith
  · have hQ3 : 0 < (Q₀ : ℝ) + 3 := by positivity
    have hlogQ3_pos : 0 < Real.log ((Q₀ : ℝ) + 3) + 3 := by
      have : 0 ≤ Real.log ((Q₀ : ℝ) + 3) := Real.log_nonneg (by linarith)
      linarith
    have hexp1 : Real.log ((Q₀ : ℝ) + 3) + 3 ≤ Real.exp t := by
      have hle : Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) ≤ t := by linarith
      exact (Real.log_le_iff_le_exp hlogQ3_pos).mp hle
    have hexp2 : (Q₀ : ℝ) + 3 ≤ Real.exp (Real.exp t) := by
      have hle : Real.log ((Q₀ : ℝ) + 3) ≤ Real.exp t := by linarith
      exact (Real.log_le_iff_le_exp hQ3).mp hle
    linarith



theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro hquad_ex hinv
  obtain ⟨c₁, K₁, hc₁, hquad⟩ := hquad_ex
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv c₁ K₁ hc₁
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hP
  let β : ℝ := (1 + 1 / A) / 2
  have hA0 : 0 < A := by linarith
  have h1A : 1 / A < 1 := (div_lt_one hA0).mpr hA1
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β < 1 := by dsimp only [β]; linarith
  have hAβ : 1 < A * β := by
    have : A * β = (A + 1) / 2 := by dsimp only [β]; field_simp [hA0.ne']
    linarith
  obtain ⟨T₀, hT₀2, hT₀⟩ := superpolylog_beats_rpow hA1 hc hβ0 hAβ
    (show (0 : ℝ) < 3 by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 128)) (max Q₀ 16)
  refine ⟨β, 1 / 2, 1, 2, T₀, hβ0, hβ1, by norm_num, by norm_num, one_pos, ?_⟩
  intro N S hN hS hScard hfree
  dsimp only
  set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  intro hp2 hloglog
  exfalso
  have hp_pos : 0 < p := by linarith
  have hloglogN_ge : T₀ ≤ Real.log (Real.log (N : ℝ)) := by
    have : 0 ≤ p ^ β := Real.rpow_nonneg hp_pos.le _; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hScard
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * N) (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hN_lt_q : (N : ℝ) < (q : ℝ) := by exact_mod_cast (show N < q by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_le_logq : Real.log (N : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hN_pos hN_lt_q.le
  have ht_ge_logN : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log hlogN_pos hlogN_le_logq
  set t : ℝ := Real.log (Real.log (q : ℝ))
  have ht_ge : T₀ ≤ t := le_trans hloglogN_ge ht_ge_logN
  obtain ⟨hbeat1, hbeat2, hbeat3⟩ := hT₀ t ht_ge
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlogN_pos hlogN_le_logq
  have hexpt : Real.exp t = Real.log (q : ℝ) := Real.exp_log hlogq_pos
  have hexpexpt : Real.exp (Real.exp t) = (q : ℝ) := by rw [hexpt, Real.exp_log hq_pos]
  have hq_ge_Q0 : Q₀ ≤ q := by
    have h1 : ((max Q₀ 16 : ℕ) : ℝ) ≤ (q : ℝ) := by rwa [hexpexpt] at hbeat3
    have h2 : max Q₀ 16 ≤ q := by exact_mod_cast h1
    omega
  have hp_le_trpow : p ≤ t ^ (1 / β) := by
    have h1 : p ^ β ≤ t := by linarith
    have h2 : (p ^ β) ^ (1 / β) ≤ t ^ (1 / β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) h1 (by positivity)
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h2
    exact h2
  have hE := cyclic_embed_4ap_free hq_prime (by omega) hS hfree
  set E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hEcard : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hE.1
  have hlog_le_p : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := le_max_right _ _
  have h2N_le : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp p :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_le_p
  have hS_ge : 2 * (N : ℝ) * Real.exp (-p) ≤ (S.card : ℝ) := by
    rw [Real.exp_neg]
    have h1 : 2 * (N : ℝ) ≤ Real.exp p * (S.card : ℝ) := by rwa [div_le_iff₀ hScard_pos] at h2N_le
    rw [mul_inv_le_iff₀ (Real.exp_pos p)]; linarith
  have hq_le8N : (q : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast (show q ≤ 8 * N by omega)
  set α : ℝ := (E.card : ℝ) / (q : ℝ)
  have hα_ge : Real.exp (-p) / 4 ≤ α := by
    dsimp only [α]; rw [hEcard, div_le_div_iff₀ (by norm_num) hq_pos]
    have := mul_le_mul_of_nonneg_right hq_le8N (Real.exp_pos (-p)).le; linarith
  have hα_exp : Real.exp (-(p + Real.log 4)) ≤ α := by
    have heq : Real.exp (-(p + Real.log 4)) = Real.exp (-p) / 4 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num : (0 : ℝ) < 4), div_eq_mul_inv]
    rwa [heq]
  have hEgt : (q : ℝ) * Real.exp (-c * t ^ A) < (E.card : ℝ) := by
    have hexp_lt : Real.exp (-c * t ^ A) < Real.exp (-(p + Real.log 4)) := Real.exp_lt_exp.mpr (by linarith)
    have h1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hexp_lt hα_exp) hq_pos
    have hqα : (q : ℝ) * α = (E.card : ℝ) := by dsimp only [α]; field_simp [hq_pos.ne']
    rwa [hqα] at h1
  have hdense : 2 ≤ α ^ 3 * (q : ℝ) := by
    have h3p : 3 * p + Real.log 128 ≤ Real.log (q : ℝ) := by rw [← hexpt]; linarith
    have hexp_le_q : Real.exp (3 * p + Real.log 128) ≤ (q : ℝ) := (Real.le_log_iff_exp_le hq_pos).mp h3p
    have h128 : Real.exp (3 * p + Real.log 128) = 128 * Real.exp (3 * p) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 128), mul_comm]
    rw [h128] at hexp_le_q
    have hα3 : (Real.exp (-p) / 4) ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ (by positivity) hα_ge 3
    have hexp_prod : Real.exp (-p) ^ 3 * Real.exp (3 * p) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (2 : ℝ) = (Real.exp (-p) / 4) ^ 3 * (128 * Real.exp (3 * p)) := by
          have : (Real.exp (-p) / 4) ^ 3 * (128 * Real.exp (3 * p)) =
              2 * (Real.exp (-p) ^ 3 * Real.exp (3 * p)) := by ring
          rw [this, hexp_prod, mul_one]
      _ ≤ α ^ 3 * (128 * Real.exp (3 * p)) := mul_le_mul_of_nonneg_right hα3 (by positivity)
      _ ≤ α ^ 3 * (q : ℝ) := mul_le_mul_of_nonneg_left hexp_le_q (by positivity)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hu3 := u3_nonuniformity q E hE.2 hdense
  have hf_bd : ∀ x, |f x| ≤ 1 := by
    intro x
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hα_le1 : α ≤ 1 := by
      dsimp only [α]; rw [div_le_one hq_pos]
      exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
    dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨ξ, hξ⟩ := u3_le_deriv_spectrum f hf_bd
  have hmul_le : (q : ℝ) * ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤
      (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ ^ 2 := by
    calc (q : ℝ) * ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) = (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
      _ ≤ _ := hu3
      _ ≤ _ := hξ
  have hcorr : (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
      ∑ h : ZMod q, ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ ^ 2 :=
    le_of_mul_le_mul_left hmul_le hq_pos
  have hα_pos : 0 < α := div_pos (lt_trans (mul_pos hq_pos (Real.exp_pos _)) hEgt) hq_pos
  have henergy := hquad q f α hf_bd hα_pos ξ hcorr
  exact hE.2 (hQ₀ q hq_ge_Q0 E hEgt ⟨ξ, hcorr, henergy⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R3
