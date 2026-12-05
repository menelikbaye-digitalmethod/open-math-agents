import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Full Gowers U^3 + Parseval reduction to additive-quadruple energy for quasipolynomial 4-AP VDW

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H1` (quasipolynomial multicolor
van der Waerden bound for 4-APs) past both `U^3` non-uniformity and Parseval derivative-
spectrum extraction (both proved in-file) to:
1. `H1` (Gowers Cauchy-Schwarz additive-quadruple energy of the derivative spectrum `ξ`).
2. `H2` (Stretched-exponential 4-AP existence from derivative-spectrum Fourier correlation
   together with large additive-quadruple energy).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3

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

/-- Stretched-exponential 4-AP existence from derivative-spectrum correlation and additive energy. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ E : Finset (ZMod p),
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (E.card : ℝ) →
        (∃ ξ : ZMod p → ZMod p,
          (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
            ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
              q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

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

lemma pigeonhole_color (N q : ℕ) (hq : 0 < q) (col : ℕ → Fin q) :
    ∃ c0 : Fin q, N ≤ q * ((Finset.Icc 1 N).filter (fun x => col x = c0)).card := by
  have hsum : ∑ c0 : Fin q, ((Finset.Icc 1 N).filter (fun x => col x = c0)).card = N := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.Icc 1 N) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Nat.card_Icc] using h.symm
  by_contra hall
  push Not at hall
  have hlt : ∑ c0 : Fin q, q * ((Finset.Icc 1 N).filter (fun x => col x = c0)).card < q * N := by
    calc
      ∑ c0 : Fin q, q * ((Finset.Icc 1 N).filter (fun x => col x = c0)).card
          < ∑ _c0 : Fin q, N := Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun c0 _ => hall c0)
      _ = q * N := by simp
  rw [← Finset.mul_sum, hsum] at hlt
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3.H1 := by
  intro h1 h2
  obtain ⟨c₁, K₁, hc₁, hquad⟩ := h1
  obtain ⟨c, ε, hc, hε0, hε1, hP⟩ := h2 c₁ K₁ hc₁
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  let A : ℝ := 2 / ε
  have hA2 : 2 < A := by
    dsimp [A]
    rw [lt_div_iff₀ hε0]
    linarith
  have hA0 : 0 < A := by linarith
  have hAε : A * ε = 2 := by dsimp [A]; field_simp [hε0.ne']
  refine ⟨1, A, zero_lt_one, hA0, ?_⟩
  have hlogq : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowA : Tendsto (fun t : ℝ => t ^ A) atTop atTop := tendsto_rpow_atTop hA0
  have hexp_pow : Tendsto (fun q : ℕ => Real.exp (1 * Real.log (q : ℝ) ^ A)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (by
      simpa only [Function.comp_def, one_mul] using hpowA.comp hlogq)
  filter_upwards [eventually_ge_atTop 4, hexp_pow.eventually_ge_atTop (max (P₀ : ℝ) 16),
    hlogq.eventually_ge_atTop (max 5 (4 / c))] with q hq4 hN_ge hlogq_ge col
  have hlogq5 : (5 : ℝ) ≤ Real.log (q : ℝ) := le_trans (le_max_left _ _) hlogq_ge
  have hlogqc : 4 / c ≤ Real.log (q : ℝ) := le_trans (le_max_right _ _) hlogq_ge
  set N : ℕ := ⌈Real.exp (1 * Real.log (q : ℝ) ^ A)⌉₊
  have hN_ge_exp : Real.exp (Real.log (q : ℝ) ^ A) ≤ (N : ℝ) := by
    dsimp [N]
    simpa only [one_mul] using Nat.le_ceil (Real.exp (1 * Real.log (q : ℝ) ^ A))
  have hN_ge_P0 : P₀ ≤ N := by
    have h1 : (P₀ : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) (le_trans hN_ge (Nat.le_ceil _))
    exact_mod_cast h1
  have hN_ge_16 : 16 ≤ N := by
    have h1 : (16 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) (le_trans hN_ge (Nat.le_ceil _))
    exact_mod_cast h1
  obtain ⟨c0, hc0⟩ := pigeonhole_color N q (by omega) col
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun x => col x = c0)
  by_contra hno
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hmem⟩
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    have hm := Finset.mem_filter.mp (hmem i hi)
    have h0 := Finset.mem_filter.mp (hmem 0 (by omega))
    simp only [zero_mul, add_zero] at h0
    exact ⟨hm.1, hm.2.trans h0.2.symm⟩
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨hEcard, hEfree⟩ := cyclic_embed_4ap_free hp_prime hp_gt (Finset.filter_subset _ _) hSfree
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp_ge_N : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hp_le_4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hE_ge : (p : ℝ) / (4 * (q : ℝ)) ≤ (E.card : ℝ) := by
    have h1 : (N : ℝ) ≤ (q : ℝ) * (S.card : ℝ) := by exact_mod_cast hc0
    have h2 : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
    rw [h2, div_le_iff₀ (by positivity)]
    nlinarith
  have hlogp_ge : Real.log (q : ℝ) ^ A ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hN_ge_exp.trans hp_ge_N)
    rwa [Real.log_exp] at h1
  have hlogq_sq_le : Real.log (q : ℝ) ^ (2 : ℝ) ≤ Real.log (p : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hA2.le).trans hlogp_ge
  have hlog4q : Real.log (4 * (q : ℝ)) < c * Real.log (p : ℝ) ^ ε := by
    have hlog4 : Real.log 4 < 2 := by
      have h4e2 : (4 : ℝ) < Real.exp 2 := by
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at this
      have := Real.log_lt_log (by norm_num) h4e2
      rwa [Real.log_exp] at this
    have h4q_lt : Real.log (4 * (q : ℝ)) < 4 * Real.log (q : ℝ) := by
      rw [Real.log_mul (by norm_num) hqpos.ne']
      linarith
    have hpowε_ge : Real.log (q : ℝ) ^ 2 ≤ Real.log (p : ℝ) ^ ε := by
      have h1 := Real.rpow_le_rpow (by positivity) hlogp_ge hε0.le
      rw [← Real.rpow_mul (by linarith), hAε, Real.rpow_two] at h1
      exact h1
    have hprod : 4 * Real.log (q : ℝ) ≤ c * Real.log (q : ℝ) ^ 2 := by
      have h1 : 4 ≤ c * Real.log (q : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogqc hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      nlinarith
    have hc_mul := mul_le_mul_of_nonneg_left hpowε_ge hc.le
    linarith
  have hEgt : (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) := by
    have h4q_lt_exp : 4 * (q : ℝ) < Real.exp (c * Real.log (p : ℝ) ^ ε) := by
      have := Real.exp_lt_exp.mpr hlog4q
      rwa [Real.exp_log (by positivity)] at this
    have hinv_lt : Real.exp (-c * Real.log (p : ℝ) ^ ε) < 1 / (4 * (q : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left h4q_lt_exp (Real.exp_pos (-c * Real.log (p : ℝ) ^ ε))
      have heq : Real.exp (-c * Real.log (p : ℝ) ^ ε) *
          Real.exp (c * Real.log (p : ℝ) ^ ε) = 1 := by
        rw [← Real.exp_add, show -c * Real.log (p : ℝ) ^ ε +
          c * Real.log (p : ℝ) ^ ε = 0 by ring, Real.exp_zero]
      linarith
    have hmul := mul_lt_mul_of_pos_left hinv_lt hppos
    have hdiv : (p : ℝ) * (1 / (4 * (q : ℝ))) = (p : ℝ) / (4 * (q : ℝ)) := by ring
    linarith
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hdense : 2 ≤ α ^ 3 * (p : ℝ) := by
    have hα_ge : 1 / (4 * (q : ℝ)) ≤ α := by
      dsimp [α]; rw [div_le_div_iff₀ (by positivity) hppos]
      have := (div_le_iff₀ (by positivity)).mp hE_ge
      linarith
    have h128 : 128 * (q : ℝ) ^ 3 ≤ (p : ℝ) := by
      have hlog128 : Real.log 128 ≤ 5 := by
        have h128e5 : (128 : ℝ) ≤ Real.exp 5 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
          rw [← Real.exp_nat_mul] at h5
          norm_num at h5 ⊢
          linarith
        have := Real.log_le_log (by norm_num) h128e5
        rwa [Real.log_exp] at this
      have hsq : 4 * Real.log (q : ℝ) ≤ Real.log (q : ℝ) ^ (2 : ℕ) := by nlinarith
      have hsq_p : Real.log (q : ℝ) ^ (2 : ℕ) ≤ Real.log (p : ℝ) := by
        simpa only [Real.rpow_two] using hlogq_sq_le
      have hlog_bd : Real.log (128 * (q : ℝ) ^ 3) ≤ Real.log (p : ℝ) := by
        calc Real.log (128 * (q : ℝ) ^ 3)
            = Real.log 128 + 3 * Real.log (q : ℝ) := by
                rw [Real.log_mul (by norm_num) (pow_pos hqpos 3).ne', Real.log_pow]
                push_cast; ring
          _ ≤ 5 + 3 * Real.log (q : ℝ) := by linarith [hlog128]
          _ ≤ 4 * Real.log (q : ℝ) := by linarith [hlogq5]
          _ ≤ Real.log (q : ℝ) ^ (2 : ℕ) := hsq
          _ ≤ Real.log (p : ℝ) := hsq_p
      exact (Real.log_le_log_iff (by positivity) hppos).mp hlog_bd
    have hpow3 : (1 / (4 * (q : ℝ))) ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ (by positivity) hα_ge 3
    have hmul := mul_le_mul hpow3 h128 (by positivity) (by positivity)
    have hsimp : (1 / (4 * (q : ℝ))) ^ 3 * (128 * (q : ℝ) ^ 3) = 2 := by
      field_simp [hqpos.ne']; ring
    linarith
  have hU3 := u3_nonuniformity p E hEfree hdense
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hppos]
    have hle : E.card ≤ p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ E
        _ = p := by simp
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
    intro x; dsimp [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨ξ, hξ⟩ := u3_le_deriv_spectrum f hf_bd
  have hmul_le : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 := by
    calc (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) = (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
      _ ≤ _ := hU3
      _ ≤ _ := hξ
  have hcorr : (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
      ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 :=
    le_of_mul_le_mul_left hmul_le hppos
  have hα_pos : 0 < α := div_pos (lt_trans (mul_pos hppos (Real.exp_pos _)) hEgt) hppos
  have henergy := hquad p f α hf_bd hα_pos ξ hcorr
  exact hEfree (hP₀ p (by omega) E hEgt ⟨ξ, hcorr, henergy⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3
