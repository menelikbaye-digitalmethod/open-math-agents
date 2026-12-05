import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R1
import Mathlib

namespace OMA.PV
open Finset

theorem chi_conj {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  exact (Complex.inv_eq_conj (Circle.norm_coe _)).symm

theorem parseval {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ a, (φ a : ℂ) * ZMod.stdAddChar (a * ξ)‖ ^ 2 = p * ∑ a, φ a ^ 2 := by
  have key : ∀ ξ : ZMod p, ((‖∑ a, (φ a : ℂ) * ZMod.stdAddChar (a * ξ)‖ : ℂ)) ^ 2 =
      ∑ a, ∑ b, (φ a : ℂ) * φ b * ZMod.stdAddChar (ξ * (a - b)) := by
    intro ξ
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, chi_conj]
    have h : ξ * (a - b) = a * ξ + -(b * ξ) := by ring
    rw [h, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [key]
  calc ∑ ξ : ZMod p, ∑ a, ∑ b, (φ a : ℂ) * φ b * ZMod.stdAddChar (ξ * (a - b))
      = ∑ a, ∑ ξ : ZMod p, ∑ b, (φ a : ℂ) * φ b * ZMod.stdAddChar (ξ * (a - b)) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ ξ : ZMod p, (φ a : ℂ) * φ b * ZMod.stdAddChar (ξ * (a - b)) :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, (φ a : ℂ) * φ b * (if a - b = 0 then (p : ℂ) else 0) := by
        simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
          ZMod.card]
        simp
    _ = (p : ℂ) * ∑ a, (φ a : ℂ) ^ 2 := by
        simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring

theorem u2 {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ0 : ZMod p, ∑ x, ∑ a, ∑ b, g x * g (x + a) * g (x + b) * g (x + a + b) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ0).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hχ : ∀ z : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ)) =
      ZMod.stdAddChar z := by
    intro z
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp_rw [hχ]
  set c : ZMod p → ℝ := fun a => ∑ x, g x * g (x + a) with hc
  set G : ZMod p → ℂ := fun ξ => ∑ x, (g x : ℂ) * ZMod.stdAddChar (x * ξ) with hG
  -- the box sum is the energy of c
  have hbox : ∑ x, ∑ a, ∑ b, g x * g (x + a) * g (x + b) * g (x + a + b) = ∑ a, c a ^ 2 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [hc]
    rw [sq, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun b => ?_)
    simp only [Equiv.coe_addLeft]
    rw [add_right_comm x a b]
    ring
  -- |G|^2 is the transform of c
  have hcg : ∀ ξ : ZMod p, ‖∑ a, (c a : ℂ) * ZMod.stdAddChar (a * ξ)‖ = ‖G ξ‖ ^ 2 := by
    intro ξ
    have e : ∑ a, (c a : ℂ) * ZMod.stdAddChar (a * ξ) = ((‖G ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [hG, hc]
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      refine Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun a => ?_)
      simp only [Equiv.coe_addLeft]
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, chi_conj]
      have h : (y + a) * ξ = a * ξ + y * ξ := by ring
      have h0 : ZMod.stdAddChar (y * ξ) * ZMod.stdAddChar (-(y * ξ)) = (1 : ℂ) := by
        rw [← AddChar.map_add_eq_mul]
        simp
      rw [h, AddChar.map_add_eq_mul]
      calc (g y : ℂ) * (g (y + a) : ℂ) * ZMod.stdAddChar (a * ξ)
          = (g y : ℂ) * (g (y + a) : ℂ) * ZMod.stdAddChar (a * ξ) *
              (ZMod.stdAddChar (y * ξ) * ZMod.stdAddChar (-(y * ξ))) := by rw [h0, mul_one]
        _ = _ := by ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hP1 := parseval c
  simp_rw [hcg] at hP1
  have hP2 := parseval g
  obtain ⟨ξ0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖G ξ‖ ^ 2) Finset.univ_nonempty
  refine ⟨ξ0, ?_⟩
  rw [hbox]
  have hg2 : ∑ a, g a ^ 2 ≤ (p : ℝ) := by
    calc ∑ a, g a ^ 2 ≤ ∑ _a : ZMod p, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
            have := hg x
            rw [abs_le] at this
            nlinarith [this.1, this.2])
      _ = p := by simp
  have hM0 : 0 ≤ ‖G ξ0‖ ^ 2 := by positivity
  have h1 : (p : ℝ) * ∑ a, c a ^ 2 ≤ ‖G ξ0‖ ^ 2 * ((p : ℝ) * ∑ a, g a ^ 2) := by
    rw [← hP1, ← hP2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun ξ _ => ?_)
    have := hmax ξ (Finset.mem_univ _)
    have h0 : 0 ≤ ‖G ξ‖ ^ 2 := by positivity
    calc (‖G ξ‖ ^ 2) ^ 2 = ‖G ξ‖ ^ 2 * ‖G ξ‖ ^ 2 := by ring
      _ ≤ ‖G ξ0‖ ^ 2 * ‖G ξ‖ ^ 2 := mul_le_mul_of_nonneg_right this h0
  have h2 : ‖G ξ0‖ ^ 2 * ((p : ℝ) * ∑ a, g a ^ 2) ≤ ‖G ξ0‖ ^ 2 * ((p : ℝ) * p) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hp.le) hM0
  have h3 : (p : ℝ) * ∑ a, c a ^ 2 ≤ (p : ℝ) * ((p : ℝ) * ‖G ξ0‖ ^ 2) := by
    calc (p : ℝ) * ∑ a, c a ^ 2 ≤ ‖G ξ0‖ ^ 2 * ((p : ℝ) * p) := h1.trans h2
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hp

end OMA.PV

namespace OMA.PV
open Finset

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem sum_rot4 {G : Type*} [Fintype G] (F : G → G → G → G → ℝ) :
    ∑ x, ∑ a, ∑ b, ∑ h, F x a b h = ∑ h, ∑ x, ∑ a, ∑ b, F x a b h := by
  calc ∑ x, ∑ a, ∑ b, ∑ h, F x a b h = ∑ x, ∑ a, ∑ h, ∑ b, F x a b h :=
        sum_congr rfl fun x _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ x, ∑ h, ∑ a, ∑ b, F x a b h := sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_rot3 {G : Type*} [Fintype G] (F : G → G → G → ℝ) :
    ∑ a, ∑ b, ∑ x, F a b x = ∑ x, ∑ a, ∑ b, F a b x := by
  calc ∑ a, ∑ b, ∑ x, F a b x = ∑ a, ∑ x, ∑ b, F a b x :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end OMA.PV


open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R1.H2 := by
  intro p _ f hf
  have hg : ∀ h₁ h₂ x : ZMod p, |f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)| ≤ 1 :=
    fun h₁ h₂ x => OMA.PV.abs_mul_le_one (OMA.PV.abs_mul_le_one
      (OMA.PV.abs_mul_le_one (hf _) (hf _)) (hf _)) (hf _)
  choose ξ hξ using fun h₁ h₂ : ZMod p =>
    OMA.PV.u2 (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (hg h₁ h₂)
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => ?_
  rw [OMA.PV.sum_rot3]
  refine le_trans (le_of_eq ?_) (hξ h₁ h₂)
  refine sum_congr rfl fun x _ => sum_congr rfl fun h₃ _ => sum_congr rfl fun h₄ _ => ?_
  beta_reduce
  rw [show x + h₃ + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₃ + h₄ by ring,
    show x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ by ring,
    show x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ by ring,
    show x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ by ring,
    show x + h₃ + h₁ = x + h₁ + h₃ by ring,
    show x + h₃ + h₂ = x + h₂ + h₃ by ring,
    show x + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₄ by ring,
    show x + h₄ + h₁ = x + h₁ + h₄ by ring,
    show x + h₄ + h₂ = x + h₂ + h₄ by ring]
  ring
