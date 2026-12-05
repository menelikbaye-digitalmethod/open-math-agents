import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

namespace OMA.EN
open Finset ZMod

theorem chi_norm {p : ℕ} [Fact p.Prime] (z : ZMod p) : ‖(stdAddChar z : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

theorem chi_conj {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (starRingEnd ℂ) (stdAddChar z) = stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (chi_norm z)).symm

theorem chi_sum {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    ∑ x : ZMod p, (stdAddChar (x * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

theorem cparseval {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℂ) :
    ∑ r : ZMod p, ‖∑ a, φ a * stdAddChar (a * r)‖ ^ 2 = p * ∑ a, ‖φ a‖ ^ 2 := by
  have key : ∀ r : ZMod p, ((‖∑ a, φ a * stdAddChar (a * r)‖ : ℂ)) ^ 2 =
      ∑ a, ∑ b, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b)) := by
    intro r
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), chi_conj]
    have h : r * (a - b) = a * r + -(b * r) := by ring
    rw [h, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [key]
  calc ∑ r : ZMod p, ∑ a, ∑ b, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b))
      = ∑ a, ∑ r : ZMod p, ∑ b, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b)) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ r : ZMod p, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b)) :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, φ a * (starRingEnd ℂ) (φ b) * (if a - b = 0 then (p : ℂ) else 0) := by
        simp_rw [← Finset.mul_sum, chi_sum]
    _ = (p : ℂ) * ∑ a, (‖φ a‖ : ℂ) ^ 2 := by
        simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        ring

theorem autocorr {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x, (g x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ((∑ y, g y * g (y + a) : ℝ) : ℂ) * stdAddChar (a * ξ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  symm
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun a => ?_)
  simp only [Equiv.coe_addLeft]
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, chi_conj]
  have h : (y + a) * ξ = a * ξ + y * ξ := by ring
  have h0 : (stdAddChar (y * ξ) : ℂ) * stdAddChar (-(y * ξ)) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    simp
  rw [h, AddChar.map_add_eq_mul]
  calc (g y : ℂ) * (g (y + a) : ℂ) * stdAddChar (a * ξ)
      = (g y : ℂ) * (g (y + a) : ℂ) * stdAddChar (a * ξ) *
          ((stdAddChar (y * ξ) : ℂ) * stdAddChar (-(y * ξ))) := by rw [h0, mul_one]
    _ = _ := by ring

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem step12 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : ZMod p → ZMod p) :
    (∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p,
        ‖∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h)‖ ^ 2 := by
  set S := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2
    with hS
  set T : ZMod p → ZMod p → ℂ :=
    fun u y => ∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h) with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun h _ => by positivity
  have hSC : (S : ℂ) = ∑ u, ∑ y, ((f y * f (y + u) : ℝ) : ℂ) * T u y := by
    rw [hS, Complex.ofReal_sum]
    have e : ∀ h : ZMod p,
        ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ((∑ y, f y * f (y + h) * (f (y + a) * f (y + a + h)) : ℝ) : ℂ) *
          stdAddChar (a * ξ h) := fun h => autocorr (fun x => f x * f (x + h)) (ξ h)
    simp_rw [e]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [hT]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    rw [add_right_comm y u h]
    ring
  have hle : S ≤ ∑ u, ∑ y, ‖T u y‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [h1, hSC]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := abs_mul_le_one (hf y) (hf (y + u))
    nlinarith [norm_nonneg (T u y)]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h2 : (∑ u, ∑ y, ‖T u y‖) ^ 2 ≤ (p : ℝ) * ∑ u, (∑ y, ‖T u y‖) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
      (f := fun u => ∑ y, ‖T u y‖)
    simpa [Finset.card_univ, ZMod.card] using this
  have h3 : ∀ u, (∑ y, ‖T u y‖) ^ 2 ≤ (p : ℝ) * ∑ y, ‖T u y‖ ^ 2 := by
    intro u
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
      (f := fun y => ‖T u y‖)
    simpa [Finset.card_univ, ZMod.card] using this
  have hpos : 0 ≤ ∑ u, ∑ y, ‖T u y‖ :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun y _ => norm_nonneg _
  calc S ^ 2 ≤ (∑ u, ∑ y, ‖T u y‖) ^ 2 := pow_le_pow_left₀ hS0 hle 2
    _ ≤ (p : ℝ) * ∑ u, (∑ y, ‖T u y‖) ^ 2 := h2
    _ ≤ (p : ℝ) * ∑ u, (p : ℝ) * ∑ y, ‖T u y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h3 u) hp
    _ = (p : ℝ) ^ 2 * ∑ u, ∑ y, ‖T u y‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

end OMA.EN

namespace OMA.EN
open Finset ZMod

theorem step3 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (u : ZMod p) :
    (p : ℝ) * ∑ y : ZMod p,
      ‖∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h)‖ ^ 2 =
    ∑ r : ZMod p, ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2 *
      ‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2 := by
  have hP := cparseval
    (fun y : ZMod p => ∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h))
  rw [← hP]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_pow, ← norm_mul]
  congr 2
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun h _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ (fun y => ?_)
  simp only [Equiv.coe_addRight]
  have e : (stdAddChar (u * ξ h) : ℂ) * stdAddChar (y * r) =
      stdAddChar ((y + h) * r) * stdAddChar (u * ξ h + -(h * r)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [mul_assoc, e, mul_assoc]

theorem step5 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ u : ZMod p, ∑ r : ZMod p,
      (‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 5 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hterm : ∀ u z : ZMod p, ‖((f z * f (z + u) : ℝ) : ℂ)‖ ≤ 1 := by
    intro u z
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_mul_le_one (hf z) (hf (z + u))
  have hb : ∀ u r : ZMod p,
      ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ≤ p := by
    intro u r
    calc ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖
        ≤ ∑ z : ZMod p, ‖((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ := norm_sum_le _ _
      _ ≤ ∑ _z : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun z _ => by
          rw [norm_mul, chi_norm, mul_one]
          exact hterm u z
      _ = p := by simp
  have hu : ∀ u : ZMod p, ∑ r : ZMod p,
      (‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 4 := by
    intro u
    have hP := cparseval (fun z : ZMod p => ((f z * f (z + u) : ℝ) : ℂ))
    have hsum : ∑ a : ZMod p, ‖((f a * f (a + u) : ℝ) : ℂ)‖ ^ 2 ≤ (p : ℝ) := by
      calc ∑ a : ZMod p, ‖((f a * f (a + u) : ℝ) : ℂ)‖ ^ 2 ≤ ∑ _a : ZMod p, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ => by
              have := hterm u a
              nlinarith [norm_nonneg ((f a * f (a + u) : ℝ) : ℂ)]
        _ = p := by simp
    calc ∑ r : ZMod p,
          (‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2) ^ 2
        ≤ ∑ r : ZMod p, (p : ℝ) ^ 2 *
          ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => by
            have h1 := hb u r
            have h0 := norm_nonneg (∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r))
            have h2 : ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2 ≤
                (p : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
            calc (‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2) ^ 2
                = ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2 *
                  ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ 2 * ((p : ℝ) * ∑ a : ZMod p, ‖((f a * f (a + u) : ℝ) : ℂ)‖ ^ 2) := by
          rw [← Finset.mul_sum, hP]
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * p) := by gcongr
      _ = (p : ℝ) ^ 4 := by ring
  calc ∑ u : ZMod p, ∑ r : ZMod p,
        (‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2) ^ 2
      ≤ ∑ _u : ZMod p, (p : ℝ) ^ 4 := Finset.sum_le_sum fun u _ => hu u
    _ = (p : ℝ) ^ 5 := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

theorem sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        sum_congr rfl fun c _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := sum_congr rfl fun c _ => Finset.sum_comm

def EQ (G : Type*) : (G × G) × (G × G) ≃ G × G × G × G where
  toFun q := (q.1.1, q.2.2, q.1.2, q.2.1)
  invFun t := ((t.1, t.2.2.1), (t.2.2.2, t.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem step6 {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) :
    ∑ u : ZMod p, ∑ r : ZMod p, (‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2) ^ 2 =
      (p : ℝ) ^ 2 * (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
  have hW : ∀ u r : ZMod p,
      ((‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ q : ZMod p × ZMod p, stdAddChar (u * (ξ q.1 - ξ q.2) + r * (q.2 - q.1)) := by
    intro u r
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [chi_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hW2 : ∀ u r : ZMod p,
      (((‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        ∑ q : ZMod p × ZMod p, ∑ q' : ZMod p × ZMod p,
          stdAddChar (u * (ξ q.1 - ξ q.2 - (ξ q'.1 - ξ q'.2)) + r * (q.2 - q.1 - (q'.2 - q'.1))) := by
    intro u r
    have e : (((‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        ((‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ)
          ((‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]
      push_cast
      ring
    rw [e, hW, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
    rw [chi_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, hW2]
  rw [sum_comm4]
  have hin : ∀ q q' : ZMod p × ZMod p,
      ∑ u : ZMod p, ∑ r : ZMod p,
        (stdAddChar (u * (ξ q.1 - ξ q.2 - (ξ q'.1 - ξ q'.2)) +
          r * (q.2 - q.1 - (q'.2 - q'.1))) : ℂ) =
      (if ξ q.1 - ξ q.2 - (ξ q'.1 - ξ q'.2) = 0 then (p : ℂ) else 0) *
        (if q.2 - q.1 - (q'.2 - q'.1) = 0 then (p : ℂ) else 0) := by
    intro q q'
    simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, chi_sum]
  simp_rw [hin]
  rw [← Fintype.sum_prod_type']
  push_cast
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Fintype.sum_equiv (EQ (ZMod p)) _ _ (fun t => ?_)
  rcases t with ⟨⟨a, c⟩, ⟨d, b⟩⟩
  simp only [EQ, Equiv.coe_fn_mk]
  have hA : ξ a - ξ c - (ξ d - ξ b) = 0 ↔ ξ a + ξ b = ξ c + ξ d := by
    constructor <;> intro h <;> linear_combination h
  have hB : c - a - (b - d) = 0 ↔ a + b = c + d := by
    constructor <;> intro h <;> linear_combination -h
  by_cases h1 : ξ a + ξ b = ξ c + ξ d <;> by_cases h2 : a + b = c + d <;>
    simp [hA, hB, h1, h2] <;> ring

end OMA.EN

namespace OMA.EN
open Finset ZMod

theorem energy {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hα : 0 < α) (ξ : ZMod p → ZMod p)
    (hyp : (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
      ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) :
    (1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hχ : ∀ z : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ)) =
      stdAddChar z := by
    intro z
    rw [stdAddChar_apply, toCircle_apply]
  simp_rw [hχ] at hyp
  set Q : ℝ := ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) with hQ
  set S := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2
    with hS
  set A : ZMod p → ZMod p → ℝ :=
    fun u r => ‖∑ z : ZMod p, ((f z * f (z + u) : ℝ) : ℂ) * stdAddChar (z * r)‖ ^ 2 with hA
  set B : ZMod p → ZMod p → ℝ :=
    fun u r => ‖∑ h : ZMod p, (stdAddChar (u * ξ h + -(h * r)) : ℂ)‖ ^ 2 with hB
  have s12 := step12 f hf ξ
  have s3 : (p : ℝ) * ∑ u : ZMod p, ∑ y : ZMod p,
        ‖∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h)‖ ^ 2 =
      ∑ u, ∑ r, A u r * B u r := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun u _ => step3 f ξ u
  have s5 : ∑ u, ∑ r, A u r ^ 2 ≤ (p : ℝ) ^ 5 := step5 f hf
  have s6 : ∑ u, ∑ r, B u r ^ 2 = (p : ℝ) ^ 2 * Q := step6 ξ
  have cs : (∑ u, ∑ r, A u r * B u r) ^ 2 ≤ (∑ u, ∑ r, A u r ^ 2) * ∑ u, ∑ r, B u r ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun t => A t.1 t.2) (fun t => B t.1 t.2)
    simpa only [Fintype.sum_prod_type] using this
  set X := ∑ u, ∑ r, A u r * B u r with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun r _ => by
    simp only [hA, hB]
    positivity
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun h _ => by positivity
  have hS2 : S ^ 2 ≤ (p : ℝ) * X := by
    have h1 : (p : ℝ) * S ^ 2 ≤ (p : ℝ) * ((p : ℝ) * X) := by
      rw [← s3]
      have := mul_le_mul_of_nonneg_left s12 hp.le
      calc (p : ℝ) * S ^ 2 ≤ _ := this
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 hp
  have hX2 : X ^ 2 ≤ (p : ℝ) ^ 7 * Q := by
    calc X ^ 2 ≤ (∑ u, ∑ r, A u r ^ 2) * ∑ u, ∑ r, B u r ^ 2 := cs
      _ ≤ (p : ℝ) ^ 5 * ((p : ℝ) ^ 2 * Q) := by
          rw [s6]
          exact mul_le_mul_of_nonneg_right s5 (by positivity)
      _ = _ := by ring
  have hS4 : S ^ 4 ≤ (p : ℝ) ^ 9 * Q := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * X) ^ 2 := pow_le_pow_left₀ (sq_nonneg S) hS2 2
      _ = (p : ℝ) ^ 2 * X ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 7 * Q) := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = _ := by ring
  have hlow : ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ^ 4 ≤ S ^ 4 :=
    pow_le_pow_left₀ (by positivity) hyp 4
  have hfin : (p : ℝ) ^ 9 * ((1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 9 * Q := by
    calc (p : ℝ) ^ 9 * ((1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3)
        = ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ^ 4 := by ring
      _ ≤ S ^ 4 := hlow
      _ ≤ _ := hS4
  exact le_of_mul_le_mul_left hfin (by positivity)

end OMA.EN


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  refine ⟨(1 / 8 : ℝ) ^ 32, 128, by positivity, ?_⟩
  intro p _ f α hf hα ξ hyp
  exact OMA.EN.energy f α hf hα ξ hyp
