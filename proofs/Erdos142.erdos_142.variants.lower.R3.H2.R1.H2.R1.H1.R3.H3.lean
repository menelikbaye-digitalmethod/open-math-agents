import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Gowers Cauchy-Schwarz Additive-Quadruple Energy of the Derivative Spectrum

If `f : ZMod p → ℝ` satisfies `|f x| ≤ 1` and `ξ : ZMod p → ZMod p` satisfies
`p ^ 3 * (α ^ 4 / 8) ^ 8 ≤ ∑ h, ‖∑ x, f x * f (x + h) * e(x * ξ h / p)‖ ^ 2`,
then two Cauchy-Schwarz applications plus additive character orthogonality yield
at least `(1 / 8) ^ 32 * α ^ 128 * p ^ 3` additive quadruples
`(h₁, h₂, h₃, h₄)` with `h₁ + h₂ = h₃ + h₄` and `ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄`.
-/

namespace Erdos142Proof43029H1

open Finset
open scoped BigOperators

private noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

private lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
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

private lemma eChar_zero (p : ℕ) [NeZero p] : eChar p 0 = 1 := by
  unfold eChar; simp

private lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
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
    unfold eChar; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : eChar p a ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (hprod2.trans hprod.symm)

private lemma eChar_sub {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar p a * starRingEnd ℂ (eChar p b) = eChar p (a - b) := by
  rw [eChar_neg, ← eChar_add, sub_eq_add_neg]

private lemma sum_eChar_eq {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar p (ξ * y) = if y = 0 then (p : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [eChar_zero, ZMod.card]
  · rw [if_neg hy]
    have hshift : eChar p y * ∑ ξ : ZMod p, eChar p (ξ * y) = ∑ ξ : ZMod p, eChar p (ξ * y) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      change eChar p y * eChar p (ξ * y) = eChar p ((1 + ξ) * y)
      rw [← eChar_add]
      congr 1; ring
    have hne : eChar p y ≠ 1 := by
      intro h1
      unfold eChar at h1
      rw [Complex.exp_eq_one_iff] at h1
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
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar p y - 1) * ∑ ξ : ZMod p, eChar p (ξ * y) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

private lemma norm_sq_complex_sum {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ((‖∑ i : ι, a i‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, ∑ j : ι, a i * starRingEnd ℂ (a j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

private lemma shift_addLeft {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (φ : G → ℂ) :
    ∑ x : G, φ (a + x) = ∑ y : G, φ y :=
  Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl

private lemma shift_addRight {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (φ : G → ℂ) :
    ∑ x : G, φ (x + a) = ∑ y : G, φ y :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem additive_quadruple_energy :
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
                ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  refine ⟨(1 / 8 : ℝ) ^ 32, 128, by positivity, ?_⟩
  intro p hp f α hf hα ξ hL_ge
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let L : ℝ := ∑ h : ZMod p,
    ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL_ge' : (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤ L := hL_ge
  let v : ZMod p → ZMod p → ℂ := fun k x =>
    ∑ h : ZMod p, ((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)
  have hLC : (L : ℂ) = ∑ k : ZMod p, ∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * v k x := by
    dsimp only [L]
    rw [Complex.ofReal_sum]
    have hexp : ∀ h : ZMod p,
        ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod p, ∑ k : ZMod p,
          ((f x * f (x + k) : ℝ) : ℂ) * (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)) := by
      intro h
      rw [norm_sq_complex_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← shift_addLeft x]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have he : eChar p (x * ξ h) * starRingEnd ℂ (eChar p ((x + k) * ξ h)) = eChar p ((-k) * ξ h) := by
        rw [eChar_sub]
        congr 1; ring
      calc
        ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h) *
            (((f (x + k) * f (x + k + h) : ℝ) : ℂ) * starRingEnd ℂ (eChar p ((x + k) * ξ h)))
            = (((f x * f (x + h) : ℝ) : ℂ) * ((f (x + k) * f (x + k + h) : ℝ) : ℂ)) *
                (eChar p (x * ξ h) * starRingEnd ℂ (eChar p ((x + k) * ξ h))) := by ring
        _ = ((f x * f (x + k) : ℝ) : ℂ) *
              (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)) := by
            rw [he]; push_cast; ring
    simp_rw [hexp]
    calc
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ k : ZMod p,
          ((f x * f (x + k) : ℝ) : ℂ) * (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h))
          = ∑ x : ZMod p, ∑ h : ZMod p, ∑ k : ZMod p,
              ((f x * f (x + k) : ℝ) : ℂ) * (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)) :=
            Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ k : ZMod p, ∑ h : ZMod p,
            ((f x * f (x + k) : ℝ) : ℂ) * (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : ZMod p, ∑ x : ZMod p, ∑ h : ZMod p,
            ((f x * f (x + k) : ℝ) : ℂ) * (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)) :=
          Finset.sum_comm
      _ = ∑ k : ZMod p, ∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * v k x := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
          exact (Finset.mul_sum _ _ _).symm
  let M₁ : ℝ := ∑ k : ZMod p, ∑ x : ZMod p, ‖v k x‖ ^ 2
  have hstep1 : L ^ 2 ≤ (p : ℝ) ^ 2 * M₁ := by
    have hL_le : L ≤ ∑ q : ZMod p × ZMod p, ‖v q.1 q.2‖ := by
      rw [Fintype.sum_prod_type]
      calc L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]
        _ = ‖∑ k : ZMod p, ∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * v k x‖ := by rw [hLC]
        _ ≤ ∑ k : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * v k x‖ := norm_sum_le _ _
        _ ≤ ∑ k : ZMod p, ∑ x : ZMod p, ‖((f x * f (x + k) : ℝ) : ℂ) * v k x‖ :=
            Finset.sum_le_sum fun k _ => norm_sum_le _ _
        _ ≤ ∑ k : ZMod p, ∑ x : ZMod p, ‖v k x‖ := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have h1 : |f x| * |f (x + k)| ≤ 1 := by
              calc |f x| * |f (x + k)| ≤ 1 * 1 := mul_le_mul (hf x) (hf (x + k)) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            nlinarith [norm_nonneg (v k x)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun _ => (1 : ℝ)) (fun q => ‖v q.1 q.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, ZMod.card, ← sq] at hcs
    have hM1_prod : ∑ q : ZMod p × ZMod p, ‖v q.1 q.2‖ ^ 2 = M₁ := Fintype.sum_prod_type _
    rw [Nat.cast_pow, hM1_prod] at hcs
    exact (pow_le_pow_left₀ hL_nn hL_le 2).trans hcs
  let g : ZMod p → ZMod p → ℝ := fun k d =>
    ∑ z : ZMod p, f z * f (z + k) * f (z + d) * f (z + k + d)
  let w : ZMod p → ZMod p → ℂ := fun k d =>
    ∑ h₁ : ZMod p, eChar p (k * (ξ (h₁ + d) - ξ h₁))
  have hM₁C : (M₁ : ℂ) = ∑ k : ZMod p, ∑ d : ZMod p, (g k d : ℂ) * w k d := by
    dsimp only [M₁]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : ∑ x : ZMod p, (‖v k x‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p,
          ((f (x + h₁) * f (x + k + h₁) * f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) *
            eChar p (k * (ξ (h₁ + d) - ξ h₁)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hn := norm_sq_complex_sum (fun h => ((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h))
      rw [Complex.ofReal_pow] at hn
      change (‖∑ h, ((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar p ((-k) * ξ h)‖ : ℂ) ^ 2 = _
      rw [hn]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← shift_addLeft h₁]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have he : eChar p ((-k) * ξ h₁) * starRingEnd ℂ (eChar p ((-k) * ξ (h₁ + d))) =
          eChar p (k * (ξ (h₁ + d) - ξ h₁)) := by
        rw [eChar_sub]
        congr 1; ring
      have ha1 : x + (h₁ + d) = x + h₁ + d := by ring
      have ha2 : x + k + (h₁ + d) = x + k + h₁ + d := by ring
      rw [ha1, ha2]
      calc
        ((f (x + h₁) * f (x + k + h₁) : ℝ) : ℂ) * eChar p ((-k) * ξ h₁) *
            (((f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) * starRingEnd ℂ (eChar p ((-k) * ξ (h₁ + d))))
            = (((f (x + h₁) * f (x + k + h₁) : ℝ) : ℂ) * ((f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ)) *
                (eChar p ((-k) * ξ h₁) * starRingEnd ℂ (eChar p ((-k) * ξ (h₁ + d)))) := by ring
        _ = ((f (x + h₁) * f (x + k + h₁) * f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) *
              eChar p (k * (ξ (h₁ + d) - ξ h₁)) := by
            rw [he]; push_cast; ring
    rw [hexp]
    calc
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p,
          ((f (x + h₁) * f (x + k + h₁) * f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) *
            eChar p (k * (ξ (h₁ + d) - ξ h₁))
          = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              ((f (x + h₁) * f (x + k + h₁) * f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) *
                eChar p (k * (ξ (h₁ + d) - ξ h₁)) := Finset.sum_comm
      _ = ∑ h₁ : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p,
            ((f (x + h₁) * f (x + k + h₁) * f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) *
              eChar p (k * (ξ (h₁ + d) - ξ h₁)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ x : ZMod p,
            ((f (x + h₁) * f (x + k + h₁) * f (x + h₁ + d) * f (x + k + h₁ + d) : ℝ) : ℂ) *
              eChar p (k * (ξ (h₁ + d) - ξ h₁)) := Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ h₁ : ZMod p, (g k d : ℂ) * eChar p (k * (ξ (h₁ + d) - ξ h₁)) := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun h₁ _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [g]
          push_cast
          have hsh := shift_addRight h₁ (fun z : ZMod p =>
            (f z : ℂ) * (f (z + k) : ℂ) * (f (z + d) : ℂ) * (f (z + k + d) : ℂ))
          rw [← hsh]
          refine Finset.sum_congr rfl fun x _ => ?_
          have e1 : x + h₁ + k = x + k + h₁ := by ring
          rw [e1]
      _ = ∑ d : ZMod p, (g k d : ℂ) * w k d :=
          Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  let M₂ : ℝ := ∑ k : ZMod p, ∑ d : ZMod p, ‖w k d‖ ^ 2
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep2 : M₁ ^ 2 ≤ (p : ℝ) ^ 4 * M₂ := by
    have hg_bd : ∀ k d : ZMod p, |g k d| ≤ (p : ℝ) := by
      intro k d
      dsimp only [g]
      calc |∑ z : ZMod p, f z * f (z + k) * f (z + d) * f (z + k + d)|
          ≤ ∑ z : ZMod p, |f z * f (z + k) * f (z + d) * f (z + k + d)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z : ZMod p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            simp only [abs_mul]
            have h12 : |f z| * |f (z + k)| ≤ 1 := by
              calc |f z| * |f (z + k)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have h34 : |f (z + d)| * |f (z + k + d)| ≤ 1 := by
              calc |f (z + d)| * |f (z + k + d)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |f z| * |f (z + k)| * |f (z + d)| * |f (z + k + d)|
                = (|f z| * |f (z + k)|) * (|f (z + d)| * |f (z + k + d)|) := by ring
              _ ≤ 1 * 1 := mul_le_mul h12 h34 (by positivity) zero_le_one
              _ = 1 := one_mul 1
        _ = (p : ℝ) := by simp [ZMod.card]
    have hM₁_le : M₁ ≤ (p : ℝ) * ∑ q : ZMod p × ZMod p, ‖w q.1 q.2‖ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      calc M₁ = ‖(M₁ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hM₁_nn]
        _ = ‖∑ k : ZMod p, ∑ d : ZMod p, (g k d : ℂ) * w k d‖ := by rw [hM₁C]
        _ ≤ ∑ k : ZMod p, ‖∑ d : ZMod p, (g k d : ℂ) * w k d‖ := norm_sum_le _ _
        _ ≤ ∑ k : ZMod p, ∑ d : ZMod p, ‖(g k d : ℂ) * w k d‖ :=
            Finset.sum_le_sum fun k _ => norm_sum_le _ _
        _ ≤ ∑ k : ZMod p, (p : ℝ) * ∑ d : ZMod p, ‖w k d‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun d _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hg_bd k d) (norm_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun _ => (1 : ℝ)) (fun q => ‖w q.1 q.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, ZMod.card, ← sq] at hcs
    have hM2_prod : ∑ q : ZMod p × ZMod p, ‖w q.1 q.2‖ ^ 2 = M₂ := Fintype.sum_prod_type _
    rw [Nat.cast_pow, hM2_prod] at hcs
    have hsq := pow_le_pow_left₀ hM₁_nn hM₁_le 2
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (p : ℝ))
    calc M₁ ^ 2 ≤ ((p : ℝ) * ∑ q : ZMod p × ZMod p, ‖w q.1 q.2‖) ^ 2 := hsq
      _ = (p : ℝ) ^ 2 * (∑ q : ZMod p × ZMod p, ‖w q.1 q.2‖) ^ 2 := mul_pow _ _ _
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * M₂) := hmul
      _ = (p : ℝ) ^ 4 * M₂ := by ring
  let T : Finset (ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter (fun t => ξ (t.2.1 + t.1) - ξ t.2.1 = ξ (t.2.2 + t.1) - ξ t.2.2)
  have hM₂_eq : M₂ = (p : ℝ) * (T.card : ℝ) := by
    have hC : (M₂ : ℂ) = ((p : ℝ) * (T.card : ℝ) : ℂ) := by
      dsimp only [M₂]
      push_cast
      have hexp : ∑ k : ZMod p, ∑ d : ZMod p, (‖w k d‖ : ℂ) ^ 2 =
          ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p,
            ∑ k : ZMod p, eChar p (k * ((ξ (h₁ + d) - ξ h₁) - (ξ (h₃ + d) - ξ h₃))) := by
        have h1 : ∑ k : ZMod p, ∑ d : ZMod p, (‖w k d‖ : ℂ) ^ 2 =
            ∑ k : ZMod p, ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p,
              eChar p (k * ((ξ (h₁ + d) - ξ h₁) - (ξ (h₃ + d) - ξ h₃))) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_
          have hn := norm_sq_complex_sum (fun h₁ => eChar p (k * (ξ (h₁ + d) - ξ h₁)))
          rw [Complex.ofReal_pow] at hn
          change (‖∑ h₁, eChar p (k * (ξ (h₁ + d) - ξ h₁))‖ : ℂ) ^ 2 = _
          rw [hn]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₃ _ => ?_
          rw [eChar_sub]
          congr 1; ring
        rw [h1]
        calc
          ∑ k : ZMod p, ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p,
              eChar p (k * ((ξ (h₁ + d) - ξ h₁) - (ξ (h₃ + d) - ξ h₃)))
              = ∑ d : ZMod p, ∑ k : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p,
                  eChar p (k * ((ξ (h₁ + d) - ξ h₁) - (ξ (h₃ + d) - ξ h₃))) := Finset.sum_comm
          _ = ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ k : ZMod p, ∑ h₃ : ZMod p,
                eChar p (k * ((ξ (h₁ + d) - ξ h₁) - (ξ (h₃ + d) - ξ h₃))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ k : ZMod p,
                eChar p (k * ((ξ (h₁ + d) - ξ h₁) - (ξ (h₃ + d) - ξ h₃))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hexp]
      simp_rw [sum_eChar_eq, sub_eq_zero]
      have hcardT : (T.card : ℂ) = ∑ d : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p,
          (if ξ (h₁ + d) - ξ h₁ = ξ (h₃ + d) - ξ h₃ then (1 : ℂ) else 0) := by
        dsimp only [T]
        rw [Finset.card_filter, Nat.cast_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₃ _ => ?_
        split_ifs <;> simp
      rw [hcardT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      split_ifs <;> simp
    exact_mod_cast hC
  let Q : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
      ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)
  have hT_le_Q : T.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun t : ZMod p × ZMod p × ZMod p =>
      (t.2.1, t.2.2 + t.1, t.2.2, t.2.1 + t.1)) ?_ ?_
    · intro t ht
      have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring, by linear_combination -hmem⟩)
    · intro t₁ _ t₂ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, _, h3, h4⟩ := heq
      have hd : t₁.1 = t₂.1 := by linear_combination h4 - h1
      exact Prod.ext hd (Prod.ext h1 h3)
  have hL4 : L ^ 4 ≤ (p : ℝ) ^ 9 * (Q.card : ℝ) := by
    have h1 : (L ^ 2) ^ 2 ≤ ((p : ℝ) ^ 2 * M₁) ^ 2 := pow_le_pow_left₀ (sq_nonneg L) hstep1 2
    have h2 : (p : ℝ) ^ 4 * M₁ ^ 2 ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * M₂) :=
      mul_le_mul_of_nonneg_left hstep2 (by positivity)
    have hTQ : (T.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hT_le_Q
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * M₁ ^ 2 := by nlinarith
      _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * M₂) := h2
      _ = (p : ℝ) ^ 9 * (T.card : ℝ) := by rw [hM₂_eq]; ring
      _ ≤ (p : ℝ) ^ 9 * (Q.card : ℝ) := mul_le_mul_of_nonneg_left hTQ (by positivity)
  have hL4_ge : (p : ℝ) ^ 9 * ((1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3) ≤ L ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity) hL_ge' 4
    calc (p : ℝ) ^ 9 * ((1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3)
        = ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ^ 4 := by ring
      _ ≤ L ^ 4 := h
  exact le_of_mul_le_mul_left (hL4_ge.trans hL4) (by positivity)

end Erdos142Proof43029H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3.H3 :=
  Erdos142Proof43029H1.additive_quadruple_energy
