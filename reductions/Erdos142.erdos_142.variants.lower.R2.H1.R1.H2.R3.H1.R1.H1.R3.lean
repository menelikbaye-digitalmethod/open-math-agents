import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers inverse reduction (TestD4R2H1R1H2R3H1R1H1R3)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R3

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Gowers Cauchy-Schwarz additive-quadruple energy of the derivative spectrum `ξ`. -/
def H2 : Prop :=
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

/-- Super-polylogarithmic 4-AP existence from derivative-spectrum additive energy. -/
def H3 : Prop :=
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
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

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

lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

lemma quasi_4_of_energy
    (hvn : ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))
    (hpars : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    (henergy : ∃ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ ∧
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
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ))
    (hinv : ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ ξ : ZMod q → ZMod q,
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
  obtain ⟨c₁, K₁, hc₁, hEn⟩ := henergy
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv c₁ K₁ hc₁
  refine ⟨1, c, A - 1, one_pos, hc, by linarith, ?_⟩
  filter_upwards [hP, exp_superpolylog_dense hA1 hc 3] with p hp_inv ⟨hp2, hdens⟩ hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  have h1A : 1 + (A - 1) = A := by ring
  rw [one_mul, h1A] at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_gt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hp_pos, mul_comm]; exact hgt
  have hα_pos : 0 < α := lt_trans (Real.exp_pos _) hα_gt
  have hα3 : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ^ 3 ≤ α ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
  have hdense : 2 ≤ α ^ 3 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα3 hp_pos.le)
  have hu3 := hvn p E hfree hdense
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  obtain ⟨ξ, hξ⟩ := hpars p f (balanced_abs_le_one E)
  have hmul : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hpow : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) = (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
    rw [hpow]; exact hu3.trans hξ
  have hcorr := le_of_mul_le_mul_left hmul hp_pos
  have he := hEn p f α (balanced_abs_le_one E) hα_pos ξ hcorr
  exact hfree (hp_inv E hgt ⟨ξ, hcorr, he⟩)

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

lemma int_quasi_of_cyclic {k : ℕ} (hk : 1 < k)
    (hcyc : ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
  obtain ⟨C, c, η, hC, hc, hη, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  refine ⟨1 + η, c / 2, by linarith, by positivity, ?_⟩
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (1 + η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + η)).comp hloglog_top
  have hdom := hpow_top.eventually_ge_atTop (Real.log (4 * C) / (c / 2))
  filter_upwards [hdom, eventually_ge_atTop (max P₀ 16)] with N hdomN hNge
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hNge
  have hNP0 : P₀ ≤ N := le_trans (le_max_left _ _) hNge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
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
  have hloglog_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log hlogN_pos hlog_le
  have hloglogN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      linarith
    exact Real.log_nonneg ((Real.le_log_iff_exp_le hN_pos).mpr h1)
  have hpow_le : Real.log (Real.log (N : ℝ)) ^ (1 + η) ≤ Real.log (Real.log (p : ℝ)) ^ (1 + η) :=
    Real.rpow_le_rpow hloglogN_nn hloglog_le (by linarith)
  have hexp_le : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) ≤
      Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h4C_le : 4 * C ≤ Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
    have h1 : Real.log (4 * C) ≤ (c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η) := by
      have h2 := (div_le_iff₀ (show 0 < c / 2 by positivity)).mp hdomN; linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mp h1
  have hprod_exp :
      Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) *
        Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)) =
      Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (r k N : ℝ)
      ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := hEb
    _ ≤ C * (4 * (N : ℝ)) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
        have h1 : C * (p : ℝ) ≤ C * (4 * (N : ℝ)) := mul_le_mul_of_nonneg_left hp_le4N hC.le
        exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = (N : ℝ) * ((4 * C) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))) := by ring
    _ ≤ (N : ℝ) * (Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) *
          Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))) := by
        apply mul_le_mul_of_nonneg_left _ hN_pos.le
        exact mul_le_mul_of_nonneg_right h4C_le (Real.exp_pos _).le
    _ = (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by rw [hprod_exp]


lemma cyc_log5_of_cyclic {k : ℕ}
    (hcyc : ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
  obtain ⟨C, c, η, hC, hc, hη, hP⟩ := hcyc
  refine ⟨1, one_pos, ?_⟩
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hloglog_top
  filter_upwards [hP, hpow_top.eventually_ge_atTop (7 / c),
    hloglog_top.eventually_ge_atTop (max 2 (Real.log C + 1)),
    hlog_top.eventually_ge_atTop 2, eventually_gt_atTop 16] with p hp hpow hll hlog2 hp16 hp_prime E hEfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have ht2 : 2 ≤ Real.log (Real.log (p : ℝ)) := le_trans (le_max_left _ _) hll
  have ht_pos : 0 < Real.log (Real.log (p : ℝ)) := by linarith
  have hsplit : Real.log (Real.log (p : ℝ)) ^ (1 + η) =
      Real.log (Real.log (p : ℝ)) * Real.log (Real.log (p : ℝ)) ^ η := by
    rw [Real.rpow_add ht_pos, Real.rpow_one]
  have h7c : 7 ≤ c * Real.log (Real.log (p : ℝ)) ^ η := by
    have h1 := (div_le_iff₀ hc).mp hpow; linarith
  have hcA : 7 * Real.log (Real.log (p : ℝ)) ≤ c * Real.log (Real.log (p : ℝ)) ^ (1 + η) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right h7c ht_pos.le
    linarith
  have hlogC : Real.log C + 1 ≤ Real.log (Real.log (p : ℝ)) := le_trans (le_max_right _ _) hll
  have hlog_lhs : Real.log (C * Real.log (p : ℝ) ^ 5) ≤ c * Real.log (Real.log (p : ℝ)) ^ (1 + η) := by
    rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
    norm_num; linarith
  have h1 : C * Real.log (p : ℝ) ^ 5 ≤ Real.exp (c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_lhs
  have hexp_pos : 0 < Real.exp (c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := Real.exp_pos _
  have h2 : C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) ≤ 1 / Real.log (p : ℝ) ^ 5 := by
    have hneg : -c * Real.log (Real.log (p : ℝ)) ^ (1 + η) = -(c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by ring
    rw [hneg, Real.exp_neg, le_div_iff₀ (by positivity)]
    calc C * (Real.exp (c * Real.log (Real.log (p : ℝ)) ^ (1 + η)))⁻¹ * Real.log (p : ℝ) ^ 5
        = (C * Real.log (p : ℝ) ^ 5) * (Real.exp (c * Real.log (Real.log (p : ℝ)) ^ (1 + η)))⁻¹ := by ring
      _ ≤ Real.exp (c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) *
            (Real.exp (c * Real.log (Real.log (p : ℝ)) ^ (1 + η)))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hexp_pos).le
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  have hEb := hp hp_prime E hEfree
  calc (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := hEb
    _ = (p : ℝ) * (C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) := by ring
    _ ≤ (p : ℝ) * (1 / Real.log (p : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h2 hp_pos.le
    _ = 1 * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by ring

lemma cyc_log_loglog3_of_cyclic {k : ℕ}
    (hcyc : ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3) := by
  obtain ⟨C, hC, hP⟩ := cyc_log5_of_cyclic hcyc
  refine ⟨C, hC, ?_⟩
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hP, hlog_top.eventually_ge_atTop 2] with p hp hlog2 hp_prime E hEfree
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
  have hll_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hlogp_pos; linarith
  have hden_le : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3 ≤ Real.log (p : ℝ) ^ 5 := by
    have h1 : Real.log (Real.log (p : ℝ)) ^ 3 ≤ Real.log (p : ℝ) ^ 3 :=
      pow_le_pow_left₀ hll_pos.le hll_le 3
    have h2 : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3 ≤ Real.log (p : ℝ) ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left h1 hlogp_pos.le
      linarith [show Real.log (p : ℝ) * Real.log (p : ℝ) ^ 3 = Real.log (p : ℝ) ^ 4 by ring]
    have h3 : Real.log (p : ℝ) ^ 4 * 1 ≤ Real.log (p : ℝ) ^ 4 * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hlogp_pos.le 4)
    linarith [show Real.log (p : ℝ) ^ 4 * Real.log (p : ℝ) = Real.log (p : ℝ) ^ 5 by ring]
  have hEb := hp hp_prime E hEfree
  exact hEb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1.H1 :=
  fun hvn he hinv => cyc_log_loglog3_of_cyclic (quasi_4_of_energy hvn (fun _ _ f hf => u3_le_deriv_spectrum f hf) he hinv)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R3
