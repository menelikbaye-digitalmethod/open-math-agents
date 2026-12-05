import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R3_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_up_lordmike_74686_142

open Finset
open scoped BigOperators Classical

private noncomputable def e (p : ℕ) (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))

private lemma e_zero (p : ℕ) [Fact p.Prime] : e p 0 = 1 := by
  simp [e]

private lemma e_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    e p (a + b) = e p a * e p b := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hval.symm
  unfold e
  rw [← Complex.exp_add]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
        (((a.val + b.val) / p : ℕ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 :
        2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
    have hq : ((((a.val + b.val) / p : ℕ) : ℤ) : ℂ) = (((a.val + b.val) / p : ℕ) : ℂ) :=
      Int.cast_natCast ((a.val + b.val) / p)
    rw [h1, hcast, hq]
    field_simp [hp0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_e {p : ℕ} [Fact p.Prime] (a : ZMod p) : ‖e p a‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma e_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    e p (-a) = starRingEnd ℂ (e p a) := by
  have h1 : e p a * e p (-a) = 1 := by
    rw [← e_add, add_neg_cancel, e_zero]
  have h2 : e p a * starRingEnd ℂ (e p a) = 1 := by
    rw [← ofReal_norm_sq, norm_e, one_pow, Complex.ofReal_one]
  have hne : e p a ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma e_sub {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    e p (a - b) = e p a * starRingEnd ℂ (e p b) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) : e p a ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun hz => ha ((ZMod.val_eq_zero a).mp hz)
  have ha_lt : a.val < p := ZMod.val_lt a
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
  have hdiv : (a.val : ℂ) / (p : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI hmul
  have hre : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_intCast]
    exact hdiv
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hre, div_lt_one hp_pos]
    exact_mod_cast ha_lt
  have hgt0 : (0 : ℝ) < (n : ℝ) := by
    rw [← hre]
    have ha_r : (0 : ℝ) < (a.val : ℝ) := by exact_mod_cast ha_pos
    exact div_pos ha_r hp_pos
  have h1 : (0 : ℤ) < n := by exact_mod_cast hgt0
  have h2 : n < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_e {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ x : ZMod p, e p (x * c) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [e_zero, ZMod.card]
  · rw [if_neg hc]
    have hshift : e p c * ∑ x : ZMod p, e p (x * c) = ∑ x : ZMod p, e p (x * c) := by
      rw [Finset.mul_sum]
      have h1 : ∑ x : ZMod p, e p c * e p (x * c) = ∑ x : ZMod p, e p ((x + 1) * c) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← e_add]
        congr 1
        ring
      rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => e p (x * c))
    have hsub : (e p c - 1) * ∑ x : ZMod p, e p (x * c) = 0 := by
      linear_combination hshift
    have hne : e p c - 1 ≠ 0 := sub_ne_zero.mpr (e_ne_one hc)
    exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma cs_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have hterm : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 - 2 * ((a i * b i) * (a j * b j)) + a j ^ 2 * b i ^ 2 := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma ofReal_norm_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ((‖∑ i ∈ s, g i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, g i * starRingEnd ℂ (g j) := by
  rw [ofReal_norm_sq, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

private lemma gowers_slice_energy {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p)
    (hf : ∀ x, |f x| ≤ 1) (hη : 0 ≤ η)
    (hS_lb : (p : ℝ) ^ 3 * η ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e p (x * ξ h)‖ ^ 2) :
    (p : ℝ) ^ 3 * η ^ 4 ≤
      (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcard_zmod : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
    simp [ZMod.card]
  let S : ℝ := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e p (x * ξ h)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A : ZMod p → ZMod p → ℂ :=
    fun d y => ∑ h : ZMod p, ((f (y + h) * f (y + d + h) : ℝ) : ℂ) * e p (d * ξ h)
  -- Step 1: Rewrite S as ∑ d, ∑ y, f(y) f(y+d) A(d, y)
  have hS_eq : ((S : ℝ) : ℂ) =
      ∑ d : ZMod p, ∑ y : ZMod p, ((f y * f (y + d) : ℝ) : ℂ) * A d y := by
    simp only [S, Complex.ofReal_sum]
    have h1 : ∀ h : ZMod p,
        ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e p (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ d : ZMod p, ∑ y : ZMod p,
          ((f y * f (y + d) : ℝ) : ℂ) * (((f (y + h) * f (y + d + h) : ℝ) : ℂ) * e p (d * ξ h)) := by
      intro h
      rw [ofReal_norm_sum_sq]
      rw [Finset.sum_comm]
      have hre : ∀ y : ZMod p,
          ∑ x : ZMod p,
              (((f x * f (x + h) : ℝ) : ℂ) * e p (x * ξ h)) *
                starRingEnd ℂ (((f y * f (y + h) : ℝ) : ℂ) * e p (y * ξ h)) =
          ∑ d : ZMod p,
              ((f y * f (y + d) : ℝ) : ℂ) * (((f (y + h) * f (y + d + h) : ℝ) : ℂ) * e p (d * ξ h)) := by
        intro y
        rw [← Equiv.sum_comp (Equiv.addLeft y)]
        apply Finset.sum_congr rfl
        intro d _
        simp only [Equiv.coe_addLeft, map_mul, Complex.conj_ofReal]
        have he : e p ((y + d) * ξ h) * starRingEnd ℂ (e p (y * ξ h)) = e p (d * ξ h) := by
          rw [← e_sub]
          congr 1
          ring
        calc ((f (y + d) * f (y + d + h) : ℝ) : ℂ) * e p ((y + d) * ξ h) *
              (((f y * f (y + h) : ℝ) : ℂ) * starRingEnd ℂ (e p (y * ξ h)))
            = ((f (y + d) * f (y + d + h) : ℝ) : ℂ) * ((f y * f (y + h) : ℝ) : ℂ) *
                (e p ((y + d) * ξ h) * starRingEnd ℂ (e p (y * ξ h))) := by ring
          _ = ((f y * f (y + d) : ℝ) : ℂ) * (((f (y + h) * f (y + d + h) : ℝ) : ℂ) * e p (d * ξ h)) := by
              rw [he]; push_cast; ring
      simp_rw [hre]
      rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [A, Finset.mul_sum]
  -- Bound S ≤ ∑ d, ∑ y, ‖A d y‖ and apply Cauchy-Schwarz
  have hS_le_sumA : S ≤ ∑ q : ZMod p × ZMod p, ‖A q.1 q.2‖ := by
    have hnorm : S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [hnorm, hS_eq, ← Finset.sum_product']
    calc ‖∑ q ∈ (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
            ((f q.2 * f (q.2 + q.1) : ℝ) : ℂ) * A q.1 q.2‖
        ≤ ∑ q ∈ (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
            ‖((f q.2 * f (q.2 + q.1) : ℝ) : ℂ) * A q.1 q.2‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)), ‖A q.1 q.2‖ := by
          apply Finset.sum_le_sum
          intro q _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |f q.2| * |f (q.2 + q.1)| ≤ 1 := by
            have := mul_le_mul (hf q.2) (hf (q.2 + q.1)) (abs_nonneg _) zero_le_one
            simpa using this
          calc |f q.2| * |f (q.2 + q.1)| * ‖A q.1 q.2‖
              ≤ 1 * ‖A q.1 q.2‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = ‖A q.1 q.2‖ := one_mul _
      _ = ∑ q : ZMod p × ZMod p, ‖A q.1 q.2‖ := by
          congr 1
  have hS_sq_le : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ d : ZMod p, ∑ y : ZMod p, ‖A d y‖ ^ 2 := by
    have hcs := cs_finset (Finset.univ : Finset (ZMod p × ZMod p)) (fun _ => (1 : ℝ)) (fun q => ‖A q.1 q.2‖)
    have hcard2 : (∑ _q : ZMod p × ZMod p, (1 : ℝ) ^ 2) = (p : ℝ) ^ 2 := by
      simp [ZMod.card, sq]
    have hsum_eq : (∑ q : ZMod p × ZMod p, ‖A q.1 q.2‖ ^ 2) = ∑ d : ZMod p, ∑ y : ZMod p, ‖A d y‖ ^ 2 := by
      rw [← Finset.sum_product']
      rfl
    have hS2 : S ^ 2 ≤ (∑ q : ZMod p × ZMod p, ‖A q.1 q.2‖) ^ 2 :=
      pow_le_pow_left₀ hS_nn hS_le_sumA 2
    simp only [one_mul] at hcs
    rw [hcard2, hsum_eq] at hcs
    exact hS2.trans hcs
  -- Step 2: Express ∑ d, ∑ y, ‖A d y‖^2 in terms of derivative Fourier transforms ĝ
  let ghat : ZMod p → ZMod p → ℂ :=
    fun k ℓ => ∑ w : ZMod p, ((f w * f (w - k) : ℝ) : ℂ) * e p (w * ℓ)
  have hA_sq_eq :
      ∑ d : ZMod p, ∑ y : ZMod p, ‖A d y‖ ^ 2 =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖ghat (h₁ - h₂) (ξ h₁ - ξ h₂)‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    have hL :
        ∑ d : ZMod p, ∑ y : ZMod p, ((‖A d y‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ d : ZMod p, ∑ y : ZMod p,
          (((f (y + h₁) * f (y + d + h₁) : ℝ) : ℂ) * e p (d * ξ h₁)) *
            starRingEnd ℂ (((f (y + h₂) * f (y + d + h₂) : ℝ) : ℂ) * e p (d * ξ h₂)) := by
      simp_rw [A, ofReal_norm_sum_sq]
      rw [Finset.sum_comm]
      trans ∑ y : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p, ∑ h₂ : ZMod p,
          (((f (y + h₁) * f (y + d + h₁) : ℝ) : ℂ) * e p (d * ξ h₁)) *
            starRingEnd ℂ (((f (y + h₂) * f (y + d + h₂) : ℝ) : ℂ) * e p (d * ξ h₂))
      · apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h₁ _
      trans ∑ y : ZMod p, ∑ h₂ : ZMod p, ∑ d : ZMod p,
          (((f (y + h₁) * f (y + d + h₁) : ℝ) : ℂ) * e p (d * ξ h₁)) *
            starRingEnd ℂ (((f (y + h₂) * f (y + d + h₂) : ℝ) : ℂ) * e p (d * ξ h₂))
      · apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h₂ _
      rw [Finset.sum_comm]
    rw [hL]
    apply Finset.sum_congr rfl; intro h₁ _
    apply Finset.sum_congr rfl; intro h₂ _
    rw [ofReal_norm_sum_sq]
    rw [Finset.sum_comm]
    -- Re-index y = v - h₁, then d = w - v
    rw [← Equiv.sum_comp (Equiv.subRight h₁)]
    trans ∑ v : ZMod p, ∑ w : ZMod p,
        (((f w * f (w - (h₁ - h₂)) : ℝ) : ℂ) * e p (w * (ξ h₁ - ξ h₂))) *
          starRingEnd ℂ (((f v * f (v - (h₁ - h₂)) : ℝ) : ℂ) * e p (v * (ξ h₁ - ξ h₂)))
    · apply Finset.sum_congr rfl; intro v _
      rw [← Equiv.sum_comp (Equiv.subRight v)]
      apply Finset.sum_congr rfl; intro w _
      simp only [Equiv.subRight_apply, map_mul, Complex.conj_ofReal]
      have hv1 : v - h₁ + h₁ = v := sub_add_cancel v h₁
      have hv2 : v - h₁ + h₂ = v - (h₁ - h₂) := by ring
      have hw1 : v - h₁ + (w - v) + h₁ = w := by ring
      have hw2 : v - h₁ + (w - v) + h₂ = w - (h₁ - h₂) := by ring
      rw [hv1, hv2, hw1, hw2]
      have he : e p ((w - v) * ξ h₁) * starRingEnd ℂ (e p ((w - v) * ξ h₂)) =
          e p (w * (ξ h₁ - ξ h₂)) * starRingEnd ℂ (e p (v * (ξ h₁ - ξ h₂))) := by
        rw [← e_sub, ← e_sub]
        congr 1
        ring
      calc ((f v * f w : ℝ) : ℂ) * e p ((w - v) * ξ h₁) *
            (((f (v - (h₁ - h₂)) * f (w - (h₁ - h₂)) : ℝ) : ℂ) * starRingEnd ℂ (e p ((w - v) * ξ h₂)))
          = ((f v * f w : ℝ) : ℂ) * ((f (v - (h₁ - h₂)) * f (w - (h₁ - h₂)) : ℝ) : ℂ) *
              (e p ((w - v) * ξ h₁) * starRingEnd ℂ (e p ((w - v) * ξ h₂))) := by ring
        _ = ((f w * f (w - (h₁ - h₂)) : ℝ) : ℂ) * e p (w * (ξ h₁ - ξ h₂)) *
              (((f v * f (v - (h₁ - h₂)) : ℝ) : ℂ) * starRingEnd ℂ (e p (v * (ξ h₁ - ξ h₂)))) := by
            rw [he]; push_cast; ring
    · rw [Finset.sum_comm]
  -- Step 3: Group by (k, ℓ) = (h₁ - h₂, ξ h₁ - ξ h₂)
  let N : ZMod p × ZMod p → ℕ :=
    fun kl => ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun h => h.1 - h.2 = kl.1 ∧ ξ h.1 - ξ h.2 = kl.2)).card
  have hgroup :
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ‖ghat (h₁ - h₂) (ξ h₁ - ξ h₂)‖ ^ 2 =
        ∑ kl : ZMod p × ZMod p, (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2 := by
    have h1 : ∀ kl : ZMod p × ZMod p,
        (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2 =
        ∑ h : ZMod p × ZMod p,
          if h.1 - h.2 = kl.1 ∧ ξ h.1 - ξ h.2 = kl.2 then ‖ghat kl.1 kl.2‖ ^ 2 else 0 := by
      intro kl
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ h : ZMod p × ZMod p,
        (∑ kl : ZMod p × ZMod p,
          if h.1 - h.2 = kl.1 ∧ ξ h.1 - ξ h.2 = kl.2 then ‖ghat kl.1 kl.2‖ ^ 2 else 0) =
        ‖ghat (h.1 - h.2) (ξ h.1 - ξ h.2)‖ ^ 2 := by
      intro h
      rw [Finset.sum_eq_single (h.1 - h.2, ξ h.1 - ξ h.2)]
      · dsimp only; rw [if_pos ⟨rfl, rfl⟩]
      · intro kl _ hne
        rw [if_neg]
        rintro ⟨hk, hl⟩
        exact hne (Prod.ext hk.symm hl.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    exact Fintype.sum_prod_type _
  -- Step 4: Identify ∑ kl, (N kl)^2 = additive energy E
  let E_fin := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)
  have hN_sq_sum : ∑ kl : ZMod p × ZMod p, (N kl : ℝ) ^ 2 = (E_fin.card : ℝ) := by
    have hnat : ∑ kl : ZMod p × ZMod p, (N kl) ^ 2 = E_fin.card := by
      have hsq : ∀ kl : ZMod p × ZMod p,
          (N kl) ^ 2 = ∑ a : ZMod p × ZMod p, ∑ b : ZMod p × ZMod p,
            if (a.1 - a.2 = kl.1 ∧ ξ a.1 - ξ a.2 = kl.2) ∧
               (b.1 - b.2 = kl.1 ∧ ξ b.1 - ξ b.2 = kl.2) then 1 else 0 := by
        intro kl
        let F := (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun h => h.1 - h.2 = kl.1 ∧ ξ h.1 - ξ h.2 = kl.2)
        have hF : F.card = N kl := rfl
        rw [← hF, sq, ← Finset.card_product]
        have h2 : (F ×ˢ F).card = ∑ a : ZMod p × ZMod p, ∑ b : ZMod p × ZMod p,
            if a ∈ F ∧ b ∈ F then 1 else 0 := by
          trans ∑ q : (ZMod p × ZMod p) × (ZMod p × ZMod p), if q.1 ∈ F ∧ q.2 ∈ F then 1 else 0
          · rw [← Finset.card_filter]
            congr 1; ext ⟨a, b⟩; simp [Finset.mem_product]
          · rw [← Finset.sum_product']; rfl
        rw [h2]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp [F]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap :
          (∑ a : ZMod p × ZMod p, ∑ kl : ZMod p × ZMod p, ∑ b : ZMod p × ZMod p,
            if (a.1 - a.2 = kl.1 ∧ ξ a.1 - ξ a.2 = kl.2) ∧
               (b.1 - b.2 = kl.1 ∧ ξ b.1 - ξ b.2 = kl.2) then 1 else 0) =
          ∑ a : ZMod p × ZMod p, ∑ b : ZMod p × ZMod p,
            if a.1 - a.2 = b.1 - b.2 ∧ ξ a.1 - ξ a.2 = ξ b.1 - ξ b.2 then 1 else 0 := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_eq_single (a.1 - a.2, ξ a.1 - ξ a.2)]
        · by_cases h : a.1 - a.2 = b.1 - b.2 ∧ ξ a.1 - ξ a.2 = ξ b.1 - ξ b.2
          · rw [if_pos h, if_pos ⟨⟨rfl, rfl⟩, ⟨h.1.symm, h.2.symm⟩⟩]
          · rw [if_neg h, if_neg]
            rintro ⟨_, ⟨h1, h2⟩⟩
            exact h ⟨h1.symm, h2.symm⟩
        · intro kl _ hne
          rw [if_neg]
          rintro ⟨⟨h1, h2⟩, _⟩
          exact hne (Prod.ext h1.symm h2.symm)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hswap]
      -- Bijection (a, b) ↦ (a.1, b.2, a.2, b.1)
      let e4 : (ZMod p × ZMod p) × (ZMod p × ZMod p) ≃ ZMod p × ZMod p × ZMod p × ZMod p :=
        { toFun := fun x => (x.1.1, x.2.2, x.1.2, x.2.1)
          invFun := fun q => ((q.1, q.2.2.1), (q.2.2.2, q.2.1))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      have hcardE : E_fin.card =
          ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
            if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hcardE, ← Equiv.sum_comp e4]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro ⟨a, b⟩ _
      have hiff : (a.1 - a.2 = b.1 - b.2 ∧ ξ a.1 - ξ a.2 = ξ b.1 - ξ b.2) ↔
          (a.1 + b.2 = a.2 + b.1 ∧ ξ a.1 + ξ b.2 = ξ a.2 + ξ b.1) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linear_combination h1, by linear_combination h2⟩
      by_cases h : a.1 - a.2 = b.1 - b.2 ∧ ξ a.1 - ξ a.2 = ξ b.1 - ξ b.2
      · simp [e4, h, hiff.mp h]
      · have h' : ¬ (a.1 + b.2 = a.2 + b.1 ∧ ξ a.1 + ξ b.2 = ξ a.2 + ξ b.1) := fun hx => h (hiff.mpr hx)
        simp [e4, h, h']
    exact_mod_cast hnat
  -- Step 5: Parseval + L∞ bound: ∑ k, ∑ ℓ, ‖ghat k ℓ‖^4 ≤ p^5
  have hghat_linf : ∀ k ℓ : ZMod p, ‖ghat k ℓ‖ ≤ (p : ℝ) := by
    intro k ℓ
    calc ‖ghat k ℓ‖
        ≤ ∑ w : ZMod p, ‖((f w * f (w - k) : ℝ) : ℂ) * e p (w * ℓ)‖ := norm_sum_le _ _
      _ ≤ ∑ _w : ZMod p, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro w _
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have := mul_le_mul (hf w) (hf (w - k)) (abs_nonneg _) zero_le_one
          simpa using this
      _ = (p : ℝ) := by simp [ZMod.card]
  have hghat_l2 : ∀ k : ZMod p, ∑ ℓ : ZMod p, ‖ghat k ℓ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    intro k
    have hparseval : ∑ ℓ : ZMod p, ‖ghat k ℓ‖ ^ 2 = (p : ℝ) * ∑ w : ZMod p, (f w * f (w - k)) ^ 2 := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [ghat, ofReal_norm_sum_sq]
      trans ∑ w : ZMod p, ∑ v : ZMod p,
          ((f w * f (w - k) : ℝ) : ℂ) * ((f v * f (v - k) : ℝ) : ℂ) *
            ∑ ℓ : ZMod p, e p (ℓ * (w - v))
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ _
        simp only [map_mul, Complex.conj_ofReal]
        have he : e p (w * ℓ) * starRingEnd ℂ (e p (v * ℓ)) = e p (ℓ * (w - v)) := by
          rw [← e_sub]; congr 1; ring
        calc ((f w * f (w - k) : ℝ) : ℂ) * e p (w * ℓ) *
              (((f v * f (v - k) : ℝ) : ℂ) * starRingEnd ℂ (e p (v * ℓ)))
            = ((f w * f (w - k) : ℝ) : ℂ) * ((f v * f (v - k) : ℝ) : ℂ) *
                (e p (w * ℓ) * starRingEnd ℂ (e p (v * ℓ))) := by ring
          _ = _ := by rw [he]
      simp_rw [sum_e]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_eq_single w]
      · simp [sq]; ring
      · intro v _ hvw
        have hne : w - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvw)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hparseval]
    have hfw : ∑ w : ZMod p, (f w * f (w - k)) ^ 2 ≤ (p : ℝ) := by
      calc ∑ w : ZMod p, (f w * f (w - k)) ^ 2
          ≤ ∑ _w : ZMod p, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro w _
            have h1 : |f w * f (w - k)| ≤ 1 := by
              rw [abs_mul]
              have := mul_le_mul (hf w) (hf (w - k)) (abs_nonneg _) zero_le_one
              simpa using this
            have h2 : |f w * f (w - k)| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs] using h2
        _ = (p : ℝ) := by simp [ZMod.card]
    calc (p : ℝ) * ∑ w : ZMod p, (f w * f (w - k)) ^ 2
        ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hfw hp_pos.le
      _ = (p : ℝ) ^ 2 := (sq (p : ℝ)).symm
  have hghat_l4 : ∑ kl : ZMod p × ZMod p, (‖ghat kl.1 kl.2‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 5 := by
    have hsplit : (∑ kl : ZMod p × ZMod p, (‖ghat kl.1 kl.2‖ ^ 2) ^ 2) =
        ∑ k : ZMod p, ∑ ℓ : ZMod p, (‖ghat k ℓ‖ ^ 2) ^ 2 := by
      rw [← Finset.sum_product']; rfl
    rw [hsplit]
    calc ∑ k : ZMod p, ∑ ℓ : ZMod p, (‖ghat k ℓ‖ ^ 2) ^ 2
        ≤ ∑ k : ZMod p, (p : ℝ) ^ 4 := by
          apply Finset.sum_le_sum; intro k _
          calc ∑ ℓ : ZMod p, (‖ghat k ℓ‖ ^ 2) ^ 2
              ≤ ∑ ℓ : ZMod p, (p : ℝ) ^ 2 * ‖ghat k ℓ‖ ^ 2 := by
                apply Finset.sum_le_sum; intro ℓ _
                have h2 : ‖ghat k ℓ‖ ^ 2 ≤ (p : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hghat_linf k ℓ) 2
                calc (‖ghat k ℓ‖ ^ 2) ^ 2 = ‖ghat k ℓ‖ ^ 2 * ‖ghat k ℓ‖ ^ 2 := sq _
                  _ ≤ (p : ℝ) ^ 2 * ‖ghat k ℓ‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
            _ = (p : ℝ) ^ 2 * ∑ ℓ : ZMod p, ‖ghat k ℓ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (hghat_l2 k) (sq_nonneg _)
            _ = (p : ℝ) ^ 4 := by ring
      _ = (p : ℝ) ^ 5 := by simp [ZMod.card]; ring
  -- Step 6: Combine via second Cauchy-Schwarz
  have hT_le :
      (∑ kl : ZMod p × ZMod p, (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2) ^ 2 ≤
        (E_fin.card : ℝ) * (p : ℝ) ^ 5 := by
    have hcs := cs_finset (Finset.univ : Finset (ZMod p × ZMod p))
      (fun kl => (N kl : ℝ)) (fun kl => ‖ghat kl.1 kl.2‖ ^ 2)
    rw [hN_sq_sum] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hghat_l4 (Nat.cast_nonneg _))
  have hS_sq_le2 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ kl : ZMod p × ZMod p, (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2 := by
    rw [← hgroup, ← hA_sq_eq]
    exact hS_sq_le
  have hS4_le : S ^ 4 ≤ (p : ℝ) ^ 9 * (E_fin.card : ℝ) := by
    have hsq := pow_le_pow_left₀ (sq_nonneg S) hS_sq_le2 2
    have h1 : S ^ 4 ≤ (p : ℝ) ^ 4 * (∑ kl : ZMod p × ZMod p, (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2) ^ 2 := by
      calc S ^ 4 = (S ^ 2) ^ 2 := by ring
        _ ≤ ((p : ℝ) ^ 2 * ∑ kl : ZMod p × ZMod p, (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2) ^ 2 := hsq
        _ = (p : ℝ) ^ 4 * (∑ kl : ZMod p × ZMod p, (N kl : ℝ) * ‖ghat kl.1 kl.2‖ ^ 2) ^ 2 := by ring
    calc S ^ 4
        ≤ (p : ℝ) ^ 4 * ((E_fin.card : ℝ) * (p : ℝ) ^ 5) :=
          h1.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
      _ = (p : ℝ) ^ 9 * (E_fin.card : ℝ) := by ring
  have hLHS4 : (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) ≤ S ^ 4 := by
    have h0 : 0 ≤ (p : ℝ) ^ 3 * η := by positivity
    have h4 := pow_le_pow_left₀ h0 hS_lb 4
    calc (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) = ((p : ℝ) ^ 3 * η) ^ 4 := by ring
      _ ≤ S ^ 4 := h4
  have hcomb : (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) ≤ (p : ℝ) ^ 9 * (E_fin.card : ℝ) :=
    hLHS4.trans hS4_le
  exact le_of_mul_le_mul_left hcomb (by positivity)

theorem solution_aux : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R3_H2_R1.H1 := by
  intro p _ f θ hf hθ ξ hlb
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let S : ZMod p → ℝ := fun h₁ =>
    ∑ h₂ : ZMod p,
      ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        e p (x * ξ h₁ h₂)‖ ^ 2
  let E : ZMod p → ℝ := fun h₁ =>
    ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)
  have hS_nn : ∀ h₁, 0 ≤ S h₁ := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hslice : ∀ h₁ : ZMod p, S h₁ ^ 4 ≤ (p : ℝ) ^ 9 * E h₁ := by
    intro h₁
    let g : ZMod p → ℝ := fun x => f x * f (x + h₁)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      simp only [g, abs_mul]
      have := mul_le_mul (hf x) (hf (x + h₁)) (abs_nonneg _) zero_le_one
      simpa using this
    let η : ℝ := S h₁ / (p : ℝ) ^ 3
    have hη_nn : 0 ≤ η := div_nonneg (hS_nn h₁) (by positivity)
    have hS_eq : (p : ℝ) ^ 3 * η =
        ∑ h₂ : ZMod p, ‖∑ x : ZMod p, ((g x * g (x + h₂) : ℝ) : ℂ) * e p (x * ξ h₁ h₂)‖ ^ 2 := by
      have hmul : (p : ℝ) ^ 3 * η = S h₁ := mul_div_cancel₀ (S h₁) (by positivity)
      rw [hmul]
      apply Finset.sum_congr rfl; intro h₂ _
      congr 2
      apply Finset.sum_congr rfl; intro x _
      have hgmul : g x * g (x + h₂) = f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) := by
        simp only [g]
        rw [show x + h₂ + h₁ = x + h₁ + h₂ by ring]
        ring
      rw [hgmul]
    have hE := gowers_slice_energy g η (ξ h₁) hg hη_nn hS_eq.le
    have hrew : (p : ℝ) ^ 3 * η ^ 4 = S h₁ ^ 4 / (p : ℝ) ^ 9 := by
      simp only [η, div_pow]
      field_simp [hp_pos.ne']
    rw [hrew, div_le_iff₀ (by positivity)] at hE
    linarith
  have hcs1 : (∑ h₁ : ZMod p, S h₁) ^ 2 ≤ (p : ℝ) * ∑ h₁ : ZMod p, S h₁ ^ 2 := by
    have h := cs_finset (Finset.univ : Finset (ZMod p)) (fun _ => (1 : ℝ)) S
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
    exact h
  have hcs2 : (∑ h₁ : ZMod p, S h₁ ^ 2) ^ 2 ≤ (p : ℝ) * ∑ h₁ : ZMod p, (S h₁ ^ 2) ^ 2 := by
    have h := cs_finset (Finset.univ : Finset (ZMod p)) (fun _ => (1 : ℝ)) (fun h₁ => S h₁ ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
    exact h
  have hS4_sum : (∑ h₁ : ZMod p, S h₁) ^ 4 ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, E h₁ := by
    have hsq1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h1 : (∑ h₁ : ZMod p, S h₁) ^ 4 ≤ (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, S h₁ ^ 4 := by
      have hpow4 : ∀ h₁, (S h₁ ^ 2) ^ 2 = S h₁ ^ 4 := fun _ => by ring
      simp_rw [hpow4] at hcs2
      calc (∑ h₁ : ZMod p, S h₁) ^ 4 = ((∑ h₁ : ZMod p, S h₁) ^ 2) ^ 2 := by ring
        _ ≤ ((p : ℝ) * ∑ h₁ : ZMod p, S h₁ ^ 2) ^ 2 := hsq1
        _ = (p : ℝ) ^ 2 * (∑ h₁ : ZMod p, S h₁ ^ 2) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h₁ : ZMod p, S h₁ ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, S h₁ ^ 4 := by ring
    have h2 : ∑ h₁ : ZMod p, S h₁ ^ 4 ≤ (p : ℝ) ^ 9 * ∑ h₁ : ZMod p, E h₁ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h₁ _ => hslice h₁
    calc (∑ h₁ : ZMod p, S h₁) ^ 4
        ≤ (p : ℝ) ^ 3 * ((p : ℝ) ^ 9 * ∑ h₁ : ZMod p, E h₁) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, E h₁ := by ring
  have hLHS4 : (p : ℝ) ^ 12 * (θ ^ 4 * (p : ℝ) ^ 4) ≤ (∑ h₁ : ZMod p, S h₁) ^ 4 := by
    have h4 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 4 * θ) hlb 4
    calc (p : ℝ) ^ 12 * (θ ^ 4 * (p : ℝ) ^ 4) = ((p : ℝ) ^ 4 * θ) ^ 4 := by ring
      _ ≤ (∑ h₁ : ZMod p, S h₁) ^ 4 := h4
  have hcomb : (p : ℝ) ^ 12 * (θ ^ 4 * (p : ℝ) ^ 4) ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, E h₁ :=
    hLHS4.trans hS4_sum
  exact le_of_mul_le_mul_left hcomb (by positivity)

end OMA.Proof_up_lordmike_74686_142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R3_H2_R1.H1 :=
  OMA.Proof_up_lordmike_74686_142.solution_aux
