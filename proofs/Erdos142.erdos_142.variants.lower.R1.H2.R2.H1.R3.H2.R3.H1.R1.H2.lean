import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1
import Mathlib
open Finset Real ZMod Complex Equiv
namespace E142Bogolyubov
variable {p : ℕ} [Fact p.Prime]
lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [stdAddChar_apply, toCircle_apply]
lemma norm_char (t : ZMod p) : ‖(stdAddChar t : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _
lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (stdAddChar t : ℂ) = stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, inv_eq_conj (norm_char t)]
lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (stdAddChar (x * t) : ℂ) :=
    sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero
lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]
lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * stdAddChar (u * ξ) *
        ((d v : ℂ) * stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), mul_sum]
    refine sum_congr rfl (fun ξ _ => ?_)
    have h3 : (stdAddChar (u * ξ) : ℂ) * stdAddChar (-(v * ξ))
        = stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (mem_univ u) h'
lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * stdAddChar (-(y * ξ))) := by
  rw [ofReal_pow, ← mul_conj', map_sum]
  congr 1
  refine sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), conj_ofReal, conj_char]
lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * stdAddChar (u * ξ) := by
  rw [normSq_expand, mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)) *
        ((a y : ℂ) * stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * stdAddChar (u * ξ) := by
    intro y
    rw [sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (stdAddChar ((y + u) * ξ) : ℂ) * stdAddChar (-(y * ξ))
        = stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [coe_addLeft, ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [ofReal_sum, sum_mul]
lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h
lemma re_char (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ).re = Real.cos (2 * Real.pi * ((t.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [← exp_eq_stdAddChar]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * ((t.val : ℕ) : ℝ) / (p : ℝ) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, exp_ofReal_mul_I_re]
lemma re_char_neg (t : ZMod p) :
    (stdAddChar (-t) : ℂ).re = (stdAddChar t : ℂ).re := by
  rw [← conj_char, conj_re]
lemma key_identity (a : ZMod p → ℝ) (x : ZMod p) :
    ∑ ξ : ZMod p, (‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2) ^ 2 *
        Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) =
      (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) * (∑ y : ZMod p, a y * a (y + (x - u))) := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        stdAddChar (-(x * ξ)) =
      (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * stdAddChar (u * ξ)) *
        (∑ w : ZMod p, ((∑ y : ZMod p, a y * a (y + (x - w)) : ℝ) : ℂ) *
          stdAddChar (-(w * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : ((‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2 : ℝ) : ℂ) *
        stdAddChar (-(x * ξ)) =
        ∑ w : ZMod p, ((∑ y : ZMod p, a y * a (y + (x - w)) : ℝ) : ℂ) *
          stdAddChar (-(w * ξ)) := by
      rw [h1, sum_mul]
      refine (Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun w => ?_)).symm
      have h3 : (stdAddChar ((x - w) * ξ) : ℂ) * stdAddChar (-(x * ξ)) =
          stdAddChar (-(w * ξ)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp only [subLeft_apply]
      rw [mul_assoc, h3]
    rw [← h1, ← h2]
    push_cast
    ring
  have hC : ((∑ ξ : ZMod p, (‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2) ^ 2 *
        (stdAddChar (-(x * ξ)) : ℂ).re : ℝ) : ℂ).re =
      ((∑ ξ : ZMod p, (((‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        stdAddChar (-(x * ξ))) : ℂ).re := by
    rw [ofReal_re, re_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rw [re_ofReal_mul]
  have hD : ∑ ξ : ZMod p, (((‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        stdAddChar (-(x * ξ)) =
      (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) *
        (∑ y : ZMod p, a y * a (y + (x - u))) : ℝ) : ℂ) := by
    simp_rw [key]
    rw [plancherel]
    push_cast
    rfl
  rw [hD, ofReal_re, ofReal_re] at hC
  rw [← hC]
  refine sum_congr rfl fun ξ _ => ?_
  rw [re_char_neg, re_char]
theorem h2_main : ∀ (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)),
    H.Nonempty →
    ∃ Λ : Finset (ZMod p),
      (Λ.card : ℝ) ≤ (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ∧
      ∀ x : ZMod p,
        (∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, a + b - c - d = x := by
  intro p _ H hne
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, ha⟩ : ∃ a : ZMod p → ℝ, ∀ y, a y = if y ∈ H then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (H.card : ℝ) := ⟨_, rfl⟩
  have hpos : 0 < h := by
    rw [hh]
    exact_mod_cast hne.card_pos
  have hsum_a : ∑ y : ZMod p, a y = h := by
    simp only [ha]
    rw [sum_boole, hh]
    simp
  have hsum_sq : ∑ y : ZMod p, a y ^ 2 = h := by
    rw [← hsum_a]
    refine sum_congr rfl fun y _ => ?_
    rw [ha]
    split_ifs <;> simp
  obtain ⟨P, hP⟩ : ∃ P : ZMod p → ℝ, ∀ ξ, P ξ =
      ‖∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * ξ)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hP0 : ∀ ξ, 0 ≤ P ξ := fun ξ => by
    rw [hP]
    positivity
  have hPsum : ∑ ξ : ZMod p, P ξ = (p : ℝ) * h := by
    simp only [hP]
    rw [parseval, hsum_sq]
  have hPzero : P 0 = h ^ 2 := by
    rw [hP]
    have h0 : ∑ y : ZMod p, (a y : ℂ) * stdAddChar (y * 0) = ((h : ℝ) : ℂ) := by
      simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
      rw [← hsum_a, ofReal_sum]
    rw [h0, norm_real, norm_eq_abs, sq_abs]
  obtain ⟨R, hR⟩ : ∃ R : ZMod p → ℝ, ∀ u, R u = ∑ y : ZMod p, a y * a (y + u) := ⟨_, fun _ => rfl⟩
  have hRpos : ∀ u, 0 < R u → ∃ y ∈ H, y + u ∈ H := by
    intro u hu
    rw [hR] at hu
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
    refine ⟨y, ?_, ?_⟩
    · by_contra hc
      apply hy
      rw [ha y, if_neg hc, zero_mul]
    · by_contra hc
      apply hy
      rw [ha (y + u), if_neg hc, mul_zero]
  have hR0 : ∀ u, 0 ≤ R u := fun u => by
    rw [hR]
    refine sum_nonneg fun y _ => ?_
    rw [ha, ha]
    split_ifs <;> simp
  refine ⟨univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ), ?_, ?_⟩
  · rw [← hh, le_div_iff₀ (by positivity)]
    have h1 : ((univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ)).card : ℝ) * h ^ 3 ≤
        ∑ ξ ∈ univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ), (p : ℝ) * P ξ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun ξ hξ => (mem_filter.mp hξ).2
    have h2 : ∑ ξ ∈ univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ), (p : ℝ) * P ξ ≤
        ∑ ξ : ZMod p, (p : ℝ) * P ξ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun ξ _ _ => mul_nonneg hp0.le (hP0 ξ)
    have h2' : ∑ ξ : ZMod p, (p : ℝ) * P ξ = (p : ℝ) * ((p : ℝ) * h) := by
      rw [← mul_sum, hPsum]
    have h3 : ((univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ)).card : ℝ) * h ^ 3 ≤
        (p : ℝ) * ((p : ℝ) * h) := h1.trans (h2.trans_eq h2')
    have h4 : ((univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ)).card : ℝ) * h ^ 2 * h ≤
        (p : ℝ) ^ 2 * h := by nlinarith
    exact le_of_mul_le_mul_right h4 hpos
  · intro x hx
    have hkey := key_identity a x
    simp only [← hP, ← hR] at hkey
    have hlow : ∀ ξ : ZMod p,
        -(h ^ 3 / (p : ℝ)) * P ξ + (if ξ = 0 then h ^ 4 + h ^ 5 / (p : ℝ) else 0) ≤
          (P ξ) ^ 2 * Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) := by
      intro ξ
      by_cases h0 : ξ = 0
      · subst h0
        rw [if_pos rfl, hPzero]
        simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one]
        have e : -(h ^ 3 / (p : ℝ)) * h ^ 2 + (h ^ 4 + h ^ 5 / (p : ℝ)) = (h ^ 2) ^ 2 := by
          field_simp
          ring
        rw [e]
      · rw [if_neg h0, add_zero]
        by_cases hmem : h ^ 3 ≤ (p : ℝ) * P ξ
        · have hc := hx ξ (mem_filter.mpr ⟨mem_univ _, hmem⟩)
          have h1 : 0 ≤ (P ξ) ^ 2 * Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) :=
            mul_nonneg (sq_nonneg _) hc
          have h2 : -(h ^ 3 / (p : ℝ)) * P ξ ≤ 0 := by
            have h3 : 0 ≤ h ^ 3 / (p : ℝ) * P ξ := mul_nonneg (by positivity) (hP0 ξ)
            linarith
          linarith
        · have hlt : P ξ ≤ h ^ 3 / (p : ℝ) := by
            rw [le_div_iff₀ hp0]
            linarith [not_le.mp hmem]
          have hc := Real.neg_one_le_cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ))
          have h1 : -(P ξ) ^ 2 ≤
              (P ξ) ^ 2 * Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) := by
            nlinarith [sq_nonneg (P ξ)]
          have h2 : (P ξ) ^ 2 ≤ h ^ 3 / (p : ℝ) * P ξ := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hlt (hP0 ξ)
          linarith
    have htot : 0 < (p : ℝ) * ∑ u : ZMod p, R u * R (x - u) := by
      rw [← hkey]
      have h1 := sum_le_sum fun ξ (_ : ξ ∈ (univ : Finset (ZMod p))) => hlow ξ
      rw [sum_add_distrib, ← mul_sum, hPsum, sum_ite_eq' univ (0 : ZMod p)] at h1
      simp only [mem_univ, if_true] at h1
      have h2 : -(h ^ 3 / (p : ℝ)) * ((p : ℝ) * h) + (h ^ 4 + h ^ 5 / (p : ℝ)) = h ^ 5 / (p : ℝ) := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : 0 < h ^ 5 / (p : ℝ) := by positivity
      linarith
    have hsumpos : 0 < ∑ u : ZMod p, R u * R (x - u) := by
      by_contra hc
      have h1 : (p : ℝ) * ∑ u : ZMod p, R u * R (x - u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.mp hc)
      linarith
    obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hsumpos.ne'
    have hu1 : 0 < R u := by
      rcases (hR0 u).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hu
        rw [← h1, zero_mul]
    have hu2 : 0 < R (x - u) := by
      rcases (hR0 (x - u)).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hu
        rw [← h1, mul_zero]
    obtain ⟨y, hy, hyu⟩ := hRpos u hu1
    obtain ⟨z, hz, hzu⟩ := hRpos (x - u) hu2
    refine ⟨y + u, hyu, z + (x - u), hzu, y, hy, z, hz, ?_⟩
    ring
end E142Bogolyubov
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1.H2 :=
  E142Bogolyubov.h2_main
