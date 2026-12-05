import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

/-!
# Bogolyubov's lemma on `ZMod p` (step `H2`)

For a nonempty `H ⊆ ZMod p` there is `Λ` with `|Λ| ≤ p^2 / |H|^2` such that every `x` with
`cos (2π (x γ).val / p) ≥ 0` for all `γ ∈ Λ` is of the form `a + b - c - d` with `a, b, c, d ∈ H`.

Proof. Let `P ξ = |∑_{y ∈ H} e(y ξ)|^2` and `R u = #{y : y, y + u ∈ H}`. Then `∑_ξ P ξ = p |H|` (`parseval`),
`P 0 = |H|^2`, and `∑_ξ (P ξ)^2 cos (2π (x ξ).val / p) = p ∑_u R u R (x - u)` (`key_identity`). Take
`Λ = {ξ : |H|^3 ≤ p P ξ}`; Parseval gives `|Λ| |H|^3 ≤ p^2 |H|`. If the cosines are nonnegative on `Λ`, then
every `ξ ≠ 0` has `(P ξ)^2 cos ≥ -(|H|^3 / p) P ξ`, so the sum is at least
`|H|^4 + |H|^5 / p - (|H|^3 / p) p |H| > 0`, and some `u` has `R u > 0` and `R (x - u) > 0`.
-/

namespace E142Bogolyubov

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

lemma re_char (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ).re = Real.cos (2 * Real.pi * ((t.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [← exp_eq_stdAddChar]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * ((t.val : ℕ) : ℝ) / (p : ℝ) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

lemma re_char_neg (t : ZMod p) :
    (ZMod.stdAddChar (-t) : ℂ).re = (ZMod.stdAddChar t : ℂ).re := by
  rw [← conj_char, Complex.conj_re]

/-- `∑_ξ P(ξ)^2 cos(2π (x ξ).val / p) = p ∑_u R(u) R(x - u)`. -/
lemma key_identity (a : ZMod p → ℝ) (x : ZMod p) :
    ∑ ξ : ZMod p, (‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2) ^ 2 *
        Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) =
      (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) * (∑ y : ZMod p, a y * a (y + (x - u))) := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        ZMod.stdAddChar (-(x * ξ)) =
      (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ w : ZMod p, ((∑ y : ZMod p, a y * a (y + (x - w)) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(w * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : ((‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2 : ℝ) : ℂ) *
        ZMod.stdAddChar (-(x * ξ)) =
        ∑ w : ZMod p, ((∑ y : ZMod p, a y * a (y + (x - w)) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(w * ξ)) := by
      rw [h1, Finset.sum_mul]
      refine (Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun w => ?_)).symm
      have h3 : (ZMod.stdAddChar ((x - w) * ξ) : ℂ) * ZMod.stdAddChar (-(x * ξ)) =
          ZMod.stdAddChar (-(w * ξ)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp only [Equiv.subLeft_apply]
      rw [mul_assoc, h3]
    rw [← h1, ← h2]
    push_cast
    ring
  have hC : ((∑ ξ : ZMod p, (‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2) ^ 2 *
        (ZMod.stdAddChar (-(x * ξ)) : ℂ).re : ℝ) : ℂ).re =
      ((∑ ξ : ZMod p, (((‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        ZMod.stdAddChar (-(x * ξ))) : ℂ).re := by
    rw [Complex.ofReal_re, Complex.re_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.re_ofReal_mul]
  have hD : ∑ ξ : ZMod p, (((‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        ZMod.stdAddChar (-(x * ξ)) =
      (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) *
        (∑ y : ZMod p, a y * a (y + (x - u))) : ℝ) : ℂ) := by
    simp_rw [key]
    rw [plancherel]
    push_cast
    rfl
  rw [hD, Complex.ofReal_re, Complex.ofReal_re] at hC
  rw [← hC]
  refine Finset.sum_congr rfl fun ξ _ => ?_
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
    rw [Finset.sum_boole, hh]
    simp
  have hsum_sq : ∑ y : ZMod p, a y ^ 2 = h := by
    rw [← hsum_a]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ha]
    split_ifs <;> simp
  obtain ⟨P, hP⟩ : ∃ P : ZMod p → ℝ, ∀ ξ, P ξ =
      ‖∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * ξ)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hP0 : ∀ ξ, 0 ≤ P ξ := fun ξ => by
    rw [hP]
    positivity
  have hPsum : ∑ ξ : ZMod p, P ξ = (p : ℝ) * h := by
    simp only [hP]
    rw [parseval, hsum_sq]
  have hPzero : P 0 = h ^ 2 := by
    rw [hP]
    have h0 : ∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (y * 0) = ((h : ℝ) : ℂ) := by
      simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
      rw [← hsum_a, Complex.ofReal_sum]
    rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨R, hR⟩ : ∃ R : ZMod p → ℝ, ∀ u, R u = ∑ y : ZMod p, a y * a (y + u) := ⟨_, fun _ => rfl⟩
  have hRpos : ∀ u, 0 < R u → ∃ y ∈ H, y + u ∈ H := by
    intro u hu
    rw [hR] at hu
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu.ne'
    refine ⟨y, ?_, ?_⟩
    · by_contra hc
      apply hy
      rw [ha y, if_neg hc, zero_mul]
    · by_contra hc
      apply hy
      rw [ha (y + u), if_neg hc, mul_zero]
  have hR0 : ∀ u, 0 ≤ R u := fun u => by
    rw [hR]
    refine Finset.sum_nonneg fun y _ => ?_
    rw [ha, ha]
    split_ifs <;> simp
  refine ⟨Finset.univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ), ?_, ?_⟩
  · rw [← hh, le_div_iff₀ (by positivity)]
    have h1 : ((Finset.univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ)).card : ℝ) * h ^ 3 ≤
        ∑ ξ ∈ Finset.univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ), (p : ℝ) * P ξ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.mp hξ).2
    have h2 : ∑ ξ ∈ Finset.univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ), (p : ℝ) * P ξ ≤
        ∑ ξ : ZMod p, (p : ℝ) * P ξ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun ξ _ _ => mul_nonneg hp0.le (hP0 ξ)
    have h2' : ∑ ξ : ZMod p, (p : ℝ) * P ξ = (p : ℝ) * ((p : ℝ) * h) := by
      rw [← Finset.mul_sum, hPsum]
    have h3 : ((Finset.univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ)).card : ℝ) * h ^ 3 ≤
        (p : ℝ) * ((p : ℝ) * h) := h1.trans (h2.trans_eq h2')
    have h4 : ((Finset.univ.filter (fun ξ => h ^ 3 ≤ (p : ℝ) * P ξ)).card : ℝ) * h ^ 2 * h ≤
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
        · have hc := hx ξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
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
      have h1 := Finset.sum_le_sum fun ξ (_ : ξ ∈ (Finset.univ : Finset (ZMod p))) => hlow ξ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPsum, Finset.sum_ite_eq' Finset.univ (0 : ZMod p)] at h1
      simp only [Finset.mem_univ, if_true] at h1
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
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumpos.ne'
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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1.H2 :=
  E142Bogolyubov.h2_main
