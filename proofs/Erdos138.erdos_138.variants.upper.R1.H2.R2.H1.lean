import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2

-- Step Erdos138.erdos_138.variants.upper.R1.H2.R2.H1: hypothesis H1 of reduction
-- Erdos138.erdos_138.variants.upper.R1.H2.R2
-- Credit: @Williamnowak

/-!
The order-two Fourier inverse inequality on `ZMod P`.

Write `F = 𝓕 g` and `A v = ∑ a, g a * g (a + v)`. Then `‖F ξ‖ ^ 2 = ∑ v, A v * ψ (v * ξ)`, so by
Parseval (twice)
`∑ ξ, ‖F ξ‖ ^ 4 = P * ∑ v, A v ^ 2` and `∑ ξ, ‖F ξ‖ ^ 2 = P * ∑ x, g x ^ 2 ≤ P ^ 2`.
The triple average in the statement is `(∑ v, A v ^ 2) / P ^ 3`, and
`∑ ξ, ‖F ξ‖ ^ 4 ≤ (max ‖F ξ‖ ^ 2) * ∑ ξ, ‖F ξ‖ ^ 2`.
-/

namespace OMA.E138F

open Finset ComplexConjugate

variable {P : ℕ} [NeZero P]

lemma orth (b : ZMod P) :
    ∑ x : ZMod P, ZMod.stdAddChar (N := P) (x * b) = if b = 0 then (P : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)
  rw [h]
  split_ifs <;> simp [ZMod.card]

lemma inner (v w : ZMod P) (a b : ℂ) :
    ∑ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) = if v = w then a * b * P else 0 := by
  have h : ∀ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) =
      a * b * ZMod.stdAddChar (N := P) (ξ * (v - w)) := by
    intro ξ
    rw [← AddChar.map_neg_eq_conj, show ξ * (v - w) = v * ξ + -(w * ξ) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← mul_sum, orth, sub_eq_zero]
  split_ifs <;> simp

/-- Parseval for the standard characters of `ZMod P`. -/
lemma parseval (h : ZMod P → ℂ) :
    ∑ ξ : ZMod P, ‖∑ v, h v * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2 = P * ∑ v, ‖h v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp_rw [inner, sum_ite_eq, mem_univ, if_true]
  ring

/-- The squared modulus of a Fourier coefficient is the transform of the autocorrelation. -/
lemma dft_normsq (g : ZMod P → ℝ) (ξ : ZMod P) :
    ((‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ v, ((∑ a, g a * g (a + v) : ℝ) : ℂ) * ZMod.stdAddChar (N := P) (v * ξ) := by
  push_cast
  rw [← Complex.mul_conj', ZMod.dft_apply]
  simp_rw [smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine (Equiv.sum_comp (Equiv.addLeft a) _).symm.trans ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [← AddChar.map_neg_eq_conj, neg_neg, show v * ξ = -(a * ξ) + (a + v) * ξ by ring,
    AddChar.map_add_eq_mul]
  ring

theorem main (g : ZMod P → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod P, (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) / (P : ℝ) ^ 3 ≤
      ‖ZMod.dft (fun x => (g x : ℂ)) ξ / (P : ℂ)‖ ^ 2 := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  -- the autocorrelation form of the triple sum
  have hQ : (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) =
      ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => g x * g (x + v) * (g y * g (y + v)))]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [show x + v + u = x + u + v by ring]
    ring
  -- fourth moment
  have h4 : ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2 =
      P * ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    have := parseval (P := P) fun v => ((∑ a, g a * g (a + v) : ℝ) : ℂ)
    simp_rw [← dft_normsq g, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    exact this
  -- second moment
  have h2 : ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 ≤ P * P := by
    have hF : ∀ ξ : ZMod P, ZMod.dft (fun x => (g x : ℂ)) ξ =
        ∑ v, (g v : ℂ) * ZMod.stdAddChar (N := P) (v * -ξ) := by
      intro ξ
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm, mul_neg]
    simp_rw [hF]
    have hneg := Equiv.sum_comp (Equiv.neg (ZMod P))
      (fun ξ => ‖∑ v, (g v : ℂ) * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2)
    simp only [Equiv.neg_apply] at hneg
    rw [hneg, parseval]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    calc ∑ v : ZMod P, ‖(g v : ℂ)‖ ^ 2 ≤ ∑ _v : ZMod P, (1 : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hg v)
      _ = P := by simp [ZMod.card]
  obtain ⟨ξ₀, -, hmax⟩ := exists_max_image univ
    (fun ξ : ZMod P => ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have h3 : ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2 ≤
      ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 * (P * P) := by
    calc ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2
        ≤ ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 *
            ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by
          refine sum_le_sum fun ξ _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax ξ (mem_univ ξ)) (sq_nonneg _)
      _ = ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 *
            ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rw [h4, ← hQ] at h3
  rw [norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (P : ℝ))
  nlinarith [h5, hP]

end OMA.E138F

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H1 := by
  intro P _ g hg σ hσ
  obtain ⟨ξ, hξ⟩ := OMA.E138F.main g hg
  refine ⟨ξ, hσ.trans (le_trans (le_of_eq ?_) hξ)⟩
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card, ← Finset.sum_div]
  rw [div_div, div_div]
  congr 1
  ring
