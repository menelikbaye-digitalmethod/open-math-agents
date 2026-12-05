import OMAStatements.S_arxiv_1901_03458
import Mathlib

-- Lemma 2.5 of arXiv:1901.03458. Instead of reducing to normal forms, differentiate directly:
-- with W = P' Q - P Q' one gets f' = W / Q^2 and S f = -6 R / W^2, where R is the resultant of
-- P and Q. Two distinct real projective zeros of the critical form force R > 0.

namespace OMA.Proof_arxiv_1901_03458

open OMA.S_arxiv_1901_03458

theorem aux (a b c d e g : ℝ)
    (hR : (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) ≠ 0)
    (hc : ∃ p q r s : ℝ, p * s - q * r ≠ 0 ∧
      critForm a b c d e g p q = 0 ∧ critForm a b c d e g r s = 0)
    (x : ℝ) (hQ : d * x ^ 2 + e * x + g ≠ 0) (hf : deriv (ratMap a b c d e g) x ≠ 0) :
    schwarzian (ratMap a b c d e g) x < 0 := by
  -- positivity of the resultant
  have hRpos : 0 < (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) := by
    obtain ⟨p, q, r, s, hps, h1, h2⟩ := hc
    unfold critForm at h1 h2
    have key : ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) * (p * s - q * r) ^ 2 =
        ((a * e - b * d) * p * r + (a * g - c * d) * (p * s + q * r) + (b * g - c * e) * q * s) ^ 2
        - ((a * e - b * d) * p ^ 2 + 2 * (a * g - c * d) * p * q + (b * g - c * e) * q ^ 2) *
          ((a * e - b * d) * r ^ 2 + 2 * (a * g - c * d) * r * s + (b * g - c * e) * s ^ 2) := by
      ring
    rw [h1, zero_mul, sub_zero] at key
    have h3 : 0 < (p * s - q * r) ^ 2 := by positivity
    have h4 : 0 ≤ ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [sq_nonneg ((a * e - b * d) * p * r + (a * g - c * d) * (p * s + q * r) +
        (b * g - c * e) * q * s)]
    exact lt_of_le_of_ne h4 (Ne.symm hR)
  set Q : ℝ → ℝ := fun y => d * y ^ 2 + e * y + g with hQdef
  set W : ℝ → ℝ := fun y => (a * e - b * d) * y ^ 2 + 2 * (a * g - c * d) * y + (b * g - c * e)
    with hWdef
  set N2 : ℝ → ℝ := fun y => (2 * (a * e - b * d) * y + 2 * (a * g - c * d)) * Q y -
    2 * W y * (2 * d * y + e) with hN2def
  set N3 : ℝ → ℝ := fun y => (2 * (a * e - b * d) * Q y
      - (2 * (a * e - b * d) * y + 2 * (a * g - c * d)) * (2 * d * y + e) - 4 * d * W y) * Q y
      - 3 * N2 y * (2 * d * y + e) with hN3def
  have hQd : ∀ y, HasDerivAt Q (2 * d * y + e) y := by
    intro y
    have := (((hasDerivAt_pow 2 y).const_mul d).add ((hasDerivAt_id y).const_mul e)).add_const g
    refine this.congr_deriv ?_
    simp; ring
  have hWd : ∀ y, HasDerivAt W (2 * (a * e - b * d) * y + 2 * (a * g - c * d)) y := by
    intro y
    have := (((hasDerivAt_pow 2 y).const_mul (a * e - b * d)).add
      ((hasDerivAt_id y).const_mul (2 * (a * g - c * d)))).add_const (b * g - c * e)
    refine this.congr_deriv ?_
    simp; ring
  have hPd : ∀ y, HasDerivAt (fun y => a * y ^ 2 + b * y + c) (2 * a * y + b) y := by
    intro y
    have := (((hasDerivAt_pow 2 y).const_mul a).add ((hasDerivAt_id y).const_mul b)).add_const c
    refine this.congr_deriv ?_
    simp; ring
  have hN2d : ∀ y, HasDerivAt N2 (2 * (a * e - b * d) * Q y
      - (2 * (a * e - b * d) * y + 2 * (a * g - c * d)) * (2 * d * y + e) - 4 * d * W y) y := by
    intro y
    have h1 : HasDerivAt (fun y => 2 * (a * e - b * d) * y + 2 * (a * g - c * d))
        (2 * (a * e - b * d)) y := by
      have := ((hasDerivAt_id y).const_mul (2 * (a * e - b * d))).add_const (2 * (a * g - c * d))
      refine this.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun y => 2 * d * y + e) (2 * d) y := by
      have := ((hasDerivAt_id y).const_mul (2 * d)).add_const e
      refine this.congr_deriv ?_
      simp
    have := (h1.mul (hQd y)).sub ((((hWd y).const_mul 2)).mul h2)
    refine this.congr_deriv ?_
    ring
  have h1 : ∀ y, Q y ≠ 0 → HasDerivAt (ratMap a b c d e g) (W y / Q y ^ 2) y := by
    intro y hy
    have := (hPd y).div (hQd y) hy
    refine this.congr_deriv ?_
    simp only [hWdef, hQdef]
    ring
  have h2 : ∀ y, Q y ≠ 0 → HasDerivAt (fun y => W y / Q y ^ 2) (N2 y / Q y ^ 3) y := by
    intro y hy
    have := (hWd y).div ((hQd y).pow 2) (pow_ne_zero 2 hy)
    refine this.congr_deriv ?_
    rw [hN2def]
    simp only [Pi.pow_apply]
    field_simp
    ring
  have h3 : ∀ y, Q y ≠ 0 → HasDerivAt (fun y => N2 y / Q y ^ 3) (N3 y / Q y ^ 4) y := by
    intro y hy
    have := (hN2d y).div ((hQd y).pow 3) (pow_ne_zero 3 hy)
    refine this.congr_deriv ?_
    rw [hN3def]
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hopen : ∀ᶠ y in nhds x, Q y ≠ 0 :=
    (hQd x).continuousAt.eventually_ne hQ
  have e1 : deriv (ratMap a b c d e g) =ᶠ[nhds x] fun y => W y / Q y ^ 2 := by
    filter_upwards [hopen] with y hy using (h1 y hy).deriv
  have e2 : deriv (deriv (ratMap a b c d e g)) =ᶠ[nhds x] fun y => N2 y / Q y ^ 3 := by
    filter_upwards [e1.eventually_nhds, hopen] with y hy hy2
    have hy3 : deriv (ratMap a b c d e g) =ᶠ[nhds y] fun y => W y / Q y ^ 2 := hy
    rw [hy3.deriv_eq]
    exact (h2 y hy2).deriv
  have d1 : deriv (ratMap a b c d e g) x = W x / Q x ^ 2 := e1.eq_of_nhds
  have d2 : deriv (deriv (ratMap a b c d e g)) x = N2 x / Q x ^ 3 := e2.eq_of_nhds
  have d3 : deriv (deriv (deriv (ratMap a b c d e g))) x = N3 x / Q x ^ 4 := by
    rw [e2.deriv_eq]
    exact (h3 x hQ).deriv
  have hQx : Q x ≠ 0 := hQ
  have hW : W x ≠ 0 := by
    intro h0
    apply hf
    rw [d1, h0, zero_div]
  unfold schwarzian
  rw [d1, d2, d3]
  have hform : N3 x / Q x ^ 4 / (W x / Q x ^ 2) - 3 / 2 * (N2 x / Q x ^ 3 / (W x / Q x ^ 2)) ^ 2
      = -(6 * ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e))) / W x ^ 2 := by
    field_simp
    rw [hN3def, hN2def, hWdef, hQdef]
    ring
  rw [hform]
  apply div_neg_of_neg_of_pos
  · linarith
  · positivity

end OMA.Proof_arxiv_1901_03458

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03458.main := by
  intro a b c d e g hR hc x hQ hf
  exact OMA.Proof_arxiv_1901_03458.aux a b c d e g hR hc x hQ hf
