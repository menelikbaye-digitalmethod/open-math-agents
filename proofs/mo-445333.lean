import OMAStatements.S_mo_445333
import Mathlib

namespace OMA.H445333
open OMA.S_mo_445333

noncomputable def K (μ v : ℂ) : ℂ :=
  Complex.I * ((1 + (Complex.normSq μ : ℂ)) * v + 2 * μ * star v) /
    ((1 - Complex.normSq μ : ℝ) : ℂ)

lemma inj (μ x : ℂ) (hμ : Complex.normSq μ ≠ 1) (h : coframe μ x = 0) : x = 0 := by
  unfold coframe at h
  have h2 : x = -(μ * star x) := by linear_combination h
  have h3 : Complex.normSq x = Complex.normSq μ * Complex.normSq x := by
    conv_lhs => rw [h2]
    rw [Complex.normSq_neg, Complex.normSq_mul]
    simp [Complex.star_def]
  have : Complex.normSq x * (1 - Complex.normSq μ) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact Complex.normSq_eq_zero.mp h
  · exact absurd (by linarith) hμ

lemma cofK (μ v : ℂ) (hμ : Complex.normSq μ ≠ 1) :
    coframe μ (K μ v) = Complex.I * coframe μ v := by
  have hd : ((1 - Complex.normSq μ : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := Complex.ofReal_eq_zero.mp h
    exact hμ (by linarith)
  have hm : μ * star μ = (Complex.normSq μ : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj μ
  unfold coframe K
  simp only [star_div₀, star_mul', star_add, star_one, star_ofNat, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, map_neg, Complex.conj_conj]
  push_cast
  have hm' : μ * (starRingEnd ℂ) μ = (Complex.normSq μ : ℂ) := by
    simpa [Complex.star_def] using hm
  push_cast at hd
  generalize (Complex.normSq μ : ℂ) = n at *
  field_simp
  linear_combination (-2 * v) * hm'


lemma Kadd (μ v w : ℂ) : K μ (v + w) = K μ v + K μ w := by
  unfold K
  simp only [star_add]
  ring

lemma Kneg (μ v : ℂ) : K μ (-v) = - K μ v := by
  unfold K
  simp only [star_neg]
  ring

lemma Kinj (μ v : ℂ) (hμ : Complex.normSq μ ≠ 1) (h : K μ v = 0) : v = 0 := by
  apply inj μ v hμ
  have := cofK μ v hμ
  rw [h] at this
  have h0 : coframe μ 0 = 0 := by simp [coframe]
  rw [h0] at this
  simpa using this.symm

lemma pm (a b c d : ℝ) (h1 : a * c + b * d = 0) (h2 : c ^ 2 + d ^ 2 = a ^ 2 + b ^ 2)
    (hN : 0 < a ^ 2 + b ^ 2) :
    (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  have hsq : (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
    have : (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by ring
    rw [this, h1, h2]; ring
  have hN' : a ^ 2 + b ^ 2 ≠ 0 := hN.ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left
    constructor
    · apply mul_left_cancel₀ hN'
      linear_combination a * h1 - b * h
    · apply mul_left_cancel₀ hN'
      linear_combination b * h1 + a * h
  · right
    constructor
    · apply mul_left_cancel₀ hN'
      linear_combination a * h1 - b * h
    · apply mul_left_cancel₀ hN'
      linear_combination b * h1 + a * h

lemma pt (φ : ℝ) (μ : ℂ) (hμ : Complex.normSq μ ≠ 1) (j : ℂ →ₗ[ℝ] ℂ)
    (horth : ∀ v : ℂ, metricPair φ μ v (j v) = 0)
    (hlen : ∀ v : ℂ, metricPair φ μ (j v) (j v) = metricPair φ μ v v)
    (v : ℂ) (hv : v ≠ 0) : j v = K μ v ∨ j v = - K μ v := by
  have h1 := horth v
  have h2 := hlen v
  unfold metricPair at h1 h2
  have hpos := Real.exp_pos (2 * φ)
  have h1' : (star (coframe μ v) * coframe μ (j v)).re = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hpos.ne'
    · exact h
  have h2' : (star (coframe μ (j v)) * coframe μ (j v)).re
      = (star (coframe μ v) * coframe μ v).re := mul_left_cancel₀ hpos.ne' h2
  have hu : coframe μ v ≠ 0 := fun h => hv (inj μ v hμ h)
  have hN : 0 < (coframe μ v).re ^ 2 + (coframe μ v).im ^ 2 := by
    by_contra hcon
    apply hu
    have e1 : (coframe μ v).re ^ 2 = 0 := by
      nlinarith [sq_nonneg (coframe μ v).re, sq_nonneg (coframe μ v).im]
    have e2 : (coframe μ v).im ^ 2 = 0 := by
      nlinarith [sq_nonneg (coframe μ v).re, sq_nonneg (coframe μ v).im]
    apply Complex.ext
    · simpa using e1
    · simpa using e2
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1' h2'
  have key := pm (coframe μ v).re (coframe μ v).im (coframe μ (j v)).re (coframe μ (j v)).im
    (by linarith) (by nlinarith) hN
  have hK := cofK μ v hμ
  have hinj : ∀ x y : ℂ, coframe μ x = coframe μ y → x = y := by
    intro x y h
    have : coframe μ (x - y) = 0 := by
      unfold coframe at h ⊢
      simp only [star_sub]
      linear_combination h
    exact sub_eq_zero.mp (inj μ _ hμ this)
  rcases key with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · left
    apply hinj
    rw [hK]
    apply Complex.ext <;> simp [hc, hd]
  · right
    apply hinj
    have : coframe μ (-K μ v) = -(coframe μ (K μ v)) := by
      unfold coframe
      simp only [star_neg]
      ring
    rw [this, hK]
    apply Complex.ext <;> simp [hc, hd]


lemma Kform (μ v : ℂ) (hμ : Complex.normSq μ ≠ 1) :
    K μ v = ((1 / (1 - Complex.normSq μ) : ℝ) : ℂ) *
      (Complex.I * ((1 + (Complex.normSq μ : ℂ)) * v + 2 * μ * star v)) := by
  unfold K
  have hdC : ((1 - Complex.normSq μ : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact hμ (by have := Complex.ofReal_eq_zero.mp h; linarith)
  push_cast at hdC ⊢
  field_simp

lemma glob (μ : ℂ) (hμ : Complex.normSq μ ≠ 1) (j : ℂ →ₗ[ℝ] ℂ) (e : ℂ)
    (he : e = 1 ∨ e = -1) (hj : j 1 = e * K μ 1)
    (pt' : ∀ v : ℂ, v ≠ 0 → j v = K μ v ∨ j v = - K μ v) (v : ℂ) :
    j v = e * K μ v := by
  have k1 : K μ 1 ≠ 0 := fun h => one_ne_zero (Kinj μ 1 hμ h)
  by_cases h0 : v = 0
  · subst h0
    simp [K]
  by_cases hm : v = -1
  · subst hm
    rw [map_neg, hj, Kneg]
    ring
  have hv1 : v + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have kv : K μ v ≠ 0 := fun h => h0 (Kinj μ v hμ h)
  have heq : j (v + 1) = j v + e * K μ 1 := by rw [map_add, hj]
  have p1 := pt' v h0
  have p2 := pt' (v + 1) hv1
  rw [Kadd] at p2
  rcases he with rfl | rfl
  · rcases p1 with p1 | p1
    · exact by rw [p1]; ring
    · exfalso
      rcases p2 with p2 | p2
      · apply kv; rw [p1, p2] at heq; linear_combination (1/2 : ℂ) * heq
      · apply k1; rw [p1, p2] at heq; linear_combination (-1/2 : ℂ) * heq
  · rcases p1 with p1 | p1
    · exfalso
      rcases p2 with p2 | p2
      · apply k1; rw [p1, p2] at heq; linear_combination (1/2 : ℂ) * heq
      · apply kv; rw [p1, p2] at heq; linear_combination (-1/2 : ℂ) * heq
    · exact by rw [p1]; ring

end OMA.H445333

open OMA.H445333 OMA.S_mo_445333 in
theorem OMA.solution : type_of% @OMA.S_mo_445333.main := by
  intro φ μ hμ j horth hlen hcw v
  have hd : (1 - Complex.normSq μ) ≠ 0 := fun h => hμ (by linarith)
  have h1 := pt φ μ hμ j horth hlen 1 one_ne_zero
  have hcw1 := hcw 1 one_ne_zero
  have hpos : 0 < (1 + Complex.normSq μ) + 2 * μ.re := by
    rw [Complex.normSq_apply]
    have : μ ≠ -1 := by
      rintro rfl
      apply hμ; simp [Complex.normSq_apply]
    by_contra hcon
    apply this
    have e1 : (μ.re + 1) ^ 2 = 0 := by nlinarith [sq_nonneg (μ.re + 1), sq_nonneg μ.im]
    have e2 : μ.im ^ 2 = 0 := by nlinarith [sq_nonneg (μ.re + 1), sq_nonneg μ.im]
    have e1' := pow_eq_zero_iff (two_ne_zero) |>.mp e1
    have e2' := pow_eq_zero_iff (two_ne_zero) |>.mp e2
    apply Complex.ext
    · simp; linarith
    · simpa using e2'
  have hKim : (K μ 1).im = (1 / (1 - Complex.normSq μ)) * ((1 + Complex.normSq μ) + 2 * μ.re) := by
    rw [Kform μ 1 hμ, Complex.im_ofReal_mul]
    simp
  have hpt : ∀ v : ℂ, v ≠ 0 → j v = K μ v ∨ j v = - K μ v := fun v hv =>
    pt φ μ hμ j horth hlen v hv
  have hdC : ((1 - Complex.normSq μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have hfin : ∀ e : ℂ, e = 1 ∨ e = -1 → j 1 = e * K μ 1 →
      j v = e * K μ v := fun e he hj => glob μ hμ j e he hj hpt v
  rcases h1 with h1 | h1
  · have hj : j 1 = (1 : ℂ) * K μ 1 := by rw [h1]; ring
    have hneg : 1 / (1 - Complex.normSq μ) < 0 := by
      rw [h1] at hcw1
      simp only [star_one, one_mul] at hcw1
      rw [hKim] at hcw1
      by_contra hcon
      push Not at hcon
      nlinarith
    have hn : 1 - Complex.normSq μ < 0 := by
      by_contra hcon
      push Not at hcon
      have := one_div_nonneg.mpr hcon
      linarith
    rw [hfin 1 (Or.inl rfl) hj, Kform μ v hμ, abs_of_neg hn]
    push_cast
    field_simp
  · have hj : j 1 = (-1 : ℂ) * K μ 1 := by rw [h1]; ring
    have hpos' : 0 < 1 / (1 - Complex.normSq μ) := by
      rw [h1] at hcw1
      simp only [star_one, one_mul, Complex.neg_im] at hcw1
      rw [hKim] at hcw1
      by_contra hcon
      push Not at hcon
      nlinarith
    have hn : 0 < 1 - Complex.normSq μ := by
      by_contra hcon
      push Not at hcon
      have : 1 / (1 - Complex.normSq μ) ≤ 0 := by
        apply div_nonpos_of_nonneg_of_nonpos <;> linarith
      linarith
    rw [hfin (-1) (Or.inr rfl) hj, Kform μ v hμ, abs_of_pos hn]
    push_cast
    field_simp
