import OMAStatements.S_arxiv_2603_24256
import Mathlib

open Complex
open scoped BigOperators Real

lemma P26_G1 (z : ℂ) (hz : Complex.sin (π * z) ≠ 0) :
    Gamma (z + 1) * Gamma (-z + 1) = π * z / Complex.sin (π * z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [Gamma_add_one z hz0, show -z + 1 = 1 - z by ring, mul_assoc, Gamma_mul_Gamma_one_sub]
  ring

lemma P26_G2 (z : ℂ) (hz : Complex.sin (π * z) ≠ 0) :
    Gamma z * Gamma (-z) = -π / (z * Complex.sin (π * z)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 : Gamma (1 - z) = -z * Gamma (-z) := by
    rw [show 1 - z = -z + 1 by ring, Gamma_add_one (-z) (neg_ne_zero.2 hz0)]
  have h2 := Gamma_mul_Gamma_one_sub z
  rw [h1] at h2
  have h3 : Gamma z * (-z * Gamma (-z)) * Complex.sin (π * z) = π := by
    rw [h2]; field_simp
  rw [eq_div_iff (mul_ne_zero hz0 hz)]
  linear_combination -h3

lemma P26_shift (u : ℂ) (n : ℤ) : Complex.sin (u + n * π) = (-1 : ℂ) ^ n * Complex.sin u := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show u + ((2 * k : ℤ) : ℂ) * π = u + (k : ℂ) * (2 * π) by push_cast; ring,
      Complex.sin_add_int_mul_two_pi, (even_two_mul k).neg_one_zpow, one_mul]
  · rw [show u + ((2 * k + 1 : ℤ) : ℂ) * π = (u + π) + (k : ℂ) * (2 * π) by push_cast; ring,
      Complex.sin_add_int_mul_two_pi, Complex.sin_add_pi, (odd_two_mul_add_one k).neg_one_zpow]
    ring

lemma P26_sgn (u : ℂ) (k : ℤ) : Complex.sin ((-1 : ℂ) ^ k * u) = (-1 : ℂ) ^ k * Complex.sin u := by
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow, one_mul, one_mul]
  · rw [hk.neg_one_zpow, neg_one_mul, neg_one_mul, Complex.sin_neg]

lemma P26_S (m : ℕ) (e x y : ℂ) (k fz : ℤ) (he : e ≠ 0) (h : x = (-1 : ℂ) ^ k * y + (fz : ℂ) * e) :
    Complex.sin (π * ((m : ℂ) / e * x)) =
      (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m : ℤ) * fz) * Complex.sin (π * ((m : ℂ) / e * y)) := by
  have : π * ((m : ℂ) / e * x) = (-1 : ℂ) ^ k * (π * ((m : ℂ) / e * y)) + (((m : ℤ) * fz : ℤ) : ℂ) * π := by
    rw [h]; push_cast; field_simp
  rw [this, P26_shift, P26_sgn]; ring

lemma P26_factor (t a b c d : ℂ) (ha : Complex.sin (π * (t * a)) ≠ 0)
    (hb : Complex.sin (π * (t * b)) ≠ 0) (hc : Complex.sin (π * (t * c)) ≠ 0)
    (hd : Complex.sin (π * (t * d)) ≠ 0) :
    t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1))) =
      Complex.sin (π * (t * a)) * Complex.sin (π * (t * b)) /
        (a * b * c * d * Complex.sin (π * (t * c)) * Complex.sin (π * (t * d))) := by
  have nz : ∀ z, Complex.sin (π * z) ≠ 0 → z ≠ 0 := fun z hz h => by rw [h] at hz; simp at hz
  have hta := nz _ ha; have htb := nz _ hb; have htc := nz _ hc; have htd := nz _ hd
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [P26_G2 _ hc, P26_G2 _ hd, P26_G1 _ ha, P26_G1 _ hb]
  have ht : t ≠ 0 := left_ne_zero_of_mul hta
  have ha0 : a ≠ 0 := right_ne_zero_of_mul hta
  have hb0 : b ≠ 0 := right_ne_zero_of_mul htb
  have hc0 : c ≠ 0 := right_ne_zero_of_mul htc
  have hd0 : d ≠ 0 := right_ne_zero_of_mul htd
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  intro n parts e a b c d p q f g hpos he hcase hsin
  have hF : ∀ i, (let t := (parts i : ℂ) / e
      t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1)))) =
      (-1 : ℂ) ^ (p + q) * ((-1 : ℂ) ^ (f + g)) ^ (parts i) * (a * b * c * d)⁻¹ := by
    intro i
    simp only
    have hs : ∀ x, x ∈ ({a, b, c, d} : Set ℂ) → Complex.sin (π * ((parts i : ℂ) / e * x)) ≠ 0 :=
      fun x hx => hsin i x hx
    have sa := hs a (by simp); have sb := hs b (by simp)
    have sc := hs c (by simp); have sd := hs d (by simp)
    rw [P26_factor _ a b c d sa sb sc sd]
    have hpow : ∀ z : ℤ, (-1 : ℂ) ^ (((parts i : ℕ) : ℤ) * z) = ((-1 : ℂ) ^ z) ^ (parts i) := by
      intro z; rw [mul_comm, zpow_mul, zpow_natCast]
    have e1 : ((-1 : ℂ) ^ (f + g)) ^ (parts i) =
        (-1 : ℂ) ^ (((parts i : ℕ) : ℤ) * f) * (-1 : ℂ) ^ (((parts i : ℕ) : ℤ) * g) := by
      rw [hpow, hpow, ← mul_pow, ← zpow_add₀ (by norm_num)]
    rw [e1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have nz : ∀ x : ℂ, Complex.sin (π * ((parts i : ℂ) / e * x)) ≠ 0 → x ≠ 0 :=
      fun x hx h0 => by rw [h0] at hx; simp at hx
    have ha0 := nz a sa; have hb0 := nz b sb; have hc0 := nz c sc; have hd0 := nz d sd
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [P26_S _ e a c p f he h1, P26_S _ e b d q g he h2]
      generalize Complex.sin (π * ((parts i : ℂ) / e * c)) = Sc at sc ⊢
      generalize Complex.sin (π * ((parts i : ℂ) / e * d)) = Sd at sd ⊢
      field_simp
    · rw [P26_S _ e a d p f he h1, P26_S _ e b c q g he h2]
      generalize Complex.sin (π * ((parts i : ℂ) / e * c)) = Sc at sc ⊢
      generalize Complex.sin (π * ((parts i : ℂ) / e * d)) = Sd at sd ⊢
      field_simp
  have hR : (-1:ℂ) ^ ((p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ))) =
      ((-1 : ℂ) ^ (p + q)) ^ n * ((-1 : ℂ) ^ (f + g)) ^ (∑ i, parts i) := by
    rw [zpow_add₀ (by norm_num), zpow_mul, zpow_mul, zpow_natCast,
      show (∑ i, (parts i : ℤ)) = ((∑ i, parts i : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  have hR2 : (a * b * c * d) ^ (-(n : ℤ)) = ((a * b * c * d)⁻¹) ^ n := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hR, hR2]
  simp only [OMA.S_arxiv_2603_24256.edgeFactor]
  rw [Finset.prod_congr rfl (fun i _ => hF i), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.prod_pow_eq_pow_sum, Finset.card_univ,
    Fintype.card_fin]
  ring
