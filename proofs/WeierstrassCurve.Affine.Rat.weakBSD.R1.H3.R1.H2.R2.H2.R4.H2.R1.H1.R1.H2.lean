import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1
-- Credit: @MatEE404

namespace OMA.GaussNormSum

-- The Gaussian integers of norm n, as a finite set cut out of a box.
noncomputable def box (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter (fun z => z.norm = (n : ℤ))

theorem norm_eq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  rw [Zsqrtd.norm_def]; ring

theorem mem_box {n : ℕ} {z : GaussianInt} : z ∈ box n ↔ z.norm = (n : ℤ) := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(z.re, z.im), ?_, rfl⟩, h⟩
    rw [norm_eq] at h
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have h1 : -(n : ℤ) ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1)]
    have h2 : z.re ≤ (n : ℤ) := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
    have h3 : -(n : ℤ) ≤ z.im := by nlinarith [sq_nonneg z.re, sq_nonneg (z.im + 1)]
    have h4 : z.im ≤ (n : ℤ) := by nlinarith [sq_nonneg z.re, sq_nonneg (z.im - 1)]
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩

theorem card_box_one : (box 1).card = 4 := by decide

theorem tsum_eq (f : GaussianInt → ℂ) (n : ℕ) :
    (∑' z : GaussianInt, if z.norm = (n : ℤ) then f z else 0) = ∑ z ∈ box n, f z := by
  rw [tsum_eq_sum (s := box n)]
  · exact Finset.sum_congr rfl (fun z hz => if_pos (mem_box.mp hz))
  · intro z hz
    exact if_neg (fun h => hz (mem_box.mpr h))

theorem norm_natCast (a : ℕ) : ((a : ℤ) : GaussianInt).norm = (a : ℤ) * a :=
  Zsqrtd.norm_intCast _

theorem dvd_of_norm {x : GaussianInt} {a : ℤ} (h : x.norm = a) : x ∣ (a : GaussianInt) :=
  ⟨star x, by rw [← h, Zsqrtd.norm_eq_mul_conj]⟩

theorem mul_star_of_norm_one {u : GaussianInt} (h : u.norm = 1) : u * star u = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, h]; rfl

-- Every Gaussian integer whose norm is a product of coprime positive integers splits accordingly.
theorem exists_split (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (hAB : IsCoprime (A : ℤ) (B : ℤ))
    (z : GaussianInt) (hz : z.norm = ((A * B : ℕ) : ℤ)) :
    ∃ x y : GaussianInt, x.norm = (A : ℤ) ∧ y.norm = (B : ℤ) ∧ x * y = z := by
  have hdvd : z ∣ ((A : ℤ) : GaussianInt) * ((B : ℤ) : GaussianInt) := by
    have := dvd_of_norm hz
    simpa [Nat.cast_mul] using this
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  refine ⟨x, y, ?_, ?_, rfl⟩ <;> rw [Zsqrtd.norm_mul] at hz <;> push_cast at hz
  all_goals
    have hxA : x.norm ∣ (A : ℤ) * A := by
      obtain ⟨w, hw⟩ := hx
      exact ⟨w.norm, by rw [← Zsqrtd.norm_mul, ← hw, norm_natCast]⟩
    have hyB : y.norm ∣ (B : ℤ) * B := by
      obtain ⟨w, hw⟩ := hy
      exact ⟨w.norm, by rw [← Zsqrtd.norm_mul, ← hw, norm_natCast]⟩
    have hxcop : IsCoprime x.norm (B : ℤ) :=
      IsCoprime.of_isCoprime_of_dvd_left (IsCoprime.mul_left hAB hAB) hxA
    have hycop : IsCoprime y.norm (A : ℤ) :=
      IsCoprime.of_isCoprime_of_dvd_left (IsCoprime.mul_left hAB.symm hAB.symm) hyB
    have hx1 : x.norm ∣ (A : ℤ) :=
      hxcop.dvd_of_dvd_mul_right ⟨y.norm, by rw [← hz]⟩
    have hy1 : y.norm ∣ (B : ℤ) :=
      hycop.dvd_of_dvd_mul_left ⟨x.norm, by rw [← hz]; ring⟩
    have hAp : (0 : ℤ) < A := by exact_mod_cast hA
    have hBp : (0 : ℤ) < B := by exact_mod_cast hB
    have hxle := Int.le_of_dvd hAp hx1
    have hyle := Int.le_of_dvd hBp hy1
    have hx0 := GaussianInt.norm_nonneg x
    have hy0 := GaussianInt.norm_nonneg y
  · nlinarith
  · nlinarith

section Psi

variable (ψ : GaussianInt → ℂ) (hmul : ∀ x y, ψ (x * y) = ψ x * ψ y)
  (hunit : ∀ u : GaussianInt, u.norm = 1 → ψ u = 1)

include hunit in
theorem sum_box_one : ∑ z ∈ box 1, ψ z = 4 := by
  rw [Finset.sum_congr rfl (fun z hz => hunit z (by simpa using mem_box.mp hz)),
    Finset.sum_const, card_box_one]
  norm_num

-- The fiber of the multiplication map over x0 * y0 is a torsor under the norm-one units.
theorem fiber_eq (A B : ℕ) (hA : 0 < A) (hAB : IsCoprime (A : ℤ) (B : ℤ))
    (x0 y0 : GaussianInt) (hx0 : x0.norm = (A : ℤ)) (hy0 : y0.norm = (B : ℤ)) :
    (box A ×ˢ box B).filter (fun p => p.1 * p.2 = x0 * y0) =
      (box 1).image (fun u => (u * x0, star u * y0)) := by
  have hx0ne : x0 ≠ 0 := by
    intro h
    rw [h, Zsqrtd.norm_zero] at hx0
    omega
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_box, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    have hcop : IsCoprime x0 y := by
      have hc : IsCoprime ((A : ℤ) : GaussianInt) ((B : ℤ) : GaussianInt) :=
        hAB.map (Int.castRingHom GaussianInt)
      exact IsCoprime.of_isCoprime_of_dvd_right
        (IsCoprime.of_isCoprime_of_dvd_left hc (dvd_of_norm hx0)) (dvd_of_norm hy)
    obtain ⟨u, hu⟩ := hcop.dvd_of_dvd_mul_right ⟨y0, hxy⟩
    have hnu : u.norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hx, hx0] at this
      have hAp : (A : ℤ) ≠ 0 := by exact_mod_cast hA.ne'
      have : (A : ℤ) * (u.norm - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hAp
      · linarith
    refine ⟨u, by simpa using hnu, ?_, ?_⟩
    · rw [hu, mul_comm]
    · have h2 : x0 * (u * y) = x0 * y0 := by rw [← mul_assoc, ← hu, hxy]
      have h3 : u * y = y0 := mul_left_cancel₀ hx0ne h2
      rw [← h3, ← mul_assoc, mul_comm (star u) u, mul_star_of_norm_one hnu, one_mul]
  · rintro ⟨u, hu, rfl, rfl⟩
    have hnu : u.norm = 1 := by simpa using hu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Zsqrtd.norm_mul, hnu, hx0, one_mul]
    · rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnu, hy0, one_mul]
    · have := mul_star_of_norm_one hnu
      calc u * x0 * (star u * y0) = (u * star u) * (x0 * y0) := by ring
        _ = x0 * y0 := by rw [this, one_mul]

theorem fiber_card (A B : ℕ) (hA : 0 < A) (hAB : IsCoprime (A : ℤ) (B : ℤ))
    (x0 y0 : GaussianInt) (hx0 : x0.norm = (A : ℤ)) (hy0 : y0.norm = (B : ℤ)) :
    ((box A ×ˢ box B).filter (fun p => p.1 * p.2 = x0 * y0)).card = 4 := by
  have hx0ne : x0 ≠ 0 := by
    intro h
    rw [h, Zsqrtd.norm_zero] at hx0
    omega
  rw [fiber_eq A B hA hAB x0 y0 hx0 hy0, Finset.card_image_of_injective, card_box_one]
  intro u v huv
  simp only [Prod.mk.injEq] at huv
  exact mul_right_cancel₀ hx0ne huv.1

include hmul in
theorem sum_mul_sum (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (hAB : IsCoprime (A : ℤ) (B : ℤ)) :
    (∑ z ∈ box A, ψ z) * (∑ z ∈ box B, ψ z) = 4 * ∑ z ∈ box (A * B), ψ z := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product' (box A) (box B) (fun x y => ψ x * ψ y)]
  have hmaps : ∀ p ∈ box A ×ˢ box B, (fun p : GaussianInt × GaussianInt => p.1 * p.2) p ∈
      box (A * B) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [mem_box] at h1 h2 ⊢
    rw [Zsqrtd.norm_mul, h1, h2]
    push_cast
    ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  obtain ⟨x0, y0, hx0, hy0, rfl⟩ := exists_split A B hA hB hAB z (mem_box.mp hz)
  rw [Finset.sum_congr rfl (g := fun _ => ψ (x0 * y0)), Finset.sum_const,
    fiber_card A B hA hAB x0 y0 hx0 hy0]
  · simp
  · intro p hp
    rw [← hmul, (Finset.mem_filter.mp hp).2]

end Psi

end OMA.GaussNormSum

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1.H2 := by
  intro m _ _ χ q hu b
  let ψ : GaussianInt → ℂ := fun z => χ (q z) * GaussianInt.toComplex z
  have hmul : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro x y
    simp only [ψ, map_mul]
    ring
  have hunit : ∀ u : GaussianInt, u.norm = 1 → ψ u = 1 := by
    intro u hn
    have hu' : IsUnit u := Zsqrtd.norm_eq_one_iff.mp (by rw [hn]; rfl)
    exact hu hu'.unit
  have hb : ∀ n : ℕ, b n = (∑ z ∈ OMA.GaussNormSum.box n, ψ z) / 4 := by
    intro n
    exact congrArg (· / 4) (OMA.GaussNormSum.tsum_eq ψ n)
  refine ⟨?_, ?_⟩
  · rw [hb, OMA.GaussNormSum.sum_box_one ψ hunit]
    norm_num
  · intro a c hac
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hc : c = 1 := Nat.coprime_zero_left _ |>.mp hac
      subst hc
      rw [hb 1, OMA.GaussNormSum.sum_box_one ψ hunit]
      norm_num
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      have ha1 : a = 1 := Nat.coprime_zero_right _ |>.mp hac
      subst ha1
      rw [hb 1, OMA.GaussNormSum.sum_box_one ψ hunit]
      norm_num
    have hcop : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hac
    rw [hb, hb a, hb c, div_mul_div_comm,
      OMA.GaussNormSum.sum_mul_sum ψ hmul a c ha hc hcop]
    ring
