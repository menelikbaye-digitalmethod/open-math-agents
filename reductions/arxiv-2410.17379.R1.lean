import OMAStatements.S_arxiv_2410_17379

open Matrix OMA.S_arxiv_2410_17379
open scoped Matrix

namespace OMA.R_arxiv_2410_17379_R1

/-- Normalized conference sequences for the finite certificate range. -/
def H1 : Prop := ∀ n : ℕ, 166 ≤ n+1 → n+1 ≤ 300 →
  ∃ (a b : ZMod (n+1) → ℂ) (c : ℝ),
    (∀ j, star (a (-j)) = a j) ∧ a 0 = 0 ∧
    (∀ j, j ≠ 0 → ‖a j‖ = c) ∧ (∀ j, ‖b j‖ = c) ∧
    (Matrix.circulant a).mulVec a +
      (Matrix.circulant (fun j ↦ star (b (-j)))).mulVec b = Pi.single 0 1

/-- Normalized conference sequences in the remaining dimensions. -/
def H2 : Prop := ∀ n : ℕ, (n+1 < 166 ∨ 300 < n+1) →
  ∃ (a b : ZMod (n+1) → ℂ) (c : ℝ),
    (∀ j, star (a (-j)) = a j) ∧ a 0 = 0 ∧
    (∀ j, j ≠ 0 → ‖a j‖ = c) ∧ (∀ j, ‖b j‖ = c) ∧
    (Matrix.circulant a).mulVec a +
      (Matrix.circulant (fun j ↦ star (b (-j)))).mulVec b = Pi.single 0 1

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_17379.main := by
  classical
  let conv {d : ℕ} [NeZero d] (a b : (ZMod d → ℂ)) := (circulant a).mulVec b
  let rev {d : ℕ} [NeZero d] (a : (ZMod d → ℂ)) : (ZMod d → ℂ) := fun j ↦ star (a (-j))
  let impulse (d : ℕ) [NeZero d] : (ZMod d → ℂ) := Pi.single 0 1
  have fourier_conv {d : ℕ} [NeZero d] (a b : (ZMod d → ℂ)) (k : ZMod d) :
      ZMod.dft (conv a b) k = ZMod.dft a k * ZMod.dft b k := by
    classical
    simp only [ZMod.dft_apply, conv, mulVec, dotProduct, circulant_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [show -(i * k) = -((i-x)*k) + -(x*k) by ring, AddChar.map_add_eq_mul]
    ring
  have fourier_rev {d : ℕ} [NeZero d] (a : (ZMod d → ℂ)) (k : ZMod d) :
      ZMod.dft (rev a) k = star (ZMod.dft a k) := by
    classical
    simp only [ZMod.dft_apply, rev, smul_eq_mul, star_sum, star_mul']
    apply Fintype.sum_equiv (Equiv.neg _) _ _
    intro i
    simp only [Equiv.neg_apply, neg_mul, neg_neg, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    congr 1
    exact Circle.coe_inv_eq_conj _
  have fourier_impulse {d : ℕ} [NeZero d] (k : ZMod d) : ZMod.dft (impulse d) k = 1 := by
    classical
    simp [ZMod.dft_apply, impulse, Pi.single_apply]
  have rank_one_factor (r s : ℝ) (b : ℂ) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (h : star b * b = (r : ℂ) * (s : ℂ)) :
      ∃ x y : ℂ, star x * x = r ∧ star y * y = s ∧ star x * y = b := by
    have sqrt_cast {t : ℝ} (ht : 0 ≤ t) :
        (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = t := by
      exact_mod_cast Real.mul_self_sqrt ht
    by_cases hz : r = 0
    · subst r
      have hb : b = 0 := by
        rcases mul_eq_zero.mp (by simpa using h : star b * b = 0) with hb | hb
        · simpa using hb
        · exact hb
      refine ⟨0, Real.sqrt s, ?_, ?_, ?_⟩ <;> simp [sqrt_cast hs, hb]
    · have hne : (Real.sqrt r : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne hr (Ne.symm hz))).ne'
      refine ⟨Real.sqrt r, b / (Real.sqrt r : ℂ), ?_, ?_, ?_⟩
      · simpa using sqrt_cast hr
      · rw [star_div₀, RCLike.star_def]
        simp only [Complex.conj_ofReal, div_mul_div_comm]
        apply (div_eq_iff (mul_ne_zero hne hne)).2
        rw [sqrt_cast hr, mul_comm (s : ℂ)]
        exact h
      · simp only [RCLike.star_def, Complex.conj_ofReal]; field_simp
  have fourier_factor {d : ℕ} [NeZero d] (a b : (ZMod d → ℂ)) (ha : rev a = a)
      (hab : conv a a + conv (rev b) b = impulse d) :
      ∃ x y : (ZMod d → ℂ), conv (rev x) x = impulse d + a ∧
        conv (rev y) y = impulse d - a ∧ conv (rev x) y = b := by
    classical
    have localFactor (k : ZMod d) :
        ∃ x y : ℂ, star x * x = 1 + ZMod.dft a k ∧
          star y * y = 1 - ZMod.dft a k ∧ star x * y = ZMod.dft b k := by
      have hreal : star (ZMod.dft a k) = ZMod.dft a k := by rw [← fourier_rev, ha]
      have hf := congrFun (congrArg (fun f : (ZMod d → ℂ) ↦ ZMod.dft f) hab) k
      simp only [map_add, Pi.add_apply, fourier_conv, fourier_rev, fourier_impulse] at hf
      let r := (ZMod.dft a k).re
      have hr : (r : ℂ) = ZMod.dft a k := by
        apply Complex.ext
        · rfl
        · have hi := congrArg Complex.im hreal
          simp [RCLike.star_def] at hi
          simp only [Complex.ofReal_im]; linarith
      have hsum : r*r + ‖ZMod.dft b k‖^2 = 1 := by
        rw [← hr, RCLike.star_def, Complex.conj_mul'] at hf
        exact_mod_cast hf
      have hc : star (ZMod.dft b k) * ZMod.dft b k = ((1+r : ℝ) : ℂ) * ((1-r : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul']
        norm_cast
        nlinarith
      have h₁ : 0 ≤ 1+r := by nlinarith [sq_nonneg (r+1), sq_nonneg ‖ZMod.dft b k‖]
      have h₂ : 0 ≤ 1-r := by nlinarith [sq_nonneg (r-1), sq_nonneg ‖ZMod.dft b k‖]
      simpa [← hr] using rank_one_factor (1+r) (1-r) (ZMod.dft b k) h₁ h₂ hc
    choose u v hu hv huv using localFactor
    refine ⟨ZMod.dft.symm u, ZMod.dft.symm v, ?_, ?_, ?_⟩
    all_goals
      apply ZMod.dft.injective
      funext k
      simp only [fourier_conv, fourier_rev, LinearEquiv.apply_symm_apply, map_add,
        map_sub, Pi.add_apply, Pi.sub_apply, fourier_impulse]
    · exact hu k
    · exact hv k
    · exact huv k
  have from_correlations (n : ℕ) (a b : (ZMod (n+1) → ℂ)) (c : ℝ) (ha : rev a = a)
      (h0 : a 0 = 0) (hA : ∀ j, j ≠ 0 → ‖a j‖ = c) (hB : ∀ j, ‖b j‖ = c)
      (hab : conv a a + conv (rev b) b = impulse (n+1)) :
      ∃ v : Fin 2 → Fin (n+1) → ℂ, IsETF (twoCirc v) := by
    classical
    obtain ⟨x, y, hx, hy, hb⟩ := fourier_factor a b ha hab
    let X := circulant x
    let Y := circulant y
    have gram {u v : (ZMod (n+1) → ℂ)} : (circulant u)ᴴ * circulant v = circulant (conv (rev u) v) := by
      rw [conjTranspose_circulant, circulant_mul]
      rfl
    have xx : Xᴴ * X = 1 + circulant a := by
      change (circulant x)ᴴ * circulant x = _
      rw [gram, hx, circulant_add]
      simp [impulse]
    have yy : Yᴴ * Y = 1 - circulant a := by
      change (circulant y)ᴴ * circulant y = _
      rw [gram, hy, circulant_sub]
      simp [impulse]
    have xy : Xᴴ * Y = circulant b := by
      change (circulant x)ᴴ * circulant y = _
      rw [gram, hb]
    have yx : Yᴴ * X = (circulant b)ᴴ := by
      rw [← xy, conjTranspose_mul, conjTranspose_conjTranspose]
    let v : Fin 2 → Fin (n+1) → ℂ := ![x, y]
    have v0 : ∀ i j : Fin (n+1), twoCirc v i (0,j) = X i j := fun _ _ ↦ rfl
    have v1 : ∀ i j : Fin (n+1), twoCirc v i (1,j) = Y i j := fun _ _ ↦ rfl
    have norm_column {M : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ} (j : ZMod (n+1))
        (hj : (Mᴴ * M) j j = 1) : ∑ i, ‖M i j‖^2 = 1 := by
      have h : (↑(∑ i, ‖M i j‖^2 : ℝ) : ℂ) = 1 := by
        push_cast
        simpa only [mul_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] using hj
      exact_mod_cast h
    have diagX (j : ZMod (n+1)) : ∑ i, ‖X i j‖^2 = 1 := by
      apply norm_column
      rw [xx]
      simp [Matrix.add_apply, h0]
    have diagY (j : ZMod (n+1)) : ∑ i, ‖Y i j‖^2 = 1 := by
      apply norm_column
      rw [yy]
      simp [Matrix.sub_apply, h0]
    have offX (j l : ZMod (n+1)) (hne : j ≠ l) : ‖(Xᴴ * X) j l‖ = c := by
      rw [xx]
      simpa [Matrix.add_apply, Matrix.one_apply, hne] using hA (j-l) (sub_ne_zero.mpr hne)
    have offY (j l : ZMod (n+1)) (hne : j ≠ l) : ‖(Yᴴ * Y) j l‖ = c := by
      rw [yy]
      simpa [Matrix.sub_apply, Matrix.one_apply, hne] using hA (j-l) (sub_ne_zero.mpr hne)
    have crossX (j l : ZMod (n+1)) : ‖(Xᴴ * Y) j l‖ = c := by rw [xy]; exact hB _
    have crossY (j l : ZMod (n+1)) : ‖(Yᴴ * X) j l‖ = c := by
      rw [yx, Matrix.conjTranspose_apply]
      simpa using hB (l-j)
    refine ⟨v, ?_, ⟨c, ?_⟩, ⟨(2 : ℂ), ?_⟩⟩
    · rintro ⟨i,j⟩
      fin_cases i
      · exact diagX j
      · exact diagY j
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      fin_cases i <;> fin_cases k
      · have hne : j ≠ l := by rintro rfl; exact h rfl
        exact offX j l hne
      · exact crossX j l
      · exact crossY j l
      · have hne : j ≠ l := by rintro rfl; exact h rfl
        exact offY j l hne
    · have normal (u : (ZMod (n+1) → ℂ)) : circulant u * (circulant u)ᴴ = (circulant u)ᴴ * circulant u := by
        rw [conjTranspose_circulant, circulant_mul_comm]
      have ht : X * Xᴴ + Y * Yᴴ = 2 • (1 : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) := by
        change circulant x * _ + circulant y * _ = _
        rw [normal, normal]
        change Xᴴ * X + Yᴴ * Y = _
        rw [xx, yy, two_smul]
        abel
      have entry (i j : ZMod (n+1)) :
          (∑ k, X i k * star (X j k)) + (∑ k, Y i k * star (Y j k)) =
          (1 : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) i j + (1 : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) i j := by
        have he := congrArg (fun M : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ ↦ M i j) ht
        simpa only [two_smul, Matrix.add_apply, mul_apply, conjTranspose_apply] using he
      ext i j
      simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        v0, v1, Matrix.smul_apply, smul_eq_mul, two_mul]
      exact entry i j

  intro small outside d hd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  by_cases h : 166 ≤ n+1 ∧ n+1 ≤ 300
  · obtain ⟨a,b,c,hs,h0,hA,hB,hab⟩ := small n h.1 h.2
    exact from_correlations n a b c (funext hs) h0 hA hB hab
  · obtain ⟨a,b,c,hs,h0,hA,hB,hab⟩ := outside n (by omega)
    exact from_correlations n a b c (funext hs) h0 hA hB hab

end OMA.R_arxiv_2410_17379_R1
