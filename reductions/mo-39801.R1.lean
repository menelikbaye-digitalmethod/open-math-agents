import OMAStatements.S_mo_39801

/-!
The integral ideal-class problem reduces exactly to rational points on the
explicit cubic surface away from the zero common-value divisor. The numerator
matrix clears all four denominators at once. Credit: @RGerhardt-Pressmind.
-/
namespace OMA.R_mo_39801_R1

open OMA.S_mo_39801

theorem cubic_is_im {D : ℤ} (u z : Zsqrtd D) :
    (u*z^3).im = u.im*z.re^3 + 3*u.re*z.re^2*z.im +
      3*D*u.im*z.re*z.im^2 + D*u.re*z.im^3 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul]
  ring

theorem rational_match_iff {D : ℤ} (u v : Zsqrtd D) :
    let f (z : Zsqrtd D) (r s : ℚ) : ℚ :=
      z.im*r^3 + 3*z.re*r^2*s + 3*D*z.im*r*s^2 + D*z.re*s^3
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      f u (A 0 0) (A 0 1) = f v (A 1 0) (A 1 1) ∧ f u (A 0 0) (A 0 1) ≠ 0) ↔
      MatchingCubes u v := by
  intro f
  have scale (z : Zsqrtd D) (r s k : ℚ) : f z (r*k) (s*k) = f z r s * k^3 := by
    dsimp [f]
    ring
  have hcast (w z : Zsqrtd D) : ((w*z^3).im : ℚ) = f w z.re z.im := by
    rw [cubic_is_im]
    dsimp [f]
    push_cast
    ring
  constructor
  · rintro ⟨A,he,hn⟩
    have hd : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
    have hnum (i j : Fin 2) : (A.num i j : ℚ) = A i j * A.den :=
      (div_eq_iff hd).mp (A.num_div_den i j)
    let x : Zsqrtd D := ⟨A.num 0 0,A.num 0 1⟩
    let y : Zsqrtd D := ⟨A.num 1 0,A.num 1 1⟩
    have hx : ((u*x^3).im : ℚ) = f u (A 0 0) (A 0 1) * A.den^3 := by
      rw [hcast]; dsimp only [x]; rw [hnum, hnum, scale]
    have hy : ((v*y^3).im : ℚ) = f v (A 1 0) (A 1 1) * A.den^3 := by
      rw [hcast]; dsimp only [y]; rw [hnum, hnum, scale]
    refine ⟨x,y, ?_, ?_⟩
    · apply Int.cast_injective (α := ℚ)
      rw [hx,hy,he]
    · intro hz
      rw [hz, Int.cast_zero] at hx
      exact (mul_ne_zero hn (pow_ne_zero 3 hd)) hx.symm
  · rintro ⟨x,y,he,hn⟩
    refine ⟨!![(x.re:ℚ), (x.im:ℚ); (y.re:ℚ), (y.im:ℚ)], ?_, ?_⟩
    · change f u x.re x.im = f v y.re y.im
      rw [← hcast u x, ← hcast v y, he]
    · change f u x.re x.im ≠ 0
      rw [← hcast u x]
      exact_mod_cast hn

/-- Neither gradient of a constituent cubic vanishes at a nonzero pair.
Applied to both sides, this verifies the usual smoothness test over any
characteristic-zero field over which D and the quadratic norm stay nonzero. -/
theorem gradient_zero {F : Type*} [Field F] [CharZero F] (D a b r s : F)
    (hD : D ≠ 0) (hn : a^2-D*b^2 ≠ 0)
    (hr : 3*b*r^2 + 6*a*r*s + 3*D*b*s^2 = 0)
    (hs : 3*a*r^2 + 6*D*b*r*s + 3*D*a*s^2 = 0) : r = 0 ∧ s = 0 := by
  have he : (a^2-D*b^2)*(r^2+D*s^2) = 0 := by
    linear_combination a/3*hs - D*b/3*hr
  have hprod : (a^2-D*b^2)*(r*s) = 0 := by
    linear_combination a/6*hr - b/6*hs
  have hq := (mul_eq_zero.mp he).resolve_left hn
  have hp := (mul_eq_zero.mp hprod).resolve_left hn
  rcases mul_eq_zero.mp hp with h | h
  · subst r
    simp [hD] at hq
    exact ⟨rfl,hq⟩
  · subst s
    simp at hq
    exact ⟨hq,rfl⟩

/-- The nonzero common imaginary coefficient in the worked example is 137842. -/
theorem worked_example : MatchingCubes (⟨121,2⟩ : Zsqrtd (-2437)) ⟨173,4⟩ := by
  refine ⟨⟨41,0⟩, ⟨-25,2⟩, ?_, ?_⟩ <;> decide

/-- The diagonal cubic surface has a projective rational point. -/
def H1 : Prop := ∀ (D : ℤ), D < 0 → Squarefree D → D % 4 ≠ 1 →
  ∀ (I J : Ideal (Zsqrtd D)) (u v : Zsqrtd D), u ≠ 0 → v ≠ 0 →
    I^3 = Ideal.span {u} → J^3 = Ideal.span {v} →
    IndependentModThree I J →
    let f (z : Zsqrtd D) (r s : ℚ) : ℚ :=
      z.im*r^3 + 3*z.re*r^2*s + 3*D*z.im*r*s^2 + D*z.re*s^3
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ≠ 0 ∧
      f u (A 0 0) (A 0 1) = f v (A 1 0) (A 1 1)

/-- The binary cubic attached to a nonprincipal ideal of order three has no
rational projective root. -/
def H2 : Prop := ∀ (D : ℤ), D < 0 → Squarefree D → D % 4 ≠ 1 →
  ∀ (I : Ideal (Zsqrtd D)) (u : Zsqrtd D), u ≠ 0 → I^3 = Ideal.span {u} →
    (¬ ∃ t : Zsqrtd D, I = Ideal.span {t}) →
    ∀ x y : ℚ, u.im*x^3 + 3*u.re*x^2*y + 3*D*u.im*x*y^2 + D*u.re*y^3 = 0 →
      x = 0 ∧ y = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_39801.main := by
  intro h k D hD hsf horder I J u v hu hv hI hJ hij
  obtain ⟨A,hA,hmatch⟩ := h D hD hsf horder I J u v hu hv hI hJ hij
  apply (rational_match_iff u v).mp
  refine ⟨A,hmatch,?_⟩
  intro h0
  have hi : ¬ ∃ t : Zsqrtd D, I = Ideal.span {t} := by
    simpa using hij 1 0 (by decide)
  have hj : ¬ ∃ t : Zsqrtd D, J = Ideal.span {t} := by
    simpa using hij 0 1 (by decide)
  obtain ⟨h00,h01⟩ := k D hD hsf horder I u hu hI hi _ _ h0
  obtain ⟨h10,h11⟩ := k D hD hsf horder J v hv hJ hj _ _ (hmatch.symm.trans h0)
  apply hA
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end OMA.R_mo_39801_R1
