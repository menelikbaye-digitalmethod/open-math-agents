import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1

/-!
A direct Cayley transform prescribes the rectangle side ratio:
with w = 1 + r i, take ζ = conjugate(w) / w. Conjugation preserves the norm,
while 1 + ζ = 2 / w and 1 - ζ = r i (1 + ζ).

Original proof and first-solve credit: ahmeterdempmk, PR 15326.
Reduction credit: justusklocke-cloud. This is a shorter proof of its rotation
step only, not a new proof of the smooth rectangular peg theorem.
-/

theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1.H2 := by
  intro r hr
  let w : ℂ := 1 + (r : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [w] at this
  have hp : 1 + star w / w = 2 / w := by
    apply (eq_div_iff hw).2
    simp [add_mul, div_mul_cancel₀ _ hw, w]
    ring
  have hm : 1 - star w / w = (r : ℂ) * Complex.I * (1 + star w / w) := by
    rw [hp, one_sub_div hw, mul_div_assoc']
    congr 1
    simp [w]
    ring
  have hp0 : 1 + star w / w ≠ 0 := by rw [hp]; exact div_ne_zero two_ne_zero hw
  refine ⟨star w / w, ?_, ?_, hp0, ?_⟩
  · rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hw)]
  · rw [hm]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero) hp0
  · rw [hm, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hr.le]

