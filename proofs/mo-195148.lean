import OMAStatements.S_mo_195148

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Q5 := ℚ_[5]
private abbrev Z5 := ℤ_[5]

private lemma residueAnisotropic :
    ∀ a b : ZMod 5, a ^ 2 - 2 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

private lemma integralNormForm (a b : Z5) (h : a = 1 ∨ b = 1) :
    ‖a ^ 2 - 2 * b ^ 2‖ = 1 := by
  have hReduction : PadicInt.toZMod (a ^ 2 - 2 * b ^ 2) ≠ 0 := by
    intro hZero
    have hResidues := residueAnisotropic (PadicInt.toZMod a) (PadicInt.toZMod b)
      (by simpa only [map_sub, map_pow, map_mul, map_ofNat] using hZero)
    rcases h with ha | hb
    · simpa [ha] using hResidues.1
    · simpa [hb] using hResidues.2
  refine le_antisymm (PadicInt.norm_le_one _) ?_
  by_contra! hNorm
  obtain ⟨r, hr⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hNorm
  apply hReduction
  rw [hr, map_mul, map_natCast]
  exact mul_eq_zero.mpr (Or.inl (by decide))

private lemma normFormScale (a b c : Q5) (hc : c ≠ 0)
    (ha : ‖a‖ ≤ ‖c‖) (hb : ‖b‖ ≤ ‖c‖) (h : c = a ∨ c = b) :
    ‖a ^ 2 - 2 * b ^ 2‖ = ‖c‖ ^ 2 := by
  let A : Z5 := ⟨a / c, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hc)).mpr ha⟩
  let B : Z5 := ⟨b / c, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hc)).mpr hb⟩
  have hOne : A = 1 ∨ B = 1 := by
    rcases h with rfl | rfl
    · left
      apply Subtype.ext
      exact div_self hc
    · right
      apply Subtype.ext
      exact div_self hc
  have hForm : a ^ 2 - 2 * b ^ 2 = c ^ 2 * (↑(A ^ 2 - 2 * B ^ 2 : Z5) : Q5) := by
    push_cast
    change a ^ 2 - 2 * b ^ 2 = c ^ 2 * ((a / c) ^ 2 - 2 * (b / c) ^ 2)
    field_simp
  have hIntegral : ‖(↑(A ^ 2 - 2 * B ^ 2 : Z5) : Q5)‖ = 1 := integralNormForm A B hOne
  rw [hForm, norm_mul, norm_pow, hIntegral, mul_one]

private lemma normFormSquare (a b : Q5) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : Q5, c ≠ 0 ∧ ‖a ^ 2 - 2 * b ^ 2‖ = ‖c‖ ^ 2 := by
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · have hb : b ≠ 0 := by
      intro hb
      rw [hb, norm_zero] at hab
      exact h.elim (fun ha => ha (norm_eq_zero.mp (le_antisymm hab (norm_nonneg _)))) (fun hb' => hb' hb)
    exact ⟨b, hb, normFormScale a b b hb hab le_rfl (Or.inr rfl)⟩
  · have ha : a ≠ 0 := by
      intro ha
      rw [ha, norm_zero] at hba
      exact h.elim (fun ha' => ha' ha) (fun hb => hb (norm_eq_zero.mp (le_antisymm hba (norm_nonneg _))))
    exact ⟨a, ha, normFormScale a b a ha le_rfl hba (Or.inl rfl)⟩

private lemma normFormNeFive (a b : Q5) : a ^ 2 - 2 * b ^ 2 ≠ 5 := by
  intro hEq
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hZero
    norm_num [hZero.1, hZero.2] at hEq
  obtain ⟨c, hc, hNorm⟩ := normFormSquare a b h
  rw [hEq, Padic.norm_eq_zpow_neg_valuation hc] at hNorm
  have hFive : ‖(5 : Q5)‖ = (5 : ℝ) ^ (-1 : ℤ) := by
    simpa [zpow_neg_one] using Padic.norm_p (p := 5)
  rw [hFive, ← zpow_natCast, ← zpow_mul] at hNorm
  have hExponent := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (5 : ℝ) ≠ 1)).mp hNorm
  omega

private lemma squareNeTwo (r : Q5) : r ^ 2 ≠ 2 + 0 * r := by
  intro hr
  obtain ⟨c, hc, hNorm⟩ := normFormSquare r 1 (Or.inr one_ne_zero)
  simp [hr] at hNorm
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)) hNorm.symm

local instance : Fact (∀ r : Q5, r ^ 2 ≠ 2 + 0 * r) := ⟨squareNeTwo⟩

private abbrev E5 := QuadraticAlgebra Q5 2 0
private abbrev M5 := Matrix (Fin 2) (Fin 2) E5

private def σ5 : E5 ≃ₐ[Q5] E5 :=
  { (starRingAut : RingAut E5) with
    commutes' := fun r => by
      change star (algebraMap Q5 E5 r) = algebraMap Q5 E5 r
      ext <;> simp }

private lemma σ5_ne_refl : σ5 ≠ AlgEquiv.refl := by
  intro h
  have hIm := congrArg (fun f : E5 ≃ₐ[Q5] E5 => (f ⟨0, 1⟩).im) h
  change -(1 : Q5) = 1 at hIm
  norm_num at hIm

private lemma adjoint_eq_star (A : M5) : OMA.S_mo_195148.adjoint σ5 A = star A := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195148.main) := by
  intro h
  let A : M5 := !![1, -4; 2, 2]
  have hInvertible : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (by norm_num [A, Matrix.det_fin_two]))
  have hDim : Module.finrank Q5 E5 = 2 := QuadraticAlgebra.finrank_eq_two 2 0
  obtain ⟨U, V, _, hU, _, hV, hEq⟩ := h 5 Q5 E5 hDim σ5 σ5_ne_refl A hInvertible
  rw [adjoint_eq_star] at hU hV
  have hUleft : star U * U = 1 := mul_eq_one_comm.mp hU
  have hAstar : star A = A.transpose := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.star_apply]
  have hAtstar : star A.transpose = A := by rw [← hAstar, star_star]
  have hGram : A.transpose * A = U * (A * A.transpose) * star U := by
    calc
      _ = A.transpose * star A.transpose := by rw [hAtstar]
      _ = (U * A * V) * star (U * A * V) := by rw [hEq]
      _ = U * A * (V * star V) * A.transpose * star U := by
        rw [star_mul, star_mul, hAstar]
        noncomm_ring
      _ = _ := by rw [hV, mul_one, mul_assoc U]
  let W := star U
  have hEigen : (A * A.transpose) * W = W * (A.transpose * A) := by
    calc
      _ = (star U * U) * (A * A.transpose) * W := by rw [hUleft, one_mul]
      _ = W * (U * (A * A.transpose) * star U) := by dsimp [W]; noncomm_ring
      _ = _ := by rw [← hGram]
  have hLeft : A * A.transpose = !![17, -6; -6, 8] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hRight : A.transpose * A = !![5, 0; 0, 20] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hLeft, hRight] at hEigen
  let t := W 0 0
  have hLine : W 1 0 = (2 : E5) * t := by
    have he := congrArg (fun M : M5 => M 0 0) hEigen
    simp [Matrix.mul_apply, Fin.sum_univ_two] at he
    change W 1 0 = 2 * W 0 0
    linear_combination (-1 / 6 : E5) * he
  have hWW : star W * W = 1 := by simpa [W] using hU
  have hNormOne : (5 : E5) * (t * star t) = 1 := by
    have he := congrArg (fun M : M5 => M 0 0) hWW
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hLine, star_mul] at he
    change 5 * (t * star t) = 1
    linear_combination he
  have hNormBase : (5 : Q5) * QuadraticAlgebra.norm t = 1 := by
    apply (algebraMap Q5 E5).injective
    rw [map_mul, QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_one]
    simpa only [map_ofNat] using hNormOne
  have hNormFive : QuadraticAlgebra.norm ((5 : E5) * t) = (5 : Q5) := by
    rw [map_mul]
    have hFive : QuadraticAlgebra.norm (5 : E5) = (25 : Q5) := by
      change QuadraticAlgebra.norm ((5 : ℕ) : E5) = (25 : Q5)
      rw [QuadraticAlgebra.norm_natCast]
      norm_num
    rw [hFive]
    linear_combination 5 * hNormBase
  let z := (5 : E5) * t
  exact normFormNeFive z.re z.im (by simpa [z, QuadraticAlgebra.norm_def, pow_two, mul_assoc] using hNormFive)
