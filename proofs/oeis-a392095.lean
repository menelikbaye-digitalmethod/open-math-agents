import OMAStatements.S_oeis_a392095

/-!
Proof for A392095, by the kernel method in one variable. Let P be the g.f. of the statement and
Cp = (P - 1)/X. Rows are read as ordinary generating functions, and Lp f = (f - f(0))/X + f * Cp
is the row operator with column zero replaced by the coefficients of Cp. Let Psi f be the series
with coefficient 0 at x^0 and the constant term of Lp^(m-1) f at x^m, and u = X/P. Then
D f = Psi f (u) - X f satisfies D f = u * D (Lp f), using X * Cp = P - 1 and u * P = X, so D f
is divisible by every power of X and vanishes. For f = 1/(1-X) this gives
Psi f (u) = X/(1-X) = (P - 1)(u) by the functional equation, and composition with u is injective,
so the constant term of Lp^n f is the coefficient of x^(n+1) in P. The array with column zero
replaced by these coefficients therefore satisfies the defining recurrence of A, and equals A by
induction on (n + k, n).
-/

namespace OMA.S_oeis_a392095

open PowerSeries

theorem cc_subst {u : ℚ⟦X⟧} (h : constantCoeff u = 0) (f : ℚ⟦X⟧) :
    constantCoeff (f.subst u : ℚ⟦X⟧) = constantCoeff f := by
  have hs : HasSubst u := HasSubst.of_constantCoeff_zero' h
  conv_lhs => rw [eq_shift_mul_X_add_const f]
  rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
  rw [map_add, map_mul, h, mul_zero, zero_add]
  rfl

theorem subst_C' (u : ℚ⟦X⟧) (r : ℚ) : ((C r : ℚ⟦X⟧).subst u : ℚ⟦X⟧) = C r := by
  rw [subst_C]; rfl

theorem subst_one' {u : ℚ⟦X⟧} (h : constantCoeff u = 0) : ((1 : ℚ⟦X⟧).subst u : ℚ⟦X⟧) = 1 := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' h), map_one]

/-- Composition with u = X * w, w a unit, has trivial kernel. -/
theorem subst_inj {w : ℚ⟦X⟧} (hw : constantCoeff w ≠ 0) :
    ∀ g : ℚ⟦X⟧, (g.subst (X * w) : ℚ⟦X⟧) = 0 → g = 0 := by
  let u : ℚ⟦X⟧ := X * w
  have h0 : constantCoeff u = 0 := by simp [u]
  have h1 : IsUnit (coeff 1 u) := by
    simpa [u, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] using
      (isUnit_iff_ne_zero.mpr hw)
  let v := u.substInvOfIsUnit h1
  have hv : HasSubst v := HasSubst.substInvOfIsUnit u h1
  intro g hg
  have he := congrArg (fun f : ℚ⟦X⟧ => f.subst v) hg
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h0) hv,
    subst_substInvOfIsUnit_right u h0 h1] at he
  simpa [← coe_substAlgHom hv, ← map_algebraMap_eq_subst_X] using he

section
variable (P : ℚ⟦X⟧)

/-- The conjectured column, shifted: Cp = (P - 1) / X. -/
noncomputable def Cp : ℚ⟦X⟧ := mk fun m => coeff (m + 1) P

/-- The row operator: shift down plus multiplication by Cp. -/
noncomputable def Lp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := mk (fun k => coeff (k + 1) f) + f * Cp P

/-- The generating series of column zero of the iterated rows. -/
noncomputable def Ψ (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun m => if m = 0 then 0 else constantCoeff ((Lp P)^[m - 1] f)

theorem X_mul_Cp (hP : constantCoeff P = 1) : X * Cp P = P - 1 := by
  simpa [Cp, hP] using (sub_const_eq_X_mul_shift P).symm

theorem X_mul_Lp (f : ℚ⟦X⟧) : X * Lp P f = f - C (constantCoeff f) + X * Cp P * f := by
  have := eq_X_mul_shift_add_const f
  rw [Lp, mul_add]
  linear_combination (-1 : ℚ⟦X⟧) * this

theorem Ψ_eq (f : ℚ⟦X⟧) : Ψ P f = X * C (constantCoeff f) + X * Ψ P (Lp P f) := by
  ext m
  rcases m with _ | m
  · simp [Ψ]
  · rw [map_add, coeff_succ_X_mul, coeff_succ_X_mul]
    rcases m with _ | m
    · simp [Ψ]
    · simp [Ψ, Function.iterate_succ_apply]
end

theorem F0_eq : (mk fun _ => (1 : ℚ)) = (1 - X : ℚ⟦X⟧)⁻¹ := by
  exact (eq_inv_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)

theorem col (P : ℚ⟦X⟧) (hP : constantCoeff P = 1)
    (hfun : P.subst (PowerSeries.X * P⁻¹) = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹) (n : ℕ) :
    constantCoeff ((Lp P)^[n] (mk fun _ => (1 : ℚ))) = coeff (n + 1) P := by
  have hw : constantCoeff P⁻¹ ≠ 0 := by simp [hP]
  have h0 : constantCoeff (X * P⁻¹) = 0 := by simp
  have hs : HasSubst (X * P⁻¹) := HasSubst.of_constantCoeff_zero' h0
  set u : ℚ⟦X⟧ := X * P⁻¹ with hu
  have huP : u * P = X := by
    rw [hu, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hP]), mul_one]
  set D : ℚ⟦X⟧ → ℚ⟦X⟧ := fun f => ((Ψ P f).subst u : ℚ⟦X⟧) - X * f with hD
  have hrec : ∀ f, D f = u * D (Lp P f) := by
    intro f
    simp only [hD]
    conv_lhs => rw [Ψ_eq P f]
    rw [subst_add hs, subst_mul hs, subst_mul hs, subst_X hs, subst_C']
    have h1 := X_mul_Lp P f
    have h2 := X_mul_Cp P hP
    linear_combination u * h1 + (f * u) * h2 + f * huP
  have hdvd : ∀ m f, X ^ m ∣ D f := by
    intro m
    induction m with
    | zero => intro f; exact one_dvd _
    | succ m ih =>
      intro f
      rw [hrec f, hu, pow_succ', mul_assoc]
      exact mul_dvd_mul_left X (Dvd.dvd.mul_left (ih _) _)
  have hzero : ∀ f, D f = 0 := by
    intro f; ext m; rw [map_zero]
    exact X_pow_dvd_iff.mp (hdvd (m + 1) f) m (Nat.lt_succ_self m)
  have hΨ : Ψ P (mk fun _ => (1 : ℚ)) = P - 1 := by
    have e1 := hzero (mk fun _ => (1 : ℚ))
    simp only [hD] at e1
    apply sub_eq_zero.mp
    apply subst_inj hw
    rw [← hu, subst_sub hs, subst_sub hs, hfun, subst_one' h0]
    have hX : X * (mk fun _ => (1 : ℚ)) = (1 - X : ℚ⟦X⟧)⁻¹ - 1 := by
      rw [← F0_eq]; ext m; rcases m with _ | m
      · simp
      · rw [coeff_succ_X_mul, map_sub]; simp [coeff_one]
    linear_combination e1 + hX
  have := congrArg (coeff (n + 1)) hΨ
  simpa [Ψ, coeff_one] using this

theorem conjecture :
    ∀ P : PowerSeries ℚ, PowerSeries.constantCoeff P = 1 →
      P.subst (PowerSeries.X * P⁻¹) = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ →
      ∀ n : ℕ, (A n 0 : ℚ) = PowerSeries.coeff (n + 1) P := by
  intro P hP hfun
  set F0 : ℚ⟦X⟧ := mk fun _ => (1 : ℚ) with hF0
  have hc := col P hP hfun
  have key : ∀ s, ∀ n k, n + k ≤ s → (A n k : ℚ) = coeff k ((Lp P)^[n] F0) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro n
      induction n with
      | zero => intro k _; simp [A, hF0]
      | succ n ihn =>
        intro k hk
        rw [A, Function.iterate_succ_apply', Lp, map_add, coeff_mk, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i ((Lp P)^[n] F0) * coeff j (Cp P))]
        push_cast
        rw [ihn (k + 1) (by omega), Fin.sum_univ_eq_sum_range
          (fun j => (A n j : ℚ) * (A (k - j) 0 : ℚ)) (k + 1)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ihn j (by omega), ihs (k - j) (by omega) (k - j) 0 (by omega), Cp, coeff_mk,
          coeff_zero_eq_constantCoeff_apply, hc]
  intro n
  rw [key n n 0 (by omega), coeff_zero_eq_constantCoeff_apply, hc]

end OMA.S_oeis_a392095

theorem OMA.solution : type_of% @OMA.S_oeis_a392095.main :=
  OMA.S_oeis_a392095.conjecture
