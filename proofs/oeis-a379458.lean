import OMAStatements.S_oeis_a379458

/-!
Proof for A379458. Read row n of the array as the exponential generating function
F n = sum of T n k * t^k / k!. The defining recurrence says F (n + 1) is the derivative of
phi * F n with phi = (1+t)/(1-t), and F 0 = exp. Differentiating the reversion identity gives
E' = phi(E). For the vector field V g = phi * g' the chain rule gives
n! * [x^n] g(E(x)) = (V^n g)(0). Since phi * F n = V^n (phi * exp), column zero is
n! * [x^n] (phi(E) * exp(E)) = n! * [x^n] (exp(E))', which is (n+1)! * [x^(n+1)] exp(E).
-/

namespace OMA.S_oeis_a379458

open PowerSeries

theorem cc_subst {E : ℚ⟦X⟧} (h : constantCoeff E = 0) (f : ℚ⟦X⟧) :
    constantCoeff (f.subst E : ℚ⟦X⟧) = constantCoeff f := by
  have hs : HasSubst E := HasSubst.of_constantCoeff_zero' h
  conv_lhs => rw [eq_shift_mul_X_add_const f]
  rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
  rw [map_add, map_mul, h, mul_zero, zero_add]
  rfl

theorem subst_one' {E : ℚ⟦X⟧} (h : constantCoeff E = 0) : ((1 : ℚ⟦X⟧).subst E : ℚ⟦X⟧) = 1 := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' h), map_one]

theorem flow {E φ : ℚ⟦X⟧} (h0 : constantCoeff E = 0) (hE : d⁄dX ℚ E = φ.subst E) :
    ∀ (n : ℕ) (g : ℚ⟦X⟧), (n.factorial : ℚ) * coeff n (g.subst E : ℚ⟦X⟧) =
      constantCoeff ((fun g => φ * d⁄dX ℚ g)^[n] g) := by
  have hs : HasSubst E := HasSubst.of_constantCoeff_zero' h0
  intro n
  induction n with
  | zero => intro g; simp [cc_subst h0]
  | succ n ih =>
    intro g
    rw [Function.iterate_succ_apply, ← ih]
    have hd : d⁄dX ℚ (g.subst E : ℚ⟦X⟧) = (φ * d⁄dX ℚ g).subst E := by
      rw [derivative_subst hs, hE, subst_mul hs, mul_comm]
    have := coeff_derivative (g.subst E : ℚ⟦X⟧) n
    rw [hd] at this
    rw [this, Nat.factorial_succ]
    push_cast
    ring

/-- The rows of the array as exponential generating functions. -/
noncomputable def F (n : ℕ) : ℚ⟦X⟧ := mk fun k => T n k / (k.factorial : ℚ)

/-- The weight (1+x)/(1-x). -/
noncomputable def φ : ℚ⟦X⟧ := mk fun k => if k = 0 then 1 else 2

theorem F_succ (n : ℕ) : F (n + 1) = d⁄dX ℚ (φ * F n) := by
  ext k
  rw [coeff_derivative, mul_comm φ (F n), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (F n) * coeff j φ), Finset.sum_range_succ]
  simp only [F, φ, coeff_mk, T, Nat.sub_self, if_true]
  have h2 : ∀ i ∈ Finset.range (k + 1), T n i / (i.factorial : ℚ) *
      (if k + 1 - i = 0 then 1 else 2) = 2 * (T n i / (i.factorial : ℚ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Nat.factorial_succ]
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem phi_one_sub : φ * (1 - X) = 1 + X := by
  ext n
  rcases n with _ | n
  · simp [φ]
  · rw [mul_sub, mul_one, map_sub, mul_comm φ X, coeff_succ_X_mul]
    rcases n with _ | n <;> simp [φ, coeff_X]
    norm_num

theorem one_add_geom : (1 + X) * (mk fun n => ((-1 : ℚ) ^ n)) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [add_mul, one_mul, map_add, coeff_succ_X_mul]
    simp [pow_succ]

theorem deriv_E {E : ℚ⟦X⟧} (h0 : constantCoeff E = 0)
    (hrev : (2 • PowerSeries.log ℚ - PowerSeries.X).subst E = (PowerSeries.X : PowerSeries ℚ)) :
    d⁄dX ℚ E = φ.subst E := by
  have hs : HasSubst E := HasSubst.of_constantCoeff_zero' h0
  set L : ℚ⟦X⟧ := d⁄dX ℚ (2 • PowerSeries.log ℚ - PowerSeries.X) with hL
  have h1 : L.subst E * d⁄dX ℚ E = 1 := by
    have := congrArg (d⁄dX ℚ) hrev
    rw [derivative_subst hs, derivative_X] at this
    exact this
  have hLX : L * (1 + X) = 1 - X := by
    have : L = 2 • (mk fun n => ((-1 : ℚ) ^ n)) - 1 := by
      rw [hL, map_sub, map_nsmul, deriv_log, derivative_X]
      simp
    rw [this, sub_mul, smul_mul_assoc, mul_comm _ (1 + X), one_add_geom]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_one, one_mul]
    ring
  have hLE : L.subst E * (1 + E) = 1 - E := by
    have := congrArg (fun f : ℚ⟦X⟧ => (f.subst E : ℚ⟦X⟧)) hLX
    simp only [subst_mul hs, subst_add hs, subst_sub hs, subst_X hs, subst_one' h0] at this
    exact this
  have hφE : φ.subst E * (1 - E) = 1 + E := by
    have := congrArg (fun f : ℚ⟦X⟧ => (f.subst E : ℚ⟦X⟧)) phi_one_sub
    simp only [subst_mul hs, subst_add hs, subst_sub hs, subst_X hs, subst_one' h0] at this
    exact this
  have hne : (1 + E : ℚ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [h0] at this
  have hinv : φ.subst E * L.subst E = 1 := by
    have : (φ.subst E * L.subst E) * (1 + E) = 1 * (1 + E) := by
      rw [mul_assoc, hLE, hφE, one_mul]
    exact mul_right_cancel₀ hne this
  calc d⁄dX ℚ E = (φ.subst E * L.subst E) * d⁄dX ℚ E := by rw [hinv, one_mul]
    _ = φ.subst E := by rw [mul_assoc, h1, mul_one]

theorem F_zero : F 0 = exp ℚ := by
  ext k; simp [F, T, coeff_exp]

theorem conjecture :
    ∀ E : PowerSeries ℚ, PowerSeries.constantCoeff E = 0 →
      (2 • PowerSeries.log ℚ - PowerSeries.X).subst E = (PowerSeries.X : PowerSeries ℚ) →
      ∀ n : ℕ, T n 0 =
        ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) ((PowerSeries.exp ℚ).subst E) := by
  intro E h0 hrev n
  have hs : HasSubst E := HasSubst.of_constantCoeff_zero' h0
  have hE := deriv_E h0 hrev
  set V : ℚ⟦X⟧ → ℚ⟦X⟧ := fun g => φ * d⁄dX ℚ g with hV
  have hrow : ∀ m, φ * F m = V^[m] (φ * F 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih, F_succ]
  have hT : T n 0 = constantCoeff (φ * F n) := by
    simp [F, φ, ← coeff_zero_eq_constantCoeff_apply, coeff_mul]
  have hB : d⁄dX ℚ ((exp ℚ).subst E : ℚ⟦X⟧) = d⁄dX ℚ E * (exp ℚ).subst E := by
    rw [derivative_subst hs, derivative_exp, mul_comm]
  rw [hT, hrow, ← flow h0 hE, F_zero, subst_mul hs, ← hE, ← hB, coeff_derivative,
    Nat.factorial_succ]
  push_cast
  ring

end OMA.S_oeis_a379458

theorem OMA.solution : type_of% @OMA.S_oeis_a379458.main :=
  OMA.S_oeis_a379458.conjecture
