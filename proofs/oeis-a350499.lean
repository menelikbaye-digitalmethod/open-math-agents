import OMAStatements.S_oeis_a350499

/-!
Proof for A350499, by the kernel method in one variable (no series reversion is needed).
Let G k = Sum_n R(n,k+1) x^n for k >= 0. The recurrence for R says
G k * (1 + G 0) = x * (m_(k+1) + G (k+1)). Substitute v = x * M for x and write J k for the
result and T k = Sum_n m_(n+k+1) x^n, so that T k = m_(k+1) + x * T (k+1) and M = 1 + x * T 0.
The defects D k = J k - x * T k satisfy D k * (M + D 0) + x * T k * D 0 = x * M * D (k+1).
Since M + D 0 is a unit, induction on m shows that every D k is divisible by x^m, so D k = 0.
Hence (1 + G 0)(v) = M = C(v), and composition with v is injective, so C = 1 + G 0, which
says that the coefficient of x^n in C is R(n,1) for n >= 1.
-/

namespace OMA.S_oeis_a350499

open PowerSeries

/-- Shorthand for the coefficient ring. -/
abbrev Ar := MvPolynomial ℕ ℤ

theorem R_two (n k : ℕ) : R (n + 2) k = R (n + 1) (k + 1) -
    ∑ i : Fin (n + 1), R (i + 1) k * R (n + 1 - i) 1 := by
  rw [R]

theorem cc_subst {u : Ar⟦X⟧} (h : constantCoeff u = 0) (f : Ar⟦X⟧) :
    constantCoeff (f.subst u : Ar⟦X⟧) = constantCoeff f := by
  have hs : HasSubst u := HasSubst.of_constantCoeff_zero' h
  conv_lhs => rw [eq_shift_mul_X_add_const f]
  rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
  rw [map_add, map_mul, h, mul_zero, zero_add]
  rfl

theorem subst_C' (u : Ar⟦X⟧) (r : Ar) : ((C r : Ar⟦X⟧).subst u : Ar⟦X⟧) = C r := by
  rw [subst_C]; rfl

theorem subst_one' {u : Ar⟦X⟧} (h : constantCoeff u = 0) : ((1 : Ar⟦X⟧).subst u : Ar⟦X⟧) = 1 := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' h), map_one]

/-- Composition with u = X * w, w with unit constant term, has trivial kernel. -/
theorem subst_inj {w : Ar⟦X⟧} (hw : IsUnit (constantCoeff w)) :
    ∀ g : Ar⟦X⟧, (g.subst (X * w) : Ar⟦X⟧) = 0 → g = 0 := by
  let u : Ar⟦X⟧ := X * w
  have h0 : constantCoeff u = 0 := by simp [u]
  have h1 : IsUnit (coeff 1 u) := by
    simpa [u, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] using hw
  let v := u.substInvOfIsUnit h1
  have hv : HasSubst v := HasSubst.substInvOfIsUnit u h1
  intro g hg
  have he := congrArg (fun f : Ar⟦X⟧ => f.subst v) hg
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h0) hv,
    subst_substInvOfIsUnit_right u h0 h1] at he
  simpa [← coe_substAlgHom hv, ← map_algebraMap_eq_subst_X] using he

/-- Column k+1 of the array: P k = Sum_n R(n+1,k+1) x^n. -/
noncomputable def P (k : ℕ) : Ar⟦X⟧ := mk fun n => R (n + 1) (k + 1)

/-- The tail series T k = Sum_n m_(n+k+1) x^n. -/
noncomputable def T (k : ℕ) : Ar⟦X⟧ := mk fun n => MvPolynomial.X (n + k + 1)

theorem P_rec (k : ℕ) :
    P k + X * (P k * P 0) = C (MvPolynomial.X (k + 1)) + X * P (k + 1) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · simp [P, R]
  · rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C, if_neg (by omega),
      zero_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (P k) * coeff j (P 0))]
    simp only [P, coeff_mk]
    rw [R_two, Fin.sum_univ_eq_sum_range (fun i => R (i + 1) (k + 1) * R (n + 1 - i) 1) (n + 1)]
    have : ∀ i ∈ Finset.range (n + 1),
        R (i + 1) (k + 1) * R (n - i + 1) (0 + 1) = R (i + 1) (k + 1) * R (n + 1 - i) 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n - i + 1 = n + 1 - i by omega]
    rw [Finset.sum_congr rfl this]
    ring

theorem T_rec (k : ℕ) : T k = C (MvPolynomial.X (k + 1)) + X * T (k + 1) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · simp [T]
  · rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (by omega), zero_add]
    simp only [T, coeff_mk]
    congr 1; omega

theorem M_eq : M = 1 + X * T 0 := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · simp [M]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
    simp [M, T]

theorem cc_M : constantCoeff M = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [M]

theorem conjecture :
    ∀ C : PowerSeries (MvPolynomial ℕ ℤ), C.subst (PowerSeries.X * M) = M →
      ∀ n : ℕ, 1 ≤ n → R n 1 = PowerSeries.coeff n C := by
  intro Cs hC n hn
  have h0 : constantCoeff (X * M) = 0 := by simp
  have hs : HasSubst (X * M) := HasSubst.of_constantCoeff_zero' h0
  set v : Ar⟦X⟧ := X * M with hv
  -- J k is the column series X * P k composed with v; D k its defect from X * T k.
  set J : ℕ → Ar⟦X⟧ := fun k => ((X * P k).subst v : Ar⟦X⟧) with hJ
  have hJrec : ∀ k, J k * (1 + J 0) = v * (C (MvPolynomial.X (k + 1)) + J (k + 1)) := by
    intro k
    have e := congrArg (fun g : Ar⟦X⟧ => (g.subst v : Ar⟦X⟧)) (congrArg (fun g => X * g) (P_rec k))
    simp only [mul_add, subst_add hs, subst_mul hs, subst_X hs, subst_C'] at e
    simp only [hJ, subst_mul hs, subst_X hs]
    linear_combination e
  set D : ℕ → Ar⟦X⟧ := fun k => J k - X * T k with hD
  have hccJ : ∀ k, constantCoeff (J k) = 0 := by
    intro k; simp only [hJ]; rw [cc_subst h0]; simp
  have hDrec : ∀ k, D k * (M + D 0) + X * T k * D 0 = X * M * D (k + 1) := by
    intro k
    have e1 := hJrec k
    have e2 := T_rec k
    have e3 := M_eq
    simp only [hD]
    linear_combination e1 + J k * e3 - X * M * e2 + (C (MvPolynomial.X (k + 1)) + J (k + 1)) * hv
  have hunit : IsUnit (M + D 0) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, cc_M]
    simp only [hD, map_sub, hccJ, map_mul, constantCoeff_X, zero_mul, sub_zero, add_zero]
    exact isUnit_one
  have hdvd : ∀ m k, X ^ m ∣ D k := by
    intro m
    induction m with
    | zero => intro k; exact one_dvd _
    | succ m ih =>
      intro k
      have h1 : X ^ (m + 1) ∣ D k * (M + D 0) := by
        have : D k * (M + D 0) = X * M * D (k + 1) - X * T k * D 0 := by
          linear_combination hDrec k
        rw [this, pow_succ']
        apply dvd_sub
        · rw [mul_assoc]; exact mul_dvd_mul_left X (Dvd.dvd.mul_left (ih _) _)
        · rw [mul_assoc]; exact mul_dvd_mul_left X (Dvd.dvd.mul_left (ih _) _)
      exact (hunit.dvd_mul_right).mp h1
  have hD0 : D 0 = 0 := by
    refine PowerSeries.ext fun m => ?_
    rw [map_zero]
    exact X_pow_dvd_iff.mp (hdvd (m + 1) 0) m (Nat.lt_succ_self m)
  have hJ0 : J 0 = M - 1 := by
    have := hD0; simp only [hD] at this
    rw [M_eq]; linear_combination this
  have hCeq : Cs = 1 + X * P 0 := by
    apply sub_eq_zero.mp
    apply subst_inj (w := M) (by rw [cc_M]; exact isUnit_one)
    rw [subst_sub hs, subst_add hs, hC, subst_one' h0]
    have : ((X * P 0).subst v : Ar⟦X⟧) = J 0 := rfl
    rw [this, hJ0]; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hCeq, map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
  simp [P]

end OMA.S_oeis_a350499

theorem OMA.solution : type_of% @OMA.S_oeis_a350499.main :=
  OMA.S_oeis_a350499.conjecture

