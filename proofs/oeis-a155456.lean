import OMAStatements.S_oeis_a155456

/-! The continued fraction is the equivalence transform T(k) = (1+2(k+1)x)*J(k) of the J-fraction
J(k) = 1/(1 + 2(k+1)x - (k+1)(k+2)x^2*J(k+1)). The products L(d) = J(0)*...*J(d) satisfy
L(d)*(1+2(d+1)x) - (d+1)(d+2)x^2*L(d+1) = L(d-1), and we check that the explicit series with
coefficients ell(n,d) = (-1)^n*(n+d)!*(n+d+1)!/(d!*(d+1)!*n!) solve these relations. The products of
the tails T(k) satisfy the matching relations, which determine them coefficient by coefficient; so
T(0) = (1+2x)*sum (-1)^n*(n+1)!*x^n, which gives the conjectured g.f. -/

open PowerSeries

namespace A155456Aux

open OMA.S_oeis_a155456

noncomputable def bb (k : ℕ) : ℚ⟦X⟧ := 1 + C (2 * ((k : ℚ) + 1)) * X
noncomputable def uu (k : ℕ) : ℚ⟦X⟧ := C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X ^ 2
noncomputable def vv (k : ℕ) : ℚ⟦X⟧ :=
  (1 + C (2 * ((k : ℚ) + 1)) * X) * (1 + C (2 * ((k : ℚ) + 2)) * X)

theorem vv_eq (k : ℕ) : vv k = bb k * bb (k + 1) := by
  simp only [vv, bb]
  rw [show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring]

noncomputable def ell (n d : ℕ) : ℚ :=
  (-1) ^ n * (((n + d).factorial : ℚ) * ((n + d + 1).factorial : ℚ)) /
    ((d.factorial : ℚ) * ((d + 1).factorial : ℚ) * (n.factorial : ℚ))

noncomputable def Lser (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => ell n d)

theorem ell_zero (d : ℕ) : ell 0 d = 1 := by
  unfold ell
  rw [pow_zero, one_mul, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
  exact div_self (by positivity)

theorem ell_succ_n (n d : ℕ) :
    ell (n + 1) d = -ell n d * (((n : ℚ) + d + 1) * ((n : ℚ) + d + 2)) / ((n : ℚ) + 1) := by
  unfold ell
  rw [show n + 1 + d = n + d + 1 by ring, Nat.factorial_succ (n + d + 1), Nat.factorial_succ (n + d),
    Nat.factorial_succ n]
  have h1 : ((n + d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((d + 1).factorial : ℚ) ≠ 0 := by positivity
  have h4 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem ell_succ_d (n d : ℕ) :
    ell n (d + 1) = ell n d * (((n : ℚ) + d + 1) * ((n : ℚ) + d + 2)) /
      (((d : ℚ) + 1) * ((d : ℚ) + 2)) := by
  unfold ell
  rw [show n + (d + 1) = n + d + 1 by ring, Nat.factorial_succ (n + d + 1), Nat.factorial_succ (n + d),
    Nat.factorial_succ (d + 1), Nat.factorial_succ d]
  have h1 : ((n + d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem R1a (m : ℕ) : ell (m + 2) 0 + 2 * ell (m + 1) 0 - 2 * ell m 1 = 0 := by
  rw [show m + 2 = (m + 1) + 1 by ring, ell_succ_n (m + 1), ell_succ_n m, ell_succ_d m 0]
  push_cast
  field_simp
  ring

theorem R1b (m e : ℕ) :
    ell (m + 2) (e + 1) + 2 * ((e : ℚ) + 2) * ell (m + 1) (e + 1) -
      ((e : ℚ) + 2) * ((e : ℚ) + 3) * ell m (e + 2) = ell (m + 2) e := by
  rw [show m + 2 = (m + 1) + 1 by ring, ell_succ_n (m + 1) (e + 1), ell_succ_n m (e + 1),
    ell_succ_n (m + 1) e, ell_succ_n m e, show e + 2 = (e + 1) + 1 by ring, ell_succ_d m (e + 1),
    ell_succ_d m e]
  push_cast
  field_simp
  ring

theorem R0b (e : ℕ) : ell 1 (e + 1) + 2 * ((e : ℚ) + 2) * ell 0 (e + 1) = ell 1 e := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, ell_succ_n 0 (e + 1), ell_succ_n 0 e, ell_zero, ell_zero]
  push_cast
  field_simp
  ring

theorem R0a : ell 1 0 + 2 * ell 0 0 = 0 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, ell_succ_n 0 0, ell_zero]
  norm_num

theorem split (d : ℕ) : Lser d * bb d - uu d * Lser (d + 1) =
    Lser d + C (2 * ((d : ℚ) + 1)) * (X ^ 1 * Lser d) -
      C (((d : ℚ) + 1) * ((d : ℚ) + 2)) * (X ^ 2 * Lser (d + 1)) := by
  unfold bb uu
  ring

theorem Lrel0 : Lser 0 * bb 0 - uu 0 * Lser 1 = 1 := by
  rw [split]
  ext n
  rcases n with _ | _ | m
  · simp [Lser, ell_zero]
  · simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', Lser, coeff_mk, coeff_one]
    norm_num
    have := R0a
    linarith
  · simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', Lser, coeff_mk, coeff_one]
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
      show m + 1 + 1 = m + 2 by omega]
    have := R1a m
    push_cast
    linarith

theorem Lrels (e : ℕ) : Lser (e + 1) * bb (e + 1) - uu (e + 1) * Lser (e + 2) = Lser e := by
  rw [split]
  ext n
  rcases n with _ | _ | m
  · simp [Lser, ell_zero]
  · simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', Lser, coeff_mk]
    norm_num
    have := R0b e
    push_cast at this ⊢
    linarith
  · simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', Lser, coeff_mk]
    rw [if_pos (by omega), if_pos (by omega),
      show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
      show m + 1 + 1 = m + 2 by omega, show e + 1 + 1 = e + 2 by omega]
    have := R1b m e
    push_cast at this ⊢
    linarith

theorem cvv (k : ℕ) : constantCoeff (vv k) = 1 := by
  simp [vv]

theorem dvd_cancel {m : ℕ} {F : ℚ⟦X⟧} (k : ℕ) (h : X ^ m ∣ F * vv k) : X ^ m ∣ F := by
  have hu : vv k * (vv k)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cvv]; norm_num)
  have e : F = F * vv k * (vv k)⁻¹ := by rw [mul_assoc, hu, mul_one]
  rw [e]
  exact dvd_mul_of_dvd_left h _

theorem dvd_uu {m : ℕ} {F : ℚ⟦X⟧} (k : ℕ) (h : X ^ m ∣ F) : X ^ (m + 1) ∣ uu k * F := by
  unfold uu
  obtain ⟨G, hG⟩ := h
  refine ⟨C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X * G, ?_⟩
  rw [hG]
  ring

end A155456Aux

open OMA.S_oeis_a155456 A155456Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a155456.main := by
  intro T W Z hW hZ hT
  have hrel : ∀ k, T k * (vv k - uu k * T (k + 1)) = vv k := fun k => by
    simp only [vv, uu]
    linear_combination
      ((1 + C (2 * ((k : ℚ) + 1)) * X) * (1 + C (2 * ((k : ℚ) + 2)) * X) -
        C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X ^ 2 * T (k + 1)) * hT k + T (k + 1) * hZ k +
        Z k * hW k
  let P : ℕ → ℚ⟦X⟧ := fun d => ∏ i ∈ Finset.range (d + 1), T i
  let B : ℕ → ℚ⟦X⟧ := fun d => ∏ i ∈ Finset.range (d + 1), bb i
  let E : ℕ → ℚ⟦X⟧ := fun d => B d * Lser d
  have P0 : P 0 = T 0 := by simp [P]
  have Ps : ∀ d, P (d + 1) = P d * T (d + 1) := fun d => Finset.prod_range_succ _ _
  have B0 : B 0 = bb 0 := by simp [B]
  have Bs : ∀ d, B (d + 1) = B d * bb (d + 1) := fun d => Finset.prod_range_succ _ _
  have PE0 : P 0 * vv 0 = vv 0 + uu 0 * P 1 := by
    rw [Ps 0, P0]
    linear_combination hrel 0
  have PEs : ∀ d, P (d + 1) * vv (d + 1) = vv (d + 1) * P d + uu (d + 1) * P (d + 2) := fun d => by
    rw [show d + 2 = (d + 1) + 1 by ring, Ps (d + 1), Ps d]
    linear_combination (P d) * hrel (d + 1)
  have EE0 : E 0 * vv 0 = vv 0 + uu 0 * E 1 := by
    simp only [E]
    rw [Bs 0, B0, vv_eq 0]
    linear_combination (bb 0 * bb (0 + 1)) * Lrel0
  have EEs : ∀ d, E (d + 1) * vv (d + 1) = vv (d + 1) * E d + uu (d + 1) * E (d + 2) := fun d => by
    simp only [E]
    rw [show d + 2 = (d + 1) + 1 by ring, Bs (d + 1), Bs d, vv_eq (d + 1)]
    linear_combination (B d * bb (d + 1) * bb (d + 1 + 1)) * Lrels d
  let D : ℕ → ℚ⟦X⟧ := fun d => P d - E d
  have D0 : D 0 * vv 0 = uu 0 * D 1 := by
    simp only [D]
    linear_combination PE0 - EE0
  have Ds : ∀ d, D (d + 1) * vv (d + 1) = vv (d + 1) * D d + uu (d + 1) * D (d + 2) := fun d => by
    simp only [D]
    linear_combination PEs d - EEs d
  have hdvd : ∀ n d, X ^ n ∣ D d := by
    intro n
    induction n with
    | zero => intro d; simp
    | succ n ih =>
      intro d
      induction d with
      | zero =>
        apply dvd_cancel 0
        rw [D0]
        exact dvd_uu 0 (ih 1)
      | succ d ihd =>
        apply dvd_cancel (d + 1)
        rw [Ds d]
        exact dvd_add (dvd_mul_of_dvd_right ihd _) (dvd_uu (d + 1) (ih (d + 2)))
  have hD0 : D 0 = 0 := by
    ext n
    have h := hdvd (n + 1) 0
    rw [PowerSeries.X_pow_dvd_iff] at h
    simpa using h n (by omega)
  have hT0 : T 0 = bb 0 * Lser 0 := by
    have h : P 0 - E 0 = 0 := hD0
    rw [P0] at h
    simp only [E, B0] at h
    linear_combination h
  have hb0 : bb 0 = 1 + 2 * X := by
    simp only [bb, Nat.cast_zero, zero_add, mul_one, map_ofNat]
  have hA : PowerSeries.mk a = X ^ 2 * Lser 0 - 1 - X := by
    ext n
    rcases n with _ | _ | m
    · simp [a, c, logOnePlus, coeff_X_pow_mul'] <;> norm_num
    · simp [a, c, logOnePlus, coeff_X_pow_mul'] <;> norm_num
    · simp only [coeff_mk, map_sub, coeff_X_pow_mul', coeff_one, coeff_X, Lser]
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
        show m + 1 + 1 - 2 = m by omega]
      simp only [a, c, logOnePlus, coeff_mk, ell]
      rw [if_neg (by omega), if_neg (by omega)]
      rw [show m + 1 + 1 + 1 = m + 2 + 1 by ring, Nat.factorial_succ (m + 2),
        show m + 2 = m + 1 + 1 by ring, Nat.factorial_succ (m + 1), Nat.add_zero,
        Nat.factorial_succ m, Nat.factorial_zero]
      have h4 : (m.factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  rw [hT0, hb0, hA]
  ring
