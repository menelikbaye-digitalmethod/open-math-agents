import OMAStatements.S_oeis_a379459

-- Problem: A379459, Kurkov's conjecture A(n,0) = A006351(n+2).
-- Upstream: formal-conjectures statements/oeis-a379459.lean:0 (declaration OMA.S_oeis_a379459.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `K_n = Sum_k A(n,k) x^(k+1)/(k+1)!`, so `K_n' = Sum_k A(n,k) x^k/k!`, and
`P_n = Sum_k (Sum_{j<=k} A(n,j)/j!) x^k`, so `(1 - x) P_n = K_n'`. The recursion of the array says
`K_{n+1} = K_n' - A(n,0) + 2 x P_n`, hence `(1 - x) (K_{n+1} + A(n,0)) = (1 + x) K_n'`.
Let `S = Sum a(m) x^m/m!` (A006351); its recurrence is the coefficient form of
`(1 - S) S' = 1 + S`, and `S(0) = 0`. Put `T_n = K_n(S)`. By the chain rule
`(1 - S) T_n' = K_n'(S) (1 + S) = (1 - S) (T_{n+1} + A(n,0))`, so `T_n' = T_{n+1} + A(n,0)`,
and `T_0 = 2S/(1 - S) = S' - 1` (`K_0 = 2x/(1 - x)`). Hence `T_n' = S^(n+2)` and, taking constant
terms, `A(n,0) = S^(n+2)(0) = a(n+2)`. -/

namespace A379459Aux

open PowerSeries OMA.S_oeis_a379459

noncomputable def S : ℚ⟦X⟧ := PowerSeries.mk fun m => (a m : ℚ) / (m.factorial : ℚ)

noncomputable def K (n : ℕ) : ℚ⟦X⟧ :=
  X * PowerSeries.mk fun k => A379459 n k / ((k + 1).factorial : ℚ)

noncomputable def P (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => ∑ j ∈ Finset.range (k + 1), A379459 n j / (j.factorial : ℚ)

theorem dK (n : ℕ) :
    derivative ℚ (K n) = PowerSeries.mk fun k => A379459 n k / (k.factorial : ℚ) := by
  ext k
  rw [coeff_derivative, K, coeff_succ_X_mul, coeff_mk, coeff_mk, Nat.factorial_succ]
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  try ring

theorem factA (n : ℕ) : (1 - X) * P n = derivative ℚ (K n) := by
  rw [dK]
  ext k
  rcases k with _ | m
  · rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul]
    simp only [P, coeff_mk, sub_zero, zero_add, Finset.sum_range_one]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp only [P, coeff_mk]
    rw [Finset.sum_range_succ]
    ring

theorem factB (n : ℕ) :
    K (n + 1) = derivative ℚ (K n) - A379459 n 0 • (1 : ℚ⟦X⟧) + (X * P n + X * P n) := by
  rw [dK]
  ext k
  rcases k with _ | m
  · rw [map_add, map_sub, map_add, K]
    simp only [coeff_zero_X_mul]
    rw [map_smul, coeff_one, if_pos rfl]
    simp [coeff_mk]
  · rw [map_add, map_sub, map_add, K]
    simp only [coeff_succ_X_mul]
    rw [map_smul, coeff_one, if_neg (Nat.succ_ne_zero m), smul_zero, sub_zero]
    simp only [P, coeff_mk, A379459]
    have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem factP (n : ℕ) :
    (1 - X) * (K (n + 1) + A379459 n 0 • (1 : ℚ⟦X⟧)) = (1 + X) * derivative ℚ (K n) := by
  have hA := factA n
  have hB := factB n
  linear_combination (1 - X) * hB + 2 * X * hA

theorem K0 : (1 - X) * K 0 = X * ((2 : ℚ) • (1 : ℚ⟦X⟧)) := by
  have hm : (PowerSeries.mk fun k => A379459 0 k / ((k + 1).factorial : ℚ)) =
      PowerSeries.mk fun _ => (2 : ℚ) := by
    ext k
    simp only [coeff_mk, A379459]
    have hf : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have h2 : (1 - X) * (PowerSeries.mk fun _ => (2 : ℚ)) = (2 : ℚ) • (1 : ℚ⟦X⟧) := by
    ext k
    rcases k with _ | m
    · rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, coeff_mk, map_smul, coeff_one, if_pos rfl]
      simp
    · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_mk, coeff_mk, map_smul, coeff_one,
        if_neg (Nat.succ_ne_zero m)]
      simp
  rw [K, hm]
  linear_combination X * h2

theorem hSd : derivative ℚ S = PowerSeries.mk fun k => (a (k + 1) : ℚ) / (k.factorial : ℚ) := by
  ext k
  rw [coeff_derivative, S, coeff_mk, coeff_mk, Nat.factorial_succ]
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  try ring

theorem egf_mul (f g : ℕ → ℚ) (n : ℕ) :
    coeff n ((PowerSeries.mk fun k => f k / (k.factorial : ℚ)) *
      (PowerSeries.mk fun k => g k / (k.factorial : ℚ))) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * f k * g (n - k)) / (n.factorial : ℚ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only
  simp only [coeff_mk]
  rw [Nat.cast_choose ℚ hk']
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  try ring

theorem ha0 : a 0 = 0 := by rw [a]

theorem ha1 : a 1 = 1 := by rw [a]

theorem hrec (n : ℕ) : (a (n + 1 + 1) : ℚ) = a (n + 1) +
    ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℚ) * (a k : ℚ) * (a (n + 1 - k + 1) : ℚ) := by
  have h0 : a (n + 2) = a (n + 1) +
      ∑ k : Fin (n + 1), (n + 1).choose (k.val + 1) * a (k.val + 1) * a (n + 1 - k.val) := by
    rw [a]
  have h1 : (a (n + 1 + 1) : ℚ) = a (n + 1) +
      ∑ k : Fin (n + 1), (((n + 1).choose (k.val + 1) * a (k.val + 1) * a (n + 1 - k.val) : ℕ) : ℚ) := by
    exact_mod_cast h0
  have hfin : (∑ k : Fin (n + 1),
      (((n + 1).choose (k.val + 1) * a (k.val + 1) * a (n + 1 - k.val) : ℕ) : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * (a (k + 1) : ℚ) * (a (n + 1 - k) : ℚ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (((n + 1).choose (k + 1) * a (k + 1) * a (n + 1 - k) : ℕ) : ℚ)) (n + 1)]
    push_cast
    rfl
  have h2 : ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℚ) * (a k : ℚ) * (a (n + 1 - k + 1) : ℚ) =
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * (a (k + 1) : ℚ) * (a (n + 1 - k) : ℚ) := by
    rw [Finset.sum_range_succ', ha0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [show n + 1 - (k + 1) + 1 = n + 1 - k by omega]
  rw [h1, hfin, h2]

theorem ode : (1 - S) * derivative ℚ S = 1 + S := by
  ext m
  rw [sub_mul, one_mul, hSd, map_sub, map_add, coeff_one]
  have hm : coeff m (S * PowerSeries.mk fun k => (a (k + 1) : ℚ) / (k.factorial : ℚ)) =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * (a k : ℚ) * (a (m - k + 1) : ℚ)) /
        (m.factorial : ℚ) :=
    egf_mul (fun k => (a k : ℚ)) (fun k => (a (k + 1) : ℚ)) m
  rw [hm]
  rcases m with _ | n
  · simp [S, ha0, ha1]
  · rw [if_neg (Nat.succ_ne_zero n), S, coeff_mk, coeff_mk, hrec n]
    ring

theorem solve : ∀ n : ℕ, A379459 n 0 = (a (n + 2) : ℚ) := by
  have hS0 : constantCoeff S = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, S, coeff_mk, ha0]
    simp
  have hA : HasSubst S := HasSubst.of_constantCoeff_zero' hS0
  have hode := ode
  have hne : (1 - S : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hS0] at this
  have key : ∀ n, derivative ℚ ((K n).subst S : ℚ⟦X⟧) =
      ((K (n + 1)).subst S : ℚ⟦X⟧) + A379459 n 0 • (1 : ℚ⟦X⟧) := by
    intro n
    have hP := factP n
    generalize hg : K (n + 1) = g at hP
    generalize hh : derivative ℚ (K n) = h at hP
    have hP2 := congrArg (substAlgHom (R := ℚ) hA) hP
    simp only [map_mul, map_sub, map_add, map_one, map_smul, substAlgHom_X,
      coe_substAlgHom] at hP2
    have hc : derivative ℚ ((K n).subst S : ℚ⟦X⟧) = (h.subst S : ℚ⟦X⟧) * derivative ℚ S := by
      rw [derivative_subst hA, hh]
    apply mul_left_cancel₀ hne
    rw [hc]
    linear_combination (h.subst S : ℚ⟦X⟧) * hode - hP2
  have h2s : ((2 : ℚ) • (1 : ℚ⟦X⟧)) = 2 := by rw [two_smul, one_add_one_eq_two]
  have T0 : ((K 0).subst S : ℚ⟦X⟧) = derivative ℚ S - 1 := by
    have hK0S := congrArg (substAlgHom (R := ℚ) hA) K0
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at hK0S
    apply mul_left_cancel₀ hne
    linear_combination hK0S - hode + S * h2s
  have hD : ∀ n, derivative ℚ ((K n).subst S : ℚ⟦X⟧) = (derivative ℚ)^[n + 2] S := by
    intro n
    induction n with
    | zero =>
      rw [T0, map_sub, Derivation.map_one_eq_zero, sub_zero]
      rfl
    | succ k ih =>
      have e : ((K (k + 1)).subst S : ℚ⟦X⟧) =
          derivative ℚ ((K k).subst S : ℚ⟦X⟧) - A379459 k 0 • (1 : ℚ⟦X⟧) := by
        rw [key k]; ring
      rw [e, map_sub, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, sub_zero, ih,
        ← Function.iterate_succ_apply' (derivative ℚ)]
  intro n
  have h0 : constantCoeff ((K (n + 1)).subst S : ℚ⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero hS0 _ (by simp [K])
  have h1 := congrArg constantCoeff (key n)
  rw [hD n, constantCoeff_iterate_derivative, map_add, h0, zero_add,
    ← coeff_zero_eq_constantCoeff_apply, map_smul, coeff_one, if_pos rfl, smul_eq_mul, mul_one,
    S, coeff_mk] at h1
  rw [← h1]
  have hf : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
  field_simp

end A379459Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a379459.main := A379459Aux.solve
