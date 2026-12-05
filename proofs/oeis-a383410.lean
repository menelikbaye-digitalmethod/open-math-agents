import OMAStatements.S_oeis_a383410
import Mathlib

-- Problem: A383410, Kurkov's conjecture A(n,0) = A005649(n).
-- Upstream: formal-conjectures statements/oeis-a383410.lean:0 (declaration OMA.S_oeis_a383410.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `L = e^x - 1`. By strong induction on `n`,
`A(n,k) = n! [x^n] Sum_{m<N} (m+1)^(k+1) L^m` for every `N > n`: the binomial theorem turns
`Sum_j C(k+1,j) (m+1)^(j+1)` into `(m+1)(m+2)^(k+1)`, the binomial convolution over `i` is the
coefficient of a product with `e^x`, and `(L^(m+1))' = (m+1) L^m e^x`; terms with `m > n` do not
reach `x^n`. For `k = 0`, `(1 - L)^2 Sum_{m<N} (m+1) L^m = 1 - (N+1) L^N + N L^(N+1)` and
`1 - L = 2 - e^x`, so `A(n,0) = n! [x^n] (2 - e^x)^(-2)`. -/

namespace A383410Aux

open PowerSeries OMA.S_oeis_a383410

noncomputable def L : ℚ⟦X⟧ := exp ℚ - 1

noncomputable def Q (k N : ℕ) : ℚ⟦X⟧ :=
  ∑ m ∈ Finset.range N, (((m : ℚ) + 1) ^ (k + 1)) • L ^ m

noncomputable def W (k N : ℕ) : ℚ⟦X⟧ :=
  ∑ m ∈ Finset.range N, (((m : ℚ) + 1) * ((m : ℚ) + 2) ^ (k + 1)) • L ^ m

theorem hL0 : constantCoeff L = 0 := by
  rw [L, map_sub, constantCoeff_exp, map_one, sub_self]

theorem dL : derivative ℚ L = exp ℚ := by
  rw [L, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero]

theorem coeff_Lpow_mul (m n : ℕ) (h : n < m) (q : ℚ⟦X⟧) : coeff n (L ^ m * q) = 0 := by
  obtain ⟨r, hr⟩ := (X_dvd_iff.mpr hL0)
  rw [hr, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_Lpow (m n : ℕ) (h : n < m) : coeff n (L ^ m) = 0 := by
  have := coeff_Lpow_mul m n h 1
  rwa [mul_one] at this

theorem coeffQ (k N n : ℕ) :
    coeff n (Q k N) = ∑ m ∈ Finset.range N, ((m : ℚ) + 1) ^ (k + 1) * coeff n (L ^ m) := by
  rw [Q, map_sum]
  simp only [coeff_smul, smul_eq_mul]

theorem binsum (k : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ) * (x + 1) ^ (j + 1) =
      (x + 1) * (x + 2) ^ (k + 1) := by
  have h := add_pow (x + 1) (1 : ℚ) (k + 1)
  rw [show x + 1 + 1 = x + 2 by ring] at h
  rw [h, Finset.mul_sum, show k + 2 = k + 1 + 1 by ring]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [one_pow, mul_one]
  ring

theorem QW (k N : ℕ) :
    ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ) • Q j N = W k N := by
  simp only [Q, W, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_smul, binsum]

theorem conv (V : ℚ⟦X⟧) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (i.factorial : ℚ) * coeff i V =
      (n.factorial : ℚ) * coeff n (V * exp ℚ) := by
  have cexp : ∀ j : ℕ, coeff j (exp ℚ) = 1 / (j.factorial : ℚ) := by
    intro j
    simp [coeff_exp]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp only
  rw [cexp, Nat.cast_choose ℚ hi']
  have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  try ring

theorem dQ (k M : ℕ) : derivative ℚ (Q k (M + 1)) = ∑ m ∈ Finset.range M,
    (((m : ℚ) + 1) * ((m : ℚ) + 2) ^ (k + 1)) • (L ^ m * exp ℚ) := by
  rw [Q, Finset.sum_range_succ', map_add, map_sum, pow_zero, Derivation.map_smul,
    Derivation.map_one_eq_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Derivation.map_smul, Derivation.leibniz_pow, dL, Nat.add_sub_cancel, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  push_cast
  ring

theorem Wexp (k M : ℕ) : W k (M + 1) * exp ℚ = ∑ m ∈ Finset.range M,
    (((m : ℚ) + 1) * ((m : ℚ) + 2) ^ (k + 1)) • (L ^ m * exp ℚ) +
    (((M : ℚ) + 1) * ((M : ℚ) + 2) ^ (k + 1)) • (L ^ M * exp ℚ) := by
  rw [W, Finset.sum_range_succ, add_mul, Finset.sum_mul]
  simp only [smul_mul_assoc]

theorem closed : ∀ n k N, n < N → (A n k : ℚ) = (n.factorial : ℚ) * coeff n (Q k N) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [coeffQ, Finset.sum_range_succ',
      Finset.sum_eq_zero (fun m _ => by rw [coeff_Lpow (m + 1) 0 (by omega), mul_zero])]
    simp [A]
  · have hA : (A (n + 1) k : ℚ) = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 2),
        (n.choose i : ℚ) * ((k + 1).choose j : ℚ) * (A i j : ℚ) := by
      simp only [A]
      push_cast
      exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (k + 2),
        (n.choose i : ℚ) * ((k + 1).choose j : ℚ) * (A i j : ℚ)) (n + 1)
    have h1 : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 2),
        (n.choose i : ℚ) * ((k + 1).choose j : ℚ) * (A i j : ℚ) =
        (n.choose i : ℚ) * (i.factorial : ℚ) * coeff i (W k (M + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have e : ∀ j, (A i j : ℚ) = (i.factorial : ℚ) * coeff i (Q j (M + 1)) :=
        fun j => ih i (by omega) j (M + 1) (by omega)
      have e3 : coeff i (W k (M + 1)) = ∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℚ) * coeff i (Q j (M + 1)) := by
        rw [← QW, map_sum]
        simp only [coeff_smul, smul_eq_mul]
      rw [e3, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [e j]
      ring
    have h2 : coeff n (W k (M + 1) * exp ℚ) = coeff n (derivative ℚ (Q k (M + 1))) := by
      rw [dQ, Wexp, map_add, coeff_smul, coeff_Lpow_mul M n (by omega), smul_zero, add_zero]
    rw [hA, Finset.sum_congr rfl h1, conv, h2, coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

theorem Q_succ (k N : ℕ) : Q k (N + 1) = Q k N + (((N : ℚ) + 1) ^ (k + 1)) • L ^ N := by
  rw [Q, Q, Finset.sum_range_succ]

theorem tele (N : ℕ) :
    (1 - L) ^ 2 * Q 0 N = 1 - ((N : ℚ) + 1) • L ^ N + (N : ℚ) • L ^ (N + 1) := by
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    rw [Q_succ, mul_add, ih]
    push_cast
    simp only [smul_eq_C_mul, map_add, map_one, map_natCast, zero_add, pow_one]
    ring

theorem solve : ∀ n : ℕ, (A n 0 : ℚ) = a n := by
  intro n
  rw [closed n 0 (n + 1) (by omega), a]
  congr 1
  have h2 : (2 : ℚ⟦X⟧) - exp ℚ = 1 - L := by rw [L]; ring
  have hc : constantCoeff ((2 : ℚ⟦X⟧) - exp ℚ) ≠ 0 := by
    rw [h2, map_sub, map_one, hL0]
    norm_num
  have hinv := PowerSeries.mul_inv_cancel _ hc
  have ht := tele (n + 1)
  rw [← h2] at ht
  generalize ((2 : ℚ⟦X⟧) - exp ℚ)⁻¹ = I at hinv ⊢
  have hQ : Q 0 (n + 1) = I ^ 2 - C (((n + 1 : ℕ) : ℚ) + 1) * (L ^ (n + 1) * I ^ 2) +
      C ((n + 1 : ℕ) : ℚ) * (L ^ (n + 1 + 1) * I ^ 2) := by
    have e : Q 0 (n + 1) = (((2 : ℚ⟦X⟧) - exp ℚ) * I) ^ 2 * Q 0 (n + 1) := by
      rw [hinv, one_pow, one_mul]
    rw [e, mul_pow, mul_comm (((2 : ℚ⟦X⟧) - exp ℚ) ^ 2), mul_assoc, ht]
    simp only [smul_eq_C_mul]
    ring
  rw [hQ, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_Lpow_mul (n + 1) n (by omega),
    coeff_Lpow_mul (n + 1 + 1) n (by omega)]
  ring

end A383410Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a383410.main := A383410Aux.solve
