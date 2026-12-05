import OMAStatements.S_oeis_a268149

/-! OEIS A268149: a linear functional on (X+1)^(2m) turns the double sum into a third absolute binomial moment, which symmetry and a telescoping sum evaluate as m² times the central binomial coefficient; the recurrence then follows from the central binomial ratio. -/

open Finset Polynomial OMA.S_oeis_a268149

theorem r (m : ℕ) : (X+1:ℤ[X])^m = ∑ i ∈ range (m+1), monomial i (m.choose i : ℤ) := by
  ext k
  simp [coeff_monomial, coeff_X_add_one_pow, Nat.choose_eq_zero_iff]

noncomputable def w (m : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  ∑ t ∈ range (m+1+m), |(t:ℤ)-m|^3 • lcoeff ℤ t

theorem c (m : ℕ) : ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
    m.choose i * m.choose j * |(i:ℤ)-j|^3 = w m ((X+1)^(2*m)) := by
  rw [two_mul, pow_add, r, sum_mul_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sum]
  refine (sum_flip _).symm.trans (sum_congr rfl fun j hj => ?_)
  have h : j ≤ m := by simpa using hj
  have := mem_range.mp hi
  simp [w, coeff_monomial, Nat.choose_symm h, monomial_mul_monomial, Nat.cast_sub h, show i+j < m+1+m by omega]
  ring_nf

def v (m k : ℕ) : ℤ := |(k:ℤ)-m|^3 * (2*m).choose k

def T (m k : ℕ) : ℤ := k*(((k:ℤ)-m)^2-k+2*m)*(2*m).choose k

theorem q (m : ℕ) : w m ((X+1)^(2*m)) = m^2 * m.centralBinom := by
  have hi : ∑ k ∈ range m, v m (m+1+k) = ∑ k ∈ range m, v m k := by
    rw [←sum_range_reflect (fun k => v m (m+1+k)) m]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [show m+1+(m-1-k)=2*m-k by omega, v, Nat.choose_symm (by omega), abs_sub_comm, v]
    congr 3
    omega
  have t := sum_range_sub (T m) m
  rw [sum_congr rfl (g := fun k => 2 * v m k)] at t
  · simp [w, v, T, coeff_X_add_one_pow, sum_range_add, sum_range_succ, ← mul_sum] at hi t ⊢
    unfold Nat.centralBinom
    linarith
  intro k hk
  have := mem_range.mp hk
  have h := congrArg (Nat.cast : ℕ → ℤ) ((2*m).choose_succ_right_eq k)
  push_cast [Nat.cast_sub (by omega : k ≤ 2*m)] at h
  unfold T v
  rw [abs_of_nonpos (by omega)]
  push_cast
  linear_combination (((k:ℤ)-m)^2+k)*h

theorem l (n : ℕ) : a n = (2*n:ℕ)^2 * (2*n).centralBinom := (c _).trans (q _)

theorem OMA.solution : type_of% @OMA.S_oeis_a268149.main := by
  intro k
  have e (m : ℕ) : ((m:ℤ)+2)*(m+1)*(m+2).centralBinom = 4*(2*m+3)*(2*m+1)*m.centralBinom := by
    have e := (m+1).succ_mul_centralBinom_succ
    have f := m.succ_mul_centralBinom_succ
    zify at e f
    linear_combination (m+1:ℤ)*e + 2*(2*m+3)*f
  have h := e (2*k+2)
  have g := e (2*k)
  simp only [l, mul_add]
  push_cast at h g ⊢
  linear_combination 2*((k:ℤ)+1)*(k+2)*h - 12*k^2*g
