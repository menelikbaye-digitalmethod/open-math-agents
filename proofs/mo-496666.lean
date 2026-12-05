import OMAStatements.S_mo_496666
import Mathlib

/-!
# Recursion for A014307 (MathOverflow 496666): proof

The argument follows the answer on MathOverflow 496666. The entries satisfy
`R(n,k) = R(n,k+1) + R(n-1,k)` for `k ≥ 1` and `R(n,n) = (m-1) R(n,0)`, which gives the column
formula `R(t+i+1,t+1) = (m-1) sum_l C(i,l) R(t+l+1,0)` and then the recurrence
`P(n+1) = P(n) + (m-1) sum_{k<n} C(n,k) P(k+1)` for `P(n) = R(n,0)`. For the e.g.f. `F` of `P`
this says `F' (m - (m-1) exp) = F`, so `W = F^m (m - (m-1) exp)` satisfies `W' = W`, `W(0) = 1`,
hence `W = exp`. Any other series with the same property agrees with `F`: equal `m`-th powers
with constant coefficient `1` are equal over `ℚ`.
-/

namespace OMA.P_mo_496666

open OMA.S_mo_496666 PowerSeries

section comb
variable (m : ℤ)

theorem R_succ_zero (n : ℕ) : R m (n+1) 0 = ∑ j ∈ Finset.range (n + 1), R m n j := by
  simp only [R]

theorem R_succ_succ (n k : ℕ) :
    R m (n+1) (k+1) = m * R m (n+1) 0 - ∑ j ∈ Finset.range (k + 1), R m n j := by
  simp only [R]

theorem R_diag (n : ℕ) : R m (n+1) (n+1) = (m - 1) * R m (n+1) 0 := by
  rw [R_succ_succ, R_succ_zero]; ring

theorem R_back (n k : ℕ) : R m (n+1) (k+1) = R m (n+1) (k+1+1) + R m n (k+1) := by
  rw [R_succ_succ, R_succ_succ, Finset.sum_range_succ _ (k+1)]; ring

theorem R_col (i : ℕ) : ∀ t : ℕ, R m (t + i + 1) (t + 1) =
    (m - 1) * ∑ l ∈ Finset.range (i + 1), (i.choose l : ℤ) * R m (t + l + 1) 0 := by
  induction i with
  | zero => intro t; simp [R_diag]
  | succ i ih =>
    intro t
    have h1 : t + (i+1) + 1 = (t + i + 1) + 1 := by ring
    rw [h1, R_back]
    have h2 : t + i + 1 + 1 = (t+1) + i + 1 := by ring
    rw [h2, ih (t+1), ih t, Finset.sum_range_succ' _ (i+1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have h3 := Finset.sum_range_succ' (fun l => (i.choose l : ℤ) * R m (t + l + 1) 0) (i+1)
    rw [Finset.sum_range_succ] at h3
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul] at h3
    have h4 : ∀ l ∈ Finset.range (i+1),
        (i.choose l : ℤ) * R m (t + 1 + l + 1) 0 = (i.choose l : ℤ) * R m (t + (l + 1) + 1) 0 := by
      intro l _; congr 2; ring
    have h5 : ∀ l ∈ Finset.range (i+1),
        (i.choose (l+1) : ℤ) * R m (t + 1 + l + 1) 0 = (i.choose (l+1) : ℤ) * R m (t + (l + 1) + 1) 0 := by
      intro l _; congr 2; ring
    simp only [Nat.succ_eq_add_one, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    rw [h3, Finset.sum_congr rfl h4]
    ring

theorem antidiag_choose (s : ℕ) : ∀ f : ℕ → ℤ,
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, ∑ l ∈ Finset.range (p.2 + 1), (p.2.choose l : ℤ) * f (p.1 + l)
      = ∑ k ∈ Finset.range (s + 1), ((s+1).choose k : ℤ) * f k := by
  induction s with
  | zero => intro f; simp
  | succ s ih =>
    intro f
    rw [Finset.Nat.sum_antidiagonal_succ]
    have h := ih (fun k => f (k + 1))
    have h' : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, ∑ l ∈ Finset.range (p.2 + 1),
        (p.2.choose l : ℤ) * f (p.1 + 1 + l) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, ∑ l ∈ Finset.range (p.2 + 1),
        (p.2.choose l : ℤ) * f (p.1 + l + 1) := by
      apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro l _
      congr 2; ring
    rw [h', h]
    have hl : ∑ l ∈ Finset.range (s + 1 + 1), ((s+1).choose l : ℤ) * f l =
        ∑ k ∈ Finset.range (s + 1), ((s+1).choose (k+1) : ℤ) * f (k + 1) + f 0 := by
      rw [Finset.sum_range_succ']; simp
    have hr : ∑ k ∈ Finset.range (s + 1 + 1), ((s+1+1).choose k : ℤ) * f k =
        ∑ k ∈ Finset.range (s + 1), (((s+1).choose k : ℤ) + ((s+1).choose (k+1) : ℤ)) * f (k + 1)
          + f 0 := by
      rw [Finset.sum_range_succ']; simp [Nat.choose_succ_succ]
    simp only [zero_add]
    rw [hl, hr]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

theorem P_rec (n : ℕ) : R m (n+1) 0 = R m n 0 +
    (m - 1) * ∑ k ∈ Finset.range n, (n.choose k : ℤ) * R m (k + 1) 0 := by
  cases n with
  | zero => simp [R_succ_zero]
  | succ s =>
    rw [R_succ_zero, Finset.sum_range_succ']
    have h : ∑ j ∈ Finset.range (s + 1), R m (s + 1) (j + 1) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, R m (p.1 + p.2 + 1) (p.1 + 1) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => R m (a + b + 1) (a + 1))]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      congr 2; omega
    rw [h]
    have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal s, R m (p.1 + p.2 + 1) (p.1 + 1) =
        (m - 1) * ∑ l ∈ Finset.range (p.2 + 1), (p.2.choose l : ℤ) * R m (p.1 + l + 1) 0 := by
      intro p _; exact R_col m p.2 p.1
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, antidiag_choose s (fun k => R m (k + 1) 0)]
    ring

end comb
section ps

/-- The e.g.f. of the column `R(n,0,m)`. -/
noncomputable def egfR (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (R m n 0 : ℚ) / (n.factorial : ℚ)

theorem P_rec_q (m : ℕ) (n : ℕ) : (R m (n+1) 0 : ℚ) = (R m n 0 : ℚ) +
    ((m : ℚ) - 1) * ∑ k ∈ Finset.range n, (n.choose k : ℚ) * (R m (k + 1) 0 : ℚ) := by
  have := P_rec (m : ℤ) n
  exact_mod_cast this

theorem egf_ode (m : ℕ) :
    d⁄dX ℚ (egfR m) * (C (m : ℚ) - C ((m : ℚ) - 1) * exp ℚ) = egfR m := by
  ext n
  have e1 : d⁄dX ℚ (egfR m) * (C (m : ℚ) - C ((m : ℚ) - 1) * exp ℚ) =
      C (m : ℚ) * d⁄dX ℚ (egfR m) - C ((m : ℚ) - 1) * (d⁄dX ℚ (egfR m) * exp ℚ) := by ring
  rw [e1, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_derivative, egfR, coeff_mk, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, Nat.succ_eq_add_one]
  have hf : ∀ k : ℕ, (R m (k+1) 0 : ℚ) / ((k+1).factorial : ℚ) * ((k : ℚ) + 1) =
      (R m (k+1) 0 : ℚ) / (k.factorial : ℚ) := by
    intro k
    rw [Nat.factorial_succ]; push_cast
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  simp only [hf]
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [← mul_right_inj' hn]
  have hs : (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1),
      (R m (k+1) 0 : ℚ) / (k.factorial : ℚ) * (1 / ((n - k).factorial : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (R m (k+1) 0 : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.cast_choose ℚ (by omega : k ≤ n)]
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [mul_sub, mul_left_comm _ ((m : ℚ) - 1), hs, Finset.sum_range_succ, Nat.choose_self,
    P_rec_q m n]
  field_simp
  ring

end ps
section ps2

theorem eq_exp_of_deriv (f : PowerSeries ℚ) (hd : d⁄dX ℚ f = f) (h0 : constantCoeff f = 1) :
    f = exp ℚ := by
  ext n
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := congrArg (coeff n) hd
    rw [coeff_derivative, ih] at h
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    field_simp at h
    linarith

theorem const_egfR (m : ℕ) : constantCoeff (egfR m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, egfR, coeff_mk]
  simp [R]

theorem egfR_isEGF (m : ℕ) (hm : 1 ≤ m) : IsEGF m (egfR m) := by
  refine ⟨const_egfR m, ?_⟩
  apply eq_exp_of_deriv
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hode := egf_ode (k + 1)
    set E := egfR (k + 1)
    have hdD : d⁄dX ℚ (C ((↑(k+1) : ℚ)) - C ((↑(k+1) : ℚ) - 1) * exp ℚ) =
        - (C ((↑(k+1) : ℚ) - 1) * exp ℚ) := by
      rw [map_sub, Derivation.leibniz, derivative_C, derivative_C, derivative_exp]
      simp
    rw [Derivation.leibniz, Derivation.leibniz_pow, hdD]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have hc : C ((↑(k+1) : ℚ)) = ((k+1 : ℕ) : PowerSeries ℚ) := map_natCast C (k+1)
    linear_combination (↑(k + 1) * E ^ k) * hode - E * E ^ k * hc
  · simp [const_egfR]

theorem unique_root (m : ℕ) (hm : 1 ≤ m) (B B' : PowerSeries ℚ) (hB : IsEGF m B)
    (hB' : IsEGF m B') : B = B' := by
  obtain ⟨h0, h1⟩ := hB
  obtain ⟨h0', h1'⟩ := hB'
  have hD : (C (m : ℚ) - C ((m : ℚ) - 1) * exp ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hpow : B ^ m = B' ^ m := mul_right_cancel₀ hD (h1.trans h1'.symm)
  have hg := geom_sum₂_mul B B' m
  rw [hpow, sub_self] at hg
  have hS : (∑ i ∈ Finset.range m, B ^ i * B' ^ (m - 1 - i)) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [map_sum, h0, h0'] at this
    omega
  have := (mul_eq_zero.mp hg).resolve_left hS
  exact sub_eq_zero.mp this

end ps2


end OMA.P_mo_496666

open OMA.S_mo_496666 PowerSeries OMA.P_mo_496666 in
theorem OMA.solution : type_of% @OMA.S_mo_496666.main := by
  intro m hm
  refine ⟨⟨egfR m, egfR_isEGF m hm⟩, ?_⟩
  intro B hB n
  rw [unique_root m hm B (egfR m) hB (egfR_isEGF m hm), egfR, coeff_mk]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
