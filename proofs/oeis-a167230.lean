import OMAStatements.S_oeis_a167230

/-!
Proof of Gerald McGarvey's A167230 conjecture for the statement in PR 45878.
The matrix power identity is David Callan's (arXiv:math/0610932, Corollary 3).
Robert Leshner's earlier Lean proof in PR 45878 used its binary-coordinate
factorization and the Bell moment recurrence. Here the power induction factors
the intermediate bit sum directly, and the exponential series is evaluated
at an individual entry. The parity computation uses Mathlib's Lucas theorem.
-/

namespace A167230Proof
open OMA.S_oeis_a167230 Finset

theorem parity (w r c : ℕ) (hr : r < 2^w) (hc : c < 2^w) :
    S w (bits w r) (bits w c) = ((r.choose c % 2 : ℕ) : ℝ) := by
  have digit (a b : ℕ) : (a % 2).choose (b % 2) =
      if b % 2 = 1 → a % 2 = 1 then 1 else 0 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
  rw [show r.choose c % 2 = _ from Choose.lucas_theorem_nat (p := 2) hr hc,
    ← Fin.prod_univ_eq_prod_range]
  simp_rw [digit]
  rw [Fintype.prod_ite_zero]
  simp only [S, contained, bits, decide_eq_true_eq, prod_const_one]
  split <;> simp_all

/-- One binary-coordinate factor in Callan's product formula. The coordinatewise
factorization also appears in Robert Leshner's proof in PR 45878. -/
def digitWeight (z : ℝ) (r c : Bool) : ℝ :=
  if c = true → r = true then if r ≠ c then z else 1 else 0

theorem product_weights {w : ℕ} (z : ℝ) (r c : Bits w) :
    ∏ i, digitWeight z (r i) (c i) = if contained r c then z ^ diff r c else 0 := by
  unfold digitWeight
  rw [Fintype.prod_ite_zero]
  simp only [prod_ite, prod_const, one_pow, mul_one, diff]
  by_cases h : contained r c
  · rw [if_pos h, if_pos (show ∀ i, c i = true → r i = true from h)]
  · rw [if_neg h, if_neg (show ¬∀ i, c i = true → r i = true from h)]

theorem powerEntry (w m : ℕ) (r c : Bits w) :
    (S w ^ m) r c = if contained r c then (m : ℝ) ^ diff r c else 0 := by
  rw [← product_weights]
  induction m generalizing r c with
  | zero =>
    have hz (a b : Bool) : digitWeight 0 a b = if a = b then 1 else 0 := by
      cases a <;> cases b <;> simp [digitWeight]
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, hz, Fintype.prod_ite_zero,
      prod_const_one, funext_iff]
  | succ m ih =>
    have hS (a b : Bits w) : S w a b = ∏ i, digitWeight 1 (a i) (b i) := by
      simp [product_weights, S]
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, hS, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin w) (b : Bool) =>
      digitWeight m (r i) b * digitWeight 1 b (c i))]
    apply prod_congr rfl
    intro i _
    cases r i <;> cases c i <;> simp [digitWeight, add_comm]

/-- Shift the factorial in each positive moment, then apply the Bell recurrence. -/
theorem moments (d : ℕ) : HasSum (fun k : ℕ => (k : ℝ)^d / k.factorial)
    (Real.exp 1 * (d.bell : ℝ)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    | succ d =>
      rw [← hasSum_nat_add_iff' 1]
      simp only [sum_range_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), zero_div, sub_zero]
      have sums := hasSum_sum (s := range (d+1)) fun i _ =>
        (ih (d-i) (by omega)).mul_right (d.choose i : ℝ)
      convert sums using 1 <;> try rfl
      · funext k
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        rw [mul_comm ((k : ℝ)+1) (k.factorial : ℝ), mul_div_mul_right _ _ (by positivity),
          add_comm (k : ℝ) 1, add_pow, sum_div]
        simp [div_mul_eq_mul_div₀]
      · rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
        push_cast
        simp [mul_sum, mul_left_comm, mul_comm, mul_assoc]

theorem scaledEntry (w : ℕ) (r c : Bits w) :
    Real.exp (-1) * NormedSpace.exp (S w) r c =
    if contained r c then ((diff r c).bell : ℝ) else 0 := by
  have entry : (∑' m : ℕ, (m.factorial : ℝ)⁻¹ * (S w ^ m) r c) =
      NormedSpace.exp (S w) r c := by
    open scoped Matrix.Norms.Operator in
      exact (Pi.hasSum.mp (Pi.hasSum.mp
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (S w)) r) c).tsum_eq
  rw [← entry]
  by_cases h : contained r c
  · simp [powerEntry, h, ← div_eq_inv_mul, (moments _).tsum_eq, Real.exp_neg]
  · simp [powerEntry, h]

end A167230Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a167230.main :=
  ⟨A167230Proof.parity, A167230Proof.scaledEntry⟩
