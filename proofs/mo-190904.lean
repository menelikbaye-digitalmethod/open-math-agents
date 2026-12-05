import OMAStatements.S_mo_190904

open Finset

open OMA.S_mo_190904

namespace Mo190904Aux

lemma ratio_succ (d k : ℕ) :
    ratio (d + 1) k =
      ((d : ℝ) + 1) * ((d : ℝ) + 2) /
        (((d : ℝ) + k + 1) * ((d : ℝ) + k + 2)) := by
  induction k with
  | zero =>
    simp only [ratio, range_zero, prod_empty, Nat.cast_zero, add_zero]
    symm
    exact div_self (by positivity)
  | succ k ih =>
    rw [ratio, prod_range_succ, ← ratio, ih]
    push_cast
    have h₁ : (d : ℝ) + k + 1 ≠ 0 := by positivity
    have h₂ : (d : ℝ) + k + 2 ≠ 0 := by positivity
    have h₃ : (d : ℝ) + 1 + 2 + k ≠ 0 := by positivity
    field_simp
    <;> ring

lemma hasDerivAt_poly (s : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v => ∑ k ∈ s, c k * v ^ (n + k))
      (∑ k ∈ s, c k * ((n + k : ℕ) : ℝ) * u ^ (n + k - 1)) u := by
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [mul_assoc] using (hasDerivAt_pow (n + k) u).const_mul (c k)

end Mo190904Aux

open Mo190904Aux

theorem OMA.solution : type_of% @OMA.S_mo_190904.main := by
  intro x t _
  cases x with
  | zero =>
    have hzero (k : ℕ) (hk : k ≠ 0) : ratio 0 k = 0 := by
      apply prod_eq_zero (i := 0)
      · exact mem_range.mpr (Nat.pos_of_ne_zero hk)
      · simp
    have hfun : hypergeom 0 t = id := by
      funext u
      unfold hypergeom
      rw [sum_eq_single 0]
      · simp [ratio]
      · intro k _ hk
        simp [hzero k hk]
      · simp
    rw [hfun]
    exact convexOn_id (convex_Ioo (0 : ℝ) 1)
  | succ d =>
    let n := t - (d + 1)
    let s := range (n + 1)
    let c : ℕ → ℝ := fun k => ratio (d + 1) k * (n.choose k : ℝ) * (-1 : ℝ) ^ k
    let f₁ : ℝ → ℝ := fun u =>
      ∑ k ∈ s, (c k * ((d + 2 + k : ℕ) : ℝ)) * u ^ (d + 1 + k)
    let f₂ : ℝ → ℝ := fun u =>
      ∑ k ∈ s, (c k * ((d + 2 + k : ℕ) : ℝ)) * ((d + 1 + k : ℕ) : ℝ) * u ^ (d + k)
    have hf : hypergeom (d + 1) t = fun u => ∑ k ∈ s, c k * u ^ (d + 2 + k) := by
      funext u
      unfold hypergeom
      change u ^ (d + 2) * (∑ k ∈ s, ratio (d + 1) k * (n.choose k : ℝ) * (-u) ^ k) = _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [show -u = (-1 : ℝ) * u by ring, mul_pow, pow_add]
      dsimp [c]
      ring
    have h₁ (u : ℝ) : HasDerivAt (hypergeom (d + 1) t) (f₁ u) u := by
      rw [hf]
      convert hasDerivAt_poly s c (d + 2) u using 1
      apply sum_congr rfl
      intro k _
      rw [show d + 2 + k - 1 = d + 1 + k by omega]
    have h₂ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
      convert hasDerivAt_poly s (fun k => c k * ((d + 2 + k : ℕ) : ℝ)) (d + 1) u using 1
      apply sum_congr rfl
      intro k _
      rw [show d + 1 + k - 1 = d + k by omega]
    have hf₂ (u : ℝ) : f₂ u = ((d : ℝ) + 1) * ((d : ℝ) + 2) * u ^ d * (1 - u) ^ n := by
      rw [sub_eq_add_neg, add_comm (1 : ℝ), add_pow, mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [c, one_pow, mul_one, ratio_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        show -u = (-1 : ℝ) * u by ring, mul_pow, pow_add]
      have h₁ : (d : ℝ) + k + 1 ≠ 0 := by positivity
      have h₂ : (d : ℝ) + k + 2 ≠ 0 := by positivity
      field_simp
      <;> ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo (0 : ℝ) 1)
      (fun u _ => (h₁ u).continuousAt.continuousWithinAt)
      (fun u _ => (h₁ u).hasDerivWithinAt)
      (fun u _ => (h₂ u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Ioo] at hu
    rw [hf₂]
    have hu₀ := hu.1
    have hu₁ : 0 < 1 - u := sub_pos.mpr hu.2
    positivity
