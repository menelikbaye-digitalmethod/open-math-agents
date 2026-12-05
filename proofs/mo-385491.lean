import OMAStatements.S_mo_385491

/-!
# Log-convexity of Lassalle's sequence

Tewodros Amdeberhan asked this question about Michel Lassalle's sequence.
William Y. C. Chen, Jeremy J. F. Guo and Larry X. W. Wang proved
log-convexity of its Catalan normalization in Theorem 4.2 of
Zeta Functions and the Log-Behaviour of Combinatorial Sequences.
Here a formal series identifies the factorial normalization with weighted
walk moments. Finite Cauchy–Schwarz then proves the required inequality.
-/

/- The coefficient series and weighted nearest-neighbor walks. -/
namespace Lassalle

noncomputable def coeffB (k n : ℕ) : ℝ :=
  (-1:ℝ)^n * k.factorial / ((n.factorial:ℝ) * (n+k).factorial)

noncomputable def ser (k : ℕ) : PowerSeries ℝ := PowerSeries.mk (coeffB k)

noncomputable def weight (h : ℕ) : ℝ := 1 / (((h:ℝ)+2)*(h+3))

noncomputable def walk : ℕ → ℕ → ℝ
  | 0, h => if h=0 then 1 else 0
  | t+1, 0 => weight 0 * walk t 1
  | t+1, h+1 => walk t h + weight (h+1) * walk t (h+2)
termination_by structural t _ => t

theorem walk_above {t h : ℕ} (ht : t < h) : walk t h = 0 := by
  induction t generalizing h with
  | zero =>
    cases h with
    | zero => omega
    | succ h => simp [walk]
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [walk, ih (h := h) (by omega), ih (h := h+2) (by omega)]
      ring

end Lassalle

/- A contiguous relation obtained directly from the factorial coefficients. -/
namespace Lassalle
open PowerSeries

theorem ser_const (k : ℕ) : constantCoeff (ser k) = 1 := by
  simp [ser, constantCoeff_mk, coeffB, Nat.factorial_ne_zero]

private theorem coefficient_step (h n : ℕ) :
    coeffB (h+1) (n+1) = coeffB (h+2) (n+1) - weight h * coeffB (h+3) n := by
  simp only [coeffB, weight, pow_succ,
    show n+1+(h+1)=n+h+2 by omega, show n+1+(h+2)=n+h+3 by omega,
    show n+(h+3)=n+h+3 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hg : ((n+h).factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (h:ℝ)+2 ≠ 0 := by positivity
  have h₃ : (h:ℝ)+3 ≠ 0 := by positivity
  field_simp
  ring

theorem ser_step (h : ℕ) :
    ser (h+1) = ser (h+2) - C (weight h) * X * ser (h+3) := by
  rw [show C (weight h) * X * ser (h+3) = X * (C (weight h) * ser (h+3)) by ring]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, ser_const]
  | succ n =>
    simpa only [map_sub, coeff_succ_X_mul, coeff_C_mul, ser, coeff_mk]
      using coefficient_step h n

end Lassalle

/- Express the registered Catalan recurrence as one product of power series. -/
namespace Lassalle
open Finset PowerSeries OMA.S_mo_385491

private theorem cat_fact (j : ℕ) :
    (catalan j : ℝ) * j.factorial * (j+1).factorial = (2*j).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
  rw [show 2*j-j=j by omega, ← Nat.centralBinom_eq_two_mul_choose j,
    ← succ_mul_catalan_eq_centralBinom] at h
  have he : catalan j * j.factorial * (j+1).factorial = (2*j).factorial := by
    rw [Nat.factorial_succ]
    nlinarith only [h]
  exact_mod_cast he

private theorem coeff_one (n : ℕ) :
    coeffB 1 n = (-1:ℝ)^n * (catalan n : ℝ) / (2*n).factorial := by
  rw [coeffB, Nat.factorial_one, Nat.cast_one, mul_one]
  field_simp
  linear_combination -cat_fact n

private theorem coeff_two (n : ℕ) :
    coeffB 2 n = (-1:ℝ)^n * (catalan (n+1) : ℝ) / (2*n+1).factorial := by
  have h := cat_fact (n+1)
  rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
    Nat.factorial_succ n] at h
  push_cast at h
  have he : (catalan (n+1) : ℝ) * n.factorial * (n+2).factorial = 2*(2*n+1).factorial := by
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    linear_combination h
  rw [coeffB, Nat.factorial_two, Nat.cast_ofNat]
  field_simp
  linear_combination -he

private def binTerm (n k : ℕ) : ℝ :=
  ((2*n+1).choose (2*k+1):ℝ) * (A (k+1):ℝ) * (catalan (n-k):ℝ)

private theorem captured (n : ℕ) :
    (A (n+1):ℝ) + ∑ k ∈ range n, (-1:ℝ)^(n-k) * binTerm n k =
      (-1:ℝ)^n * (catalan (n+1):ℝ) := by
  by_cases hz : n=0
  · subst n
    norm_num [A]
  have hr : A (n+1) = (-1:ℤ)^n * catalan (n+1) +
      (-1:ℤ)^n * ∑ k ∈ range n, (-1:ℤ)^(k+1) * ((2*n+1).choose (2*k+1):ℤ) *
        A (k+1) * (catalan (n-k):ℤ) := by
    conv_lhs => rw [A]
    rw [if_neg (by omega), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, if_true, Nat.succ_ne_zero, if_false, zero_add,
      Nat.succ_sub_succ_eq_sub]
    rw [← Fin.sum_univ_eq_sum_range]
    congr 2
  have hR := congrArg (Int.cast : ℤ → ℝ) hr
  push_cast at hR
  rw [Finset.mul_sum] at hR
  have hsg (k : ℕ) (hk : k ≤ n) : (-1:ℝ)^n * (-1)^(k+1) = -(-1)^(n-k) := by
    rw [← pow_add, show n+(k+1)=(n-k)+2*k+1 by omega, pow_succ, pow_add, pow_mul]
    simp
  rw [hR]
  have hs : (∑ k ∈ range n, (-1:ℝ)^n * ((-1:ℝ)^(k+1) *
      ((2*n+1).choose (2*k+1):ℝ) * (A (k+1):ℝ) * (catalan (n-k):ℝ))) =
      -(∑ k ∈ range n, (-1:ℝ)^(n-k) * binTerm n k) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    dsimp [binTerm]
    linear_combination ((2*n+1).choose (2*k+1):ℝ) * (A (k+1):ℝ) *
      (catalan (n-k):ℝ) * hsg k (mem_range.mp hk).le
  rw [hs]
  ring

theorem seq_series :
    ser 1 * PowerSeries.mk (fun n => (A (n+1) : ℝ) / ((2*n+1).factorial : ℝ)) = ser 2 := by
  apply PowerSeries.ext
  intro n
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ser, PowerSeries.coeff_mk, coeff_two]
  apply (eq_div_iff (by positivity)).2
  rw [Finset.sum_mul, Finset.sum_range_succ]
  have ht : ∀ k ∈ range n,
      (A (k+1):ℝ)/(2*k+1).factorial * coeffB 1 (n-k) * (2*n+1).factorial =
        (-1:ℝ)^(n-k) * binTerm n k := by
    intro k hk
    rw [coeff_one, binTerm, Nat.cast_choose ℝ (by have := mem_range.mp hk; omega),
      show 2*n+1-(2*k+1)=2*(n-k) by have := mem_range.mp hk; omega]
    ring
  rw [Finset.sum_congr rfl ht]
  simp only [Nat.sub_self, coeffB, pow_zero, Nat.factorial_one, Nat.factorial_zero,
    zero_add, Nat.cast_one, mul_one, div_one]
  rw [div_mul_cancel₀ _ (show ((2*n+1).factorial:ℝ) ≠ 0 by positivity)]
  simpa only [add_comm] using captured n

end Lassalle

/- Identify the weighted returns by comparing all height series coefficientwise. -/
namespace Lassalle

open PowerSeries

private theorem walk_diagonal (h : ℕ) : walk h h = 1 := by
  induction h with
  | zero => simp [walk]
  | succ h ih =>
    rw [walk, ih, walk_above (t := h) (h := h+2) (by omega)]
    ring

private noncomputable def heightSeries (h : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => walk (2*n+h) h

private theorem height_zero :
    heightSeries 0 = 1 + C (weight 0) * X * heightSeries 1 := by
  ext n
  cases n with
  | zero =>
    simp only [heightSeries, coeff_mk, map_add, mul_assoc, coeff_C_mul,
      coeff_zero_X_mul, mul_zero, add_zero, coeff_zero_one]
    exact walk_diagonal 0
  | succ n =>
    simp only [heightSeries, coeff_mk, map_add, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, zero_add, Nat.add_zero]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, walk]

private theorem height_succ (h : ℕ) :
    heightSeries (h+1) = heightSeries h + C (weight (h+1)) * X * heightSeries (h+2) := by
  ext n
  cases n with
  | zero =>
    simp only [heightSeries, coeff_mk, map_add, mul_assoc, coeff_C_mul,
      coeff_zero_X_mul, mul_zero, add_zero, Nat.zero_add, walk_diagonal]
  | succ n =>
    simp only [heightSeries, coeff_mk, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    rw [show 2*(n+1)+(h+1) = (2*(n+1)+h)+1 by omega, walk]
    rw [show 2*(n+1)+h = 2*n+(h+2) by omega]

/-- Coefficient induction for the weighted walks and the adjacent Bessel series. -/
theorem walk_series_of_step (step : ∀ h : ℕ,
    ser (h+1) = ser (h+2) - C (weight h) * X * ser (h+3)) :
    ser 1 * PowerSeries.mk (fun n => walk (2*n) 0) = ser 2 := by
  let D : ℕ → PowerSeries ℝ := fun h => ser 1 * heightSeries h - ser (h+2)
  have d0 : D 0 = C (weight 0) * X * D 1 := by
    dsimp [D]
    rw [height_zero]
    linear_combination step 0
  have ds (h : ℕ) : D (h+1) = D h + C (weight (h+1)) * X * D (h+2) := by
    dsimp [D]
    rw [height_succ]
    linear_combination step (h+1)
  have vanish (n h : ℕ) : coeff n (D h) = 0 := by
    induction n generalizing h with
    | zero =>
      induction h with
      | zero => rw [d0, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero]
      | succ h ih =>
        rw [ds, map_add, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, ih]
    | succ n ih =>
      induction h with
      | zero => rw [d0, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih, mul_zero]
      | succ h ihh =>
        rw [ds, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih, ihh, mul_zero, add_zero]
  have hD : D 0 = 0 := PowerSeries.ext fun n => by simpa using vanish n 0
  apply sub_eq_zero.mp
  simpa only [D, heightSeries, Nat.add_zero, Nat.zero_add] using hD

end Lassalle

/- Self-adjointness of the walk recurrence and the finite Cauchy–Schwarz inequality. -/
namespace Lassalle

private theorem edge_nonneg (h : ℕ) : 0 ≤ weight h := by
  unfold weight
  positivity

theorem walk_nonneg (t h : ℕ) : 0 ≤ walk t h := by
  induction t generalizing h with
  | zero =>
    rw [walk]
    split <;> positivity
  | succ t ih =>
    cases h with
    | zero =>
      rw [walk]
      exact mul_nonneg (edge_nonneg _) (ih _)
    | succ h =>
      rw [walk]
      exact add_nonneg (ih _) (mul_nonneg (edge_nonneg _) (ih _))

private noncomputable def density : ℕ → ℝ
  | 0 => 1
  | h+1 => density h * weight h

private theorem density_nonneg (h : ℕ) : 0 ≤ density h := by
  induction h with
  | zero => exact zero_le_one
  | succ h ih => exact mul_nonneg ih (edge_nonneg h)

private noncomputable def pairing (N s t : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (N+1), density h * walk s h * walk t h

private theorem pairing_succ (N s t : ℕ) : pairing (N+1) s t =
    pairing N s t + density (N+1) * walk s (N+1) * walk t (N+1) := by
  exact Finset.sum_range_succ _ _

/-- Moving one time step between the two walks leaves only the term at the top edge. -/
private theorem pairing_boundary (N s t : ℕ) :
    pairing N (s+1) t - pairing N s (t+1) =
      density (N+1) * (walk s (N+1) * walk t N - walk s N * walk t (N+1)) := by
  induction N with
  | zero =>
    simp [pairing, density, walk]
    ring
  | succ N ih =>
    rw [pairing_succ, pairing_succ]
    have hd : density (N+1+1) = density (N+1) * weight (N+1) := rfl
    rw [hd]
    simp only [walk]
    linear_combination ih

private theorem pairing_moment (N s t : ℕ) (hn : s+t ≤ N) :
    pairing N s t = walk (s+t) 0 := by
  induction s generalizing t with
  | zero =>
    simp [pairing, walk, density, Finset.sum_ite_eq', ite_mul, mul_ite]
  | succ s ih =>
    have h := pairing_boundary N s t
    rw [walk_above (t := s) (h := N+1) (by omega), walk_above (t := t) (h := N+1) (by omega)] at h
    have he : pairing N (s+1) t = pairing N s (t+1) := by linarith
    rw [he, ih (t+1) (by omega)]
    congr 1
    omega

theorem walk_convex (m : ℕ) :
    walk (2*(m+1)) 0 ^ 2 ≤ walk (2*m) 0 * walk (2*(m+2)) 0 := by
  let N := 2*(m+2)
  have cs : pairing N m (m+2) ^ 2 ≤ pairing N m m * pairing N (m+2) (m+2) := by
    unfold pairing
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro h _
      exact mul_nonneg (mul_nonneg (density_nonneg _) (walk_nonneg _ _)) (walk_nonneg _ _)
    · intro h _
      exact mul_nonneg (mul_nonneg (density_nonneg _) (walk_nonneg _ _)) (walk_nonneg _ _)
    · intro h _
      exact le_of_eq (by ring)
  rw [pairing_moment N m (m+2) (by dsimp [N]; omega),
      pairing_moment N m m (by dsimp [N]; omega),
      pairing_moment N (m+2) (m+2) (by dsimp [N]; omega)] at cs
  convert cs using 1 <;> congr 2 <;> omega

end Lassalle

/- Restore the odd factorials and return to the original integer sequence. -/
namespace Lassalle
open OMA.S_mo_385491 PowerSeries

private theorem identified (m : ℕ) :
    (A (m+1) : ℝ) = ((2*m+1).factorial : ℝ) * walk (2*m) 0 := by
  have hs : ser 1 ≠ 0 := fun h => by
    have hz := ser_const 1
    rw [h, map_zero] at hz
    exact zero_ne_one hz
  have he := mul_left_cancel₀ hs (seq_series.trans (walk_series_of_step ser_step).symm)
  have hc := congrArg (fun F : PowerSeries ℝ => coeff m F) he
  simp only [coeff_mk] at hc
  rw [mul_comm]
  exact (div_eq_iff (by positivity : ((2*m+1).factorial : ℝ) ≠ 0)).mp hc

private theorem factorial_convex (b : ℕ) :
    (((b+2).factorial : ℝ))^2 ≤ (b.factorial : ℝ) * (b+4).factorial := by
  have h : (b+2)*(b+1) ≤ (b+4)*(b+3) := Nat.mul_le_mul (by omega) (by omega)
  have hi : ((b:ℝ)+2)*(b+1) ≤ ((b:ℝ)+4)*(b+3) := by exact_mod_cast h
  have hn : 0 ≤ ((b:ℝ)+2)*((b:ℝ)+1)*(b.factorial:ℝ)^2 := by positivity
  have ht := mul_le_mul_of_nonneg_right hi hn
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  convert ht using 1 <;> first | rfl | ring

private theorem adjacent (m : ℕ) :
    (A (m+2) : ℝ)^2 ≤ (A (m+1) : ℝ) * A (m+3) := by
  rw [identified m, identified (m+1), identified (m+2)]
  have h := factorial_convex (2*m+1)
  have hf : (((2*(m+1)+1).factorial : ℝ))^2 ≤
      ((2*m+1).factorial : ℝ) * (2*(m+2)+1).factorial := by
    simpa only [show 2*(m+1)+1=2*m+1+2 by omega,
      show 2*(m+2)+1=2*m+1+4 by omega] using h
  have hall := mul_le_mul hf (walk_convex m) (sq_nonneg (walk (2*(m+1)) 0)) (by positivity)
  convert hall using 1 <;> first | rfl | ring

end Lassalle

theorem OMA.solution : type_of% @OMA.S_mo_385491.main := by
  intro n hn
  have h := Lassalle.adjacent (n-2)
  rw [show n-2+1=n-1 by omega, show n-2+2=n by omega, show n-2+3=n+1 by omega] at h
  have h' : (OMA.S_mo_385491.A n)^2 ≤
      OMA.S_mo_385491.A (n-1) * OMA.S_mo_385491.A (n+1) := by exact_mod_cast h
  rw [mul_comm]
  exact sub_nonneg.mpr h'
