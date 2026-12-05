import OMAStatements.S_oeis_a084262

/-! In the variable y = x/(1-x) the continued fraction is the Stieltjes fraction
1/(1 - y/(1 - 2y/(1 - 3y/...))), whose tail products R(d) = T(0)*...*T(d) are
sum_n C(2n+d, d)*(2n-1)!!*y^n. Composing with y = x/(1-x) and dividing by 1-x is the binomial transform,
so the candidate tail products are E(d) = (1-x)*sum_N A(N,d)*x^N with A(N,d) = sum_n C(N,n)*c(n,d) and
c(n,d) = C(2n+d, d)*(2n-1)!!. They satisfy the same three-term relations as the products of the given
tails, which determine them coefficient by coefficient; at d = 0 this gives T(0) = (1-x)*sum a(N)*x^N. -/

open PowerSeries

namespace A084262Aux

open OMA.S_oeis_a084262

theorem df_succ (n : ℕ) :
    ((Nat.doubleFactorial (2 * (n + 1) - 1) : ℕ) : ℚ) = (2 * (n : ℚ) + 1) * (Nat.doubleFactorial (2 * n - 1) : ℕ) := by
  rcases n with _ | m
  · simp
  · rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast
    ring

noncomputable def cc (n d : ℕ) : ℚ := ((2 * n + d).choose d : ℚ) * (Nat.doubleFactorial (2 * n - 1) : ℕ)

theorem Y0 (n : ℕ) : cc (n + 1) 0 = cc n 1 := by
  unfold cc
  rw [df_succ, Nat.choose_zero_right, show 2 * n + 1 = (2 * n) + 1 from rfl, Nat.choose_one_right]
  push_cast
  ring

theorem Y1 (n e : ℕ) : cc (n + 1) (e + 1) - cc (n + 1) e = ((e : ℚ) + 2) * cc n (e + 2) := by
  unfold cc
  rw [df_succ, show 2 * (n + 1) + (e + 1) = (2 * n + e + 2) + 1 by ring,
    show 2 * (n + 1) + e = 2 * n + e + 2 by ring, show 2 * n + (e + 2) = 2 * n + e + 2 by ring,
    Nat.choose_succ_succ (2 * n + e + 2) e]
  have h := Nat.choose_succ_right_eq (2 * n + e + 2) (e + 1)
  rw [show 2 * n + e + 2 - (e + 1) = 2 * n + 1 by omega] at h
  have h' : (((2 * n + e + 2).choose (e + 1 + 1) : ℕ) : ℚ) * ((e : ℚ) + 2) =
      (((2 * n + e + 2).choose (e + 1) : ℕ) : ℚ) * (2 * (n : ℚ) + 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at this
    linarith
  push_cast
  simp only [Nat.succ_eq_add_one] at *
  rw [show e + 2 = e + 1 + 1 by ring]
  linear_combination (-((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℚ)) * h'

noncomputable def AA (N d : ℕ) : ℚ := ∑ n ∈ Finset.range (N + 1), (N.choose n : ℚ) * cc n d

noncomputable def Aser (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun N => AA N d)

theorem BT (f : ℕ → ℚ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1 + 1), ((M + 1).choose n : ℚ) * f n =
      ∑ n ∈ Finset.range (M + 1), (M.choose n : ℚ) * f n +
        ∑ n ∈ Finset.range (M + 1), (M.choose n : ℚ) * f (n + 1) := by
  have h1 : ∑ n ∈ Finset.range (M + 1 + 1), ((M + 1).choose n : ℚ) * f n =
      ∑ n ∈ Finset.range (M + 1), ((M + 1).choose (n + 1) : ℚ) * f (n + 1) + f 0 := by
    rw [Finset.sum_range_succ']
    simp
  have h2 : ∀ n, ((M + 1).choose (n + 1) : ℚ) = M.choose n + M.choose (n + 1) := fun n => by
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h3 : ∑ n ∈ Finset.range (M + 1), (M.choose n : ℚ) * f n =
      ∑ n ∈ Finset.range M, (M.choose (n + 1) : ℚ) * f (n + 1) + f 0 := by
    rw [Finset.sum_range_succ']
    simp
  have h4 : ∑ n ∈ Finset.range (M + 1), (M.choose (n + 1) : ℚ) * f (n + 1) =
      ∑ n ∈ Finset.range M, (M.choose (n + 1) : ℚ) * f (n + 1) := by
    rw [Finset.sum_range_succ]
    simp [Nat.choose_succ_self]
  rw [h1, h3]
  simp only [h2, add_mul, Finset.sum_add_distrib]
  rw [h4]
  ring

theorem AA_succ (M d : ℕ) :
    AA (M + 1) d = AA M d + ∑ n ∈ Finset.range (M + 1), (M.choose n : ℚ) * cc (n + 1) d := by
  unfold AA
  exact BT (fun n => cc n d) M

theorem AA_zero (d : ℕ) : AA 0 d = 1 := by
  simp [AA, cc]

theorem Arel0 : (1 - X) * Aser 0 = 1 + X * Aser 1 := by
  ext N
  rcases N with _ | M
  · simp [Aser, AA_zero]
  · have e : (1 - X) * Aser 0 = Aser 0 - X * Aser 0 := by ring
    rw [e, map_sub, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_one, if_neg (by omega)]
    simp only [Aser, coeff_mk]
    rw [AA_succ]
    unfold AA
    simp only [Y0]
    ring

theorem Arels (e : ℕ) :
    (1 - X) * Aser (e + 1) = (1 - X) * Aser e + C ((e : ℚ) + 2) * X * Aser (e + 2) := by
  ext N
  rcases N with _ | M
  · simp [Aser, AA_zero]
  · have h : (1 - X) * Aser (e + 1) - ((1 - X) * Aser e + C ((e : ℚ) + 2) * X * Aser (e + 2)) =
        Aser (e + 1) - Aser e - X * (Aser (e + 1) - Aser e + C ((e : ℚ) + 2) * Aser (e + 2)) := by ring
    rw [← sub_eq_zero, ← map_sub, h, map_sub, map_sub, coeff_succ_X_mul, map_add (coeff M),
      map_sub (coeff M), coeff_C_mul]
    simp only [Aser, coeff_mk]
    rw [AA_succ, AA_succ]
    have hs : ∑ n ∈ Finset.range (M + 1), (M.choose n : ℚ) * cc (n + 1) (e + 1) -
        ∑ n ∈ Finset.range (M + 1), (M.choose n : ℚ) * cc (n + 1) e =
        ((e : ℚ) + 2) * AA M (e + 2) := by
      unfold AA
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_sub, Y1]
      ring
    linear_combination hs

theorem dvd_cancel1 {m : ℕ} {F : ℚ⟦X⟧} (h : X ^ m ∣ F * (1 - X)) : X ^ m ∣ F := by
  have hu : (1 - X : ℚ⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have e : F = F * (1 - X) * (1 - X)⁻¹ := by rw [mul_assoc, hu, mul_one]
  rw [e]
  exact dvd_mul_of_dvd_left h _

theorem dvd_u {m : ℕ} {F : ℚ⟦X⟧} (q : ℚ) (h : X ^ m ∣ F) : X ^ (m + 1) ∣ C q * X * F := by
  obtain ⟨G, hG⟩ := h
  exact ⟨C q * G, by rw [hG]; ring⟩

end A084262Aux

open OMA.S_oeis_a084262 A084262Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a084262.main := by
  intro T W Z hW hZ hT
  have hrel : ∀ k, T k * ((1 - X) - C ((k : ℚ) + 1) * X * T (k + 1)) = 1 - X := fun k => by
    linear_combination ((1 - X) - C ((k : ℚ) + 1) * X * T (k + 1)) * hT k + T (k + 1) * hZ k +
      Z k * hW k
  let P : ℕ → ℚ⟦X⟧ := fun d => ∏ i ∈ Finset.range (d + 1), T i
  let E : ℕ → ℚ⟦X⟧ := fun d => (1 - X) * Aser d
  have P0 : P 0 = T 0 := by simp [P]
  have Ps : ∀ d, P (d + 1) = P d * T (d + 1) := fun d => Finset.prod_range_succ _ _
  have hc : ∀ d : ℕ, C (((d + 1 : ℕ) : ℚ) + 1) = C ((d : ℚ) + 2) := fun d => by
    congr 1
    push_cast
    ring
  have PE0 : P 0 * (1 - X) = (1 - X) + C (((0 : ℕ) : ℚ) + 1) * X * P 1 := by
    rw [Ps 0, P0]
    linear_combination hrel 0
  have PEs : ∀ d, P (d + 1) * (1 - X) = (1 - X) * P d + C ((d : ℚ) + 2) * X * P (d + 2) := fun d => by
    rw [show d + 2 = (d + 1) + 1 by ring, Ps (d + 1), Ps d, ← hc d]
    linear_combination (P d) * hrel (d + 1)
  have EE0 : E 0 * (1 - X) = (1 - X) + C (((0 : ℕ) : ℚ) + 1) * X * E 1 := by
    simp only [E]
    rw [show C (((0 : ℕ) : ℚ) + 1) = (1 : ℚ⟦X⟧) by simp]
    linear_combination (1 - X) * Arel0
  have EEs : ∀ d, E (d + 1) * (1 - X) = (1 - X) * E d + C ((d : ℚ) + 2) * X * E (d + 2) := fun d => by
    simp only [E]
    linear_combination (1 - X) * Arels d
  let D : ℕ → ℚ⟦X⟧ := fun d => P d - E d
  have D0 : D 0 * (1 - X) = C (((0 : ℕ) : ℚ) + 1) * X * D 1 := by
    simp only [D]
    linear_combination PE0 - EE0
  have Ds : ∀ d, D (d + 1) * (1 - X) = (1 - X) * D d + C ((d : ℚ) + 2) * X * D (d + 2) := fun d => by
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
        apply dvd_cancel1
        rw [D0]
        exact dvd_u _ (ih 1)
      | succ d ihd =>
        apply dvd_cancel1
        rw [Ds d]
        exact dvd_add (dvd_mul_of_dvd_right ihd _) (dvd_u _ (ih (d + 2)))
  have hD0 : D 0 = 0 := by
    ext n
    have h := hdvd (n + 1) 0
    rw [PowerSeries.X_pow_dvd_iff] at h
    simpa using h n (by omega)
  have hT0 : T 0 = (1 - X) * Aser 0 := by
    have h : P 0 - E 0 = 0 := hD0
    rw [P0] at h
    simp only [E] at h
    linear_combination h
  have hA : PowerSeries.mk (fun n => (a n : ℚ)) = Aser 0 := by
    ext N
    simp only [coeff_mk, Aser, AA, cc, a]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    simp
  rw [hT0, hA]
