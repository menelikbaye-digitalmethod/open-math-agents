import OMAStatements.S_mo_450857
import Mathlib

/-!
Proof of the conjecture of MathOverflow question 450857: the coefficients of the reciprocal of
the multi-continued fraction G(0) are a(n) = Sum_k E2(n,k) 2^k (OEIS A112487).

Step 1, a family of series in an auxiliary variable s. Put W = 1 - s, B = 1 - 2 s and let Bi be
the inverse of B. Define

  c_n = Sum_{k=0..n} E2(n,k) 2^k W^k Bi^(2n+1).

Then c_0 = Bi, the constant coefficient of c_n is a(n) (`coeff_zero_c`), and

  B c_(n+1) = W (d/ds) c_n                                  (`B_mul_c_succ`).

Indeed, since (d/ds) W = -1, (d/ds) Bi = 2 Bi^2 and B = 2 W - 1,

  W (d/ds) (W^k Bi^(2n+1)) = B (k W^k Bi^(2n+3) + 2 (2n+1-k) W^(k+1) Bi^(2n+3))

(`W_mul_deriv_f`), and the recurrence of E2 collects the right sides into B c_(n+1)
(`sum_w_succ`). So one differentiation step (W/B) d/ds reproduces the recurrence of E2.

Step 2. Let u(n,j) be the coefficient of s^j in c_n. Comparing coefficients in B Bi = 1 and in
the identity of step 1 gives

  u(0,0) = 1,  u(0,j+1) = 2 u(0,j),  u(n+1,0) = u(n,1),
  u(n+1,j+1) = 2 u(n+1,j) + (j+2) u(n,j+2) - (j+1) u(n,j+1),

and u(n,0) = a(n).

Step 3, back to the variable x. Let X_j = Sum_n u(n,j) x^n (`Xs j`) and
Y_j = X_j - (j+1) x X_(j+1) (`Ys j`). The relations of step 2 say exactly that

  Y_(j+1) = Y_j + X_j   and   Y_0 = 1                       (`Ys_succ`, `Ys_zero`),

and X_0 is the generating function of a(n). Consequently X_j / Y_j satisfies the recurrence of
1/G(j): with t = (j+1) x X_(j+1) / Y_(j+1) one has (1 + t)/(1 - t) = X_j / Y_j.

Step 4, the truncations. By induction on the depth m, x^(m+1) divides G m j * X_j - Y_j for all
j (`G_approx`). For m = 0 this is the definition of Y_j. For the step put g = G m (j+1) and
d = 1 + (j+1) x / g, so that G (m+1) j = (1 - (j+1) x / g) / d; then

  G (m+1) j * X_j - Y_j = ((j+1) x / (d g)) (g X_(j+1) - Y_(j+1)),

by the two relations of step 3. For j = 0 this gives that x^(m+1) divides G m 0 * X_0 - 1, hence
also X_0 - 1 / G m 0, so the coefficients of x^n of 1 / G m 0 and of X_0 agree for all n <= m.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_450857

open Finset PowerSeries

/-! The second-order Eulerian numbers. -/

lemma E2_succ_zero (n : ℕ) : E2 (n + 1) 0 = 0 := by rw [E2]

lemma E2_zero_succ (k : ℕ) : E2 0 (k + 1) = 0 := by rw [E2]

lemma E2_succ_succ (n k : ℕ) :
    E2 (n + 1) (k + 1) =
      ((k : ℤ) + 1) * E2 n (k + 1) + (2 * ((n : ℤ) + 1) - ((k : ℤ) + 1)) * E2 n k := by
  rw [E2]

lemma E2_eq_zero : ∀ n k : ℕ, n < k → E2 n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact E2_zero_succ k
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [E2_succ_succ, ih (k + 1) (by omega), ih k (by omega), mul_zero, mul_zero, add_zero]

/-- The weight `E2(n,k) 2^k` as a rational number. -/
def w (n k : ℕ) : ℚ := (E2 n k : ℚ) * 2 ^ k

lemma w_succ_zero (n : ℕ) : w (n + 1) 0 = 0 := by
  rw [w, E2_succ_zero]
  simp

lemma w_top (n : ℕ) : w n (n + 1) = 0 := by
  rw [w, E2_eq_zero n (n + 1) (Nat.lt_succ_self n)]
  simp

lemma w_succ_succ (n k : ℕ) :
    w (n + 1) (k + 1) =
      ((k : ℚ) + 1) * w n (k + 1) + 2 * (2 * (n : ℚ) + 1 - k) * w n k := by
  unfold w
  rw [E2_succ_succ]
  push_cast
  ring

/-- The recurrence of `E2`, summed against an arbitrary sequence `g`. -/
lemma sum_w_succ (n : ℕ) (g : ℕ → PowerSeries ℚ) :
    ∑ k ∈ range (n + 1 + 1), C (w (n + 1) k) * g k =
      ∑ k ∈ range (n + 1),
        C (w n k) * (C (k : ℚ) * g k + C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * g (k + 1)) := by
  have hC : ∀ k : ℕ, C (w (n + 1) (k + 1)) =
      (C (k : ℚ) + 1) * C (w n (k + 1)) +
        C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * C (w n k) := by
    intro k
    rw [w_succ_succ]
    simp only [map_add, map_mul, map_sub, map_one]
  have hF : ∑ k ∈ range (n + 1), (C (k : ℚ) + 1) * C (w n (k + 1)) * g (k + 1) =
      ∑ k ∈ range (n + 1), C (k : ℚ) * C (w n k) * g k := by
    have h1 := sum_range_succ' (fun k : ℕ => C (k : ℚ) * C (w n k) * g k) (n + 1)
    have h2 := sum_range_succ (fun k : ℕ => C (k : ℚ) * C (w n k) * g k) (n + 1)
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, map_add,
      map_one] at h1
    simp only [w_top, map_zero, mul_zero, zero_mul, add_zero] at h2
    rw [← h1, h2]
  have hsum : ∀ k ∈ range (n + 1), C (w (n + 1) (k + 1)) * g (k + 1) =
      (C (k : ℚ) + 1) * C (w n (k + 1)) * g (k + 1) +
        C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * C (w n k) * g (k + 1) := by
    intro k _
    rw [hC k, add_mul]
  rw [sum_range_succ' (fun k : ℕ => C (w (n + 1) k) * g k) (n + 1), w_succ_zero, map_zero,
    zero_mul, add_zero, sum_congr rfl hsum, sum_add_distrib, hF, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-! Step 1: the series `c n` in the auxiliary variable. -/

/-- `1 - s`. -/
noncomputable def W : PowerSeries ℚ := 1 - X

/-- `1 - 2 s`. -/
noncomputable def B : PowerSeries ℚ := 1 - C 2 * X

/-- `1 / (1 - 2 s)`. -/
noncomputable def Bi : PowerSeries ℚ := B⁻¹

lemma constantCoeff_W : constantCoeff W = 1 := by simp [W]

lemma constantCoeff_B : constantCoeff B = 1 := by simp [B]

lemma constantCoeff_Bi : constantCoeff Bi = 1 := by
  rw [Bi, constantCoeff_inv, constantCoeff_B, inv_one]

lemma B_mul_Bi : B * Bi = 1 := by
  rw [Bi]
  exact PowerSeries.mul_inv_cancel B (by rw [constantCoeff_B]; exact one_ne_zero)

lemma B_eq : B = C 2 * W - 1 := by
  have h2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  rw [B, W, h2]
  ring

lemma deriv_W : derivative ℚ W = -1 := by simp [W]

lemma deriv_B : derivative ℚ B = -C 2 := by simp [B]

lemma deriv_Bi : derivative ℚ Bi = C 2 * Bi ^ 2 := by
  rw [Bi, derivative_inv', deriv_B]
  ring

lemma W_mul_deriv_W_pow (k : ℕ) : W * derivative ℚ (W ^ k) = -(C (k : ℚ) * W ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, deriv_W, smul_eq_mul, smul_eq_mul, Nat.cast_succ, map_add,
      map_one]
    linear_combination W * ih

lemma deriv_Bi_pow (r : ℕ) : derivative ℚ (Bi ^ r) = C 2 * C (r : ℚ) * Bi ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Derivation.leibniz, ih, deriv_Bi, smul_eq_mul, smul_eq_mul, Nat.cast_succ,
      map_add, map_one]
    ring

/-- One step of `W d/ds` on `W^k Bi^(2n+1)`. -/
lemma W_mul_deriv_f (n k : ℕ) :
    W * derivative ℚ (W ^ k * Bi ^ (2 * n + 1)) =
      B * (C (k : ℚ) * (W ^ k * Bi ^ (2 * n + 3)) +
        C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * (W ^ (k + 1) * Bi ^ (2 * n + 3))) := by
  have h1 := W_mul_deriv_W_pow k
  have h2 := deriv_Bi_pow (2 * n + 1)
  have h3 : (C ((2 * n + 1 : ℕ) : ℚ) : PowerSeries ℚ) = C 2 * C (n : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_one]
  rw [h3] at h2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h2]
  linear_combination (Bi ^ (2 * n + 1)) * h1 +
    (-(C (k : ℚ) * W ^ k * Bi ^ (2 * n + 2))
      - C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * W ^ (k + 1) * Bi ^ (2 * n + 2)
      + C (k : ℚ) * W ^ k * Bi ^ (2 * n + 1)) * B_mul_Bi +
    (-(C (k : ℚ) * W ^ k * Bi ^ (2 * n + 2))) * B_eq

/-- `c n = Sum_{k=0..n} E2(n,k) 2^k W^k Bi^(2n+1)`. -/
noncomputable def c (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (n + 1), C (w n k) * (W ^ k * Bi ^ (2 * n + 1))

lemma c_zero : c 0 = Bi := by
  simp [c, w, E2]

lemma coeff_zero_c (n : ℕ) : coeff 0 (c n) = (a n : ℚ) := by
  rw [coeff_zero_eq_constantCoeff_apply, c, map_sum, a, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [w, constantCoeff_W, constantCoeff_Bi]

lemma B_mul_c_succ (n : ℕ) : B * c (n + 1) = W * derivative ℚ (c n) := by
  unfold c
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 from by omega,
    sum_w_succ n (fun k => W ^ k * Bi ^ (2 * n + 3)), map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  linear_combination (-(C (w n k))) * W_mul_deriv_f n k

/-! Step 2: the coefficients `u n j` of `c n`. -/

lemma coeff_succ_B_mul (j : ℕ) (g : PowerSeries ℚ) :
    coeff (j + 1) (B * g) = coeff (j + 1) g - 2 * coeff j g := by
  have h : B * g = g - C 2 * (X * g) := by
    unfold B
    ring
  rw [h, map_sub, coeff_C_mul, coeff_succ_X_mul]

lemma coeff_zero_B_mul (g : PowerSeries ℚ) : coeff 0 (B * g) = coeff 0 g := by
  have h : B * g = g - C 2 * (X * g) := by
    unfold B
    ring
  rw [h, map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

lemma coeff_succ_W_mul (j : ℕ) (g : PowerSeries ℚ) :
    coeff (j + 1) (W * g) = coeff (j + 1) g - coeff j g := by
  have h : W * g = g - X * g := by
    unfold W
    ring
  rw [h, map_sub, coeff_succ_X_mul]

lemma coeff_zero_W_mul (g : PowerSeries ℚ) : coeff 0 (W * g) = coeff 0 g := by
  have h : W * g = g - X * g := by
    unfold W
    ring
  rw [h, map_sub, coeff_zero_X_mul, sub_zero]

/-- The coefficient of `s^j` in `c n`. -/
noncomputable def u (n j : ℕ) : ℚ := coeff j (c n)

lemma u_zero_right (n : ℕ) : u n 0 = (a n : ℚ) := coeff_zero_c n

lemma u_zero_zero : u 0 0 = 1 := by
  rw [u, c_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_Bi]

lemma u_zero_succ (j : ℕ) : u 0 (j + 1) = 2 * u 0 j := by
  have h := congrArg (coeff (j + 1)) B_mul_Bi
  rw [coeff_succ_B_mul, coeff_one, if_neg (Nat.succ_ne_zero j)] at h
  rw [u, u, c_zero]
  linear_combination h

lemma u_succ_zero (n : ℕ) : u (n + 1) 0 = u n 1 := by
  have h := congrArg (coeff 0) (B_mul_c_succ n)
  rw [coeff_zero_B_mul, coeff_zero_W_mul, coeff_derivative] at h
  rw [u, u, h]
  simp

lemma u_succ_succ (n j : ℕ) :
    u (n + 1) (j + 1) =
      2 * u (n + 1) j + ((j : ℚ) + 2) * u n (j + 2) - ((j : ℚ) + 1) * u n (j + 1) := by
  have h := congrArg (coeff (j + 1)) (B_mul_c_succ n)
  rw [coeff_succ_B_mul, coeff_succ_W_mul, coeff_derivative, coeff_derivative,
    show j + 1 + 1 = j + 2 from rfl] at h
  push_cast at h
  unfold u
  linear_combination h

/-! Step 3: the series `Xs j` and `Ys j` in the variable `x`. -/

/-- `X_j = Sum_n u(n,j) x^n`. -/
noncomputable def Xs (j : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => u n j

/-- `Y_j = X_j - (j+1) x X_(j+1)`. -/
noncomputable def Ys (j : ℕ) : PowerSeries ℚ := Xs j - C ((j : ℚ) + 1) * X * Xs (j + 1)

lemma coeff_zero_Ys (j : ℕ) : coeff 0 (Ys j) = u 0 j := by
  rw [Ys, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero, Xs, coeff_mk]

lemma coeff_succ_Ys (j n : ℕ) :
    coeff (n + 1) (Ys j) = u (n + 1) j - ((j : ℚ) + 1) * u n (j + 1) := by
  rw [Ys, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, Xs, Xs, coeff_mk, coeff_mk]

lemma Ys_succ (j : ℕ) : Ys (j + 1) = Ys j + Xs j := by
  ext n
  cases n with
  | zero =>
    rw [map_add, coeff_zero_Ys, coeff_zero_Ys, Xs, coeff_mk, u_zero_succ]
    ring
  | succ n =>
    rw [map_add, coeff_succ_Ys, coeff_succ_Ys, Xs, coeff_mk, u_succ_succ,
      show j + 1 + 1 = j + 2 from rfl]
    push_cast
    ring

lemma Ys_zero : Ys 0 = 1 := by
  ext n
  cases n with
  | zero => rw [coeff_zero_Ys, u_zero_zero, coeff_one, if_pos rfl]
  | succ n =>
    rw [coeff_succ_Ys, u_succ_zero, coeff_one, if_neg (Nat.succ_ne_zero n)]
    simp

/-! Step 4: the truncations. -/

lemma G_zero (j : ℕ) : G 0 j = 1 := by rw [G]

lemma G_succ (m j : ℕ) :
    G (m + 1) j =
      (1 - C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹) *
        (1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹)⁻¹ := by
  rw [G]

lemma constantCoeff_G (m j : ℕ) : constantCoeff (G m j) = 1 := by
  cases m with
  | zero => rw [G_zero, map_one]
  | succ m =>
    rw [G_succ]
    simp

/-- The truncation of depth `m` at level `j` agrees with `Y_j / X_j` up to `x ^ m`. -/
lemma G_approx : ∀ m j : ℕ, X ^ (m + 1) ∣ G m j * Xs j - Ys j := by
  intro m
  induction m with
  | zero =>
    intro j
    refine ⟨C ((j : ℚ) + 1) * Xs (j + 1), ?_⟩
    rw [G_zero, Ys]
    ring
  | succ m ih =>
    intro j
    obtain ⟨e, he⟩ := ih (j + 1)
    obtain ⟨g, hg⟩ : ∃ g : PowerSeries ℚ, g = G m (j + 1) := ⟨_, rfl⟩
    have hg1 : g * g⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel g (by rw [hg, constantCoeff_G]; exact one_ne_zero)
    obtain ⟨d, hd⟩ : ∃ d : PowerSeries ℚ, d = 1 + C ((j : ℚ) + 1) * X * g⁻¹ := ⟨_, rfl⟩
    have hd1 : d * d⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel d (by rw [hd]; simp)
    have hY : Ys (j + 1) = Ys j + Xs j := Ys_succ j
    have hYdef : Ys j = Xs j - C ((j : ℚ) + 1) * X * Xs (j + 1) := by rw [Ys]
    rw [← hg] at he
    refine ⟨d⁻¹ * C ((j : ℚ) + 1) * g⁻¹ * e, ?_⟩
    rw [G_succ, ← hg, ← hd]
    linear_combination (Ys j) * hd1 - (Ys j * d⁻¹) * hd - d⁻¹ * hYdef
      - (X * d⁻¹ * C ((j : ℚ) + 1) * Xs (j + 1)) * hg1
      + (C ((j : ℚ) + 1) * X * g⁻¹ * d⁻¹) * hY
      + (X * d⁻¹ * C ((j : ℚ) + 1) * g⁻¹) * he

end OMA.S_mo_450857

open OMA.S_mo_450857 in
theorem OMA.solution : type_of% @OMA.S_mo_450857.main := by
  intro n m hnm
  obtain ⟨e, he⟩ := G_approx m 0
  rw [Ys_zero] at he
  have hG : (G m 0)⁻¹ * G m 0 = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_G]; exact one_ne_zero)
  have h2 : Xs 0 - (G m 0)⁻¹ = PowerSeries.X ^ (m + 1) * ((G m 0)⁻¹ * e) := by
    linear_combination (G m 0)⁻¹ * he - Xs 0 * hG
  have h3 : PowerSeries.X ^ (m + 1) ∣ Xs 0 - (G m 0)⁻¹ := ⟨_, h2⟩
  rw [PowerSeries.X_pow_dvd_iff] at h3
  have h4 := h3 n (by omega)
  rw [map_sub, sub_eq_zero, Xs, PowerSeries.coeff_mk, u_zero_right] at h4
  exact h4
