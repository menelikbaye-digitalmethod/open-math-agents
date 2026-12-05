import OMAStatements.S_oeis_a027059

/-!
OEIS A027059 (Clark Kimberling): a(n) = A027052(n, 2n-3).
Conjecture D-finite with recurrence (n+1)*a(n) +2*(-4*n-1)*a(n-1) +(19*n-5)*a(n-2) +6*(-n-5)*a(n-3) +3*(-7*n+41)*a(n-4) +2*(4*n-29)*a(n-5) +(n+1)*a(n-6) +6*(n-5)*a(n-7)=0.

Proof (kernel method). With u(n, d) = T(n, 2n - d), the row polynomials E_n(y) = sum_d u(n, d) y^d
satisfy y E_n = (1 + y + y^2) E_(n-1) - (1 + u(n-1, 1) y + y^(2n) - y^(2n+1)) for n >= 2
(`row_poly`). At the kernel root y = X M, M the Motzkin series, the left side cancels after
telescoping (`telescope`, `kernel`), which gives the first diagonal F_1 = sum_n u(n, 1) X^n as R F_1
= P_1 + Q_1 M with R = (1 - X)(1 - 3X - X^2 - X^3) (`hF1`). The array recursion along the diagonals
(`vert`) gives R F_d = P_d + Q_d M for the other diagonals (`hF`). Mathar's recurrence is the
differential equation L F_d = B in θ = X d/dX, an identity linear in M once θ M is replaced by its
value from the Motzkin equation (`θM`, `ode`); the coefficient of X^n is the recurrence (`recur`).
-/

namespace OMA.S_oeis_a027059

open Finset PowerSeries

/-! ### The operator θ = X d/dX on rational power series -/

/-- θ multiplies the n-th coefficient by n. -/
noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

/-! ### The Motzkin series -/

/-- The Motzkin numbers: m(n+1) = m(n) + sum_(k<n) m(k) m(n-1-k). -/
def mz : ℕ → ℚ
  | 0 => 1
  | n + 1 => mz n + ∑ k : Fin n, mz k * mz (n - 1 - k)

/-- The Motzkin series M = 1 + X M + X^2 M^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk mz

lemma M_quad : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [M, mz]
  · simp [M, mz, coeff_X_pow_mul', coeff_one]
  · have h1 : coeff (m + 1 + 1) (X * M) = mz (m + 1) := by
      rw [coeff_succ_X_mul]
      simp [M]
    have h2 : coeff (m + 1 + 1) (X ^ 2 * M ^ 2) = ∑ p ∈ antidiagonal m, mz p.1 * mz p.2 := by
      rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, pow_two, coeff_mul]
      simp [M]
    rw [map_add, map_add, h1, h2, coeff_one, if_neg (by omega), zero_add]
    simp only [M, coeff_mk]
    rw [mz, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    simp

lemma M_const : constantCoeff M = 1 := by
  simp [M, ← coeff_zero_eq_constantCoeff_apply, mz]

/-- θ M from the quadratic: (1 - 2X - 3X^2) θ M = (3X^2 + 3X - 2) M + 2. -/
lemma θM : (1 - 2 * X - 3 * X ^ 2) * θ M = (3 * X ^ 2 + 3 * X - 2) * M + 2 := by
  have hq := M_quad
  have h := congrArg θ hq
  rw [θ_add, θ_add, θ_one, θ_mul, θ_mul, θ_X, θ_X_pow, pow_two M, θ_mul] at h
  push_cast at h
  linear_combination (1 - X - 2 * X ^ 2 * M) * h + (2 + 4 * X ^ 2 * M + 4 * X ^ 2 * θ M) * hq

lemma M_ne_zero : M ≠ 0 := by
  intro h
  have := M_const
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The coefficients of A * B up to K only see those of B up to K. -/
lemma coeff_mul_low (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega), mul_zero]

lemma coeff_X_pow_mul_low (W : ℚ⟦X⟧) (K : ℕ) : coeff K (X ^ (K + 1) * W) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

/-- Telescoping X M E(m+2) = M E(m+1) - c(m). -/
lemma telescope (E c : ℕ → ℚ⟦X⟧) (h : ∀ m, X * M * E (m + 2) = M * E (m + 1) - c m) (N : ℕ) :
    X * M * E 1 = ∑ m ∈ range N, X ^ (m + 1) * c m + X ^ (N + 1) * (M * E (N + 1)) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, pow_one]
    ring
  | succ N ih =>
    rw [ih, sum_range_succ]
    linear_combination (-X ^ (N + 1)) * h N

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

lemma ne_zero_of_constantCoeff {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := by
  intro hG
  rw [hG, map_zero] at h
  exact h rfl

/-- The polynomial sum_i cs_i X^i. -/
noncomputable def pl (cs : List ℚ) : ℚ⟦X⟧ := ∑ i ∈ range cs.length, C (cs.getD i 0) * X ^ i

lemma coeff_pl_mul (cs : List ℚ) (G : ℚ⟦X⟧) (n : ℕ) (h : cs.length ≤ n + 1) :
    coeff n (pl cs * G) = ∑ i ∈ range cs.length, cs.getD i 0 * coeff (n - i) G := by
  unfold pl
  rw [sum_mul, map_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]

lemma coeff_pl_big (cs : List ℚ) (n : ℕ) (h : cs.length ≤ n) : coeff n (pl cs) = 0 := by
  unfold pl
  rw [map_sum]
  refine sum_eq_zero (fun i hi => ?_)
  rw [mem_range] at hi
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

/-! ### The array A027052 -/

lemma T_one (n k : ℕ) (h1 : k ≤ 2 * n) (h2 : k = 0 ∨ k = 2 ∨ k = 2 * n) : T n k = 1 := by
  cases n with
  | zero => simp only [T]; rw [if_pos (by omega)]
  | succ n => rw [T, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma T_zero_one (n : ℕ) (hn : 1 ≤ n) : T n 1 = 0 := by
  cases n with
  | zero => omega
  | succ n => rw [T, if_neg (by omega), if_pos rfl]

lemma T_rec (n k : ℕ) (h1 : 3 ≤ k) (h2 : k < 2 * (n + 1)) :
    T (n + 1) k = T n (k - 3) + T n (k - 2) + T n (k - 1) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- u(n, d) = T(n, 2n - d): the d-th diagonal from the right edge (0 for d > 2n). -/
def u (n d : ℕ) : ℕ := if d ≤ 2 * n then T n (2 * n - d) else 0

lemma u_big (n d : ℕ) (h : 2 * n < d) : u n d = 0 := by
  rw [u, if_neg (by omega)]

lemma u_eqT (n d : ℕ) (h : d ≤ 2 * n) : u n d = T n (2 * n - d) := by
  rw [u, if_pos h]

lemma u_zero (n : ℕ) : u n 0 = 1 := by
  rw [u_eqT n 0 (by omega)]
  exact T_one n _ (by omega) (Or.inr (Or.inr (by omega)))

lemma u_rec (n d : ℕ) (h1 : 1 ≤ d) (h2 : d + 1 ≤ 2 * n) :
    u (n + 1) d = u n (d - 1) + u n d + u n (d + 1) := by
  rw [u, if_pos (by omega), T_rec n _ (by omega) (by omega), u, u, u, if_pos (by omega),
    if_pos (by omega), if_pos (by omega), show 2 * (n + 1) - d - 3 = 2 * n - (d + 1) by omega,
    show 2 * (n + 1) - d - 2 = 2 * n - d by omega, show 2 * (n + 1) - d - 1 = 2 * n - (d - 1) by omega]
  ring

/-- The row polynomial sum_d u(n, d) y^d. -/
noncomputable def rowP (n : ℕ) : Polynomial ℚ :=
  ∑ d ∈ range (2 * n + 1), Polynomial.C (u n d : ℚ) * Polynomial.X ^ d

lemma coeff_rowP (n e : ℕ) : (rowP n).coeff e = (u n e : ℚ) := by
  unfold rowP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [u_big n e (by omega)]
    simp

/-- The row recursion as a polynomial identity. -/
lemma row_poly (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X ^ 1 * rowP (n + 1) + (1 + Polynomial.C (u n 1 : ℚ) * Polynomial.X ^ 1 +
      Polynomial.X ^ (2 * n + 2) - Polynomial.X ^ (2 * n + 3)) =
      rowP n + Polynomial.X ^ 1 * rowP n + Polynomial.X ^ 2 * rowP n := by
  ext e
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', coeff_rowP]
  rcases (show e = 0 ∨ e = 1 ∨ (2 ≤ e ∧ e ≤ 2 * n) ∨ e = 2 * n + 1 ∨ e = 2 * n + 2 ∨
      e = 2 * n + 3 ∨ 2 * n + 3 < e by omega) with h | h | h | h | h | h | h
  · subst h
    simp [u_zero]
  · subst h
    simp [u_zero, show n ≠ 0 by omega]
    ring
  · simp only [if_pos (show 1 ≤ e by omega), if_neg (show ¬ e = 0 by omega),
      if_neg (show ¬ e = 1 by omega), if_neg (show ¬ e = 2 * n + 2 by omega),
      if_neg (show ¬ e = 2 * n + 3 by omega), if_pos (show 2 ≤ e by omega)]
    rw [u_rec n (e - 1) (by omega) (by omega), show e - 1 - 1 = e - 2 by omega,
      show e - 1 + 1 = e by omega]
    push_cast
    ring
  · subst h
    simp only [if_pos (show 1 ≤ 2 * n + 1 by omega), if_neg (show ¬ 2 * n + 1 = 0 by omega),
      if_neg (show ¬ 2 * n + 1 = 1 by omega), if_neg (show ¬ 2 * n + 1 = 2 * n + 2 by omega),
      if_neg (show ¬ 2 * n + 1 = 2 * n + 3 by omega), if_pos (show 2 ≤ 2 * n + 1 by omega)]
    rw [u_eqT (n + 1) _ (by omega), show 2 * (n + 1) - (2 * n + 1 - 1) = 2 by omega,
      T_one (n + 1) 2 (by omega) (Or.inr (Or.inl rfl)), u_big n (2 * n + 1) (by omega),
      u_eqT n (2 * n + 1 - 1) (by omega), show 2 * n - (2 * n + 1 - 1) = 0 by omega,
      T_one n 0 (by omega) (Or.inl rfl), u_eqT n (2 * n + 1 - 2) (by omega),
      show 2 * n - (2 * n + 1 - 2) = 1 by omega, T_zero_one n hn]
    norm_num
  · subst h
    simp only [if_pos (show 1 ≤ 2 * n + 2 by omega), if_neg (show ¬ 2 * n + 2 = 0 by omega),
      if_neg (show ¬ 2 * n + 2 = 1 by omega), if_true,
      if_neg (show ¬ 2 * n + 2 = 2 * n + 3 by omega), if_pos (show 2 ≤ 2 * n + 2 by omega)]
    rw [u_eqT (n + 1) _ (by omega), show 2 * (n + 1) - (2 * n + 2 - 1) = 1 by omega,
      T_zero_one (n + 1) (by omega), u_big n (2 * n + 2) (by omega),
      u_big n (2 * n + 2 - 1) (by omega), u_eqT n (2 * n + 2 - 2) (by omega),
      show 2 * n - (2 * n + 2 - 2) = 0 by omega, T_one n 0 (by omega) (Or.inl rfl)]
    norm_num
  · subst h
    simp only [if_pos (show 1 ≤ 2 * n + 3 by omega), if_neg (show ¬ 2 * n + 3 = 0 by omega),
      if_neg (show ¬ 2 * n + 3 = 1 by omega), if_neg (show ¬ 2 * n + 3 = 2 * n + 2 by omega),
      if_true, if_pos (show 2 ≤ 2 * n + 3 by omega)]
    rw [u_eqT (n + 1) _ (by omega), show 2 * (n + 1) - (2 * n + 3 - 1) = 0 by omega,
      T_one (n + 1) 0 (by omega) (Or.inl rfl), u_big n (2 * n + 3) (by omega),
      u_big n (2 * n + 3 - 1) (by omega), u_big n (2 * n + 3 - 2) (by omega)]
    norm_num
  · simp only [if_pos (show 1 ≤ e by omega), if_neg (show ¬ e = 0 by omega),
      if_neg (show ¬ e = 1 by omega), if_neg (show ¬ e = 2 * n + 2 by omega),
      if_neg (show ¬ e = 2 * n + 3 by omega), if_pos (show 2 ≤ e by omega)]
    rw [u_big (n + 1) _ (by omega), u_big n e (by omega), u_big n (e - 1) (by omega),
      u_big n (e - 2) (by omega)]
    norm_num

/-- The row polynomial at the kernel root X M. -/
noncomputable def E (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (X * M) (rowP n)

lemma XM_eq : X * M = X * (1 + X * M + (X * M) ^ 2) := by
  linear_combination X * M_quad

/-- The row recursion at the kernel root. -/
lemma row_ps (m : ℕ) : X * M * E (m + 2) = M * E (m + 1) -
    (1 + (u (m + 1) 1 : ℚ⟦X⟧) * (X * M) + (X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) := by
  have h := congrArg (Polynomial.aeval (X * M)) (row_poly (m + 1) (by omega))
  simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, map_natCast] at h
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, show 2 * (m + 1) + 3 = 2 * m + 5 by ring] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  unfold E
  linear_combination X * h - Polynomial.aeval (X * M) (rowP (m + 1)) * XM_eq

/-- The diagonal series F_d = sum_n u(n, d) X^n. -/
noncomputable def F (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (u n d : ℚ)

lemma E_one : E 1 = 1 + (X * M) ^ 2 := by
  have h0 : u 1 0 = 1 := by decide
  have h1 : u 1 1 = 0 := by decide
  have h2 : u 1 2 = 1 := by decide
  unfold E rowP
  simp only [show 2 * 1 + 1 = 3 by rfl, sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Nat.cast_one,
    Nat.cast_zero, map_one, map_zero, pow_zero, one_mul, zero_mul, add_zero, pow_one]

lemma F_zero : (1 - X) * F 0 = 1 := by
  ext n
  rcases n with _ | n
  · simp [F, u_zero]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp [F, u_zero, coeff_one]

lemma geom1 (N : ℕ) : (1 - X) * ∑ m ∈ range N, (X : ℚ⟦X⟧) ^ (m + 1) = X - X ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma geom3 (N : ℕ) : (1 - X * (X * M) ^ 2) *
    ∑ m ∈ range N, X ^ (m + 1) * ((X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) =
      X * ((X * M) ^ 4 - (X * M) ^ 5) -
        X ^ (N + 1) * ((X * M) ^ (2 * N + 4) - (X * M) ^ (2 * N + 5)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma low1 (N j : ℕ) (hj : j ≤ N) :
    coeff j (∑ m ∈ range N, X ^ (m + 1) * ((u (m + 1) 1 : ℕ) : ℚ⟦X⟧)) = coeff j (F 1) := by
  rw [map_sum]
  simp only [F, coeff_mk]
  rcases j with _ | j
  · rw [sum_eq_zero (fun m _ => by rw [coeff_X_pow_mul', if_neg (by omega)])]
    rw [u_big 0 1 (by omega)]
    simp
  · rw [sum_eq_single j]
    · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, coeff_zero_C]
    · intro m _ hm
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [← map_natCast C, coeff_C, if_neg (by omega)]
      · rfl
    · intro h
      rw [mem_range] at h
      omega

/-- The kernel identity: the boundary terms of the row recursion, summed. -/
lemma kernel : (1 - X) * (1 - X * (X * M) ^ 2) * (X * M * (1 + (X * M) ^ 2)) =
    (1 - X * (X * M) ^ 2) * X + (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) * F 1 +
      (1 - X) * X * ((X * M) ^ 4 - (X * M) ^ 5) := by
  ext K
  have ht := telescope E (fun m => 1 + (u (m + 1) 1 : ℚ⟦X⟧) * (X * M) + (X * M) ^ (2 * m + 4) -
    (X * M) ^ (2 * m + 5)) row_ps K
  rw [E_one] at ht
  have hs : ∑ m ∈ range K, X ^ (m + 1) * (1 + (u (m + 1) 1 : ℚ⟦X⟧) * (X * M) +
      (X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) =
      ∑ m ∈ range K, (X : ℚ⟦X⟧) ^ (m + 1) +
        X * M * ∑ m ∈ range K, X ^ (m + 1) * ((u (m + 1) 1 : ℕ) : ℚ⟦X⟧) +
        ∑ m ∈ range K, X ^ (m + 1) * ((X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun m _ => ?_)
    ring
  have hd : (1 - X) * (1 - X * (X * M) ^ 2) * (X * M * (1 + (X * M) ^ 2)) -
      ((1 - X * (X * M) ^ 2) * X + (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) * F 1 +
        (1 - X) * X * ((X * M) ^ 4 - (X * M) ^ 5)) =
      (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) *
          (∑ m ∈ range K, X ^ (m + 1) * ((u (m + 1) 1 : ℕ) : ℚ⟦X⟧) - F 1) +
        X ^ (K + 1) * (-(1 - X * (X * M) ^ 2) -
          (1 - X) * ((X * M) ^ (2 * K + 4) - (X * M) ^ (2 * K + 5)) +
          (1 - X) * (1 - X * (X * M) ^ 2) * (M * E (K + 1))) := by
    linear_combination (1 - X) * (1 - X * (X * M) ^ 2) * ht + (1 - X) * (1 - X * (X * M) ^ 2) * hs +
      (1 - X * (X * M) ^ 2) * geom1 K + (1 - X) * geom3 K
  have h0 : coeff K ((1 - X) * (1 - X * (X * M) ^ 2) * (X * M * (1 + (X * M) ^ 2)) -
      ((1 - X * (X * M) ^ 2) * X + (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) * F 1 +
        (1 - X) * X * ((X * M) ^ 4 - (X * M) ^ 5))) = 0 := by
    rw [hd, map_add, coeff_X_pow_mul_low, add_zero]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, low1 K j hj, sub_self]
  rwa [map_sub, sub_eq_zero] at h0

/-! ### The diagonals -/

/-- The first diagonal from the kernel identity: R F_1 = P_1 + Q_1 M. -/
lemma hF1 : (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * F 1 = (2 * X ^ 2 - 2 * X ^ 3) + (-2 * X ^ 3 - 2 * X ^ 4) * M := by
  have hk := kernel
  have hA : (1 - X) * (1 - X * (X * M) ^ 2) * X * M ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) X_ne_zero) M_ne_zero
    · apply ne_zero_of_constantCoeff
      simp
    · apply ne_zero_of_constantCoeff
      simp
  apply mul_left_cancel₀ hA
  linear_combination (-(1 - 4 * X + 2 * X ^ 2 + X ^ 4)) * hk + ((X - 4 * X ^ 2 + 2 * X ^ 3 + X ^ 5) + (2 * X ^ 3 - 4 * X ^ 4 + 2 * X ^ 5) * M + (X ^ 3 - 5 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6 - X ^ 7 - X ^ 8) * M ^ 2) * M_quad

lemma vert1 : F 1 = X * (F 0 + F 1 + F 2) + X * (-1) := by
  have f0 : u 0 0 = 1 := by decide
  have f1 : u 0 1 = 0 := by decide
  have f2 : u 0 2 = 0 := by decide
  have f3 : u 1 1 = 0 := by decide
  ext n
  rcases n with _ | m
  · simp [F, u_big 0 1 (by omega)]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, coeff_X, coeff_X_pow,
      map_mul]
    rcases (show m < 1 ∨ 1 ≤ m by omega) with hm | hm
    · interval_cases m <;> simp [f0, f1, f2, f3]
    · rw [u_rec m 1 (by omega) (by omega)]
      simp [show m ≠ 0 by omega]

lemma hF2 : (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * F 2 = (X - X ^ 2 + 3 * X ^ 3 + X ^ 4) + (-2 * X ^ 2 + 2 * X ^ 4) * M := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  linear_combination (-(1 - 4 * X + 2 * X ^ 2 + X ^ 4)) * vert1 + (1 - X) * hF1 + (-X * (1 - 3 * X - X ^ 2 - X ^ 3)) * F_zero

lemma vert2 : F 2 = X * (F 1 + F 2 + F 3) + X * (1) := by
  have f0 : u 0 1 = 0 := by decide
  have f1 : u 0 2 = 0 := by decide
  have f2 : u 0 3 = 0 := by decide
  have f3 : u 1 1 = 0 := by decide
  have f4 : u 1 2 = 1 := by decide
  have f5 : u 1 3 = 0 := by decide
  have f6 : u 2 2 = 1 := by decide
  ext n
  rcases n with _ | m
  · simp [F, u_big 0 2 (by omega)]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, coeff_X, coeff_X_pow,
      map_mul]
    rcases (show m < 2 ∨ 2 ≤ m by omega) with hm | hm
    · interval_cases m <;> simp [f0, f1, f2, f3, f4, f5, f6]
    · rw [u_rec m 2 (by omega) (by omega)]
      simp [show m ≠ 0 by omega, show m ≠ 1 by omega]

lemma hF3 : (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * F 3 = (2 * X - 2 * X ^ 4) + (-2 * X + 2 * X ^ 2 + 4 * X ^ 3) * M := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  linear_combination (-(1 - 4 * X + 2 * X ^ 2 + X ^ 4)) * vert2 + (1 - X) * hF2 + (-X) * hF1

/-! ### The differential equation and the recurrence -/

lemma θR : θ (1 - 4 * X + 2 * X ^ 2 + X ^ 4) = (-4 * X + 4 * X ^ 2 + 4 * X ^ 4) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θP : θ (2 * X - 2 * X ^ 4) = (2 * X - 8 * X ^ 4) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θQ : θ (-2 * X + 2 * X ^ 2 + 4 * X ^ 3) = (-2 * X + 4 * X ^ 2 + 12 * X ^ 3) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

/-- Mathar's recurrence as a differential equation: L F_3 = B. -/
lemma ode : pl [1, -8, 19, -6, -21, 8, 1, 6] * θ (F 3) + pl [1, -10, 33, -48, 39, -18, 7, 12] * F 3 = pl [0, 0, 0, 8, -38, 36, -14, -24] := by
  have e1 : (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * F 3 = (2 * X - 2 * X ^ 4) + (-2 * X + 2 * X ^ 2 + 4 * X ^ 3) * M := hF3
  have e2 : (-4 * X + 4 * X ^ 2 + 4 * X ^ 4) * F 3 + (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * θ (F 3) =
      (2 * X - 8 * X ^ 4) + (-2 * X + 4 * X ^ 2 + 12 * X ^ 3) * M + (-2 * X + 2 * X ^ 2 + 4 * X ^ 3) * θ M := by
    have h := congrArg θ e1
    rw [θ_mul (1 - 4 * X + 2 * X ^ 2 + X ^ 4) (F 3), θ_add (2 * X - 2 * X ^ 4) ((-2 * X + 2 * X ^ 2 + 4 * X ^ 3) * M), θ_mul (-2 * X + 2 * X ^ 2 + 4 * X ^ 3) M, θR, θP, θQ] at h
    linear_combination h
  have e4 := θM
  have hK : ((1 - 10 * X + 33 * X ^ 2 - 32 * X ^ 3 - 22 * X ^ 4 + 28 * X ^ 5 + 2 * X ^ 6 + 16 * X ^ 7 - 11 * X ^ 8 - 2 * X ^ 9 - 3 * X ^ 10) : ℚ⟦X⟧) ≠ 0 := by
    apply ne_zero_of_constantCoeff
    simp
  have h : (1 - 10 * X + 33 * X ^ 2 - 32 * X ^ 3 - 22 * X ^ 4 + 28 * X ^ 5 + 2 * X ^ 6 + 16 * X ^ 7 - 11 * X ^ 8 - 2 * X ^ 9 - 3 * X ^ 10) * ((1 - 8 * X + 19 * X ^ 2 - 6 * X ^ 3 - 21 * X ^ 4 + 8 * X ^ 5 + X ^ 6 + 6 * X ^ 7) * θ (F 3) + (1 - 10 * X + 33 * X ^ 2 - 48 * X ^ 3 + 39 * X ^ 4 - 18 * X ^ 5 + 7 * X ^ 6 + 12 * X ^ 7) * F 3) = (1 - 10 * X + 33 * X ^ 2 - 32 * X ^ 3 - 22 * X ^ 4 + 28 * X ^ 5 + 2 * X ^ 6 + 16 * X ^ 7 - 11 * X ^ 8 - 2 * X ^ 9 - 3 * X ^ 10) * (8 * X ^ 3 - 38 * X ^ 4 + 36 * X ^ 5 - 14 * X ^ 6 - 24 * X ^ 7) := by
    linear_combination (1 - 12 * X + 56 * X ^ 2 - 140 * X ^ 3 + 261 * X ^ 4 - 420 * X ^ 5 + 264 * X ^ 6 + 360 * X ^ 7 - 373 * X ^ 8 + 44 * X ^ 9 - 224 * X ^ 10 + 132 * X ^ 11 + 15 * X ^ 12 + 36 * X ^ 13) * e1 + (1 - 14 * X + 74 * X ^ 2 - 168 * X ^ 3 + 79 * X ^ 4 + 282 * X ^ 5 - 324 * X ^ 6 - 96 * X ^ 7 + 95 * X ^ 8 + 70 * X ^ 9 + 90 * X ^ 10 - 56 * X ^ 11 - 15 * X ^ 12 - 18 * X ^ 13) * e2 + (-2 * X + 26 * X ^ 2 - 126 * X ^ 3 + 254 * X ^ 4 - 68 * X ^ 5 - 452 * X ^ 6 + 420 * X ^ 7 + 156 * X ^ 8 - 106 * X ^ 9 - 78 * X ^ 10 - 134 * X ^ 11 + 70 * X ^ 12 + 16 * X ^ 13 + 24 * X ^ 14) * e4
  have ha1 : pl [1, -8, 19, -6, -21, 8, 1, 6] = (1 - 8 * X + 19 * X ^ 2 - 6 * X ^ 3 - 21 * X ^ 4 + 8 * X ^ 5 + X ^ 6 + 6 * X ^ 7) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [1, -10, 33, -48, 39, -18, 7, 12] = (1 - 10 * X + 33 * X ^ 2 - 48 * X ^ 3 + 39 * X ^ 4 - 18 * X ^ 5 + 7 * X ^ 6 + 12 * X ^ 7) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [0, 0, 0, 8, -38, 36, -14, -24] = (8 * X ^ 3 - 38 * X ^ 4 + 36 * X ^ 5 - 14 * X ^ 6 - 24 * X ^ 7) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

lemma u_a (m : ℕ) (hm : 3 ≤ 2 * m) : u m 3 = a m := by
  rw [u, if_pos hm, a]

/-- Mathar's recurrence. -/
theorem recur : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ) + 1) * (a n : ℤ) + 2 * (-4 * (n : ℤ) - 1) * (a (n - 1) : ℤ) + (19 * (n : ℤ) - 5) * (a (n - 2) : ℤ) + 6 * (-(n : ℤ) - 5) * (a (n - 3) : ℤ) + 3 * (-7 * (n : ℤ) + 41) * (a (n - 4) : ℤ) + 2 * (4 * (n : ℤ) - 29) * (a (n - 5) : ℤ) + ((n : ℤ) + 1) * (a (n - 6) : ℤ) + 6 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, F, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have u1 : (u (n - 1) 3 : ℚ) = (a (n - 1) : ℚ) := by rw [u_a _ (by omega)]
  have u2 : (u (n - 2) 3 : ℚ) = (a (n - 2) : ℚ) := by rw [u_a _ (by omega)]
  have u3 : (u (n - 3) 3 : ℚ) = (a (n - 3) : ℚ) := by rw [u_a _ (by omega)]
  have u4 : (u (n - 4) 3 : ℚ) = (a (n - 4) : ℚ) := by rw [u_a _ (by omega)]
  have u5 : (u (n - 5) 3 : ℚ) = (a (n - 5) : ℚ) := by rw [u_a _ (by omega)]
  have u6 : (u (n - 6) 3 : ℚ) = (a (n - 6) : ℚ) := by rw [u_a _ (by omega)]
  have u7 : (u (n - 7) 3 : ℚ) = (a (n - 7) : ℚ) := by rw [u_a _ (by omega)]
  have u0 : (u n 3 : ℚ) = (a n : ℚ) := by rw [u_a _ (by omega)]
  rw [u0, u1, u2, u3, u4, u5, u6, u7, c1, c2, c3, c4, c5, c6, c7] at h
  have goal : ((n : ℚ) + 1) * (a n : ℚ) + 2 * (-4 * (n : ℚ) - 1) * (a (n - 1) : ℚ) + (19 * (n : ℚ) - 5) * (a (n - 2) : ℚ) + 6 * (-(n : ℚ) - 5) * (a (n - 3) : ℚ) + 3 * (-7 * (n : ℚ) + 41) * (a (n - 4) : ℚ) + 2 * (4 * (n : ℚ) - 29) * (a (n - 5) : ℚ) + ((n : ℚ) + 1) * (a (n - 6) : ℚ) + 6 * ((n : ℚ) - 5) * (a (n - 7) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-- Mathar's conjecture. -/
theorem conjecture : ∀ n : ℕ, 9 ≤ n →
      ((n : ℤ) + 1) * (a n : ℤ) + 2 * (-4 * (n : ℤ) - 1) * (a (n - 1) : ℤ) + (19 * (n : ℤ) - 5) * (a (n - 2) : ℤ) + 6 * (-(n : ℤ) - 5) * (a (n - 3) : ℤ) + 3 * (-7 * (n : ℤ) + 41) * (a (n - 4) : ℤ) + 2 * (4 * (n : ℤ) - 29) * (a (n - 5) : ℤ) + ((n : ℤ) + 1) * (a (n - 6) : ℤ) + 6 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0 :=
  recur

end OMA.S_oeis_a027059

theorem OMA.solution : type_of% @OMA.S_oeis_a027059.main :=
  OMA.S_oeis_a027059.conjecture
