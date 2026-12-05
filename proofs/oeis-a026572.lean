import OMAStatements.S_oeis_a026572

/-!
OEIS A026572 (Clark Kimberling): a(n) = T(n,n-3), T given by A026568. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=3.
Conjectured g.f.: (1/2)*((-3*x^2-x+1)*((x-1)/(4*x^2+x-1))^(1/2)-1+x+x^2)/x^3. · Conjecture: (n+3)*a(n) +(-3*n-5)*a(n-1) +4*(-n-1)*a(n-2) +(13*n-9)*a(n-3) +(5*n-9)*a(n-4) +6*(-2*n+7)*a(n-5)=0.

Proof (kernel method on the half rows). With v(n, s) = T(n, n - s), the number of strings of the
comment of A026568 that end at s, the symmetry of the rows gives the recursion of v on s >= 0 (from
even values the strings may stay) with the middle column v(n+1, 0) = v(n, 0) + 2 v(n, 1) (`v_rec`,
`v_edge`). The even and odd parts of the half rows, alpha_n(z) = sum_m v(n, 2m) z^m and beta_n(z) =
sum_m v(n, 2m+1) z^m, satisfy z beta_(n+1) = (z + 1) alpha_n - v(n, 0) and alpha_(n+1) = alpha_n +
(z + 1) beta_n + v(n, 1) (`polyI`, `polyII`). At the root z = W - 1 of the kernel z (1 - X) = X^2 (z
+ 1)^2 (`kerW`) the half rows telescope (`ker_partial`, `kernel`), and with the middle column this
gives F_0^2 (1 - X)(1 - X - 4X^2) = 1 for F_0 = sum_n v(n, 0) X^n (`hF0`, `KL`). The recursion along
the diagonals then gives 2 X^s F_s = P_s + Q_s F_0 for explicit polynomials (`hF`). So F_0 satisfies
a first-order differential equation in θ = X d/dX (`ode0`), and Mathar's recurrence is the
differential equation L f = B for the target series f, an identity linear in F_0 (`ode`); its
coefficient of X^n is the recurrence (`recur`). The square root of van Hoeij's generating function
is (1 - X) F_0 (`hS`), which gives the generating function (`gf`).
-/

namespace OMA.S_oeis_a026572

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

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

lemma θ_sq (F : ℚ⟦X⟧) : θ (F ^ 2) = 2 * F * θ F := by
  rw [pow_two, θ_mul]
  ring

/-- The coefficients of A * B up to K only see those of B up to K. -/
lemma coeff_mul_low (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega), mul_zero]

lemma coeff_X_pow_mul_low (W : ℚ⟦X⟧) (K : ℕ) : coeff K (X ^ (K + 1) * W) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma ne_zero_of_constantCoeff {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := by
  intro hG
  rw [hG, map_zero] at h
  exact h rfl

lemma cc_ofNat (c : ℕ) [c.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = OfNat.ofNat c := by
  rw [← map_ofNat C c, constantCoeff_C]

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

/-! ### The kernel root -/

/-- w(n+1) = w(n) - [n = 0] + sum_(k<n) w(k) w(n-1-k). -/
def wz : ℕ → ℚ
  | 0 => 1
  | n + 1 => wz n - (if n = 0 then 1 else 0) + ∑ k : Fin n, wz k * wz (n - 1 - k)

/-- W = 1 - X + X W + X^2 W^2, so that Z = W - 1 solves the kernel equation
Z (1 - X) = X^2 (Z + 1)^2. -/
noncomputable def W : ℚ⟦X⟧ := PowerSeries.mk wz

lemma W_quad : W = 1 - X + X * W + X ^ 2 * W ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [W, wz]
  · simp [W, wz, coeff_X_pow_mul', coeff_one, coeff_X]
  · have h1 : coeff (m + 1 + 1) (X * W) = wz (m + 1) := by
      rw [coeff_succ_X_mul]
      simp [W]
    have h2 : coeff (m + 1 + 1) (X ^ 2 * W ^ 2) = ∑ p ∈ antidiagonal m, wz p.1 * wz p.2 := by
      rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, pow_two, coeff_mul]
      simp [W]
    rw [map_add, map_add, map_sub, h1, h2, coeff_one, if_neg (by omega), coeff_X, if_neg (by omega),
      sub_zero, zero_add]
    simp only [W, coeff_mk]
    rw [wz, if_neg (by omega), sub_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range]
    simp

/-- The kernel equation at z = W - 1. -/
lemma kerW : (W - 1) * (1 - X) = X ^ 2 * W ^ 2 := by
  linear_combination W_quad

lemma W_sub_one_ne : W - 1 ≠ 0 := by
  intro h
  have h2 := congrArg (coeff 2) h
  rw [map_sub, coeff_one, if_neg (by norm_num), map_zero] at h2
  have : coeff 2 W = 1 := by simp [W, wz]
  rw [this] at h2
  norm_num at h2

/-! ### The array A026568 -/

lemma T_zero (i : ℕ) : T i 0 = 1 := by
  cases i with
  | zero => rfl
  | succ i => rw [T, if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_top (i : ℕ) : T i (2 * i) = 1 := by
  cases i with
  | zero => rfl
  | succ i => rw [T, if_neg (by omega), if_pos (Or.inr rfl)]

lemma T_one (i : ℕ) : T (i + 1) 1 = (i + 2) / 2 := by
  rw [T, if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_top1 (i : ℕ) : T (i + 1) (2 * (i + 1) - 1) = (i + 2) / 2 := by
  rw [T, if_neg (by omega), if_neg (by omega), if_pos (Or.inr rfl)]

lemma T_rec (i j : ℕ) (h1 : 2 ≤ j) (h2 : j ≤ 2 * i) :
    T (i + 1) j = T i (j - 2) + T i j + (if (i + 1 + j) % 2 = 0 then T i (j - 1) else 0) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split_ifs <;> ring

/-- The rows are symmetric. -/
lemma T_sym (i j : ℕ) (h : j ≤ 2 * i) : T i (2 * i - j) = T i j := by
  induction i generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ i ih =>
    rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j ≤ 2 * i) ∨ j = 2 * i + 1 ∨ j = 2 * i + 2 by omega)
      with hj | hj | hj | hj | hj
    · subst hj
      rw [Nat.sub_zero, T_top, T_zero]
    · subst hj
      rw [T_top1, T_one]
    · have a1 : T i (2 * (i + 1) - j - 2) = T i j := by
        rw [show 2 * (i + 1) - j - 2 = 2 * i - j by omega]
        exact ih j (by omega)
      have a2 : T i (2 * (i + 1) - j) = T i (j - 2) := by
        rw [show 2 * (i + 1) - j = 2 * i - (j - 2) by omega]
        exact ih (j - 2) (by omega)
      have a3 : T i (2 * (i + 1) - j - 1) = T i (j - 1) := by
        rw [show 2 * (i + 1) - j - 1 = 2 * i - (j - 1) by omega]
        exact ih (j - 1) (by omega)
      have hp : (i + 1 + (2 * (i + 1) - j)) % 2 = (i + 1 + j) % 2 := by omega
      rw [T_rec i _ (by omega) (by omega), T_rec i j hj.1 hj.2, a1, a2, a3, hp]
      ring
    · subst hj
      rw [show 2 * (i + 1) - (2 * i + 1) = 1 by omega, T_one,
        show 2 * i + 1 = 2 * (i + 1) - 1 by omega, T_top1]
    · subst hj
      rw [show 2 * (i + 1) - (2 * i + 2) = 0 by omega, T_zero,
        show 2 * i + 2 = 2 * (i + 1) by ring, T_top]

/-- v(n, s) = T(n, n - s), the strings of the comment of A026568 that end at s (0 for s > n). -/
def v (n s : ℕ) : ℕ := if s ≤ n then T n (n - s) else 0

lemma v_big (n s : ℕ) (h : n < s) : v n s = 0 := by
  rw [v, if_neg (by omega)]

lemma v_eqT (n s : ℕ) (h : s ≤ n) : v n s = T n (n - s) := by
  rw [v, if_pos h]

/-- The middle column: v(n+1, 0) = v(n, 0) + 2 v(n, 1), by the symmetry of the rows. -/
lemma v_edge (n : ℕ) : v (n + 1) 0 = v n 0 + 2 * v n 1 := by
  rcases n with _ | n
  · decide
  · have hs := T_sym (n + 1) (n + 2) (by omega)
    rw [show 2 * (n + 1) - (n + 2) = n by omega] at hs
    rw [v_eqT _ _ (by omega), v_eqT _ _ (by omega), v_eqT _ _ (by omega),
      show n + 1 + 1 - 0 = n + 2 by omega, show n + 1 - 0 = n + 1 by omega,
      show n + 1 - 1 = n by omega, T_rec (n + 1) (n + 2) (by omega) (by omega), if_pos (by omega),
      show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega, ← hs]
    ring

/-- The strings off the middle: from an even value one may also stay. -/
lemma v_rec (n s : ℕ) (hs : 1 ≤ s) :
    v (n + 1) s = v n (s - 1) + v n (s + 1) + (if s % 2 = 0 then v n s else 0) := by
  rcases (show n + 1 < s ∨ s = n + 1 ∨ s = n ∨ s + 1 ≤ n by omega) with h | h | h | h
  · rw [v_big _ _ h, v_big n (s - 1) (by omega), v_big n (s + 1) (by omega), v_big n s (by omega)]
    simp
  · subst h
    rw [v_eqT _ _ le_rfl, Nat.sub_self, T_zero, show n + 1 - 1 = n by omega, v_eqT n n le_rfl,
      Nat.sub_self, T_zero, v_big n (n + 1 + 1) (by omega), v_big n (n + 1) (by omega)]
    simp
  · subst h
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [v_eqT _ _ (by omega), show m + 1 + 1 - (m + 1) = 1 by omega, T_one, v_eqT _ _ (by omega),
      show m + 1 - (m + 1 - 1) = 1 by omega, show m + 1 = m + 1 by rfl, T_one,
      v_big _ (m + 1 + 1) (by omega), v_eqT _ (m + 1) le_rfl, Nat.sub_self, T_zero]
    split_ifs with h <;> omega
  · rw [v_eqT _ _ (by omega), v_eqT n (s - 1) (by omega), v_eqT n (s + 1) (by omega),
      v_eqT n s (by omega), T_rec n (n + 1 - s) (by omega) (by omega),
      show (n + 1 + (n + 1 - s)) % 2 = s % 2 by omega, show n + 1 - s - 2 = n - (s + 1) by omega,
      show n + 1 - s - 1 = n - s by omega, show n + 1 - s = n - (s - 1) by omega]
    ring

/-- The even and odd parts of the half row n as polynomials in z = y^2:
alpha_n = sum_m v(n, 2m) z^m, beta_n = sum_m v(n, 2m + 1) z^m. -/
noncomputable def α (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (n + 1), Polynomial.C (v n (2 * m) : ℚ) * Polynomial.X ^ m

noncomputable def β (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (n + 1), Polynomial.C (v n (2 * m + 1) : ℚ) * Polynomial.X ^ m

lemma coeff_α (n m : ℕ) : (α n).coeff m = (v n (2 * m) : ℚ) := by
  unfold α
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [v_big n (2 * m) (by omega)]
    simp

lemma coeff_β (n m : ℕ) : (β n).coeff m = (v n (2 * m + 1) : ℚ) := by
  unfold β
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [v_big n (2 * m + 1) (by omega)]
    simp

/-- The odd values: z beta_(n+1) = (z + 1) alpha_n - v(n, 0). -/
lemma polyI (n : ℕ) :
    Polynomial.X * β (n + 1) = (Polynomial.X + 1) * α n - Polynomial.C (v n 0 : ℚ) := by
  ext m
  rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_C]
  rcases m with _ | m
  · simp [coeff_α]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_β, coeff_α, coeff_α, if_neg (by omega),
      v_rec n (2 * m + 1) (by omega), if_neg (by omega), show 2 * m + 1 - 1 = 2 * m by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    push_cast
    ring

/-- The even values: alpha_(n+1) = alpha_n + (z + 1) beta_n + v(n, 1). -/
lemma polyII (n : ℕ) :
    α (n + 1) = α n + (Polynomial.X + 1) * β n + Polynomial.C (v n 1 : ℚ) := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_add, add_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_C]
  rcases m with _ | m
  · simp only [coeff_α, coeff_β, Polynomial.coeff_X_mul_zero, mul_zero, zero_add]
    rw [v_edge]
    push_cast
    ring
  · rw [Polynomial.coeff_X_mul, coeff_α, coeff_α, coeff_β, coeff_β, if_neg (by omega),
      v_rec n (2 * (m + 1)) (by omega), if_pos (by omega), show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast
    ring

/-- The half rows at the kernel root z = W - 1. -/
noncomputable def e (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (W - 1) (α n)

noncomputable def f (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (W - 1) (β n)

lemma ef_I (n : ℕ) : (W - 1) * f (n + 1) = W * e n - (v n 0 : ℚ⟦X⟧) := by
  have h := congrArg (Polynomial.aeval (W - 1)) (polyI n)
  simp only [map_mul, map_sub, map_add, Polynomial.aeval_X, map_one, map_natCast] at h
  unfold e f
  linear_combination h

lemma ef_II (n : ℕ) : e (n + 1) = e n + W * f n + (v n 1 : ℚ⟦X⟧) := by
  have h := congrArg (Polynomial.aeval (W - 1)) (polyII n)
  simp only [map_mul, map_add, Polynomial.aeval_X, map_one, map_natCast] at h
  unfold e f
  linear_combination h

lemma e_zero : e 0 = 1 := by
  have h0 : v 0 0 = 1 := by decide
  simp [e, α, h0]

lemma f_zero : f 0 = 0 := by
  have h0 : v 0 1 = 0 := by decide
  simp [f, β, h0]

/-- The truncated kernel identity: the partial sums of the series below. -/
lemma ker_partial (N : ℕ) :
    (W - 1) - X ^ 2 * W * (∑ n ∈ range N, X ^ n * (v n 0 : ℚ⟦X⟧))
      + X * (W - 1) * (∑ n ∈ range N, X ^ n * (v n 1 : ℚ⟦X⟧)) =
      X ^ N * ((W - 1) * e N + X * W * (W - 1) * f N) := by
  induction N with
  | zero => simp [e_zero, f_zero]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih - X ^ (N + 1) * (W - 1) * ef_II N - X ^ (N + 2) * W * ef_I N +
      X ^ N * e N * kerW

/-- The diagonal series F_s = sum_n v(n, s) X^n. -/
noncomputable def F (s : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (v n s : ℚ)

lemma trunc_F (s N j : ℕ) (hj : j < N) :
    coeff j (∑ n ∈ range N, X ^ n * ((v n s : ℕ) : ℚ⟦X⟧)) = coeff j (F s) := by
  rw [map_sum, sum_eq_single j]
  · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, coeff_zero_C]
    simp [F]
  · intro m _ hm
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [← map_natCast C, coeff_C, if_neg (by omega)]
    · rfl
  · intro h
    rw [mem_range] at h
    omega

/-- The kernel identity. -/
lemma kernel : (W - 1) - X ^ 2 * W * F 0 + X * (W - 1) * F 1 = 0 := by
  ext K
  have h := congrArg (coeff K) (ker_partial (K + 1))
  rw [coeff_X_pow_mul_low] at h
  have d0 : coeff K (X ^ 2 * W * (∑ n ∈ range (K + 1), X ^ n * ((v n 0 : ℕ) : ℚ⟦X⟧)) -
      X ^ 2 * W * F 0) = 0 := by
    rw [← mul_sub]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, trunc_F 0 (K + 1) j (by omega), sub_self]
  have d1 : coeff K (X * (W - 1) * (∑ n ∈ range (K + 1), X ^ n * ((v n 1 : ℕ) : ℚ⟦X⟧)) -
      X * (W - 1) * F 1) = 0 := by
    rw [← mul_sub]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, trunc_F 1 (K + 1) j (by omega), sub_self]
  rw [map_add, map_sub] at h
  rw [map_sub] at d0 d1
  rw [map_add, map_sub, map_zero]
  linarith

/-- The middle column along the diagonals. -/
lemma edge : F 0 = 1 + X * (F 0 + F 1 + F 1) := by
  ext n
  rcases n with _ | m
  · have : v 0 0 = 1 := by decide
    simp [F, this]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
    simp only [F, map_add, coeff_mk]
    rw [v_edge m]
    push_cast
    ring

lemma vert_odd (k : ℕ) : F (2 * k + 1) = X * (F (2 * k) + F (2 * k + 2)) := by
  ext n
  rcases n with _ | m
  · simp [F, v_big 0 (2 * k + 1) (by omega)]
  · rw [coeff_succ_X_mul]
    simp only [F, map_add, coeff_mk]
    rw [v_rec m (2 * k + 1) (by omega), if_neg (by omega), show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    push_cast
    ring

lemma vert_even (k : ℕ) : F (2 * k + 2) = X * (F (2 * k + 1) + F (2 * k + 3) + F (2 * k + 2)) := by
  ext n
  rcases n with _ | m
  · simp [F, v_big 0 (2 * k + 2) (by omega)]
  · rw [coeff_succ_X_mul]
    simp only [F, map_add, coeff_mk]
    rw [v_rec m (2 * k + 2) (by omega), if_pos (by omega), show 2 * k + 2 - 1 = 2 * k + 1 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    push_cast
    ring

/-- The middle column from the kernel identity: F_0 (2 X^2 W - (1 - X)(W - 1)) = W - 1. -/
lemma hF0 : F 0 * (2 * X ^ 2 * W - (1 - X) * (W - 1)) = W - 1 := by
  linear_combination (-2 : ℚ⟦X⟧) * kernel - (W - 1) * edge

/-- F_0^2 (1 - X)(1 - X - 4X^2) = 1. -/
lemma KL : F 0 ^ 2 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) = 1 := by
  have hD : (2 * X ^ 2 * W - (1 - X) * (W - 1)) ^ 2 =
      (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) * (W - 1) ^ 2 := by
    linear_combination (-4 * X ^ 2) * kerW
  apply mul_right_cancel₀ (pow_ne_zero 2 W_sub_one_ne)
  linear_combination (-F 0 ^ 2) * hD + (F 0 * (2 * X ^ 2 * W - (1 - X) * (W - 1)) + (W - 1)) * hF0

/-! ### The target series -/

/-- The first diagonal from the middle column: 2 X F_1 = P_1 + Q_1 F_0. -/
lemma hF1 : (2 * X) * F 1 = (-1) + (1 - X) * F 0 := by
  linear_combination (-1 : ℚ⟦X⟧) * edge

lemma hF2 : (2 * X ^ 2) * F 2 = (-1) + (1 - X - 2 * X ^ 2) * F 0 := by
  have hv : F 1 = X * (F 0 + F 2) := vert_odd 0
  linear_combination (-2 * X) * hv + (1) * hF1

lemma hF3 : (2 * X ^ 3) * F 3 = (-1 + X + X ^ 2) + (1 - 2 * X - 2 * X ^ 2 + 3 * X ^ 3) * F 0 := by
  have hv : F 2 = X * (F 1 + F 3 + F 2) := vert_even 0
  linear_combination (-2 * X ^ 2) * hv + (1 - X) * hF2 + (-X ^ 2) * hF1

/-! ### The differential equation and the recurrence -/

/-- The middle column's differential equation, from F_0^2 R = c^2. -/
lemma ode0 : (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3) * θ (F 0) = (2 * X + 6 * X ^ 2 - 12 * X ^ 3) * F 0 := by
  have h := congrArg θ KL
  simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
  linear_combination (F 0 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3)) * h - (2 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) * θ (F 0) + F 0 * (-2 * X - 6 * X ^ 2 + 12 * X ^ 3)) * KL

/-- Mathar's recurrence as a differential equation: L f = B. -/
lemma ode : pl [1, -3, -4, 13, 5, -12] * θ (F 3) + pl [3, -8, -12, 30, 11, -18] * F 3 = pl [0, 0, 0, 6, -3] := by
  have e1 : (2 * X ^ 3) * F 3 = (-1 + X + X ^ 2) + (1 - 2 * X - 2 * X ^ 2 + 3 * X ^ 3) * F 0 := hF3
  have e2 : (6 * X ^ 3) * F 3 + (2 * X ^ 3) * θ (F 3) =
      (X + 2 * X ^ 2) + (-2 * X - 4 * X ^ 2 + 9 * X ^ 3) * F 0 + (1 - 2 * X - 2 * X ^ 2 + 3 * X ^ 3) * θ (F 0) := by
    have h := congrArg θ e1
    simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
    linear_combination h
  have o1 := ode0
  have hK : ((X ^ 3 * (4)) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_constantCoeff (by simp [cc_ofNat]))
  have h : (X ^ 3 * (4)) * ((1 - 3 * X - 4 * X ^ 2 + 13 * X ^ 3 + 5 * X ^ 4 - 12 * X ^ 5) * θ (F 3) + (3 - 8 * X - 12 * X ^ 2 + 30 * X ^ 3 + 11 * X ^ 4 - 18 * X ^ 5) * F 3) = (X ^ 3 * (4)) * (6 * X ^ 3 - 3 * X ^ 4) := by
    linear_combination (2 * X - 18 * X ^ 3 - 8 * X ^ 4 + 36 * X ^ 5) * e1 + (2 - 6 * X - 8 * X ^ 2 + 26 * X ^ 3 + 10 * X ^ 4 - 24 * X ^ 5) * e2 + (1 - 3 * X - 3 * X ^ 2 + 11 * X ^ 3 + 3 * X ^ 4 - 9 * X ^ 5) * o1
  have ha1 : pl [1, -3, -4, 13, 5, -12] = (1 - 3 * X - 4 * X ^ 2 + 13 * X ^ 3 + 5 * X ^ 4 - 12 * X ^ 5) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [3, -8, -12, 30, 11, -18] = (3 - 8 * X - 12 * X ^ 2 + 30 * X ^ 3 + 11 * X ^ 4 - 18 * X ^ 5) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [0, 0, 0, 6, -3] = (6 * X ^ 3 - 3 * X ^ 4) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

lemma u_a (m : ℕ) (hm : 3 ≤ m) : v m 3 = a m := by
  rw [v, if_pos hm, a]

/-- Mathar's recurrence. -/
theorem recur : ∀ n : ℕ, 8 ≤ n →
    ((n : ℤ) + 3) * (a n : ℤ) + (-3 * (n : ℤ) - 5) * (a (n - 1) : ℤ) + 4 * (-(n : ℤ) - 1) * (a (n - 2) : ℤ) + (13 * (n : ℤ) - 9) * (a (n - 3) : ℤ) + (5 * (n : ℤ) - 9) * (a (n - 4) : ℤ) + 6 * (-2 * (n : ℤ) + 7) * (a (n - 5) : ℤ) = 0 := by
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
  have u0 : (v n 3 : ℚ) = (a n : ℚ) := by rw [u_a _ (by omega)]
  have u1 : (v (n - 1) 3 : ℚ) = (a (n - 1) : ℚ) := by rw [u_a _ (by omega)]
  have u2 : (v (n - 2) 3 : ℚ) = (a (n - 2) : ℚ) := by rw [u_a _ (by omega)]
  have u3 : (v (n - 3) 3 : ℚ) = (a (n - 3) : ℚ) := by rw [u_a _ (by omega)]
  have u4 : (v (n - 4) 3 : ℚ) = (a (n - 4) : ℚ) := by rw [u_a _ (by omega)]
  have u5 : (v (n - 5) 3 : ℚ) = (a (n - 5) : ℚ) := by rw [u_a _ (by omega)]
  rw [u0, u1, u2, u3, u4, u5, c1, c2, c3, c4, c5] at h
  have goal : ((n : ℚ) + 3) * (a n : ℚ) + (-3 * (n : ℚ) - 5) * (a (n - 1) : ℚ) + 4 * (-(n : ℚ) - 1) * (a (n - 2) : ℚ) + (13 * (n : ℚ) - 9) * (a (n - 3) : ℚ) + (5 * (n : ℚ) - 9) * (a (n - 4) : ℚ) + 6 * (-2 * (n : ℚ) + 7) * (a (n - 5) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-! ### The generating function -/

lemma rad_const : constantCoeff ((X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ - 1) = 0 := by
  rw [map_sub, map_mul, PowerSeries.constantCoeff_inv]
  simp

lemma S_sq : S ^ 2 = (X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ := by
  have ha : HasSubst ((X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ - 1) :=
    HasSubst.of_constantCoeff_zero' rad_const
  rw [S, ← subst_pow ha, pow_two (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)),
    ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, PowerSeries.binomialSeries_nat, pow_one,
    ← coe_substAlgHom ha, map_add, map_one, coe_substAlgHom ha, subst_X ha]
  ring

lemma S_const : constantCoeff S = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' rad_const
  have h := constantCoeff_subst ha (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  rw [finsum_eq_single _ 0] at h
  · refine h.trans ?_
    simp
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff ((X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ - 1) = 0 :=
      rad_const
    rw [map_pow, h0, zero_pow hd, smul_zero]

lemma F0_const : constantCoeff (F 0) = 1 := by
  have : v 0 0 = 1 := by decide
  simp [F, ← coeff_zero_eq_constantCoeff_apply, this]

/-- The square root of the entry: S = (1 - X) F_0. -/
lemma hS : S = (1 - X) * F 0 := by
  have hinv : (4 * X ^ 2 + X - 1 : ℚ⟦X⟧) * (4 * X ^ 2 + X - 1 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hne : (4 * X ^ 2 + X - 1 : ℚ⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff (by simp)
  have h1 : (S - (1 - X) * F 0) * (S + (1 - X) * F 0) = 0 := by
    apply mul_left_cancel₀ hne
    rw [mul_zero]
    linear_combination (4 * X ^ 2 + X - 1) * S_sq + (X - 1) * hinv + (1 - X) * KL
  rcases mul_eq_zero.mp h1 with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_add, map_mul, S_const, F0_const] at this
    simp at this

/-- van Hoeij's generating function. -/
lemma gf : X ^ 3 * PowerSeries.mk (fun n => if 3 ≤ n then (a n : ℚ) else 0) =
    C (1 / 2 : ℚ) * ((-3 * X ^ 2 - X + 1) * S - 1 + X + X ^ 2) := by
  have hm : PowerSeries.mk (fun n => if 3 ≤ n then (a n : ℚ) else 0) = F 3 := by
    ext n
    simp only [coeff_mk, F]
    split_ifs with h
    · rw [u_a n h]
    · rw [v_big n 3 (by omega)]
      simp
  have h2 : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  rw [hm, hS]
  linear_combination C (1 / 2 : ℚ) * hF3 - X ^ 3 * F 3 * h2

/-- The block: van Hoeij's generating function, as the series sum_{n >= 3} a(n) x^n,
and Mathar's recurrence. -/
theorem conjecture :
    X ^ 3 * PowerSeries.mk (fun n => if 3 ≤ n then (a n : ℚ) else 0) =
        C (1 / 2 : ℚ) * ((-3 * X ^ 2 - X + 1) * S - 1 + X + X ^ 2) ∧
    ∀ n : ℕ, 8 ≤ n →
      ((n : ℤ) + 3) * (a n : ℤ) + (-3 * (n : ℤ) - 5) * (a (n - 1) : ℤ) + 4 * (-(n : ℤ) - 1) * (a (n - 2) : ℤ) + (13 * (n : ℤ) - 9) * (a (n - 3) : ℤ) + (5 * (n : ℤ) - 9) * (a (n - 4) : ℤ) + 6 * (-2 * (n : ℤ) + 7) * (a (n - 5) : ℤ) = 0 :=
  ⟨gf, recur⟩

end OMA.S_oeis_a026572

theorem OMA.solution : type_of% @OMA.S_oeis_a026572.main :=
  OMA.S_oeis_a026572.conjecture
