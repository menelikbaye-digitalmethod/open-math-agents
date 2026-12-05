import OMAStatements.S_oeis_a026155
-- oeis-a026155: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
OEIS A026155 (Clark Kimberling): T(n,n-4), where T is the array in A026148.
Conjectures from Chai Wah Wu, Mar 23 2020: a(n) = 12*a(n-1) - 53*a(n-2) + 90*a(n-3) + 26*a(n-4) - 256*a(n-5) + 160*a(n-6) + 224*a(n-7) - 203*a(n-8) - 84*a(n-9) + 77*a(n-10) + 14*a(n-11) - 7*a(n-12) for n > 15. G.f.: x^4*(x - 1)^2*(x^6 - 6*x^5 - 13*x^4 + 8*x^3 + 8*x^2 - 6*x + 1)/((7*x^6 + 7*x^5 - 21*x^4 + 14*x^2 - 7*x + 1)*(x^6 - 3*x^5 - 5*x^4 + 8*x^3 + 4*x^2 - 5*x + 1)).

Proof (kernel method). With u(m, d) = T(m+2, m+4-d), the row polynomials E_m(y) = sum_d u(m, d) y^d
satisfy y E_(m+1) = (1 + y + y^2) E_m - u(m, 0) (`row_poly`); at the kernel root y = X M, M the
Motzkin series, they telescope to F_0 = M E_0 (`kernel`), so X^4 F_0 = P_0 + Q_0 M (`hF0`). The
right edge F_0 = 1 + X (F_0 + F_1) and the recursion along the diagonals (`vert`) give X^(d+4) F_d =
P_d + Q_d M (`hF`). The target T(n, n - k) is the diagonal d = k + 2 at n = m + 2 (`G`, `hG`); a
recurrence of order 10 for it, found by linear algebra, is the differential equation L G = B in θ =
X d/dX, an identity linear in M once θ M is replaced by its value from the Motzkin equation (`ode`,
`rec10`). It computes a(20) to a(32) from the values below n = 14 (`decide`), and Wu's recurrence
fails at n = 32 (`disproof`).
-/

namespace OMA.S_oeis_a026155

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

/-! ### The array A026148 -/

lemma T_zero (m : ℕ) : T (m + 2) 0 = 1 := by
  cases m with
  | zero => rfl
  | succ m => rw [T, if_neg (by omega), if_pos rfl]

lemma T_one (m : ℕ) : T (m + 2) 1 = m + 1 := by
  cases m with
  | zero => rfl
  | succ m => rw [T, if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma T_edge (m : ℕ) : T (m + 3) (m + 5) = T (m + 2) (m + 3) + T (m + 2) (m + 4) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma T_rec (m k : ℕ) (h1 : 2 ≤ k) (h2 : k ≤ m + 4) :
    T (m + 3) k = T (m + 2) (k - 2) + T (m + 2) (k - 1) + T (m + 2) k := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- u(m, d) = T(m + 2, m + 4 - d): the d-th diagonal from the right edge of row m + 2 (0 for
d > m + 4). -/
def u (m d : ℕ) : ℕ := if d ≤ m + 4 then T (m + 2) (m + 4 - d) else 0

lemma u_big (m d : ℕ) (h : m + 4 < d) : u m d = 0 := by
  rw [u, if_neg (by omega)]

lemma u_eqT (m d : ℕ) (h : d ≤ m + 4) : u m d = T (m + 2) (m + 4 - d) := by
  rw [u, if_pos h]

/-- The right edge: u(m+1, 0) = u(m, 0) + u(m, 1). -/
lemma u_edge (m : ℕ) : u (m + 1) 0 = u m 0 + u m 1 := by
  rw [u_eqT (m + 1) 0 (by omega), u_eqT m 0 (by omega), u_eqT m 1 (by omega),
    show m + 1 + 4 - 0 = m + 5 by omega, show m + 1 + 2 = m + 3 by omega, T_edge,
    show m + 4 - 0 = m + 4 by omega, show m + 4 - 1 = m + 3 by omega, add_comm]

lemma u_rec (m d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ m + 3) :
    u (m + 1) d = u m (d - 1) + u m d + u m (d + 1) := by
  rw [u_eqT (m + 1) d (by omega), show m + 1 + 2 = m + 3 by omega,
    T_rec m _ (by omega) (by omega), u_eqT m (d - 1) (by omega), u_eqT m d (by omega),
    u_eqT m (d + 1) (by omega), show m + 1 + 4 - d - 2 = m + 4 - (d + 1) by omega,
    show m + 1 + 4 - d - 1 = m + 4 - d by omega, show m + 1 + 4 - d = m + 4 - (d - 1) by omega]
  ring

/-- The row polynomial sum_d u(m, d) y^d of row m + 2. -/
noncomputable def rowP (m : ℕ) : Polynomial ℚ :=
  ∑ d ∈ range (m + 5), Polynomial.C (u m d : ℚ) * Polynomial.X ^ d

lemma coeff_rowP (m e : ℕ) : (rowP m).coeff e = (u m e : ℚ) := by
  unfold rowP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [u_big m e (by omega)]
    simp

/-- The row recursion as a polynomial identity: only the right edge needs a correction. -/
lemma row_poly (m : ℕ) :
    Polynomial.X ^ 1 * rowP (m + 1) + Polynomial.C (u m 0 : ℚ) =
      rowP m + Polynomial.X ^ 1 * rowP m + Polynomial.X ^ 2 * rowP m := by
  ext e
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow_mul', coeff_rowP]
  rcases (show e = 0 ∨ e = 1 ∨ (2 ≤ e ∧ e ≤ m + 4) ∨ e = m + 5 ∨ e = m + 6 ∨ m + 6 < e by omega)
    with h | h | h | h | h | h
  · subst h
    simp
  · subst h
    simp only [if_pos (show 1 ≤ 1 by omega), if_neg (show ¬ (1 : ℕ) = 0 by omega),
      if_neg (show ¬ 2 ≤ 1 by omega)]
    rw [show 1 - 1 = 0 by rfl, u_edge m]
    push_cast
    ring
  · simp only [if_pos (show 1 ≤ e by omega), if_neg (show ¬ e = 0 by omega),
      if_pos (show 2 ≤ e by omega)]
    rw [u_rec m (e - 1) (by omega) (by omega), show e - 1 - 1 = e - 2 by omega,
      show e - 1 + 1 = e by omega]
    push_cast
    ring
  · subst h
    simp only [if_pos (show 1 ≤ m + 5 by omega), if_neg (show ¬ m + 5 = 0 by omega),
      if_pos (show 2 ≤ m + 5 by omega)]
    rw [u_eqT (m + 1) _ (by omega), show m + 1 + 4 - (m + 5 - 1) = 1 by omega,
      show m + 1 + 2 = (m + 1) + 2 by rfl, T_one (m + 1), u_big m (m + 5) (by omega),
      u_eqT m (m + 5 - 1) (by omega), show m + 4 - (m + 5 - 1) = 0 by omega, T_zero,
      u_eqT m (m + 5 - 2) (by omega), show m + 4 - (m + 5 - 2) = 1 by omega, T_one]
    push_cast
    ring
  · subst h
    simp only [if_pos (show 1 ≤ m + 6 by omega), if_neg (show ¬ m + 6 = 0 by omega),
      if_pos (show 2 ≤ m + 6 by omega)]
    rw [u_eqT (m + 1) _ (by omega), show m + 1 + 4 - (m + 6 - 1) = 0 by omega,
      show m + 1 + 2 = (m + 1) + 2 by rfl, T_zero (m + 1), u_big m (m + 6) (by omega),
      u_big m (m + 6 - 1) (by omega), u_eqT m (m + 6 - 2) (by omega),
      show m + 4 - (m + 6 - 2) = 0 by omega, T_zero]
    norm_num
  · simp only [if_pos (show 1 ≤ e by omega), if_neg (show ¬ e = 0 by omega),
      if_pos (show 2 ≤ e by omega)]
    rw [u_big (m + 1) _ (by omega), u_big m e (by omega), u_big m (e - 1) (by omega),
      u_big m (e - 2) (by omega)]
    norm_num

/-- The row polynomial at the kernel root X M. -/
noncomputable def E (m : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (X * M) (rowP m)

lemma XM_eq : X * M = X * (1 + X * M + (X * M) ^ 2) := by
  linear_combination X * M_quad

/-- The row recursion at the kernel root. -/
lemma row_ps (m : ℕ) : X * M * E (m + 1) = M * E m - (u m 0 : ℚ⟦X⟧) := by
  have h := congrArg (Polynomial.aeval (X * M)) (row_poly m)
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  unfold E
  linear_combination X * h - Polynomial.aeval (X * M) (rowP m) * XM_eq

/-- The diagonal series F_d = sum_m u(m, d) X^m (row m + 2 at X^m). -/
noncomputable def F (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (u m d : ℚ)

lemma E_zero : E 0 = 1 + X * M + 2 * (X * M) ^ 2 + (X * M) ^ 3 + (X * M) ^ 4 := by
  have h0 : u 0 0 = 1 := by decide
  have h1 : u 0 1 = 1 := by decide
  have h2 : u 0 2 = 2 := by decide
  have h3 : u 0 3 = 1 := by decide
  have h4 : u 0 4 = 1 := by decide
  unfold E rowP
  simp only [show 0 + 5 = 5 by rfl, sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2, h3,
    h4]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Nat.cast_one,
    Nat.cast_ofNat, map_one, map_ofNat, pow_zero, one_mul, pow_one]

lemma low0 (N j : ℕ) (hj : j ≤ N) :
    coeff j (∑ m ∈ range N, X ^ (m + 1) * ((u m 0 : ℕ) : ℚ⟦X⟧)) = coeff j (X * F 0) := by
  rw [map_sum]
  rcases j with _ | j
  · rw [sum_eq_zero (fun m _ => by rw [coeff_X_pow_mul', if_neg (by omega)])]
    simp
  · rw [coeff_succ_X_mul, sum_eq_single j]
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

/-- The kernel identity: the edge terms of the rows, summed, give F_0 = M E_0. -/
lemma kernel : F 0 = M * (1 + X * M + 2 * (X * M) ^ 2 + (X * M) ^ 3 + (X * M) ^ 4) := by
  rw [← E_zero]
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  ext K
  have ht := telescope (fun j => E (j - 1)) (fun m => (u m 0 : ℚ⟦X⟧))
    (fun m => by simpa using row_ps m) K
  simp only [show (1 : ℕ) - 1 = 0 by rfl, show K + 1 - 1 = K by omega] at ht
  have hd : X * F 0 - X * (M * E 0) =
      (X * F 0 - ∑ m ∈ range K, X ^ (m + 1) * ((u m 0 : ℕ) : ℚ⟦X⟧)) - X ^ (K + 1) * (M * E K) := by
    linear_combination -ht
  have h0 : coeff K (X * F 0 - X * (M * E 0)) = 0 := by
    rw [hd, map_sub, coeff_X_pow_mul_low, sub_zero, map_sub, low0 K K le_rfl, sub_self]
  rwa [map_sub, sub_eq_zero] at h0

/-- The right edge along the diagonals: F_0 = 1 + X (F_0 + F_1). -/
lemma vert0 : F 0 = 1 + X * (F 0 + F 1) := by
  ext n
  rcases n with _ | m
  · have : u 0 0 = 1 := by decide
    simp [F, this]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, coeff_one, u_edge m]
    simp

/-! ### The diagonals -/

/-- The edge diagonal from the kernel identity: X^4 F_0 = P_0 + Q_0 M. -/
lemma hF0 : (X ^ 4) * F 0 = (-1 + 2 * X - X ^ 2) + (1 - 3 * X + 2 * X ^ 2) * M := by
  linear_combination X ^ 4 * kernel + ((-1 + 2 * X - X ^ 2) + (-X ^ 2 + X ^ 3 - X ^ 4) * M + (-X ^ 4) * M ^ 2 + (-X ^ 6) * M ^ 3) * M_quad

lemma hF1 : (X ^ 5) * F 1 = (-1 + 3 * X - 3 * X ^ 2 + X ^ 3 - X ^ 4) + (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * M := by
  linear_combination (-X ^ 4) * vert0 + (1 - X) * hF0

lemma vert1 : F 1 = 1 + X * (F 0 + F 1 + F 2) := by
  have f0 : u 0 1 = 1 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rw [u_rec m 1 (by omega) (by omega)]
    simp

lemma hF2 : (X ^ 6) * F 2 = (-1 + 4 * X - 5 * X ^ 2 + 2 * X ^ 3 - X ^ 4) + (1 - 5 * X + 8 * X ^ 2 - 4 * X ^ 3) * M := by
  linear_combination (-X ^ 5) * vert1 + (1 - X) * hF1 + (-X ^ 2) * hF0

lemma vert2 : F 2 = 2 + X * (F 1 + F 2 + F 3) := by
  have f0 : u 0 2 = 2 := by decide
  rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
  ext n
  rcases n with _ | m
  · simp [F, f0]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rw [u_rec m 2 (by omega) (by omega)]
    simp

lemma hF3 : (X ^ 7) * F 3 = (-1 + 5 * X - 8 * X ^ 2 + 4 * X ^ 3 - X ^ 6) + (1 - 6 * X + 12 * X ^ 2 - 8 * X ^ 3 - X ^ 4 + 2 * X ^ 5) * M := by
  linear_combination (-X ^ 6) * vert2 + (1 - X) * hF2 + (-X ^ 2) * hF1

lemma vert3 : F 3 = 1 + X * (F 2 + F 3 + F 4) := by
  have f0 : u 0 3 = 1 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rw [u_rec m 3 (by omega) (by omega)]
    simp

lemma hF4 : (X ^ 8) * F 4 = (-1 + 6 * X - 12 * X ^ 2 + 8 * X ^ 3 + X ^ 4 - 2 * X ^ 5) + (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * M := by
  linear_combination (-X ^ 7) * vert3 + (1 - X) * hF3 + (-X ^ 2) * hF2

lemma vert4 : F 4 = 1 + X * (F 3 + F 4 + F 5) := by
  have f0 : u 0 3 = 1 := by decide
  have f1 : u 0 4 = 1 := by decide
  have f2 : u 0 5 = 0 := by decide
  have f3 : u 1 4 = 2 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0, f1, f2, f3]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rcases (show m < 1 ∨ 1 ≤ m by omega) with hm | hm
    · interval_cases m <;> norm_num [f0, f1, f2, f3]
    · rw [u_rec m 4 (by omega) (by omega)]
      simp [show m ≠ 0 by omega]

lemma hF5 : (X ^ 9) * F 5 = (-1 + 7 * X - 17 * X ^ 2 + 15 * X ^ 3 + X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6) + (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) * M := by
  linear_combination (-X ^ 8) * vert4 + (1 - X) * hF4 + (-X ^ 2) * hF3

lemma vert5 : F 5 = X * (F 4 + F 5 + F 6) := by
  have f0 : u 0 4 = 1 := by decide
  have f1 : u 0 5 = 0 := by decide
  have f2 : u 0 6 = 0 := by decide
  have f3 : u 1 4 = 2 := by decide
  have f4 : u 1 5 = 1 := by decide
  have f5 : u 1 6 = 0 := by decide
  have f6 : u 2 5 = 3 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0, f1, f2, f3, f4, f5, f6]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rcases (show m < 2 ∨ 2 ≤ m by omega) with hm | hm
    · interval_cases m <;> norm_num [f0, f1, f2, f3, f4, f5, f6]
    · rw [u_rec m 5 (by omega) (by omega)]
      simp [show m ≠ 0 by omega, show m ≠ 1 by omega]

lemma hF6 : (X ^ 10) * F 6 = (-1 + 8 * X - 23 * X ^ 2 + 26 * X ^ 3 - 2 * X ^ 4 - 16 * X ^ 5 + 8 * X ^ 6) + (1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) * M := by
  linear_combination (-X ^ 9) * vert5 + (1 - X) * hF5 + (-X ^ 2) * hF4

/-- The target diagonal at index n = m + 2. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => if 2 ≤ n then (u (n - 2) 6 : ℚ) else 0

lemma G_eq : G = X ^ 2 * F 6 := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [G, F, coeff_mk]

lemma hG : (X ^ 8) * G = (-1 + 8 * X - 23 * X ^ 2 + 26 * X ^ 3 - 2 * X ^ 4 - 16 * X ^ 5 + 8 * X ^ 6) + (1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) * M := by
  linear_combination (X ^ 8) * G_eq + hF6

/-! ### The differential equation and the recurrence -/

lemma θR : θ (X ^ 8) = (8 * X ^ 8) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θP : θ (-1 + 8 * X - 23 * X ^ 2 + 26 * X ^ 3 - 2 * X ^ 4 - 16 * X ^ 5 + 8 * X ^ 6) = (8 * X - 46 * X ^ 2 + 78 * X ^ 3 - 8 * X ^ 4 - 80 * X ^ 5 + 48 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θQ : θ (1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) = (-9 * X + 60 * X ^ 2 - 126 * X ^ 3 + 44 * X ^ 4 + 145 * X ^ 5 - 138 * X ^ 6 + 7 * X ^ 7 + 16 * X ^ 8) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

/-- The recurrence as a differential equation: L G = B. -/
lemma ode : pl [-1, 11, -45, 75, -5, -133, 114, 40, -69, 7, 6] * θ (G) + pl [-10, 100, -366, 528, 18, -780, 518, 184, -206, 12, 6] * G = pl [0, 0, 0, 0, -14, 84, -182, 168, -56] := by
  have e1 : (X ^ 8) * G = (-1 + 8 * X - 23 * X ^ 2 + 26 * X ^ 3 - 2 * X ^ 4 - 16 * X ^ 5 + 8 * X ^ 6) + (1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) * M := hG
  have e2 : (8 * X ^ 8) * G + (X ^ 8) * θ (G) =
      (8 * X - 46 * X ^ 2 + 78 * X ^ 3 - 8 * X ^ 4 - 80 * X ^ 5 + 48 * X ^ 6) + (-9 * X + 60 * X ^ 2 - 126 * X ^ 3 + 44 * X ^ 4 + 145 * X ^ 5 - 138 * X ^ 6 + 7 * X ^ 7 + 16 * X ^ 8) * M + (1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) * θ M := by
    have h := congrArg θ e1
    rw [θ_mul (X ^ 8) (G), θ_add (-1 + 8 * X - 23 * X ^ 2 + 26 * X ^ 3 - 2 * X ^ 4 - 16 * X ^ 5 + 8 * X ^ 6) ((1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) * M), θ_mul (1 - 9 * X + 30 * X ^ 2 - 42 * X ^ 3 + 11 * X ^ 4 + 29 * X ^ 5 - 23 * X ^ 6 + X ^ 7 + 2 * X ^ 8) M, θR, θP, θQ] at h
    linear_combination h
  have e4 := θM
  have hK : ((X ^ 16 * (1 - 2 * X - 3 * X ^ 2)) : ℚ⟦X⟧) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_constantCoeff (by simp))
  have h : (X ^ 16 * (1 - 2 * X - 3 * X ^ 2)) * ((-1 + 11 * X - 45 * X ^ 2 + 75 * X ^ 3 - 5 * X ^ 4 - 133 * X ^ 5 + 114 * X ^ 6 + 40 * X ^ 7 - 69 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10) * θ (G) + (-10 + 100 * X - 366 * X ^ 2 + 528 * X ^ 3 + 18 * X ^ 4 - 780 * X ^ 5 + 518 * X ^ 6 + 184 * X ^ 7 - 206 * X ^ 8 + 12 * X ^ 9 + 6 * X ^ 10) * G) = (X ^ 16 * (1 - 2 * X - 3 * X ^ 2)) * (-14 * X ^ 4 + 84 * X ^ 5 - 182 * X ^ 6 + 168 * X ^ 7 - 56 * X ^ 8) := by
    linear_combination (-2 * X ^ 8 + 16 * X ^ 9 - 24 * X ^ 10 - 96 * X ^ 11 + 220 * X ^ 12 + 384 * X ^ 13 - 1136 * X ^ 14 - 200 * X ^ 15 + 1800 * X ^ 16 - 328 * X ^ 17 - 992 * X ^ 18 + 216 * X ^ 19 + 126 * X ^ 20) * e1 + (-X ^ 8 + 13 * X ^ 9 - 64 * X ^ 10 + 132 * X ^ 11 - 20 * X ^ 12 - 348 * X ^ 13 + 395 * X ^ 14 + 211 * X ^ 15 - 491 * X ^ 16 + 25 * X ^ 17 + 199 * X ^ 18 - 33 * X ^ 19 - 18 * X ^ 20) * e2 + (-X ^ 8 + 20 * X ^ 9 - 174 * X ^ 10 + 852 * X ^ 11 - 2503 * X ^ 12 + 4144 * X ^ 13 - 2142 * X ^ 14 - 5500 * X ^ 15 + 11741 * X ^ 16 - 6316 * X ^ 17 - 6310 * X ^ 18 + 10004 * X ^ 19 - 2478 * X ^ 20 - 3248 * X ^ 21 + 2124 * X ^ 22 + 24 * X ^ 23 - 269 * X ^ 24 + 20 * X ^ 25 + 12 * X ^ 26) * e4
  have ha1 : pl [-1, 11, -45, 75, -5, -133, 114, 40, -69, 7, 6] = (-1 + 11 * X - 45 * X ^ 2 + 75 * X ^ 3 - 5 * X ^ 4 - 133 * X ^ 5 + 114 * X ^ 6 + 40 * X ^ 7 - 69 * X ^ 8 + 7 * X ^ 9 + 6 * X ^ 10) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [-10, 100, -366, 528, 18, -780, 518, 184, -206, 12, 6] = (-10 + 100 * X - 366 * X ^ 2 + 528 * X ^ 3 + 18 * X ^ 4 - 780 * X ^ 5 + 518 * X ^ 6 + 184 * X ^ 7 - 206 * X ^ 8 + 12 * X ^ 9 + 6 * X ^ 10) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [0, 0, 0, 0, -14, 84, -182, 168, -56] = (-14 * X ^ 4 + 84 * X ^ 5 - 182 * X ^ 6 + 168 * X ^ 7 - 56 * X ^ 8) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

lemma u_a (m : ℕ) (h2 : 2 ≤ m) (hk : 4 ≤ m) : u (m - 2) 6 = a m := by
  rw [u, if_pos (by omega), a, show m - 2 + 2 = m by omega, show m - 2 + 4 - 6 = m - 4 by omega]

/-- A recurrence of order 10 for the diagonal, found by linear algebra. -/
theorem rec10 : ∀ n : ℕ, 14 ≤ n →
    (-(n : ℤ) - 10) * (a n : ℤ) + (11 * (n : ℤ) + 89) * (a (n - 1) : ℤ) + (-45 * (n : ℤ) - 276) * (a (n - 2) : ℤ) + (75 * (n : ℤ) + 303) * (a (n - 3) : ℤ) + (-5 * (n : ℤ) + 38) * (a (n - 4) : ℤ) + (-133 * (n : ℤ) - 115) * (a (n - 5) : ℤ) + (114 * (n : ℤ) - 166) * (a (n - 6) : ℤ) + (40 * (n : ℤ) - 96) * (a (n - 7) : ℤ) + (-69 * (n : ℤ) + 346) * (a (n - 8) : ℤ) + (7 * (n : ℤ) - 51) * (a (n - 9) : ℤ) + (6 * (n : ℤ) - 54) * (a (n - 10) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, G, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 2 ≤ n - 1 by omega), if_pos (show 2 ≤ n - 2 by omega), if_pos (show 2 ≤ n - 3 by omega), if_pos (show 2 ≤ n - 4 by omega), if_pos (show 2 ≤ n - 5 by omega), if_pos (show 2 ≤ n - 6 by omega), if_pos (show 2 ≤ n - 7 by omega), if_pos (show 2 ≤ n - 8 by omega), if_pos (show 2 ≤ n - 9 by omega), if_pos (show 2 ≤ n - 10 by omega)] at h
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
  have c8 : ((n - 8 : ℕ) : ℚ) = (n : ℚ) - 8 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c9 : ((n - 9 : ℕ) : ℚ) = (n : ℚ) - 9 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c10 : ((n - 10 : ℕ) : ℚ) = (n : ℚ) - 10 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have u0 : (u (n - 2) 6 : ℚ) = (a (n) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u1 : (u (n - 1 - 2) 6 : ℚ) = (a (n - 1) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u2 : (u (n - 2 - 2) 6 : ℚ) = (a (n - 2) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u3 : (u (n - 3 - 2) 6 : ℚ) = (a (n - 3) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u4 : (u (n - 4 - 2) 6 : ℚ) = (a (n - 4) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u5 : (u (n - 5 - 2) 6 : ℚ) = (a (n - 5) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u6 : (u (n - 6 - 2) 6 : ℚ) = (a (n - 6) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u7 : (u (n - 7 - 2) 6 : ℚ) = (a (n - 7) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u8 : (u (n - 8 - 2) 6 : ℚ) = (a (n - 8) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u9 : (u (n - 9 - 2) 6 : ℚ) = (a (n - 9) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u10 : (u (n - 10 - 2) 6 : ℚ) = (a (n - 10) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  rw [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] at h
  have goal : (-(n : ℚ) - 10) * (a n : ℚ) + (11 * (n : ℚ) + 89) * (a (n - 1) : ℚ) + (-45 * (n : ℚ) - 276) * (a (n - 2) : ℚ) + (75 * (n : ℚ) + 303) * (a (n - 3) : ℚ) + (-5 * (n : ℚ) + 38) * (a (n - 4) : ℚ) + (-133 * (n : ℚ) - 115) * (a (n - 5) : ℚ) + (114 * (n : ℚ) - 166) * (a (n - 6) : ℚ) + (40 * (n : ℚ) - 96) * (a (n - 7) : ℚ) + (-69 * (n : ℚ) + 346) * (a (n - 8) : ℚ) + (7 * (n : ℚ) - 51) * (a (n - 9) : ℚ) + (6 * (n : ℚ) - 54) * (a (n - 10) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-- Wu's recurrence fails at n = 32: a(32) = 62706875413576, while the right side is 62706875413575. -/
theorem disproof :¬ ((∀ n : ℕ, 15 < n →
      (a n : ℤ) = 12 * a (n - 1) - 53 * a (n - 2) + 90 * a (n - 3) + 26 * a (n - 4) -
        256 * a (n - 5) + 160 * a (n - 6) + 224 * a (n - 7) - 203 * a (n - 8) -
        84 * a (n - 9) + 77 * a (n - 10) + 14 * a (n - 11) - 7 * a (n - 12)) ∧
    PowerSeries.mk (fun n => if 4 ≤ n then (a n : ℚ) else 0) =
      X ^ 4 * (X - 1) ^ 2 * (X ^ 6 - 6 * X ^ 5 - 13 * X ^ 4 + 8 * X ^ 3 + 8 * X ^ 2 - 6 * X + 1) *
        ((7 * X ^ 6 + 7 * X ^ 5 - 21 * X ^ 4 + 14 * X ^ 2 - 7 * X + 1) *
          (X ^ 6 - 3 * X ^ 5 - 5 * X ^ 4 + 8 * X ^ 3 + 4 * X ^ 2 - 5 * X + 1) : PowerSeries ℚ)⁻¹) := by
  intro h
  have h1 := h.1 32 (by norm_num)
  have v4 : a 4 = 1 := by decide +kernel
  have v5 : a 5 = 4 := by decide +kernel
  have v6 : a 6 = 16 := by decide +kernel
  have v7 : a 7 = 56 := by decide +kernel
  have v8 : a 8 = 189 := by decide +kernel
  have v9 : a 9 = 616 := by decide +kernel
  have v10 : a 10 = 1967 := by decide +kernel
  have v11 : a 11 = 6182 := by decide +kernel
  have v12 : a 12 = 19205 := by decide +kernel
  have v13 : a 13 = 59124 := by decide +kernel
  have v14 : a 14 = 180726 := by
    have h := rec10 14 (by norm_num)
    rw [show (14 : ℕ) - 1 = 13 from rfl, show (14 : ℕ) - 2 = 12 from rfl, show (14 : ℕ) - 3 = 11 from rfl, show (14 : ℕ) - 4 = 10 from rfl, show (14 : ℕ) - 5 = 9 from rfl, show (14 : ℕ) - 6 = 8 from rfl, show (14 : ℕ) - 7 = 7 from rfl, show (14 : ℕ) - 8 = 6 from rfl, show (14 : ℕ) - 9 = 5 from rfl, show (14 : ℕ) - 10 = 4 from rfl, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4] at h
    generalize a 14 = x at h ⊢
    push_cast at h
    omega
  have v15 : a 15 = 549276 := by
    have h := rec10 15 (by norm_num)
    rw [show (15 : ℕ) - 1 = 14 from rfl, show (15 : ℕ) - 2 = 13 from rfl, show (15 : ℕ) - 3 = 12 from rfl, show (15 : ℕ) - 4 = 11 from rfl, show (15 : ℕ) - 5 = 10 from rfl, show (15 : ℕ) - 6 = 9 from rfl, show (15 : ℕ) - 7 = 8 from rfl, show (15 : ℕ) - 8 = 7 from rfl, show (15 : ℕ) - 9 = 6 from rfl, show (15 : ℕ) - 10 = 5 from rfl, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5] at h
    generalize a 15 = x at h ⊢
    push_cast at h
    omega
  have v16 : a 16 = 1661646 := by
    have h := rec10 16 (by norm_num)
    rw [show (16 : ℕ) - 1 = 15 from rfl, show (16 : ℕ) - 2 = 14 from rfl, show (16 : ℕ) - 3 = 13 from rfl, show (16 : ℕ) - 4 = 12 from rfl, show (16 : ℕ) - 5 = 11 from rfl, show (16 : ℕ) - 6 = 10 from rfl, show (16 : ℕ) - 7 = 9 from rfl, show (16 : ℕ) - 8 = 8 from rfl, show (16 : ℕ) - 9 = 7 from rfl, show (16 : ℕ) - 10 = 6 from rfl, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6] at h
    generalize a 16 = x at h ⊢
    push_cast at h
    omega
  have v17 : a 17 = 5007520 := by
    have h := rec10 17 (by norm_num)
    rw [show (17 : ℕ) - 1 = 16 from rfl, show (17 : ℕ) - 2 = 15 from rfl, show (17 : ℕ) - 3 = 14 from rfl, show (17 : ℕ) - 4 = 13 from rfl, show (17 : ℕ) - 5 = 12 from rfl, show (17 : ℕ) - 6 = 11 from rfl, show (17 : ℕ) - 7 = 10 from rfl, show (17 : ℕ) - 8 = 9 from rfl, show (17 : ℕ) - 9 = 8 from rfl, show (17 : ℕ) - 10 = 7 from rfl, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7] at h
    generalize a 17 = x at h ⊢
    push_cast at h
    omega
  have v18 : a 18 = 15042722 := by
    have h := rec10 18 (by norm_num)
    rw [show (18 : ℕ) - 1 = 17 from rfl, show (18 : ℕ) - 2 = 16 from rfl, show (18 : ℕ) - 3 = 15 from rfl, show (18 : ℕ) - 4 = 14 from rfl, show (18 : ℕ) - 5 = 13 from rfl, show (18 : ℕ) - 6 = 12 from rfl, show (18 : ℕ) - 7 = 11 from rfl, show (18 : ℕ) - 8 = 10 from rfl, show (18 : ℕ) - 9 = 9 from rfl, show (18 : ℕ) - 10 = 8 from rfl, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8] at h
    generalize a 18 = x at h ⊢
    push_cast at h
    omega
  have v19 : a 19 = 45068836 := by
    have h := rec10 19 (by norm_num)
    rw [show (19 : ℕ) - 1 = 18 from rfl, show (19 : ℕ) - 2 = 17 from rfl, show (19 : ℕ) - 3 = 16 from rfl, show (19 : ℕ) - 4 = 15 from rfl, show (19 : ℕ) - 5 = 14 from rfl, show (19 : ℕ) - 6 = 13 from rfl, show (19 : ℕ) - 7 = 12 from rfl, show (19 : ℕ) - 8 = 11 from rfl, show (19 : ℕ) - 9 = 10 from rfl, show (19 : ℕ) - 10 = 9 from rfl, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9] at h
    generalize a 19 = x at h ⊢
    push_cast at h
    omega
  have v20 : a 20 = 134727499 := by
    have h := rec10 20 (by norm_num)
    rw [show (20 : ℕ) - 1 = 19 from rfl, show (20 : ℕ) - 2 = 18 from rfl, show (20 : ℕ) - 3 = 17 from rfl, show (20 : ℕ) - 4 = 16 from rfl, show (20 : ℕ) - 5 = 15 from rfl, show (20 : ℕ) - 6 = 14 from rfl, show (20 : ℕ) - 7 = 13 from rfl, show (20 : ℕ) - 8 = 12 from rfl, show (20 : ℕ) - 9 = 11 from rfl, show (20 : ℕ) - 10 = 10 from rfl, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10] at h
    generalize a 20 = x at h ⊢
    push_cast at h
    omega
  have v21 : a 21 = 401991436 := by
    have h := rec10 21 (by norm_num)
    rw [show (21 : ℕ) - 1 = 20 from rfl, show (21 : ℕ) - 2 = 19 from rfl, show (21 : ℕ) - 3 = 18 from rfl, show (21 : ℕ) - 4 = 17 from rfl, show (21 : ℕ) - 5 = 16 from rfl, show (21 : ℕ) - 6 = 15 from rfl, show (21 : ℕ) - 7 = 14 from rfl, show (21 : ℕ) - 8 = 13 from rfl, show (21 : ℕ) - 9 = 12 from rfl, show (21 : ℕ) - 10 = 11 from rfl, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11] at h
    generalize a 21 = x at h ⊢
    push_cast at h
    omega
  have v22 : a 22 = 1197519631 := by
    have h := rec10 22 (by norm_num)
    rw [show (22 : ℕ) - 1 = 21 from rfl, show (22 : ℕ) - 2 = 20 from rfl, show (22 : ℕ) - 3 = 19 from rfl, show (22 : ℕ) - 4 = 18 from rfl, show (22 : ℕ) - 5 = 17 from rfl, show (22 : ℕ) - 6 = 16 from rfl, show (22 : ℕ) - 7 = 15 from rfl, show (22 : ℕ) - 8 = 14 from rfl, show (22 : ℕ) - 9 = 13 from rfl, show (22 : ℕ) - 10 = 12 from rfl, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12] at h
    generalize a 22 = x at h ⊢
    push_cast at h
    omega
  have v23 : a 23 = 3562523314 := by
    have h := rec10 23 (by norm_num)
    rw [show (23 : ℕ) - 1 = 22 from rfl, show (23 : ℕ) - 2 = 21 from rfl, show (23 : ℕ) - 3 = 20 from rfl, show (23 : ℕ) - 4 = 19 from rfl, show (23 : ℕ) - 5 = 18 from rfl, show (23 : ℕ) - 6 = 17 from rfl, show (23 : ℕ) - 7 = 16 from rfl, show (23 : ℕ) - 8 = 15 from rfl, show (23 : ℕ) - 9 = 14 from rfl, show (23 : ℕ) - 10 = 13 from rfl, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13] at h
    generalize a 23 = x at h ⊢
    push_cast at h
    omega
  have v24 : a 24 = 10585937404 := by
    have h := rec10 24 (by norm_num)
    rw [show (24 : ℕ) - 1 = 23 from rfl, show (24 : ℕ) - 2 = 22 from rfl, show (24 : ℕ) - 3 = 21 from rfl, show (24 : ℕ) - 4 = 20 from rfl, show (24 : ℕ) - 5 = 19 from rfl, show (24 : ℕ) - 6 = 18 from rfl, show (24 : ℕ) - 7 = 17 from rfl, show (24 : ℕ) - 8 = 16 from rfl, show (24 : ℕ) - 9 = 15 from rfl, show (24 : ℕ) - 10 = 14 from rfl, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14] at h
    generalize a 24 = x at h ⊢
    push_cast at h
    omega
  have v25 : a 25 = 31424706800 := by
    have h := rec10 25 (by norm_num)
    rw [show (25 : ℕ) - 1 = 24 from rfl, show (25 : ℕ) - 2 = 23 from rfl, show (25 : ℕ) - 3 = 22 from rfl, show (25 : ℕ) - 4 = 21 from rfl, show (25 : ℕ) - 5 = 20 from rfl, show (25 : ℕ) - 6 = 19 from rfl, show (25 : ℕ) - 7 = 18 from rfl, show (25 : ℕ) - 8 = 17 from rfl, show (25 : ℕ) - 9 = 16 from rfl, show (25 : ℕ) - 10 = 15 from rfl, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15] at h
    generalize a 25 = x at h ⊢
    push_cast at h
    omega
  have v26 : a 26 = 93206486620 := by
    have h := rec10 26 (by norm_num)
    rw [show (26 : ℕ) - 1 = 25 from rfl, show (26 : ℕ) - 2 = 24 from rfl, show (26 : ℕ) - 3 = 23 from rfl, show (26 : ℕ) - 4 = 22 from rfl, show (26 : ℕ) - 5 = 21 from rfl, show (26 : ℕ) - 6 = 20 from rfl, show (26 : ℕ) - 7 = 19 from rfl, show (26 : ℕ) - 8 = 18 from rfl, show (26 : ℕ) - 9 = 17 from rfl, show (26 : ℕ) - 10 = 16 from rfl, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16] at h
    generalize a 26 = x at h ⊢
    push_cast at h
    omega
  have v27 : a 27 = 276253350360 := by
    have h := rec10 27 (by norm_num)
    rw [show (27 : ℕ) - 1 = 26 from rfl, show (27 : ℕ) - 2 = 25 from rfl, show (27 : ℕ) - 3 = 24 from rfl, show (27 : ℕ) - 4 = 23 from rfl, show (27 : ℕ) - 5 = 22 from rfl, show (27 : ℕ) - 6 = 21 from rfl, show (27 : ℕ) - 7 = 20 from rfl, show (27 : ℕ) - 8 = 19 from rfl, show (27 : ℕ) - 9 = 18 from rfl, show (27 : ℕ) - 10 = 17 from rfl, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17] at h
    generalize a 27 = x at h ⊢
    push_cast at h
    omega
  have v28 : a 28 = 818278951035 := by
    have h := rec10 28 (by norm_num)
    rw [show (28 : ℕ) - 1 = 27 from rfl, show (28 : ℕ) - 2 = 26 from rfl, show (28 : ℕ) - 3 = 25 from rfl, show (28 : ℕ) - 4 = 24 from rfl, show (28 : ℕ) - 5 = 23 from rfl, show (28 : ℕ) - 6 = 22 from rfl, show (28 : ℕ) - 7 = 21 from rfl, show (28 : ℕ) - 8 = 20 from rfl, show (28 : ℕ) - 9 = 19 from rfl, show (28 : ℕ) - 10 = 18 from rfl, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18] at h
    generalize a 28 = x at h ⊢
    push_cast at h
    omega
  have v29 : a 29 = 2422518642516 := by
    have h := rec10 29 (by norm_num)
    rw [show (29 : ℕ) - 1 = 28 from rfl, show (29 : ℕ) - 2 = 27 from rfl, show (29 : ℕ) - 3 = 26 from rfl, show (29 : ℕ) - 4 = 25 from rfl, show (29 : ℕ) - 5 = 24 from rfl, show (29 : ℕ) - 6 = 23 from rfl, show (29 : ℕ) - 7 = 22 from rfl, show (29 : ℕ) - 8 = 21 from rfl, show (29 : ℕ) - 9 = 20 from rfl, show (29 : ℕ) - 10 = 19 from rfl, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19] at h
    generalize a 29 = x at h ⊢
    push_cast at h
    omega
  have v30 : a 30 = 7168675672389 := by
    have h := rec10 30 (by norm_num)
    rw [show (30 : ℕ) - 1 = 29 from rfl, show (30 : ℕ) - 2 = 28 from rfl, show (30 : ℕ) - 3 = 27 from rfl, show (30 : ℕ) - 4 = 26 from rfl, show (30 : ℕ) - 5 = 25 from rfl, show (30 : ℕ) - 6 = 24 from rfl, show (30 : ℕ) - 7 = 23 from rfl, show (30 : ℕ) - 8 = 22 from rfl, show (30 : ℕ) - 9 = 21 from rfl, show (30 : ℕ) - 10 = 20 from rfl, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20] at h
    generalize a 30 = x at h ⊢
    push_cast at h
    omega
  have v31 : a 31 = 21205395371566 := by
    have h := rec10 31 (by norm_num)
    rw [show (31 : ℕ) - 1 = 30 from rfl, show (31 : ℕ) - 2 = 29 from rfl, show (31 : ℕ) - 3 = 28 from rfl, show (31 : ℕ) - 4 = 27 from rfl, show (31 : ℕ) - 5 = 26 from rfl, show (31 : ℕ) - 6 = 25 from rfl, show (31 : ℕ) - 7 = 24 from rfl, show (31 : ℕ) - 8 = 23 from rfl, show (31 : ℕ) - 9 = 22 from rfl, show (31 : ℕ) - 10 = 21 from rfl, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21] at h
    generalize a 31 = x at h ⊢
    push_cast at h
    omega
  have v32 : a 32 = 62706875413576 := by
    have h := rec10 32 (by norm_num)
    rw [show (32 : ℕ) - 1 = 31 from rfl, show (32 : ℕ) - 2 = 30 from rfl, show (32 : ℕ) - 3 = 29 from rfl, show (32 : ℕ) - 4 = 28 from rfl, show (32 : ℕ) - 5 = 27 from rfl, show (32 : ℕ) - 6 = 26 from rfl, show (32 : ℕ) - 7 = 25 from rfl, show (32 : ℕ) - 8 = 24 from rfl, show (32 : ℕ) - 9 = 23 from rfl, show (32 : ℕ) - 10 = 22 from rfl, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22] at h
    generalize a 32 = x at h ⊢
    push_cast at h
    omega
  rw [show (32 : ℕ) - 1 = 31 from rfl, show (32 : ℕ) - 2 = 30 from rfl, show (32 : ℕ) - 3 = 29 from rfl, show (32 : ℕ) - 4 = 28 from rfl, show (32 : ℕ) - 5 = 27 from rfl, show (32 : ℕ) - 6 = 26 from rfl, show (32 : ℕ) - 7 = 25 from rfl, show (32 : ℕ) - 8 = 24 from rfl, show (32 : ℕ) - 9 = 23 from rfl, show (32 : ℕ) - 10 = 22 from rfl, show (32 : ℕ) - 11 = 21 from rfl, show (32 : ℕ) - 12 = 20 from rfl, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20] at h1
  norm_num at h1

end OMA.S_oeis_a026155

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a026155.main) :=
  OMA.S_oeis_a026155.disproof
