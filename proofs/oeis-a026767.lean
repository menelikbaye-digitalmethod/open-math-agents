import OMAStatements.S_oeis_a026767

/-!
OEIS A026767 (Clark Kimberling): a(n) = Sum_{i=0..n} Sum_{j=0..n} T(i,j), T given by A026758.
Conjecture: (n+1)*a(n) +(-n-3)*a(n-1) +2*(-5*n+4)*a(n-2) +2*(5*n+3)*a(n-3) +(29*n-83)*a(n-4) +(-29*n+61)*a(n-5) +10*(-2*n+11)*a(n-6) +20*(n-5)*a(n-7)=0. - R. J. Mathar, Jun 30 2013

Proof. Even rows of A026758 are Pascal steps of the odd rows, so two rows at once take row 2m+1 to
row 2m+3 by T(2m+3, k+2) = T(2m+1, k) + c T(2m+1, k+1) + T(2m+1, k+2) with c = 3 on the lower half
and c = 2 on the upper half (`T_two`). Read from the middle outwards, the two halves l(m, i) =
T(2m+1, m-i) and r(m, i) = T(2m+1, m+1+i) are walks with level steps of weight 3 and 2 that feed
each other at the middle (`l_succ`, `r_succ`), so their polynomials obey a first-order system
(`polyL`, `polyR`). At the power series roots A = X(1 + 3A + A^2) and B = X(1 + B)^2 of the two
kernels the half rows telescope (`kernel_gen`), which ties the two middle columns together (`kerL`,
`kerR`); their difference d solves X^2 d^2 - (1 - 5X + 2X^2) d + X^2 = 0 (`d_quad`), and the odd row
sums S give (1-5X)(1-4X) S = 2 - 9X - X d (`hSodd`), so W = (1-4x^2)(1-5x^2)(1 + 2x^2 S(x^2))
satisfies W^2 = (1-x^2)(1-4x^2)(1-5x^2) (`Wt_sq`, `Wx_sq`). Even row sums are twice the odd ones
(`rs_even`), and a(n) sums the row sums, which gives 2x(1-x)(1-4x^2)(1-5x^2) G = (1+2x) W -
(1-4x^2)(1-5x^2) for the series G of the entry (`hG`). W satisfies a first-order equation in θ = X
d/dX (`ode0`), so the recurrence is the differential equation L G = B, an identity linear in W
(`ode`), read off coefficientwise (`recur`).
-/

namespace OMA.S_oeis_a026767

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


/-! ### The array A026758 -/

lemma T_big (n k : ℕ) (h : n < k) : T n k = 0 := by
  rcases n with _ | _ | n
  · simp only [T]
    rw [if_neg (by omega)]
  · simp only [T]
    rw [if_neg (by omega)]
  · rw [T, if_pos h]

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  rcases n with _ | _ | n
  · simp [T]
  · simp [T]
  · rw [T, if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_diag (n : ℕ) : T n n = 1 := by
  rcases n with _ | _ | n
  · simp [T]
  · simp [T]
  · rw [T, if_neg (by omega), if_pos (Or.inr rfl)]

lemma T_rec (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n + 1) :
    T (n + 2) k = T (n + 1) (k - 1) + T (n + 1) k +
      (if n % 2 = 1 ∧ k ≤ (n + 1) / 2 then T n (k - 1) else 0) := by
  rw [T, if_neg (by omega), if_neg (by omega)]
  split_ifs <;> ring

/-- Even rows are Pascal steps of the odd rows before them. -/
lemma T_even (m k : ℕ) : T (2 * m + 2) (k + 1) = T (2 * m + 1) k + T (2 * m + 1) (k + 1) := by
  rcases (show k + 1 ≤ 2 * m + 1 ∨ k = 2 * m + 1 ∨ 2 * m + 1 < k by omega) with h | h | h
  · have hr := T_rec (2 * m) (k + 1) (by omega) (by omega)
    rw [if_neg (by omega), add_zero, Nat.add_sub_cancel] at hr
    exact hr
  · subst h
    rw [T_big (2 * m + 1) (2 * m + 1 + 1) (by omega), T_diag (2 * m + 1), add_zero]
    exact T_diag (2 * m + 2)
  · rw [T_big (2 * m + 2) (k + 1) (by omega), T_big (2 * m + 1) k (by omega),
      T_big (2 * m + 1) (k + 1) (by omega)]

/-- Odd rows: the extra term on the lower half. -/
lemma T_odd (m k : ℕ) : T (2 * m + 3) (k + 1) = T (2 * m + 2) k + T (2 * m + 2) (k + 1) +
    (if k ≤ m then T (2 * m + 1) k else 0) := by
  rcases (show k + 1 ≤ 2 * m + 2 ∨ k = 2 * m + 2 ∨ 2 * m + 2 < k by omega) with h | h | h
  · have hr := T_rec (2 * m + 1) (k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring] at hr
    rw [hr]
    congr 1
    split_ifs with h1 h2 h2 <;> omega
  · subst h
    rw [T_big (2 * m + 2) (2 * m + 2 + 1) (by omega), if_neg (show ¬ (2 * m + 2 ≤ m) by omega),
      T_diag (2 * m + 2), add_zero, add_zero]
    exact T_diag (2 * m + 3)
  · rw [T_big (2 * m + 3) (k + 1) (by omega), T_big (2 * m + 2) k (by omega),
      T_big (2 * m + 2) (k + 1) (by omega), if_neg (show ¬ (k ≤ m) by omega)]

/-- Two rows at once: odd row to odd row. -/
lemma T_two (m k : ℕ) : T (2 * m + 3) (k + 2) = T (2 * m + 1) k +
    (if k + 1 ≤ m then 3 else 2) * T (2 * m + 1) (k + 1) + T (2 * m + 1) (k + 2) := by
  rw [T_odd m (k + 1), T_even m k, T_even m (k + 1)]
  split_ifs <;> ring

lemma T_two_one (m : ℕ) : T (2 * m + 3) 1 = 3 + T (2 * m + 1) 1 := by
  rw [T_odd m 0, if_pos (Nat.zero_le m), T_even m 0, T_zero, T_zero]
  ring

/-! ### The odd rows from the middle outwards -/

/-- l(m, i) = T(2m+1, m-i): the lower half of row 2m + 1, read leftwards from the middle. -/
def l (m i : ℕ) : ℕ := if i ≤ m then T (2 * m + 1) (m - i) else 0

/-- r(m, i) = T(2m+1, m+1+i): the upper half of row 2m + 1, read rightwards from the middle. -/
def r (m i : ℕ) : ℕ := T (2 * m + 1) (m + 1 + i)

lemma l_big (m i : ℕ) (h : m < i) : l m i = 0 := by
  rw [l, if_neg (by omega)]

lemma r_big (m i : ℕ) (h : m < i) : r m i = 0 :=
  T_big _ _ (by omega)

/-- The lower half: level steps of weight 3, the middle fed from the upper half. -/
lemma l_succ (m i : ℕ) :
    l (m + 1) i = l m (i + 1) + 3 * l m i + (if i = 0 then r m 0 else l m (i - 1)) := by
  rcases (show m + 1 < i ∨ i = m + 1 ∨ i = m ∨ i + 1 ≤ m by omega) with h | h | h | h
  · rw [l_big (m + 1) i h, l_big m (i + 1) (by omega), l_big m i (by omega),
      if_neg (show i ≠ 0 by omega), l_big m (i - 1) (by omega)]
  · subst h
    rw [l_big m (m + 1 + 1) (by omega), l_big m (m + 1) (by omega),
      if_neg (show m + 1 ≠ 0 by omega), Nat.add_sub_cancel]
    simp [l, T_zero]
  · subst h
    have e1 : l (i + 1) i = T (2 * i + 3) 1 := by
      rw [l, if_pos (by omega), show 2 * (i + 1) + 1 = 2 * i + 3 by ring,
        show i + 1 - i = 1 by omega]
    have e2 : l i i = 1 := by
      rw [l, if_pos le_rfl, Nat.sub_self, T_zero]
    rw [e1, T_two_one, l_big i (i + 1) (by omega), e2]
    rcases i with _ | j
    · rw [if_pos rfl]
      decide
    · rw [if_neg (by omega), l, if_pos (by omega), show j + 1 - (j + 1 - 1) = 1 by omega]
  · have e1 : l (m + 1) i = T (2 * m + 1) (m - 1 - i) + 3 * T (2 * m + 1) (m - 1 - i + 1) +
        T (2 * m + 1) (m - 1 - i + 2) := by
      rw [l, if_pos (by omega), show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
        show m + 1 - i = (m - 1 - i) + 2 by omega, T_two, if_pos (by omega)]
    have e2 : l m (i + 1) = T (2 * m + 1) (m - 1 - i) := by
      rw [l, if_pos (by omega), show m - (i + 1) = m - 1 - i by omega]
    have e3 : l m i = T (2 * m + 1) (m - 1 - i + 1) := by
      rw [l, if_pos (by omega), show m - i = m - 1 - i + 1 by omega]
    rw [e1, e2, e3]
    rcases i with _ | j
    · rw [if_pos rfl, r, show m + 1 + 0 = m - 1 - 0 + 2 by omega]
    · rw [if_neg (by omega), l, if_pos (by omega),
        show m - (j + 1 - 1) = m - 1 - (j + 1) + 2 by omega]

/-- The upper half: level steps of weight 2, the middle fed from the lower half. -/
lemma r_succ (m i : ℕ) :
    r (m + 1) i = (if i = 0 then l m 0 else r m (i - 1)) + 2 * r m i + r m (i + 1) := by
  have e1 : r (m + 1) i = T (2 * m + 1) (m + i) + 2 * T (2 * m + 1) (m + i + 1) +
      T (2 * m + 1) (m + i + 2) := by
    rw [r, show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show m + 1 + 1 + i = (m + i) + 2 by ring,
      T_two, if_neg (by omega)]
  have e2 : r m i = T (2 * m + 1) (m + i + 1) := by
    rw [r, show m + 1 + i = m + i + 1 by ring]
  have e3 : r m (i + 1) = T (2 * m + 1) (m + i + 2) := by
    rw [r, show m + 1 + (i + 1) = m + i + 2 by ring]
  rw [e1, e2, e3]
  rcases i with _ | j
  · simp [l]
  · rw [if_neg (by omega), r, show m + 1 + (j + 1 - 1) = m + (j + 1) by omega]

/-! ### The half-row polynomials -/

noncomputable def Pp (m : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (m + 1), Polynomial.C (l m i : ℚ) * Polynomial.X ^ i

noncomputable def Qp (m : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (m + 1), Polynomial.C (r m i : ℚ) * Polynomial.X ^ i

lemma coeff_Pp (m s : ℕ) : (Pp m).coeff s = (l m s : ℚ) := by
  unfold Pp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [l_big m s (by omega)]
    simp

lemma coeff_Qp (m s : ℕ) : (Qp m).coeff s = (r m s : ℚ) := by
  unfold Qp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [r_big m s (by omega)]
    simp

/-- The common shape of the two half-row recursions. -/
def HalfStep (c : ℚ) (P : ℕ → Polynomial ℚ) (u v : ℕ → ℕ) : Prop :=
  ∀ m, Polynomial.X * P (m + 1) = P m + Polynomial.C c * (Polynomial.X * P m) +
    Polynomial.X ^ 2 * P m - Polynomial.C (u m : ℚ) + Polynomial.C (v m : ℚ) * Polynomial.X

lemma polyL : HalfStep 3 Pp (fun m => l m 0) (fun m => r m 0) := by
  intro m
  ext s
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    Polynomial.coeff_X_pow_mul']
  rcases s with _ | t
  · simp [coeff_Pp]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_Pp, coeff_Pp, coeff_Pp, l_succ]
    rcases t with _ | t
    · simp
    · have c1 : ¬ (t + 1 + 1 = 0) := by omega
      have c2 : ¬ (t + 1 + 1 = 1) := by omega
      have c3 : 2 ≤ t + 1 + 1 := by omega
      have c4 : ¬ (t + 1 = 0) := by omega
      rw [if_neg c1, if_neg c2, if_pos c3, if_neg c4, coeff_Pp, show t + 1 + 1 - 2 = t by omega,
        show t + 1 - 1 = t by omega]
      push_cast
      ring

lemma polyR : HalfStep 2 Qp (fun m => r m 0) (fun m => l m 0) := by
  intro m
  ext s
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    Polynomial.coeff_X_pow_mul']
  rcases s with _ | t
  · simp [coeff_Qp]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_Qp, coeff_Qp, coeff_Qp, r_succ]
    rcases t with _ | t
    · simp
      ring
    · have c1 : ¬ (t + 1 + 1 = 0) := by omega
      have c2 : ¬ (t + 1 + 1 = 1) := by omega
      have c3 : 2 ≤ t + 1 + 1 := by omega
      have c4 : ¬ (t + 1 = 0) := by omega
      rw [if_neg c1, if_neg c2, if_pos c3, if_neg c4, coeff_Qp, show t + 1 + 1 - 2 = t by omega,
        show t + 1 - 1 = t by omega]
      push_cast
      ring

lemma Pp_zero : Pp 0 = 1 := by
  have h : l 0 0 = 1 := by decide
  simp [Pp, h]

lemma Qp_zero : Qp 0 = 1 := by
  have h : r 0 0 = 1 := by decide
  simp [Qp, h]

/-! ### The kernel roots -/

/-- The coefficients of the root y = X (1 + c y + y^2), y(0) = 0. -/
def rz (c : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => (if n = 0 then 1 else 0) + c * rz c n + ∑ k : Fin (n + 1), rz c k * rz c (n - k)

noncomputable def Rt (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (rz c)

lemma coeff_Rt_sq (c : ℚ) (n : ℕ) :
    coeff n (Rt c ^ 2) = ∑ k ∈ range (n + 1), rz c k * rz c (n - k) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Rt]

lemma Rt_quad (c : ℚ) : Rt c = X * (1 + C c * Rt c + Rt c ^ 2) := by
  ext n
  rcases n with _ | n
  · simp [Rt, rz]
  · rw [coeff_succ_X_mul, map_add, map_add, coeff_C_mul, coeff_Rt_sq, coeff_one]
    simp only [Rt, coeff_mk]
    rw [rz, Fin.sum_univ_eq_sum_range (fun k => rz c k * rz c (n - k)) (n + 1)]

lemma Rt_const (c : ℚ) : constantCoeff (Rt c) = 0 := by
  simp [Rt, ← coeff_zero_eq_constantCoeff_apply, rz]

/-! ### The kernel identity and the row sums, for either half -/

lemma kernel_gen (c : ℚ) (P : ℕ → Polynomial ℚ) (u v : ℕ → ℕ) (h0 : P 0 = 1)
    (hs : HalfStep c P u v) :
    Rt c - X * PowerSeries.mk (fun m => (u m : ℚ)) +
      Rt c * X * PowerSeries.mk (fun m => (v m : ℚ)) = 0 := by
  have step : ∀ m, Rt c * Polynomial.aeval (Rt c) (P (m + 1)) =
      Polynomial.aeval (Rt c) (P m) + C c * (Rt c * Polynomial.aeval (Rt c) (P m)) +
      Rt c ^ 2 * Polynomial.aeval (Rt c) (P m) - C (u m : ℚ) + C (v m : ℚ) * Rt c := by
    intro m
    have hh := congrArg (Polynomial.aeval (Rt c)) (hs m)
    simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] at hh
    exact hh
  have hpart : ∀ N : ℕ, X ^ N * (Rt c * Polynomial.aeval (Rt c) (P N)) =
      Rt c - X * (∑ m ∈ range N, X ^ m * C (u m : ℚ)) +
      Rt c * X * (∑ m ∈ range N, X ^ m * C (v m : ℚ)) := by
    intro N
    induction N with
    | zero =>
      simp [h0]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      linear_combination ih + X ^ (N + 1) * step N - X ^ N * Polynomial.aeval (Rt c) (P N) * Rt_quad c
  have trunc : ∀ (w : ℕ → ℕ) (N j : ℕ), j < N →
      coeff j (∑ m ∈ range N, X ^ m * C (w m : ℚ)) = coeff j (PowerSeries.mk fun m => (w m : ℚ)) := by
    intro w N j hj
    rw [map_sum, sum_eq_single j]
    · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_C, coeff_mk]
    · intro m _ hm
      rw [coeff_X_pow_mul']
      split_ifs with hh
      · rw [coeff_C, if_neg (by omega)]
      · rfl
    · intro hh
      rw [mem_range] at hh
      omega
  ext K
  have hk := congrArg (coeff K) (hpart (K + 1))
  rw [coeff_X_pow_mul_low] at hk
  have d1 : coeff K (X * (∑ m ∈ range (K + 1), X ^ m * C (u m : ℚ)) -
      X * PowerSeries.mk (fun m => (u m : ℚ))) = 0 := by
    rw [← mul_sub]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, trunc u (K + 1) j (by omega), sub_self]
  have d2 : coeff K (Rt c * X * (∑ m ∈ range (K + 1), X ^ m * C (v m : ℚ)) -
      Rt c * X * PowerSeries.mk (fun m => (v m : ℚ))) = 0 := by
    rw [← mul_sub]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, trunc v (K + 1) j (by omega), sub_self]
  rw [map_sub] at d1 d2
  rw [map_add, map_sub] at hk
  rw [map_add, map_sub, map_zero]
  linarith

lemma rowsum_gen (c : ℚ) (P : ℕ → Polynomial ℚ) (u v : ℕ → ℕ) (h0 : P 0 = 1)
    (hs : HalfStep c P u v) :
    (1 - (2 + C c) * X) * PowerSeries.mk (fun m => (P m).eval 1) =
      1 - X * PowerSeries.mk (fun m => (u m : ℚ)) + X * PowerSeries.mk (fun m => (v m : ℚ)) := by
  ext n
  rcases n with _ | n
  · simp [h0]
  · have hh := congrArg (Polynomial.eval 1) (hs n)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, one_mul, one_pow, mul_one] at hh
    have e : coeff (n + 1) ((1 - (2 + C c) * X) * PowerSeries.mk (fun m => (P m).eval 1)) =
        (P (n + 1)).eval 1 - (2 + c) * (P n).eval 1 := by
      rw [sub_mul, one_mul, map_sub, add_mul, add_mul, map_add, mul_assoc, mul_assoc,
        show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_C_mul,
        coeff_succ_X_mul]
      simp only [coeff_mk]
      ring
    have f : coeff (n + 1) (1 - X * PowerSeries.mk (fun m => (u m : ℚ)) +
        X * PowerSeries.mk (fun m => (v m : ℚ))) = -(u n : ℚ) + v n := by
      rw [map_add, map_sub, coeff_one, if_neg (by omega), coeff_succ_X_mul, coeff_succ_X_mul]
      simp only [coeff_mk]
      ring
    rw [e, f]
    linear_combination hh

/-! ### The row sums -/

/-- The row sums of the array. -/
def rs (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), T n k

lemma rs_odd (m : ℕ) : (rs (2 * m + 1) : ℚ) = (Pp m).eval 1 + (Qp m).eval 1 := by
  have hP : (Pp m).eval 1 = ∑ k ∈ range (m + 1), (T (2 * m + 1) k : ℚ) := by
    rw [Pp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    rw [← sum_range_reflect (fun k => (T (2 * m + 1) k : ℚ)) (m + 1)]
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    rw [l, if_pos (by omega), show m + 1 - 1 - i = m - i by omega]
  have hQ : (Qp m).eval 1 = ∑ i ∈ range (m + 1), (T (2 * m + 1) (m + 1 + i) : ℚ) := by
    rw [Qp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    rfl
  rw [hP, hQ, rs, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring, sum_range_add]
  push_cast
  rfl

lemma rs_even (m : ℕ) : rs (2 * m + 2) = 2 * rs (2 * m + 1) := by
  have hL : rs (2 * m + 2) = ∑ k ∈ range (2 * m + 2), T (2 * m + 2) (k + 1) + 1 := by
    rw [rs, sum_range_succ', T_zero]
  rw [hL, sum_congr rfl (fun k _ => T_even m k), sum_add_distrib]
  have hA : ∑ k ∈ range (2 * m + 2), T (2 * m + 1) k = rs (2 * m + 1) := rfl
  have hB : ∑ k ∈ range (2 * m + 2), T (2 * m + 1) (k + 1) + 1 = rs (2 * m + 1) := by
    rw [rs, sum_range_succ' (fun k => T (2 * m + 1) k) (2 * m + 1), T_zero,
      show 2 * m + 2 = 2 * m + 1 + 1 by ring,
      sum_range_succ (fun k => T (2 * m + 1) (k + 1)) (2 * m + 1),
      T_big (2 * m + 1) (2 * m + 1 + 1) (by omega), add_zero]
  omega

lemma a_rs (n : ℕ) : a n = ∑ i ∈ range (n + 1), rs i := by
  rw [a]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have hz : ∑ k ∈ Ico (i + 1) (n + 1), T i k = 0 :=
    sum_eq_zero (fun k hk => T_big i k (by rw [mem_Ico] at hk; omega))
  rw [rs, ← sum_range_add_sum_Ico _ (show i + 1 ≤ n + 1 by omega), hz, add_zero]

/-! ### The odd row sums in closed form -/

noncomputable def Lser : ℚ⟦X⟧ := PowerSeries.mk fun m => (l m 0 : ℚ)

noncomputable def Rser : ℚ⟦X⟧ := PowerSeries.mk fun m => (r m 0 : ℚ)

noncomputable def Sodd : ℚ⟦X⟧ := PowerSeries.mk fun m => (rs (2 * m + 1) : ℚ)

lemma kerL : Rt 3 - X * Lser + Rt 3 * X * Rser = 0 :=
  kernel_gen 3 Pp _ _ Pp_zero polyL

lemma kerR : Rt 2 - X * Rser + Rt 2 * X * Lser = 0 :=
  kernel_gen 2 Qp _ _ Qp_zero polyR

lemma A_quad : Rt 3 = X * (1 + 3 * Rt 3 + Rt 3 ^ 2) := by
  have h := Rt_quad 3
  rwa [map_ofNat] at h

lemma B_quad : Rt 2 = X * (1 + 2 * Rt 2 + Rt 2 ^ 2) := by
  have h := Rt_quad 2
  rwa [map_ofNat] at h

lemma hSodd : (1 - 5 * X) * (1 - 4 * X) * Sodd = 2 - 9 * X - X * (X * Lser - X * Rser) := by
  have hL := rowsum_gen 3 Pp _ _ Pp_zero polyL
  have hR := rowsum_gen 2 Qp _ _ Qp_zero polyR
  rw [show (2 : ℚ⟦X⟧) + C 3 = 5 by rw [map_ofNat]; norm_num] at hL
  rw [show (2 : ℚ⟦X⟧) + C 2 = 4 by rw [map_ofNat]; norm_num] at hR
  have hS : Sodd = PowerSeries.mk (fun m => (Pp m).eval 1) +
      PowerSeries.mk (fun m => (Qp m).eval 1) := by
    ext m
    simp only [Sodd, map_add, coeff_mk]
    exact rs_odd m
  rw [hS]
  unfold Lser Rser
  linear_combination (1 - 4 * X) * hL + (1 - 5 * X) * hR

/-- The difference d of the two middle columns solves X^2 d^2 - (1 - 5X + 2X^2) d + X^2 = 0. -/
lemma d_quad : X ^ 2 * (X * Lser - X * Rser) ^ 2 -
    (1 - 5 * X + 2 * X ^ 2) * (X * Lser - X * Rser) + X ^ 2 = 0 := by
  have hd : (X * Lser - X * Rser) * (1 - Rt 3 * Rt 2) = Rt 3 - Rt 2 := by
    linear_combination (Rt 2 - 1) * kerL + (1 - Rt 3) * kerR
  have h : X * ((1 - Rt 3 * Rt 2) ^ 2 * (X ^ 2 * (X * Lser - X * Rser) ^ 2 -
      (1 - 5 * X + 2 * X ^ 2) * (X * Lser - X * Rser) + X ^ 2)) = 0 := by
    linear_combination (X * (X ^ 2 * ((X * Lser - X * Rser) * (1 - Rt 3 * Rt 2) + Rt 3 - Rt 2) -
        (1 - 5 * X + 2 * X ^ 2) * (1 - Rt 3 * Rt 2))) * hd +
      (Rt 3 * (1 - 6 * X + 5 * X ^ 2)) * B_quad +
      (Rt 2 * (-1 + 4 * X) + X * (Rt 2 - X * (1 + 2 * Rt 2 + Rt 2 ^ 2))) * A_quad
  have hu : (1 - Rt 3 * Rt 2) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    apply ne_zero_of_constantCoeff
    rw [map_sub, map_one, map_mul, Rt_const, Rt_const]
    norm_num
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 X_ne_zero
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hu
    · exact h2

/-- W = (1 - 4X)(1 - 5X)(1 + 2X Sodd) is the square root of (1 - X)(1 - 4X)(1 - 5X). -/
lemma Wt_sq : ((1 - 4 * X) * (1 - 5 * X) * (1 + 2 * X * Sodd)) ^ 2 =
    (1 - X) * (1 - 4 * X) * (1 - 5 * X) := by
  linear_combination (4 * X ^ 2) * d_quad + (2 * X * ((1 - 5 * X + 2 * X ^ 2 -
    2 * X ^ 2 * (X * Lser - X * Rser)) + (1 - 4 * X) * (1 - 5 * X) * (1 + 2 * X * Sodd))) * hSodd

/-! ### The entry's series, at t = x^2 -/

lemma coeff_sub_X_pow (q : ℕ) (hq : q ≠ 0) (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X ^ q : ℚ⟦X⟧)) = if q ∣ n then coeff (n / q) F else 0 := by
  rw [coeff_subst_X_pow hq]
  simp

noncomputable def Sx : ℚ⟦X⟧ := Sodd.subst (X ^ 2 : ℚ⟦X⟧)

noncomputable def Wx : ℚ⟦X⟧ := (1 - 4 * X ^ 2) * (1 - 5 * X ^ 2) * (1 + 2 * X ^ 2 * Sx)

lemma Wx_sq : Wx ^ 2 = (1 - X ^ 2) * (1 - 4 * X ^ 2) * (1 - 5 * X ^ 2) := by
  have ha : HasSubst (X ^ 2 : ℚ⟦X⟧) := HasSubst.X_pow (by norm_num)
  have h := congrArg (substAlgHom ha) Wt_sq
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, substAlgHom_X ha,
    coe_substAlgHom] at h
  rw [Wx, Sx]
  exact h

lemma coeff_Sx (j : ℕ) : coeff j Sx = if 2 ∣ j then (rs (2 * (j / 2) + 1) : ℚ) else 0 := by
  rw [Sx, coeff_sub_X_pow 2 (by norm_num)]
  simp [Sodd]

noncomputable def Gs : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

noncomputable def Rs : ℚ⟦X⟧ := PowerSeries.mk fun n => (rs n : ℚ)

lemma hGR : (1 - X) * Gs = Rs := by
  ext n
  rcases n with _ | n
  · simp [Gs, Rs, a_rs]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp only [Gs, Rs, coeff_mk]
    rw [a_rs, a_rs, sum_range_succ _ (n + 1)]
    push_cast
    ring

lemma hRs : Rs = 1 + (X + 2 * X ^ 2) * Sx := by
  ext n
  rw [add_mul, mul_assoc, map_add, map_add, coeff_one,
    show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [Rs, rs, T_zero]
  · rw [coeff_succ_X_mul, coeff_Sx 0, if_pos (dvd_zero 2)]
    simp [Rs]
  · rw [coeff_succ_X_mul, if_neg (show n + 1 + 1 ≠ 0 by omega),
      if_pos (show 2 ≤ n + 1 + 1 by omega), show n + 1 + 1 - 2 = n by omega, coeff_Sx, coeff_Sx]
    simp only [Rs, coeff_mk]
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj
      rw [if_neg (show ¬ 2 ∣ j + j + 1 by omega), if_pos (show 2 ∣ j + j by omega),
        show (j + j) / 2 = j by omega, show j + j + 1 + 1 = 2 * j + 2 by ring, rs_even]
      push_cast
      ring
    · subst hj
      rw [if_pos (show 2 ∣ 2 * j + 1 + 1 by omega), if_neg (show ¬ 2 ∣ 2 * j + 1 by omega),
        show (2 * j + 1 + 1) / 2 = j + 1 by omega,
        show 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 by ring]
      ring

/-- The entry's series in terms of the square root W. -/
lemma hG : 2 * X * (1 - X) * ((1 - 4 * X ^ 2) * (1 - 5 * X ^ 2)) * Gs =
    (1 + 2 * X) * Wx - (1 - 4 * X ^ 2) * (1 - 5 * X ^ 2) := by
  have h := hGR.trans hRs
  unfold Wx
  linear_combination (2 * X * ((1 - 4 * X ^ 2) * (1 - 5 * X ^ 2))) * h

/-! ### The recurrence -/

/-- W satisfies a first-order equation, from W^2 = (1 - X^2)(1 - 4X^2)(1 - 5X^2). -/
lemma ode0 : (2 - 20 * X ^ 2 + 58 * X ^ 4 - 40 * X ^ 6) * θ Wx = (-20 * X ^ 2 + 116 * X ^ 4 - 120 * X ^ 6) * Wx := by
  have h := congrArg θ Wx_sq
  simp only [θ_sub, θ_mul, θ_sq, θ_X, θ_ofNat, θ_one] at h
  linear_combination (-2 * θ Wx) * Wx_sq + Wx * h

/-- Mathar's recurrence as a differential equation: L G = B. -/
lemma ode : pl [1, -1, -10, 10, 29, -29, -20, 20] * θ Gs + pl [1, -4, -12, 36, 33, -84, -10, 40] * Gs = pl [1, 2, -6, -8, 5] := by
  have e1 : (2 * X - 2 * X ^ 2 - 18 * X ^ 3 + 18 * X ^ 4 + 40 * X ^ 5 - 40 * X ^ 6) * Gs = (-1 + 9 * X ^ 2 - 20 * X ^ 4) + (1 + 2 * X) * Wx := by
    linear_combination hG
  have e2 : (2 * X - 4 * X ^ 2 - 54 * X ^ 3 + 72 * X ^ 4 + 200 * X ^ 5 - 240 * X ^ 6) * Gs + (2 * X - 2 * X ^ 2 - 18 * X ^ 3 + 18 * X ^ 4 + 40 * X ^ 5 - 40 * X ^ 6) * θ Gs = (18 * X ^ 2 - 80 * X ^ 4) + (2 * X) * Wx + (1 + 2 * X) * θ Wx := by
    have h := congrArg θ e1
    simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
    linear_combination h
  have o1 := ode0
  have hK : ((4 * X - 36 * X ^ 3 + 80 * X ^ 5) : ℚ⟦X⟧) ≠ 0 := by
    rw [show ((4 * X - 36 * X ^ 3 + 80 * X ^ 5) : ℚ⟦X⟧) = X ^ 1 * ((4 - 36 * X ^ 2 + 80 * X ^ 4)) by ring]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_constantCoeff (by simp [cc_ofNat]))
  have h : (4 * X - 36 * X ^ 3 + 80 * X ^ 5) * ((1 - X - 10 * X ^ 2 + 10 * X ^ 3 + 29 * X ^ 4 - 29 * X ^ 5 - 20 * X ^ 6 + 20 * X ^ 7) * θ Gs + (1 - 4 * X - 12 * X ^ 2 + 36 * X ^ 3 + 33 * X ^ 4 - 84 * X ^ 5 - 10 * X ^ 6 + 40 * X ^ 7) * Gs) = (4 * X - 36 * X ^ 3 + 80 * X ^ 5) * (1 + 2 * X - 6 * X ^ 2 - 8 * X ^ 3 + 5 * X ^ 4) := by
    linear_combination ((-4 * X + 28 * X ^ 2 + 24 * X ^ 3 - 164 * X ^ 4 - 20 * X ^ 5 + 160 * X ^ 6)) * e1 + ((2 - 20 * X ^ 2 + 58 * X ^ 4 - 40 * X ^ 6)) * e2 + ((1 + 2 * X)) * o1
  have ha1 : pl [1, -1, -10, 10, 29, -29, -20, 20] = (1 - X - 10 * X ^ 2 + 10 * X ^ 3 + 29 * X ^ 4 - 29 * X ^ 5 - 20 * X ^ 6 + 20 * X ^ 7) := by
    simp [pl, sum_range_succ, map_ofNat C]
    ring
  have ha0 : pl [1, -4, -12, 36, 33, -84, -10, 40] = (1 - 4 * X - 12 * X ^ 2 + 36 * X ^ 3 + 33 * X ^ 4 - 84 * X ^ 5 - 10 * X ^ 6 + 40 * X ^ 7) := by
    simp [pl, sum_range_succ, map_ofNat C]
    ring
  have hB : pl [1, 2, -6, -8, 5] = (1 + 2 * X - 6 * X ^ 2 - 8 * X ^ 3 + 5 * X ^ 4) := by
    simp [pl, sum_range_succ, map_ofNat C]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

/-- Mathar's recurrence. -/
theorem recur : ∀ n : ℕ, 7 ≤ n →
    ((n : ℤ) + 1) * (a n : ℤ) + (-(n : ℤ) - 3) * (a (n - 1) : ℤ) + 2 * (-5 * (n : ℤ) + 4) * (a (n - 2) : ℤ) + 2 * (5 * (n : ℤ) + 3) * (a (n - 3) : ℤ) + (29 * (n : ℤ) - 83) * (a (n - 4) : ℤ) + (-29 * (n : ℤ) + 61) * (a (n - 5) : ℤ) + 10 * (-2 * (n : ℤ) + 11) * (a (n - 6) : ℤ) + 20 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega),
    coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, Gs, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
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
  rw [c1, c2, c3, c4, c5, c6, c7] at h
  have goal : ((n : ℚ) + 1) * (a n : ℚ) + (-(n : ℚ) - 3) * (a (n - 1) : ℚ) + 2 * (-5 * (n : ℚ) + 4) * (a (n - 2) : ℚ) + 2 * (5 * (n : ℚ) + 3) * (a (n - 3) : ℚ) + (29 * (n : ℚ) - 83) * (a (n - 4) : ℚ) + (-29 * (n : ℚ) + 61) * (a (n - 5) : ℚ) + 10 * (-2 * (n : ℚ) + 11) * (a (n - 6) : ℚ) + 20 * ((n : ℚ) - 5) * (a (n - 7) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-- Mathar's conjecture. -/
theorem conjecture : ∀ n : ℕ, 7 ≤ n →
      ((n : ℤ) + 1) * (a n : ℤ) + (-(n : ℤ) - 3) * (a (n - 1) : ℤ) + 2 * (-5 * (n : ℤ) + 4) * (a (n - 2) : ℤ) + 2 * (5 * (n : ℤ) + 3) * (a (n - 3) : ℤ) + (29 * (n : ℤ) - 83) * (a (n - 4) : ℤ) + (-29 * (n : ℤ) + 61) * (a (n - 5) : ℤ) + 10 * (-2 * (n : ℤ) + 11) * (a (n - 6) : ℤ) + 20 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0 :=
  recur

end OMA.S_oeis_a026767

theorem OMA.solution : type_of% @OMA.S_oeis_a026767.main :=
  OMA.S_oeis_a026767.conjecture
