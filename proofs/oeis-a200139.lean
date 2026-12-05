import OMAStatements.S_oeis_a200139
import Mathlib

namespace A200139Proof
open OMA.S_oeis_a200139 MvPolynomial

abbrev R2 := MvPolynomial (Fin 2) ℤ
/-- coefficient of x^a y^b -/
noncomputable def cf (p : R2) (a b : ℕ) : ℤ :=
  coeff (Finsupp.single 0 a + Finsupp.single 1 b) p

lemma cX0 (p : R2) (a b : ℕ) : cf (X 0 * p) (a + 1) b = cf p a b := by
  unfold cf
  rw [show (Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 b)
      = Finsupp.single 0 1 + (Finsupp.single 0 a + Finsupp.single 1 b) by
    rw [Finsupp.single_add]; abel]
  exact coeff_X_mul _ _ _

lemma cX1 (p : R2) (a b : ℕ) : cf (X 1 * p) a (b + 1) = cf p a b := by
  unfold cf
  rw [show (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 (b + 1))
      = Finsupp.single 1 1 + (Finsupp.single 0 a + Finsupp.single 1 b) by
    rw [Finsupp.single_add]; abel]
  exact coeff_X_mul _ _ _

lemma cX0z (p : R2) (b : ℕ) : cf (X 0 * p) 0 b = 0 := by
  unfold cf
  classical
  rw [coeff_X_mul']
  simp

lemma cX1z (p : R2) (a : ℕ) : cf (X 1 * p) a 0 = 0 := by
  unfold cf
  classical
  rw [coeff_X_mul']
  simp

lemma cf_lin (p : R2) (a b : ℕ) :
    cf ((C 2 * X 0 + X 1) * p) a b = 2 * cf (X 0 * p) a b + cf (X 1 * p) a b := by
  unfold cf
  rw [add_mul, coeff_add, mul_assoc, coeff_C_mul]

lemma cf_one : cf (1 : R2) 0 0 = 1 := by
  unfold cf
  simp

abbrev r0 : ℕ → ℤ := fun i => if i ≤ 1 then 1 else 0
abbrev s0 : ℕ → ℤ := fun i => if i = 0 then 1 else 0

lemma q0 : q r0 s0 0 = X 0 + X 1 := by simp [q]
lemma q1 : q r0 s0 1 = X 0 := by simp [q]
lemma q2 (k : ℕ) : q r0 s0 (k + 2) = 0 := by simp [q]

lemma P2 (n k : ℕ) : P r0 s0 n (k + 1) = P r0 s0 n 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => simp [P]
    | succ n => rw [P, q2, zero_mul, add_zero, ih]

lemma P1 (n : ℕ) : P r0 s0 (n + 1) 1 = (C 2 * X 0 + X 1) * P r0 s0 n 1 := by
  rw [P, P, q0, q1, P2 n 1]
  simp only [map_ofNat]; ring

lemma Ps0 (n : ℕ) : P r0 s0 (n + 1) 0 = (X 0 + X 1) * P r0 s0 n 1 := by
  rw [P, q0]

lemma P0 (n : ℕ) : P r0 s0 (n + 2) 0 = (C 2 * X 0 + X 1) * P r0 s0 (n + 1) 0 := by
  rw [Ps0, P1, Ps0]; ring

lemma T_eq (n k : ℕ) : T n k = cf (P r0 s0 n 0) (n - k) k := rfl

lemma T00 : T 0 0 = 1 := by
  rw [T_eq, P]; exact cf_one
lemma P10 : P r0 s0 1 0 = X 0 * 1 + X 1 * 1 := by
  rw [P, P, q0]; ring
lemma cf_add (p p' : R2) (a b : ℕ) : cf (p + p') a b = cf p a b + cf p' a b := by
  unfold cf; rw [coeff_add]
lemma T10 : T 1 0 = 1 := by
  rw [T_eq, P10, cf_add, cX0, cX1z, cf_one]; rfl
lemma T11 : T 1 1 = 1 := by
  rw [T_eq, P10, cf_add]
  show cf (X 0 * 1) 0 (0 + 1) + cf (X 1 * 1) 0 (0 + 1) = 1
  rw [cX0z, cX1, cf_one]; rfl

lemma Wa (n : ℕ) : T (n + 2) 0 = 2 * T (n + 1) 0 := by
  rw [T_eq, T_eq, P0, cf_lin]
  show 2 * cf _ (n + 1 + 1) 0 + cf _ (n + 2) 0 = _
  rw [cX0, cX1z]; simp

lemma Wb (k d : ℕ) : T (k + d + 2) (k + 1) = 2 * T (k + d + 1) (k + 1) + T (k + d + 1) k := by
  rw [T_eq, T_eq, T_eq, P0, cf_lin]
  rw [show k + d + 2 - (k + 1) = d + 1 by omega, show k + d + 1 - (k + 1) = d by omega,
    show k + d + 1 - k = d + 1 by omega]
  rw [cX0, cX1]

lemma Wc (n : ℕ) : T (n + 2) (n + 2) = T (n + 1) (n + 1) := by
  rw [T_eq, T_eq, P0, cf_lin]
  rw [show n + 2 - (n + 2) = 0 by omega, show n + 1 - (n + 1) = 0 by omega]
  rw [cX0z, cX1]; simp

/-- Chebyshev coefficients -/
noncomputable def t (m j : ℕ) : ℤ := (Polynomial.Chebyshev.T ℤ (m : ℤ)).coeff j

lemma t_poly (m : ℕ) : Polynomial.Chebyshev.T ℤ ((m + 2 : ℕ) : ℤ)
    = Polynomial.X * (2 * Polynomial.Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ))
      - Polynomial.Chebyshev.T ℤ (m : ℤ) := by
  have := Polynomial.Chebyshev.T_add_two ℤ (m : ℤ)
  push_cast
  rw [this]; ring

lemma t_rec (m j : ℕ) : t (m + 2) (j + 1) = 2 * t (m + 1) j - t m (j + 1) := by
  unfold t
  rw [t_poly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul]

lemma t_rec0 (m : ℕ) : t (m + 2) 0 = - t m 0 := by
  unfold t
  rw [t_poly, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub]

lemma t00 : t 0 0 = 1 := by simp [t]
lemma t0 (j : ℕ) : t 0 (j + 1) = 0 := by simp [t, Polynomial.coeff_one]
lemma t10 : t 1 0 = 0 := by simp [t]
lemma t11 : t 1 1 = 1 := by simp [t]
lemma t1 (j : ℕ) : t 1 (j + 2) = 0 := by simp [t, Polynomial.coeff_X]

lemma t_deg : ∀ m j : ℕ, m < j → t m j = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj
    match m, j, hj with
    | 0, j + 1, _ => exact t0 j
    | 1, j + 2, _ => exact t1 j
    | m + 2, j + 1, hj =>
      rw [t_rec, ih (m + 1) (by omega) j (by omega), ih m (by omega) (j + 1) (by omega)]; simp

lemma key : ∀ n k : ℕ, k ≤ n → 0 ≤ T n k ∧ t (n + k) (n - k) = (-1) ^ k * T n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    match n, k, hk with
    | 0, 0, _ => simp [T00, t00]
    | 1, 0, _ => simp [T10, t11]
    | 1, 1, _ =>
      rw [T11]; refine ⟨by norm_num, ?_⟩
      show t (0 + 2) 0 = _
      rw [t_rec0, t00]; norm_num
    | n + 2, 0, _ =>
      obtain ⟨h1, h2⟩ := ih (n + 1) (by omega) 0 (by omega)
      rw [Wa]; refine ⟨by positivity, ?_⟩
      show t (n + 2) (n + 1 + 1) = _
      rw [t_rec, t_deg n (n + 1 + 1) (by omega)]
      simp only [Nat.add_zero, Nat.sub_zero] at h2
      rw [h2]; ring
    | n + 2, k + 1, hk =>
      rcases Nat.lt_or_ge k (n + 1) with hlt | hge
      · obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
        obtain ⟨h1, h2⟩ := ih (k + d + 1) (by omega) (k + 1) (by omega)
        obtain ⟨h3, h4⟩ := ih (k + d + 1) (by omega) k (by omega)
        rw [Wb]; refine ⟨by positivity, ?_⟩
        rw [show k + d + 2 + (k + 1) = (2 * k + d + 1) + 2 by omega,
          show k + d + 2 - (k + 1) = d + 1 by omega, t_rec]
        rw [show k + d + 1 + (k + 1) = 2 * k + d + 1 + 1 by omega,
          show k + d + 1 - (k + 1) = d by omega] at h2
        rw [show k + d + 1 + k = 2 * k + d + 1 by omega,
          show k + d + 1 - k = d + 1 by omega] at h4
        rw [h2, h4]; ring
      · obtain rfl : k = n + 1 := by omega
        obtain ⟨h1, h2⟩ := ih (n + 1) (by omega) (n + 1) (by omega)
        rw [Wc]; refine ⟨h1, ?_⟩
        rw [show n + 2 + (n + 1 + 1) = (n + 1 + (n + 1)) + 2 by omega,
          show n + 2 - (n + 1 + 1) = 0 by omega, t_rec0]
        rw [show n + 1 - (n + 1) = 0 by omega] at h2
        rw [h2]; ring

theorem main' : ∀ n k : ℕ, k ≤ n → T n k = |A028297 (n + k) k| := by
  intro n k hk
  obtain ⟨h1, h2⟩ := key n k hk
  have : A028297 (n + k) k = t (n + k) (n - k) := by
    unfold A028297 t
    rw [show n + k - 2 * k = n - k by omega]
  rw [this, h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h1]

end A200139Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a200139.main := A200139Proof.main'
