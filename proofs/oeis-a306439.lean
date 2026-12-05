import OMAStatements.S_oeis_a306439

/-!
# A306439, Conjecture 1 (Zhi-Wei Sun)

Every n > 5 has a representation, and a(n) = 1 only for n = 0, 2, 7, 9, 11, 12, 16, 31, 33, 41.
We show a(n) >= 2 for every other n except n = 1, 3, 5 (where a(n) = 0).

* n < 2^18: one kernel computation. The generating polynomial of the representations is evaluated
  at B = 2^34, so that multiplication of naturals performs the convolution; the count for n is the
  n-th base-B digit, and a binary recursion checks every digit below 2^18 (piece C).
* n >= 2^18: with N = 24n + 7, a representation is the same as
  N = A^2 + B^2 + 2C^2 + 3E^2 with A, B, C, E positive and = 1 mod 6. For each m in a suitable
  window with m = 1 mod 3 and the right residue mod 9, K = (N - 16m^2)/3 = 13 mod 24 is written as
  3x^2 + 4y^2 + 6z^2 with x, y, z odd, and an explicit linear map gives a representation whose
  invariant A + B + 2C + 6E equals 16m. Two such m give two different representations (piece L).
* K = 13 mod 24 is 3x^2 + 4y^2 + 6z^2 by a mod-3 descent from K = X^2 + Y^2 + 2Z^2 (piece S).
* K = 5 mod 8 is X^2 + Y^2 + 2Z^2: Dirichlet gives a prime P = 4K - 1 mod 8K, quadratic
  reciprocity makes -2K a square mod P, which yields a positive definite ternary form of
  determinant 2 with first coefficient K (piece D); such a form represents its first coefficient
  by X^2 + Y^2 + 2Z^2 by Hermite-style reduction (piece T).

The proof strategy follows the accepted Claude Fable 5.1 run in Epoch AI's OEIS Open benchmark
(LeanOpenProblems-results); the Lean code here is written independently, and the finite range is
handled by a different kernel computation.
-/

namespace A306439

/-- Value of the ternary form with Gram matrix [[a,p,q],[p,b,r],[q,r,c]]. -/
def T_F (a b c p q r x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * p * x * y + 2 * q * x * z + 2 * r * y * z

/-- Determinant of the Gram matrix [[a,p,q],[p,b,r],[q,r,c]]. -/
def T_det (a b c p q r : ℤ) : ℤ :=
  a * b * c + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - c * p ^ 2

/-- Value of the binary form A y^2 + 2 B y z + C z^2. -/
def T_G (A B C y z : ℤ) : ℤ := A * y ^ 2 + 2 * B * y * z + C * z ^ 2

/-- Rounding: some multiple of A brings 2 B into [-A, A]. -/
theorem T_round (A B : ℤ) (hA : 0 < A) :
    ∃ k : ℤ, -A ≤ 2 * (B + A * k) ∧ 2 * (B + A * k) ≤ A := by
  have h1 := Int.emod_nonneg (2 * B + A) (show (2 * A) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * B + A) (show 0 < 2 * A by omega)
  have h3 := Int.mul_ediv_add_emod (2 * B + A) (2 * A)
  generalize (2 * B + A) / (2 * A) = d at h3
  generalize (2 * B + A) % (2 * A) = e at h1 h2 h3
  refine ⟨-d, ?_, ?_⟩ <;> linarith

/-- A positive-definite binary form is positive at a primitive vector. -/
theorem T_G_pos (A B C s t u v : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2)
    (h : s * v - t * u = 1) : 0 < T_G A B C s u := by
  unfold T_G
  have key : A * (A * s ^ 2 + 2 * B * s * u + C * u ^ 2) =
      (A * s + B * u) ^ 2 + (A * C - B ^ 2) * u ^ 2 := by ring
  rcases eq_or_ne u 0 with hu | hu
  · subst hu
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    have : 0 < s ^ 2 := by positivity
    nlinarith
  · have hu2 : 0 < u ^ 2 := by positivity
    have h3 := mul_pos hD hu2
    nlinarith [sq_nonneg (A * s + B * u)]

/-- Binary Hermite bound, by Lagrange reduction (induction on a bound for A). -/
theorem T_bin_red_aux (n : ℕ) : ∀ A B C : ℤ, 0 < A → A ≤ n → 0 < A * C - B ^ 2 →
    ∃ s t u v : ℤ, s * v - t * u = 1 ∧ 3 * (T_G A B C s u) ^ 2 ≤ 4 * (A * C - B ^ 2) := by
  induction n with
  | zero =>
    intro A B C hA hn _
    exfalso
    omega
  | succ n ih =>
    intro A B C hA hn hD
    obtain ⟨k, hk1, hk2⟩ := T_round A B hA
    have hDk : A * C - B ^ 2 = (C + 2 * B * k + A * k ^ 2) * A - (B + A * k) ^ 2 := by ring
    by_cases hc : A ≤ C + 2 * B * k + A * k ^ 2
    · refine ⟨1, 0, 0, 1, by ring, ?_⟩
      have e : T_G A B C 1 0 = A := by unfold T_G; ring
      rw [e, hDk]
      have h1 : A * A ≤ (C + 2 * B * k + A * k ^ 2) * A := mul_le_mul_of_nonneg_right hc hA.le
      have h2 : (2 * (B + A * k)) ^ 2 ≤ A ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hk2) (show 0 ≤ A + 2 * (B + A * k) by linarith)]
      nlinarith
    · push Not at hc
      have hCpos : 0 < C + 2 * B * k + A * k ^ 2 := by nlinarith
      generalize hC' : C + 2 * B * k + A * k ^ 2 = C' at hc hCpos hDk
      obtain ⟨s, t, u, v, h1, h2⟩ := ih C' (B + A * k) A hCpos
        (by push_cast at hn; omega) (by rw [← hDk]; exact hD)
      refine ⟨u + k * s, -(v + k * t), s, -t, by linear_combination h1, ?_⟩
      have e : T_G A B C (u + k * s) s = T_G C' (B + A * k) A s u := by
        rw [← hC']; unfold T_G; ring
      rw [e, hDk]
      exact h2

theorem T_bin_red (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ s t u v : ℤ, s * v - t * u = 1 ∧ 3 * (T_G A B C s u) ^ 2 ≤ 4 * (A * C - B ^ 2) :=
  T_bin_red_aux A.toNat A B C hA (by omega) hD

theorem T_G_lin (A B C s t u v Y Z : ℤ) :
    T_G A B C (s * Y + t * Z) (u * Y + v * Z) =
      T_G (T_G A B C s u) (A * s * t + B * (s * v + t * u) + C * u * v) (T_G A B C t v) Y Z := by
  unfold T_G; ring

theorem T_G_det (A B C s t u v : ℤ) :
    T_G A B C s u * T_G A B C t v - (A * s * t + B * (s * v + t * u) + C * u * v) ^ 2 =
      (A * C - B ^ 2) * (s * v - t * u) ^ 2 := by
  unfold T_G; ring

/-- Every value of a positive-definite binary form of determinant 2 is Y^2 + 2 Z^2. -/
theorem T_bin_val (A B C : ℤ) (hA : 0 < A) (hD : A * C - B ^ 2 = 2) (y z : ℤ) :
    ∃ Y Z : ℤ, T_G A B C y z = Y ^ 2 + 2 * Z ^ 2 := by
  obtain ⟨s, t, u, v, hδ, hb⟩ := T_bin_red A B C hA (by omega)
  have hg := T_G_pos A B C s t u v hA (by omega) hδ
  rw [hD] at hb
  have hg1 : T_G A B C s u = 1 := by
    generalize T_G A B C s u = g at hg hb
    have : g ≤ 1 := by nlinarith
    omega
  have hdet := T_G_det A B C s t u v
  rw [hg1, hD, hδ] at hdet
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℤ, Y0 = v * y - t * z := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℤ, Z0 = -u * y + s * z := ⟨_, rfl⟩
  have hy : s * Y0 + t * Z0 = y := by rw [hY0, hZ0]; linear_combination y * hδ
  have hz : u * Y0 + v * Z0 = z := by rw [hY0, hZ0]; linear_combination z * hδ
  refine ⟨Y0 + (A * s * t + B * (s * v + t * u) + C * u * v) * Z0, Z0, ?_⟩
  rw [← hy, ← hz, T_G_lin, hg1]
  generalize T_G A B C t v = g2 at hdet ⊢
  unfold T_G
  linear_combination Z0 ^ 2 * hdet

theorem T_det_lin (a b c p q r s t u v : ℤ) :
    T_det a (T_G b r c s u) (T_G b r c t v) (p * s + q * u) (p * t + q * v)
        (b * s * t + r * (s * v + t * u) + c * u * v) =
      T_det a b c p q r * (s * v - t * u) ^ 2 := by
  unfold T_det T_G; ring

theorem T_det_shift (a b c p q r k : ℤ) :
    T_det a (b + 2 * p * k + a * k ^ 2) c (p + a * k) q (r + q * k) = T_det a b c p q r := by
  unfold T_det; ring

theorem T_det_swap (a b c p q r : ℤ) : T_det b a c p r q = T_det a b c p q r := by
  unfold T_det; ring

theorem T_adj_det (a b c p q r : ℤ) :
    (a * b - p ^ 2) * (a * c - q ^ 2) - (a * r - p * q) ^ 2 = a * T_det a b c p q r := by
  unfold T_det; ring

/-- The combined substitution y,z by (s t; u v), x by x - k y, then swap of x and y. -/
theorem T_transform (a b c p q r s t u v k : ℤ) (hδ : s * v - t * u = 1) :
    ∃ b' c' p' q' r' : ℤ, p' = p * s + q * u + a * k ∧
      b' * a - p' ^ 2 = T_G (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) s u ∧
      T_det b' a c' p' q' r' = T_det a b c p q r ∧
      ∀ x y z : ℤ, ∃ x' y' z' : ℤ, T_F a b c p q r x y z = T_F b' a c' p' q' r' x' y' z' := by
  refine ⟨T_G b r c s u + 2 * (p * s + q * u) * k + a * k ^ 2, T_G b r c t v,
    p * s + q * u + a * k, b * s * t + r * (s * v + t * u) + c * u * v + (p * t + q * v) * k,
    p * t + q * v, rfl, ?_, ?_, ?_⟩
  · unfold T_G; ring
  · rw [T_det_swap, T_det_shift, T_det_lin, hδ]; ring
  · intro x y z
    obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℤ, Y0 = v * y - t * z := ⟨_, rfl⟩
    obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℤ, Z0 = -u * y + s * z := ⟨_, rfl⟩
    have hy : s * Y0 + t * Z0 = y := by rw [hY0, hZ0]; linear_combination y * hδ
    have hz : u * Y0 + v * Z0 = z := by rw [hY0, hZ0]; linear_combination z * hδ
    refine ⟨Y0, x - k * Y0, Z0, ?_⟩
    rw [← hy, ← hz]
    unfold T_F T_G
    ring

/-- Main descent: every value of a positive-definite form of determinant 2 is
    X^2 + Y^2 + 2 Z^2 (induction on a bound for the first coefficient). -/
theorem T_tern (n : ℕ) : ∀ a b c p q r : ℤ, 0 < a → a ≤ n → 0 < a * b - p ^ 2 →
    T_det a b c p q r = 2 →
    ∀ x y z : ℤ, ∃ X Y Z : ℤ, T_F a b c p q r x y z = X ^ 2 + Y ^ 2 + 2 * Z ^ 2 := by
  induction n with
  | zero =>
    intro a b c p q r ha hn
    exfalso
    omega
  | succ n ih =>
    intro a b c p q r ha hn hm hd x y z
    rcases eq_or_ne a 1 with h1 | h1
    · subst h1
      have e : T_F 1 b c p q r x y z =
          (x + p * y + q * z) ^ 2 + T_G (b - p ^ 2) (r - p * q) (c - q ^ 2) y z := by
        unfold T_F T_G; ring
      obtain ⟨Y, Z, hYZ⟩ := T_bin_val (b - p ^ 2) (r - p * q) (c - q ^ 2) (by linarith)
        (by unfold T_det at hd; linear_combination hd) y z
      exact ⟨x + p * y + q * z, Y, Z, by rw [e, hYZ]; ring⟩
    · have ha2 : 2 ≤ a := by omega
      have hD2 : (a * b - p ^ 2) * (a * c - q ^ 2) - (a * r - p * q) ^ 2 = 2 * a := by
        rw [T_adj_det, hd]; ring
      obtain ⟨s, t, u, v, hδ, hbd⟩ :=
        T_bin_red (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) hm (by rw [hD2]; omega)
      have hg := T_G_pos (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) s t u v hm
        (by rw [hD2]; omega) hδ
      rw [hD2] at hbd
      obtain ⟨k, hk1, hk2⟩ := T_round a (p * s + q * u) ha
      obtain ⟨b', c', p', q', r', hp', hkey, hdet, hval⟩ := T_transform a b c p q r s t u v k hδ
      rw [← hp'] at hk1 hk2
      generalize T_G (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) s u = g at hkey hbd hg
      have hb'lt : b' < a := by
        by_contra hcon
        push Not at hcon
        have h4 : 4 * p' ^ 2 ≤ a ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hk2) (show 0 ≤ a + 2 * p' by linarith)]
        have h5 : a * a ≤ b' * a := mul_le_mul_of_nonneg_right hcon ha.le
        have h6 : 3 * a ^ 2 ≤ 4 * g := by nlinarith
        have h7 : 9 * a ^ 4 ≤ 16 * g ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 h6)
            (add_nonneg (show (0 : ℤ) ≤ 4 * g by linarith) (show (0 : ℤ) ≤ 3 * a ^ 2 by positivity))]
        have h8 : 8 ≤ a ^ 3 := by
          nlinarith [mul_nonneg (sub_nonneg.2 ha2) (sq_nonneg a), mul_nonneg (sub_nonneg.2 ha2) ha.le]
        have h9 : 8 * a ≤ a ^ 4 := by nlinarith
        nlinarith
      have hb'pos : 0 < b' := by nlinarith [sq_nonneg p']
      obtain ⟨x', y', z', hxyz⟩ := hval x y z
      rw [hxyz]
      exact ih b' a c' p' q' r' hb'pos (by push_cast at hn; omega) (by rw [hkey]; exact hg)
        (by rw [hdet, hd]) x' y' z'

/-- A positive-definite integral ternary form
    a x² + b y² + c z² + 2p xy + 2q xz + 2r yz of determinant 2 has a = X² + Y² + 2Z². -/
theorem tern_rep (a b c p q r : ℤ) (ha : 0 < a) (hm : 0 < a * b - p ^ 2)
    (hd : a * b * c + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - c * p ^ 2 = 2) :
    ∃ X Y Z : ℤ, a = X ^ 2 + Y ^ 2 + 2 * Z ^ 2 := by
  obtain ⟨X, Y, Z, h⟩ := T_tern a.toNat a b c p q r ha (by omega) hm hd 1 0 0
  refine ⟨X, Y, Z, ?_⟩
  rw [← h]
  unfold T_F
  ring

/-- Dirichlet step: for `K = 8t+5` there is a prime `P > 8K` with `P = 4K - 1 (mod 8K)`,
    written as `P + 1 = K * b` with `P % 8 = 3`. -/
theorem D_prime (t : ℕ) : ∃ P b : ℕ, P.Prime ∧ 8 * (8 * t + 5) < P ∧
    P + 1 = (8 * t + 5) * b ∧ P % 8 = 3 := by
  have : NeZero (8 * (8 * t + 5)) := ⟨by omega⟩
  have hunit : IsUnit ((32 * t + 19 : ℕ) : ZMod (8 * (8 * t + 5))) := by
    rw [ZMod.isUnit_iff_coprime, ← Nat.isCoprime_iff_coprime]
    refine ⟨(32 * t + 19 : ℤ), -(16 * t + 9 : ℤ), ?_⟩
    push_cast
    ring
  obtain ⟨P, hPgt, hPprime, hPmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (8 * (8 * t + 5))
  have hPmod' : P % (8 * (8 * t + 5)) = 32 * t + 19 := by
    rw [(ZMod.natCast_eq_natCast_iff' P (32 * t + 19) (8 * (8 * t + 5))).mp hPmod]
    exact Nat.mod_eq_of_lt (by omega)
  have hdec := Nat.div_add_mod P (8 * (8 * t + 5))
  rw [hPmod'] at hdec
  set j := P / (8 * (8 * t + 5))
  refine ⟨P, 8 * j + 4, hPprime, hPgt, ?_, ?_⟩
  · have : P + 1 = 8 * (8 * t + 5) * j + 32 * t + 20 := by omega
    rw [this]
    ring
  · have : P = 8 * ((8 * t + 5) * j + 4 * t + 2) + 3 := by
      have : 8 * (8 * t + 5) * j = 8 * ((8 * t + 5) * j) := by ring
      omega
    omega

/-- The Jacobi symbol computation: `-2K` is a square mod `P`. -/
theorem D_jacobi (K P b : ℕ) (hK : K % 4 = 1) (hb : P + 1 = K * b) (hP8 : P % 8 = 3) :
    jacobiSym (-2 * (K : ℤ)) P = 1 := by
  have hPodd : Odd P := Nat.odd_iff.mpr (by omega)
  have hKodd : Odd K := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mul_left, jacobiSym.at_neg_two hPodd, ZMod.χ₈'_nat_eq_if_mod_eight,
    jacobiSym.quadratic_reciprocity_one_mod_four hK hPodd]
  have hmod : (P : ℤ) ≡ -1 [ZMOD (K : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(b : ℤ), ?_⟩
    have : ((P + 1 : ℕ) : ℤ) = ((K * b : ℕ) : ℤ) := by rw [hb]
    push_cast at this
    linear_combination -this
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hKodd, ZMod.χ₄_nat_one_mod_four hK]
  have h2 : P % 2 = 1 := by omega
  simp [h2, hP8]

/-- From the square root of `-2K` mod `P`, an `e` with `P ∣ 2 + K e²`. -/
theorem D_root (K P : ℕ) (hP : P.Prime) (hK0 : 0 < K) (hKP : K < P)
    (hJ : jacobiSym (-2 * (K : ℤ)) P = 1) : ∃ e c : ℕ, 2 + K * e ^ 2 = P * c := by
  have := Fact.mk hP
  obtain ⟨s, hs⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hK : (K : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hK0 h) (by omega)
  refine ⟨(s * (K : ZMod P)⁻¹).val, ?_⟩
  have h0 : ((2 + K * (s * (K : ZMod P)⁻¹).val ^ 2 : ℕ) : ZMod P) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at hs
    have hinv : (K : ZMod P) * (K : ZMod P)⁻¹ = 1 := mul_inv_cancel₀ hK
    calc (2 : ZMod P) + K * (s * (K : ZMod P)⁻¹) ^ 2
        = 2 + (s * s) * (K : ZMod P)⁻¹ * ((K : ZMod P) * (K : ZMod P)⁻¹) := by ring
      _ = 0 := by
        rw [← hs, hinv]
        linear_combination (-2 : ZMod P) * hinv
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
  exact ⟨c, hc⟩

/-- Every K = 5 mod 8 is X^2 + Y^2 + 2Z^2. -/
theorem rep112 (K : ℕ) (hK : K % 8 = 5) : ∃ X Y Z : ℤ, (K : ℤ) = X ^ 2 + Y ^ 2 + 2 * Z ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, K = 8 * t + 5 := ⟨K / 8, by omega⟩
  obtain ⟨P, b, hP, hPgt, hb, hP8⟩ := D_prime t
  have hJ := D_jacobi (8 * t + 5) P b (by omega) hb hP8
  obtain ⟨e, c, hc⟩ := D_root (8 * t + 5) P hP (by omega) (by omega) hJ
  have hb' : ((P : ℤ) + 1) = ((8 * t + 5 : ℕ) : ℤ) * b := by exact_mod_cast hb
  have hc' : (2 : ℤ) + ((8 * t + 5 : ℕ) : ℤ) * (e : ℤ) ^ 2 = (P : ℤ) * c := by exact_mod_cast hc
  have hPpos : (0 : ℤ) < P := by exact_mod_cast hP.pos
  apply tern_rep ((8 * t + 5 : ℕ) : ℤ) b c 1 0 e
  · push_cast
    linarith
  · linarith
  · linear_combination (-(c : ℤ)) * hb' - hc'

/-- Squares modulo 8 by parity. -/
theorem S_sq2 (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 8 = 1) := by
  have h := Int.emod_add_mul_ediv a 4
  have h0 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
  have h1 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
  generalize a % 4 = r at h h0 h1
  generalize a / 4 = q at h
  have hsq : a ^ 2 = 16 * q ^ 2 + 8 * q * r + r ^ 2 := by rw [← h]; ring
  interval_cases r
  · left
    constructor
    · omega
    · have : a ^ 2 = 4 * (4 * q ^ 2) := by rw [hsq]; ring
      omega
  · right
    constructor
    · omega
    · have : a ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hsq]; ring
      omega
  · left
    constructor
    · omega
    · have : a ^ 2 = 4 * (4 * q ^ 2 + 4 * q + 1) := by rw [hsq]; ring
      omega
  · right
    constructor
    · omega
    · have : a ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hsq]; ring
      omega

/-- Squares modulo 3. -/
theorem S_sq3 (a : ℤ) : (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 = 1 ∧ a ^ 2 % 3 = 1) ∨
    (a % 3 = 2 ∧ a ^ 2 % 3 = 1) := by
  have h := Int.emod_add_mul_ediv a 3
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
  have h1 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
  generalize a % 3 = r at h h0 h1
  generalize a / 3 = q at h
  have hsq : a ^ 2 = 9 * q ^ 2 + 6 * q * r + r ^ 2 := by rw [← h]; ring
  interval_cases r
  · left
    constructor
    · omega
    · have : a ^ 2 = 3 * (3 * q ^ 2) := by rw [hsq]; ring
      omega
  · right; left
    constructor
    · omega
    · have : a ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hsq]; ring
      omega
  · right; right
    constructor
    · omega
    · have : a ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hsq]; ring
      omega

/-- The mod 3 case split. -/
theorem S_mod3 (K X Y Z : ℤ) (hK : K % 3 = 1) (h : K = X ^ 2 + Y ^ 2 + 2 * Z ^ 2) :
    (3 : ℤ) ∣ X - Z ∨ (3 : ℤ) ∣ X + Z ∨ ((3 : ℤ) ∣ Y ∧ (3 : ℤ) ∣ Z) := by
  rcases S_sq3 X with hX | hX | hX <;> rcases S_sq3 Y with hY | hY | hY <;>
    rcases S_sq3 Z with hZ | hZ | hZ <;> omega

/-- The descent on the 3-adic valuation of `(Y, Z)`. -/
theorem S_descent (K : ℤ) (hK : K % 3 = 1) (k : ℕ) : ∀ X Y Z : ℤ,
    K = X ^ 2 + Y ^ 2 + 2 * Z ^ 2 → Y % 2 = 0 → ¬ ((3 : ℤ) ^ k ∣ Y ∧ (3 : ℤ) ^ k ∣ Z) →
    ∃ x y z : ℤ, K = 3 * x ^ 2 + 4 * y ^ 2 + 6 * z ^ 2 := by
  induction k with
  | zero =>
    intro X Y Z _ _ hk
    exact absurd ⟨by simp, by simp⟩ hk
  | succ k ih =>
    intro X Y Z h hY hk
    obtain ⟨y', hy'⟩ : (2 : ℤ) ∣ Y := Int.dvd_of_emod_eq_zero hY
    rcases S_mod3 K X Y Z hK h with ⟨d, hd⟩ | ⟨d, hd⟩ | ⟨⟨Y1, rfl⟩, ⟨Z1, rfl⟩⟩
    · exact ⟨d + Z, y', d, by linear_combination h + (X + Z + 3 * d) * hd + (Y + 2 * y') * hy'⟩
    · exact ⟨d - Z, y', d, by linear_combination h + (X - Z + 3 * d) * hd + (Y + 2 * y') * hy'⟩
    · have hY1 : Y1 % 2 = 0 := by omega
      have hcop : IsCoprime ((3 : ℤ) ^ k) 2 := IsCoprime.pow_left ⟨1, -1, by norm_num⟩
      by_cases hA : (3 : ℤ) ^ k ∣ Y1 - 4 * Z1 ∧ (3 : ℤ) ^ k ∣ 2 * Y1 + Z1
      · apply ih X (Y1 + 4 * Z1) (2 * Y1 - Z1) (by linear_combination h) (by omega)
        rintro ⟨hB1, hB2⟩
        apply hk
        have hY1' : (3 : ℤ) ^ k ∣ 2 * Y1 := by
          have := dvd_add hA.1 hB1
          rwa [show Y1 - 4 * Z1 + (Y1 + 4 * Z1) = 2 * Y1 by ring] at this
        have hZ1' : (3 : ℤ) ^ k ∣ 2 * Z1 := by
          have := dvd_sub hA.2 hB2
          rwa [show 2 * Y1 + Z1 - (2 * Y1 - Z1) = 2 * Z1 by ring] at this
        rw [pow_succ']
        exact ⟨mul_dvd_mul_left 3 (hcop.dvd_of_dvd_mul_left hY1'),
          mul_dvd_mul_left 3 (hcop.dvd_of_dvd_mul_left hZ1')⟩
      · exact ih X (Y1 - 4 * Z1) (2 * Y1 + Z1) (by linear_combination h) (by omega) hA

/-- A starting exponent: if `(Y, Z) ≠ 0` then `3^k` does not divide both for `k = |Y| + |Z|`. -/
theorem S_start (Y Z : ℤ) (hYZ : ¬ (Y = 0 ∧ Z = 0)) :
    ¬ ((3 : ℤ) ^ (Y.natAbs + Z.natAbs) ∣ Y ∧ (3 : ℤ) ^ (Y.natAbs + Z.natAbs) ∣ Z) := by
  rintro ⟨h1, h2⟩
  have hlt : Y.natAbs + Z.natAbs < 3 ^ (Y.natAbs + Z.natAbs) := Nat.lt_pow_self (by norm_num)
  have h1' : 3 ^ (Y.natAbs + Z.natAbs) ∣ Y.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_pow] using this
  have h2' : 3 ^ (Y.natAbs + Z.natAbs) ∣ Z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h2
    simpa [Int.natAbs_pow] using this
  rcases Nat.eq_zero_or_pos Y.natAbs with hy | hy
  · rcases Nat.eq_zero_or_pos Z.natAbs with hz | hz
    · exact hYZ ⟨Int.natAbs_eq_zero.mp hy, Int.natAbs_eq_zero.mp hz⟩
    · have := Nat.le_of_dvd hz h2'
      omega
  · have := Nat.le_of_dvd hy h1'
    omega

/-- Every K = 13 mod 24 is 3x^2 + 4y^2 + 6z^2 with x, y, z odd. -/
theorem rep346 (K : ℕ) (hK : K % 24 = 13) :
    ∃ x y z : ℤ, x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ (K : ℤ) = 3 * x ^ 2 + 4 * y ^ 2 + 6 * z ^ 2 := by
  obtain ⟨X, Y, Z, h⟩ := rep112 K (by omega)
  have hK8 : (K : ℤ) % 8 = 5 := by omega
  have hK3 : (K : ℤ) % 3 = 1 := by omega
  obtain ⟨X', Y', hXY, hY'⟩ : ∃ X' Y' : ℤ, (K : ℤ) = X' ^ 2 + Y' ^ 2 + 2 * Z ^ 2 ∧ Y' % 2 = 0 := by
    rcases S_sq2 X with hX | hX <;> rcases S_sq2 Y with hY | hY <;>
      rcases S_sq2 Z with hZ | hZ
    all_goals first
      | exact ⟨X, Y, h, hY.1⟩
      | exact ⟨Y, X, by linear_combination h, hX.1⟩
      | omega
  have hYZ : ¬ (Y' = 0 ∧ Z = 0) := by
    rintro ⟨rfl, rfl⟩
    have h0 : (K : ℤ) = X' ^ 2 := by simpa using hXY
    rcases S_sq2 X' with hX | hX <;> omega
  obtain ⟨x, y, z, hxyz⟩ := S_descent K hK3 _ X' Y' Z hXY hY' (S_start Y' Z hYZ)
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz⟩ <;>
    rcases S_sq2 x with hx | hx <;> rcases S_sq2 y with hy | hy <;>
      rcases S_sq2 z with hz | hz <;> omega

/-- From the shifted quadratic equation back to the original equation with divisions. -/
theorem L_eqn (n x y z w : ℕ)
    (h : (6 * x + 1) ^ 2 + (6 * y + 1) ^ 2 + 2 * (6 * z + 1) ^ 2 + 3 * (6 * w + 1) ^ 2
      = 24 * n + 7) :
    x * (3 * x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z + 1) + 3 * w * (3 * w + 1) / 2 = n := by
  have ex : x * (3 * x + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  have ey : y * (3 * y + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  have ew : 3 * w * (3 * w + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self (3 * w))
  have ix : (6 * x + 1) ^ 2 = 12 * (x * (3 * x + 1)) + 1 := by ring
  have iy : (6 * y + 1) ^ 2 = 12 * (y * (3 * y + 1)) + 1 := by ring
  have iz : (6 * z + 1) ^ 2 = 12 * (z * (3 * z + 1)) + 1 := by ring
  have iw : (6 * w + 1) ^ 2 = 4 * (3 * w * (3 * w + 1)) + 1 := by ring
  omega

/-- A positive integer that is 1 mod 6 has the form 6x+1 with x natural. -/
theorem L_nat_of_int (A : ℤ) (hA : A % 6 = 1) (hA0 : 0 < A) : ∃ x : ℕ, A = 6 * (x : ℤ) + 1 :=
  ⟨(A / 6).toNat, by omega⟩

/-- The four values attached to one representation of K. -/
theorem L_build (m K y g E : ℤ) (hm : 0 < m) (hm3 : m % 3 = 1) (hy : y % 6 = 5) (hE : E % 2 = 1)
    (hmg : (m + g) % 2 = 1) (hK : K = 3 * (y + 2 * g) ^ 2 + 4 * y ^ 2 + 6 * E ^ 2)
    (hbig : 45 * K < 16 * m ^ 2) :
    ∃ v1 v2 v3 v4 : ℤ, v1 % 6 = 1 ∧ v2 % 6 = 1 ∧ v3 % 6 = 1 ∧ v4 % 6 = 1 ∧
      0 < v1 ∧ 0 < v2 ∧ 0 < v3 ∧ 0 < v4 ∧
      v1 ^ 2 + v2 ^ 2 + 2 * v3 ^ 2 + 3 * v4 ^ 2 = 16 * m ^ 2 + 3 * K ∧
      v1 + v2 + 2 * v3 + 6 * v4 = 16 * m := by
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨m + 3 * E - 3 * y - 3 * g, m - 3 * E - 3 * y - 3 * g, m + 3 * g, 2 * m + y,
    by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, by rw [hK]; ring, by ring⟩
  · have h1 : 7 * (45 * K - 16 * (3 * E - 3 * y - 3 * g) ^ 2) =
        18 * (7 * E + 8 * (y + g)) ^ 2 + 45 * (6 * g - y) ^ 2 := by rw [hK]; ring
    have h2 : (3 * E - 3 * y - 3 * g) ^ 2 < m ^ 2 := by
      nlinarith [sq_nonneg (7 * E + 8 * (y + g)), sq_nonneg (6 * g - y)]
    have := abs_lt_of_sq_lt_sq' h2 hm.le
    linarith [this.1]
  · have h1 : 7 * (45 * K - 16 * (-3 * E - 3 * y - 3 * g) ^ 2) =
        18 * (-7 * E + 8 * (y + g)) ^ 2 + 45 * (6 * g - y) ^ 2 := by rw [hK]; ring
    have h2 : (-3 * E - 3 * y - 3 * g) ^ 2 < m ^ 2 := by
      nlinarith [sq_nonneg (-7 * E + 8 * (y + g)), sq_nonneg (6 * g - y)]
    have := abs_lt_of_sq_lt_sq' h2 hm.le
    linarith [this.1]
  · have h1 : 21 * K - 144 * g ^ 2 = 3 * (7 * y + 6 * g) ^ 2 + 126 * E ^ 2 := by rw [hK]; ring
    have h2 : (3 * g) ^ 2 < m ^ 2 := by
      nlinarith [sq_nonneg (7 * y + 6 * g), sq_nonneg E]
    have := abs_lt_of_sq_lt_sq' h2 hm.le
    linarith [this.1]
  · have h2 : y ^ 2 < (2 * m) ^ 2 := by
      nlinarith [sq_nonneg (y + 2 * g), sq_nonneg E]
    have := abs_lt_of_sq_lt_sq' h2 (by linarith)
    linarith [this.1]

/-- Normalizing a representation K = 3T^2 + 4y^2 + 6E^2 (T, y, E odd, K = 1 mod 3). -/
theorem L_normal (m K T y E : ℤ) (hK3 : K % 3 = 1) (hT : T % 2 = 1) (hy : y % 2 = 1)
    (hK : K = 3 * T ^ 2 + 4 * y ^ 2 + 6 * E ^ 2) :
    ∃ y g : ℤ, y % 6 = 5 ∧ (m + g) % 2 = 1 ∧ K = 3 * (y + 2 * g) ^ 2 + 4 * y ^ 2 + 6 * E ^ 2 := by
  have hy3 : y % 3 ≠ 0 := by
    intro h0
    obtain ⟨k, rfl⟩ : (3 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero h0
    have : K = 3 * (T ^ 2 + 12 * k ^ 2 + 2 * E ^ 2) := by rw [hK]; ring
    omega
  obtain ⟨y', hy'6, hy'K⟩ : ∃ y' : ℤ, y' % 6 = 5 ∧ K = 3 * T ^ 2 + 4 * y' ^ 2 + 6 * E ^ 2 := by
    rcases (by omega : y % 6 = 5 ∨ y % 6 = 1) with h | h
    · exact ⟨y, h, hK⟩
    · exact ⟨-y, by omega, by rw [hK]; ring⟩
  rcases (by omega : (m + (T - y') / 2) % 2 = 1 ∨ (m + (-T - y') / 2) % 2 = 1) with h | h
  · refine ⟨y', (T - y') / 2, hy'6, h, ?_⟩
    have e : y' + 2 * ((T - y') / 2) = T := by omega
    rw [e, hy'K]
  · refine ⟨y', (-T - y') / 2, hy'6, h, ?_⟩
    have e : y' + 2 * ((-T - y') / 2) = -T := by omega
    rw [e, hy'K]; ring

/-- One representation from one admissible m, with linear invariant 16 m. -/
theorem L_rep (n m K : ℕ) (hm3 : m % 3 = 1) (hK : K % 24 = 13)
    (hKN : 3 * K + 16 * m ^ 2 = 24 * n + 7) (hbig : 45 * K < 16 * m ^ 2) :
    ∃ x y z w : ℕ, (x ≤ y ∧
      x * (3 * x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z + 1) + 3 * w * (3 * w + 1) / 2 = n) ∧
      6 * (x + y + 2 * z + 6 * w) + 10 = 16 * m := by
  obtain ⟨T, y, E, hT, hy, hE, hKe⟩ := rep346 K hK
  obtain ⟨y1, g, hy1, hmg, hK1⟩ := L_normal (m : ℤ) (K : ℤ) T y E (by omega) hT hy hKe
  obtain ⟨v1, v2, v3, v4, h1, h2, h3, h4, p1, p2, p3, p4, hsq, hlin⟩ :=
    L_build (m : ℤ) (K : ℤ) y1 g E (by omega) (by omega) hy1 hE hmg hK1 (by exact_mod_cast hbig)
  obtain ⟨a, rfl⟩ := L_nat_of_int v1 h1 p1
  obtain ⟨b, rfl⟩ := L_nat_of_int v2 h2 p2
  obtain ⟨c, rfl⟩ := L_nat_of_int v3 h3 p3
  obtain ⟨d, rfl⟩ := L_nat_of_int v4 h4 p4
  have hsq' : (6 * a + 1) ^ 2 + (6 * b + 1) ^ 2 + 2 * (6 * c + 1) ^ 2 + 3 * (6 * d + 1) ^ 2
      = 16 * m ^ 2 + 3 * K := by exact_mod_cast hsq
  have hN : (6 * a + 1) ^ 2 + (6 * b + 1) ^ 2 + 2 * (6 * c + 1) ^ 2 + 3 * (6 * d + 1) ^ 2
      = 24 * n + 7 := by omega
  have hN' : (6 * b + 1) ^ 2 + (6 * a + 1) ^ 2 + 2 * (6 * c + 1) ^ 2 + 3 * (6 * d + 1) ^ 2
      = 24 * n + 7 := by omega
  rcases le_total a b with hab | hab
  · exact ⟨a, b, c, d, ⟨hab, L_eqn n a b c d hN⟩, by omega⟩
  · exact ⟨b, a, c, d, ⟨hab, L_eqn n b a c d hN'⟩, by omega⟩

/-- The residue condition: m = r (mod 9) with r matched to n mod 3 gives K = 13 (mod 24). -/
theorem L_mod (n m r : ℕ)
    (hr : (r = 4 ∧ n % 3 = 0) ∨ (r = 7 ∧ n % 3 = 1) ∨ (r = 1 ∧ n % 3 = 2))
    (hmr : m % 9 = r) (hlo : 16 * m ^ 2 < 24 * n + 7) :
    ∃ K : ℕ, K % 24 = 13 ∧ 3 * K + 16 * m ^ 2 = 24 * n + 7 := by
  have hsq : m ^ 2 % 9 = r ^ 2 % 9 := by rw [Nat.pow_mod, hmr]
  refine ⟨(24 * n + 7 - 16 * m ^ 2) / 3, ?_, ?_⟩ <;>
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> norm_num at hsq <;> omega

/-- Two distinct representations for every n ≥ 2^18. -/
theorem large (n : ℕ) (hn : 2 ^ 18 ≤ n) : ∃ x y z w x' y' z' w' : ℕ,
    (x ≤ y ∧ x * (3 * x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z + 1) + 3 * w * (3 * w + 1) / 2 = n) ∧
    (x' ≤ y' ∧ x' * (3 * x' + 1) / 2 + y' * (3 * y' + 1) / 2 + z' * (3 * z' + 1) + 3 * w' * (3 * w' + 1) / 2 = n) ∧
    (x, y, z, w) ≠ (x', y', z', w') := by
  norm_num at hn
  obtain ⟨q, hq⟩ : ∃ q, q = (24 * n + 6) / 16 := ⟨_, rfl⟩
  have hs1 : Nat.sqrt q ^ 2 ≤ q := Nat.sqrt_le' q
  have hs2 : q < (Nat.sqrt q + 1) ^ 2 := Nat.lt_succ_sqrt' q
  generalize Nat.sqrt q = s at hs1 hs2
  have hs627 : 627 ≤ s := by
    by_contra h
    have : (s + 1) ^ 2 ≤ 393129 := by
      calc (s + 1) ^ 2 ≤ 627 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 393129 := by norm_num
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r = 4 ∧ n % 3 = 0) ∨ (r = 7 ∧ n % 3 = 1) ∨ (r = 1 ∧ n % 3 = 2) := by
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · exact ⟨4, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨7, Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨rfl, h⟩)⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = 9 * ((s - r) / 9) + r := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = m2 - 9 := ⟨_, rfl⟩
  have hm2s : m2 ≤ s := by omega
  have hm1s : s ≤ m1 + 17 := by omega
  have hm12 : m1 + 9 = m2 := by omega
  have hm1r : m1 % 9 = r := by omega
  have hm2r : m2 % 9 = r := by omega
  have hm1big : 610 ≤ m1 := by omega
  have hlo2 : 16 * m2 ^ 2 < 24 * n + 7 := by
    have : m2 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hm2s 2
    omega
  have hlo1 : 16 * m1 ^ 2 < 24 * n + 7 := by
    have : m1 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hhi1 : 15 * (24 * n + 7) < 256 * m1 ^ 2 := by
    have e1 : 24 * n + 7 ≤ 16 * (s + 1) ^ 2 := by omega
    have e2 : (s + 1) ^ 2 ≤ (m1 + 18) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e3 : 15 * (m1 + 18) ^ 2 < 16 * m1 ^ 2 := by nlinarith
    omega
  have hhi2 : 15 * (24 * n + 7) < 256 * m2 ^ 2 := by
    have : m1 ^ 2 ≤ m2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨K1, hK1, hKN1⟩ := L_mod n m1 r hr hm1r hlo1
  obtain ⟨K2, hK2, hKN2⟩ := L_mod n m2 r hr hm2r hlo2
  obtain ⟨x, y, z, w, h1, i1⟩ := L_rep n m1 K1 (by omega) hK1 hKN1 (by omega)
  obtain ⟨x', y', z', w', h2, i2⟩ := L_rep n m2 K2 (by omega) hK2 hKN2 (by omega)
  refine ⟨x, y, z, w, x', y', z', w', h1, h2, ?_⟩
  intro heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  omega

open Finset Polynomial

/-! ### Piece C: all n < 2^18 by one kernel computation, and the bridge to `Set.ncard`.

The generating polynomial of the representations is evaluated at `B = 2^34` (Kronecker
substitution), so GMP multiplication of naturals performs the convolution; the count for `n` is the
`n`-th base-`B` digit, and a binary recursion checks all digits below `2^18`. All definitions take
`B`, `M` and the loop bounds as parameters, so that the elaborator never sees the huge constants. -/

/-- the value of a tuple. -/
def C_val (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  t.1 * (3 * t.1 + 1) / 2 + t.2.1 * (3 * t.2.1 + 1) / 2 + t.2.2.1 * (3 * t.2.2.1 + 1) +
    3 * t.2.2.2 * (3 * t.2.2.2 + 1) / 2

/-- `∑_{k < K} B^(f k)`, reduced mod `M` at every step. -/
def C_sumPow (B M : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (C_sumPow B M f k + B ^ f k) % M

/-- first component `∑_{x < k} B^(P3 x)`; second `∑_{x ≤ y < k} B^(P3 x + P3 y)` mod `M`. -/
def C_pair (B M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := C_pair B M k
    let t := B ^ (k * (3 * k + 1) / 2)
    let s := p.1 + t
    (s, (p.2 + t * s) % M)

def C_total (B M Kxy Kz Kw : ℕ) : ℕ :=
  ((C_pair B M Kxy).2 * C_sumPow B M (fun z => z * (3 * z + 1)) Kz % M) *
    C_sumPow B M (fun w => 3 * w * (3 * w + 1) / 2) Kw % M

/-- the expected count for `n`: exactly 1 on the ten listed values, 0 on 1, 3, 5, else ≥ 2. -/
def C_good (n c : ℕ) : Bool :=
  if n < 42 then
    (if n = 0 ∨ n = 2 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 16 ∨ n = 31 ∨ n = 33 ∨ n = 41
      then c = 1 else if n = 1 ∨ n = 3 ∨ n = 5 then c = 0 else 2 ≤ c)
  else 2 ≤ c

/-- check the base-`B` digits `0, …, 2^d - 1` of `F` (digit `i` belongs to `n + i`). -/
def C_chk (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, n, F => C_good n (F % B)
  | d + 1, n, F => C_chk B d n (F % B ^ 2 ^ d) && C_chk B d (n + 2 ^ d) (F / B ^ 2 ^ d)

set_option maxRecDepth 100000 in
theorem C_kernel :
    C_chk (2 ^ 34) 18 0 (C_total (2 ^ 34) ((2 ^ 34) ^ 2 ^ 18) 418 296 242) = true := by
  decide +kernel

/-! ### Soundness of the computation -/

theorem C_digit_mod {a b B l n : ℕ} (h : a % B ^ l = b % B ^ l) (hn : n < l) :
    a / B ^ n % B = b / B ^ n % B := by
  have hd : B ^ n * B ∣ B ^ l := by rw [← pow_succ]; exact pow_dvd_pow B hn
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← Nat.mod_mod_of_dvd a hd,
    ← Nat.mod_mod_of_dvd b hd, h]

theorem C_eval_split (B : ℕ) (p : ℕ[X]) : p.eval B = p.coeff 0 + B * (divX p).eval B := by
  conv_lhs => rw [← X_mul_divX_add p]
  simp [eval_add, eval_mul, add_comm]

theorem C_digit_poly (B : ℕ) (hB : 0 < B) :
    ∀ n (p : ℕ[X]), (∀ i, p.coeff i < B) → p.eval B / B ^ n % B = p.coeff n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, Nat.div_one, C_eval_split, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hp 0)
  | succ n ih =>
    intro p hp
    have h1 : (p.coeff 0 + B * (divX p).eval B) / B = (divX p).eval B := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hp 0), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, C_eval_split, h1,
      ih (divX p) (fun i => by rw [coeff_divX]; exact hp _), coeff_divX]

theorem C_coeff_sum {α : Type*} (T : Finset α) (e : α → ℕ) (n : ℕ) :
    (∑ t ∈ T, (X : ℕ[X]) ^ e t).coeff n = #(T.filter (fun t => e t = n)) := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun t _ => by simp only [eq_comm])

theorem C_chk_sound (B : ℕ) : ∀ d n F, C_chk B d n F = true →
    ∀ i < 2 ^ d, C_good (n + i) (F / B ^ i % B) = true := by
  intro d
  induction d with
  | zero =>
    intro n F h i hi
    have : i = 0 := by simpa using hi
    subst this
    simpa [C_chk] using h
  | succ d ih =>
    intro n F h i hi
    simp only [C_chk, Bool.and_eq_true] at h
    by_cases hid : i < 2 ^ d
    · have := ih n _ h.1 i hid
      rwa [C_digit_mod (b := F) (Nat.mod_mod _ _) hid] at this
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ d + j := ⟨i - 2 ^ d, by omega⟩
      have hj : j < 2 ^ d := by rw [pow_succ] at hi; omega
      have := ih (n + 2 ^ d) _ h.2 j hj
      rwa [Nat.div_div_eq_div_mul, ← pow_add, add_assoc] at this

/-- the finite search space. -/
def C_T (Kxy Kz Kw : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range Kxy ×ˢ range Kxy ×ˢ range Kz ×ˢ range Kw).filter (fun t => t.1 ≤ t.2.1)

def C_D (B k : ℕ) : ℕ :=
  ∑ x ∈ range k, ∑ y ∈ range k,
    if x ≤ y then B ^ (x * (3 * x + 1) / 2 + y * (3 * y + 1) / 2) else 0

theorem C_pair_fst (B M k : ℕ) : (C_pair B M k).1 = ∑ i ∈ range k, B ^ (i * (3 * i + 1) / 2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [C_pair, ih, sum_range_succ]

theorem C_D_succ (B k : ℕ) :
    C_D B (k + 1) = C_D B k + B ^ (k * (3 * k + 1) / 2) * ∑ i ∈ range (k + 1), B ^ (i * (3 * i + 1) / 2) := by
  have h0 : ∑ y ∈ range k, (if k ≤ y then B ^ (k * (3 * k + 1) / 2 + y * (3 * y + 1) / 2) else 0) = 0 :=
    Finset.sum_eq_zero (fun y hy => by rw [mem_range] at hy; rw [if_neg (by omega)])
  have h1 : ∀ x ∈ range k, (if x ≤ k then B ^ (x * (3 * x + 1) / 2 + k * (3 * k + 1) / 2) else 0)
      = B ^ (k * (3 * k + 1) / 2) * B ^ (x * (3 * x + 1) / 2) := by
    intro x hx
    rw [mem_range] at hx
    rw [if_pos (by omega), pow_add, mul_comm]
  unfold C_D
  simp only [sum_range_succ, sum_add_distrib]
  rw [h0, sum_congr rfl h1, if_pos le_rfl, mul_add (B ^ (k * (3 * k + 1) / 2)), mul_sum]
  ring

theorem C_pair_snd (B M k : ℕ) : (C_pair B M k).2 ≡ C_D B k [MOD M] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : (C_pair B M (k + 1)).2 = ((C_pair B M k).2 + B ^ (k * (3 * k + 1) / 2) *
        ((C_pair B M k).1 + B ^ (k * (3 * k + 1) / 2))) % M := rfl
    rw [e, C_D_succ, C_pair_fst, ← sum_range_succ (fun i => B ^ (i * (3 * i + 1) / 2)) k]
    exact (Nat.mod_modEq _ _).trans (ih.add_right _)

theorem C_sumPow_spec (B M : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    C_sumPow B M f k ≡ ∑ i ∈ range k, B ^ f i [MOD M] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ]
    exact (Nat.mod_modEq _ _).trans (ih.add_right _)

/-- the generating polynomial of the search space. -/
noncomputable def C_poly (Kxy Kz Kw : ℕ) : ℕ[X] := ∑ t ∈ C_T Kxy Kz Kw, X ^ C_val t

theorem C_poly_eval (B Kxy Kz Kw : ℕ) : (C_poly Kxy Kz Kw).eval B =
    C_D B Kxy * (∑ z ∈ range Kz, B ^ (z * (3 * z + 1))) *
      ∑ w ∈ range Kw, B ^ (3 * w * (3 * w + 1) / 2) := by
  simp only [C_poly, eval_finsetSum, eval_pow, eval_X, C_T, sum_filter, sum_product, C_val]
  rw [mul_assoc, sum_mul_sum]
  simp only [C_D, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => sum_congr rfl (fun z _ =>
    sum_congr rfl (fun w _ => ?_))))
  split_ifs
  · simp only [eval_mul, eval_pow, eval_X, pow_add]
    ring
  · simp

theorem C_total_modEq (B M Kxy Kz Kw : ℕ) :
    C_total B M Kxy Kz Kw ≡ (C_poly Kxy Kz Kw).eval B [MOD M] := by
  rw [C_poly_eval]
  unfold C_total
  exact (Nat.mod_modEq _ _).trans (((Nat.mod_modEq _ _).trans ((C_pair_snd _ _ _).mul
    (C_sumPow_spec _ _ _ _))).mul (C_sumPow_spec _ _ _ _))

theorem C_coeff_le (Kxy Kz Kw i : ℕ) : (C_poly Kxy Kz Kw).coeff i ≤ Kxy * (Kxy * (Kz * Kw)) := by
  rw [C_poly, C_coeff_sum]
  calc #((C_T Kxy Kz Kw).filter _) ≤ #(C_T Kxy Kz Kw) := card_filter_le _ _
    _ ≤ #(range Kxy ×ˢ range Kxy ×ˢ range Kz ×ˢ range Kw) := card_filter_le _ _
    _ = Kxy * (Kxy * (Kz * Kw)) := by simp only [card_product, card_range]

theorem C_small_count (n : ℕ) (hn : n < 2 ^ 18) :
    C_good n #((C_T 418 296 242).filter (fun t => C_val t = n)) = true := by
  have h := C_chk_sound (2 ^ 34) 18 0 _ C_kernel n hn
  have hc : ∀ i, (C_poly 418 296 242).coeff i < 2 ^ 34 :=
    fun i => lt_of_le_of_lt (C_coeff_le _ _ _ i) (by norm_num)
  rw [zero_add, C_digit_mod (b := (C_poly 418 296 242).eval (2 ^ 34)) (C_total_modEq _ _ _ _ _) hn,
    C_digit_poly (2 ^ 34) (by norm_num) n _ hc, C_poly, C_coeff_sum] at h
  exact h

/-! ### Bridge to `Set.ncard` -/

theorem C_lt_of_pent {x K : ℕ} (h : x * (3 * x + 1) / 2 < K * (3 * K + 1) / 2) : x < K := by
  by_contra hx
  exact absurd h (not_lt.mpr (Nat.div_le_div_right (Nat.mul_le_mul (not_lt.mp hx) (by omega))))

theorem C_lt_of_z {z K : ℕ} (h : z * (3 * z + 1) < K * (3 * K + 1)) : z < K := by
  by_contra hz
  exact absurd h (not_lt.mpr (Nat.mul_le_mul (not_lt.mp hz) (by omega)))

theorem C_lt_of_w {w K : ℕ} (h : 3 * w * (3 * w + 1) / 2 < 3 * K * (3 * K + 1) / 2) : w < K := by
  by_contra hw
  have hw' := not_lt.mp hw
  exact absurd h (not_lt.mpr (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))))

theorem C_set_eq (n : ℕ) (hn : n < 2 ^ 18) :
    {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a306439.P n t.1 t.2.1 t.2.2.1 t.2.2.2} =
      ↑((C_T 418 296 242).filter (fun t => C_val t = n)) := by
  ext ⟨x, y, z, w⟩
  simp only [Set.mem_setOf_eq, Finset.mem_coe, C_T, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  simp only [OMA.S_oeis_a306439.P, C_val]
  constructor
  · rintro ⟨hxy, h⟩
    refine ⟨⟨⟨C_lt_of_pent (by norm_num; omega), C_lt_of_pent (by norm_num; omega),
      C_lt_of_z (by norm_num; omega), C_lt_of_w (by norm_num; omega)⟩, hxy⟩, h⟩
  · rintro ⟨⟨-, hxy⟩, h⟩
    exact ⟨hxy, h⟩

theorem C_a_small (n : ℕ) (hn : n < 2 ^ 18) : C_good n (OMA.S_oeis_a306439.a n) = true := by
  rw [OMA.S_oeis_a306439.a, C_set_eq n hn, Set.ncard_coe_finset]
  exact C_small_count n hn

theorem C_le_pent (k : ℕ) : k ≤ k * (3 * k + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Nat.mul_le_mul_left k (by omega)

theorem C_finite (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a306439.P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).finite_toSet.subset ?_
  rintro ⟨x, y, z, w⟩ ⟨-, h⟩
  dsimp only at h
  have hx := C_le_pent x
  have hy := C_le_pent y
  have hz : z ≤ z * (3 * z + 1) := Nat.le_mul_of_pos_right z (by omega)
  have hw : w ≤ 3 * w * (3 * w + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · exact Nat.mul_le_mul (by omega) (by omega)
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

theorem C_two_le (n : ℕ) (s t : ℕ × ℕ × ℕ × ℕ) (hs : OMA.S_oeis_a306439.P n s.1 s.2.1 s.2.2.1 s.2.2.2)
    (ht : OMA.S_oeis_a306439.P n t.1 t.2.1 t.2.2.1 t.2.2.2) (hne : s ≠ t) : 2 ≤ OMA.S_oeis_a306439.a n := by
  rw [OMA.S_oeis_a306439.a, ← Set.ncard_pair hne]
  refine Set.ncard_le_ncard ?_ (C_finite n)
  intro u hu
  rcases hu with rfl | rfl
  · exact hs
  · exact ht

theorem C_main : ∀ n : ℕ, (5 < n → 0 < OMA.S_oeis_a306439.a n) ∧ (OMA.S_oeis_a306439.a n = 1 →
    n ∈ ({0, 2, 7, 9, 11, 12, 16, 31, 33, 41} : Finset ℕ)) := by
  intro n
  by_cases hn : n < 2 ^ 18
  · have h := C_a_small n hn
    generalize OMA.S_oeis_a306439.a n = c at h ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold C_good at h
    split_ifs at h <;> simp at h <;> omega
  · obtain ⟨x, y, z, w, x', y', z', w', h1, h2, hne⟩ := large n (by omega)
    have := C_two_le n (x, y, z, w) (x', y', z', w') h1 h2 hne
    exact ⟨fun _ => by omega, fun h => by omega⟩

end A306439

theorem OMA.solution : type_of% @OMA.S_oeis_a306439.main := A306439.C_main
