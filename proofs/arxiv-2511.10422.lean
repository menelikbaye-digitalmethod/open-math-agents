import OMAStatements.S_arxiv_2511_10422

/-!
Proof of Theorem 2 of arXiv 2511.10422 (Buyalos, Thadani, Wang, Zykoski, Zshornack): every
Kim-Koberda `1`-step relation number `(r + t) / (r s t)` is a limit of non-free rationals.

The paper obtains the approximating sequences from integral points on conics. Here an explicit
family of two-step relations is used instead. For integers with `m1 + m3 + m5 = 0` the word
`W = b^m1 a^m2 b^m3 a^m4 b^m5` is upper triangular at
`q = (m4 m5^2 + m1^2 m2) / (m1 m2 m3 m4 m5)`, so the commutator of `W a W⁻¹` with `a` maps to the
identity. It does not map to the identity at `2 q`, so it is nontrivial in the free group
(Lyndon-Ullman). Taking `(m1, m2, m3, m4, m5) = (-(r + t), N, r, -s, t)` gives
`q_N = (r + t) / (r s t) - t / (N r (r + t))`, which tends to `(r + t) / (r s t)` as `N → ∞`.
-/

namespace OMA.KimKoberda

open OMA.S_arxiv_2511_10422 Filter Topology

open Matrix

theorem slmul (X Y : SpecialLinearGroup (Fin 2) ℝ) (i j : Fin 2) :
    (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem slinv (X : SpecialLinearGroup (Fin 2) ℝ) :
    X⁻¹ 0 0 = X 1 1 ∧ X⁻¹ 0 1 = - X 0 1 ∧ X⁻¹ 1 0 = - X 1 0 ∧ X⁻¹ 1 1 = X 0 0 := by
  simp [adjugate_fin_two]

theorem sldet (X : SpecialLinearGroup (Fin 2) ℝ) : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by
  have := X.2
  rw [Matrix.det_fin_two] at this
  exact this

theorem slext (X Y : SpecialLinearGroup (Fin 2) ℝ) (h00 : X 0 0 = Y 0 0) (h01 : X 0 1 = Y 0 1)
    (h10 : X 1 0 = Y 1 0) (h11 : X 1 1 = Y 1 1) : X = Y := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem powA (m : ℤ) :
    (matA ^ m) 0 0 = 1 ∧ (matA ^ m) 0 1 = m ∧ (matA ^ m) 1 0 = 0 ∧ (matA ^ m) 1 1 = 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one]
    simp only [slmul, ih]
    simp [matA]; ring
  | pred k ih =>
    rw [_root_.zpow_sub_one]
    simp only [slmul, ih, (slinv matA).1, (slinv matA).2.1, (slinv matA).2.2.1, (slinv matA).2.2.2]
    simp [matA]; ring

theorem powB (q : ℝ) (m : ℤ) :
    (matB q ^ m) 0 0 = 1 ∧ (matB q ^ m) 0 1 = 0 ∧ (matB q ^ m) 1 0 = m * q ∧ (matB q ^ m) 1 1 = 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one]
    simp only [slmul, ih]
    simp [matB]; ring
  | pred k ih =>
    rw [_root_.zpow_sub_one]
    simp only [slmul, ih, (slinv (matB q)).1, (slinv (matB q)).2.1, (slinv (matB q)).2.2.1,
      (slinv (matB q)).2.2.2]
    simp [matB]; ring

theorem comm_iff (M : SpecialLinearGroup (Fin 2) ℝ) :
    M * matA * M⁻¹ * matA = matA * (M * matA * M⁻¹) ↔ M 1 0 = 0 := by
  have hN := sldet M
  obtain ⟨i00, i01, i10, i11⟩ := slinv M
  constructor
  · intro h
    have h1 := congrArg (fun X : SpecialLinearGroup (Fin 2) ℝ => X 0 0) h
    simp only [slmul, i00, i01, i10, i11] at h1
    simp [matA] at h1
    nlinarith [sq_nonneg (M 1 0)]
  · intro h
    apply slext <;> simp only [slmul, i00, i01, i10, i11] <;> simp [matA, h] <;> nlinarith [hN, h]

theorem word10 (q : ℝ) (m1 m2 m3 m4 m5 : ℤ) :
    (matB q ^ m1 * matA ^ m2 * matB q ^ m3 * matA ^ m4 * matB q ^ m5) 1 0 =
      q * (m1 + m3 + m5) + q ^ 2 * (m1 * m2 * m3 + m1 * m2 * m5 + m1 * m4 * m5 + m3 * m4 * m5)
        + q ^ 3 * (m1 * m2 * m3 * m4 * m5) := by
  simp only [slmul, (powA _).1, (powA _).2.1, (powA _).2.2.1, (powA _).2.2.2,
    (powB _ _).1, (powB _ _).2.1, (powB _ _).2.2.1, (powB _ _).2.2.2]
  ring

theorem lift_word (p : ℝ) (m1 m2 m3 m4 m5 : ℤ) :
    FreeGroup.lift ![matA, matB p]
        (FreeGroup.of 1 ^ m1 * FreeGroup.of 0 ^ m2 * FreeGroup.of 1 ^ m3 * FreeGroup.of 0 ^ m4 *
          FreeGroup.of 1 ^ m5) =
      matB p ^ m1 * matA ^ m2 * matB p ^ m3 * matA ^ m4 * matB p ^ m5 := by
  simp [map_mul, map_zpow]

/-- If the word `b^m1 a^m2 b^m3 a^m4 b^m5` is upper triangular at `q` but not at `2 q`, then the
commutator of its conjugate of `a` with `a` is a nontrivial element of the free group that maps to
the identity, so `G_q` is not freely generated. -/
theorem nonfree_of (q : ℝ) (m1 m2 m3 m4 m5 : ℤ)
    (h0 : q * (m1 + m3 + m5) + q ^ 2 * (m1 * m2 * m3 + m1 * m2 * m5 + m1 * m4 * m5 + m3 * m4 * m5)
        + q ^ 3 * (m1 * m2 * m3 * m4 * m5) = 0)
    (h1 : (2 * q) * (m1 + m3 + m5) + (2 * q) ^ 2 * (m1 * m2 * m3 + m1 * m2 * m5 + m1 * m4 * m5
        + m3 * m4 * m5) + (2 * q) ^ 3 * (m1 * m2 * m3 * m4 * m5) ≠ 0) :
    ¬ IsFreelyGenerated q := by
  intro hinj
  set W : FreeGroup (Fin 2) := FreeGroup.of 1 ^ m1 * FreeGroup.of 0 ^ m2 * FreeGroup.of 1 ^ m3 *
    FreeGroup.of 0 ^ m4 * FreeGroup.of 1 ^ m5 with hW
  have hA : ∀ p : ℝ, FreeGroup.lift ![matA, matB p] (FreeGroup.of 0) = matA := by
    intro p; simp
  have key : FreeGroup.lift ![matA, matB q] (W * FreeGroup.of 0 * W⁻¹ * FreeGroup.of 0) =
      FreeGroup.lift ![matA, matB q] (FreeGroup.of 0 * (W * FreeGroup.of 0 * W⁻¹)) := by
    simp only [map_mul, map_inv, hA]
    rw [hW, lift_word, comm_iff, word10]
    exact h0
  have heq := hinj key
  apply h1
  have h2 := congrArg (FreeGroup.lift ![matA, matB (2 * q)]) heq
  simp only [map_mul, map_inv, hA] at h2
  rw [hW, lift_word, comm_iff, word10] at h2
  exact h2

theorem family (m1 m2 m3 m4 m5 : ℤ) (hs : m1 + m3 + m5 = 0) (hP : m1 * m2 * m3 * m4 * m5 ≠ 0)
    (hK : m4 * m5 ^ 2 + m1 ^ 2 * m2 ≠ 0) :
    ¬ IsFreelyGenerated (((m4 * m5 ^ 2 + m1 ^ 2 * m2 : ℤ) : ℝ) / ((m1 * m2 * m3 * m4 * m5 : ℤ) : ℝ)) := by
  obtain rfl : m3 = -m1 - m5 := by omega
  have hP' : ((m1 * m2 * (-m1 - m5) * m4 * m5 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hP
  have hK' : ((m4 * m5 ^ 2 + m1 ^ 2 * m2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hK
  push_cast at hP' hK' ⊢
  apply nonfree_of _ m1 m2 (-m1 - m5) m4 m5
  · push_cast
    field_simp
    ring
  · push_cast
    have hE : (2 * ((↑m4 * ↑m5 ^ 2 + ↑m1 ^ 2 * ↑m2) / (↑m1 * ↑m2 * (-↑m1 - ↑m5) * ↑m4 * ↑m5))) *
          ((m1 : ℝ) + (-↑m1 - ↑m5) + ↑m5) +
        (2 * ((↑m4 * ↑m5 ^ 2 + ↑m1 ^ 2 * ↑m2) / (↑m1 * ↑m2 * (-↑m1 - ↑m5) * ↑m4 * ↑m5))) ^ 2 *
          (↑m1 * ↑m2 * (-↑m1 - ↑m5) + ↑m1 * ↑m2 * ↑m5 + ↑m1 * ↑m4 * ↑m5 + (-↑m1 - ↑m5) * ↑m4 * ↑m5) +
        (2 * ((↑m4 * ↑m5 ^ 2 + ↑m1 ^ 2 * ↑m2) / (↑m1 * ↑m2 * (-↑m1 - ↑m5) * ↑m4 * ↑m5))) ^ 3 *
          (↑m1 * ↑m2 * (-↑m1 - ↑m5) * ↑m4 * ↑m5) =
        4 * (↑m4 * ↑m5 ^ 2 + ↑m1 ^ 2 * ↑m2) ^ 3 / (↑m1 * ↑m2 * (-↑m1 - ↑m5) * ↑m4 * ↑m5) ^ 2 := by
      field_simp
      ring
    rw [hE]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hK')) (pow_ne_zero _ hP')

theorem kk_main :
    ∀ r s t : ℤ, r ≠ 0 → s ≠ 0 → t ≠ 0 →
      ∃ u : ℕ → ℚ, (∀ n, ¬ IsFreelyGenerated (u n)) ∧
        (∀ n, u n ≠ (r + t) / (r * s * t)) ∧
        Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (((r : ℝ) + t) / (r * s * t))) := by
  intro r s t hr hs ht
  by_cases hrt : r + t = 0
  · -- the limit is `0`; use the words `b^(-2) a^N b a^N b`
    have hL : ((r : ℝ) + t) / (r * s * t) = 0 := by
      have : (r : ℝ) + t = 0 := by exact_mod_cast hrt
      rw [this, zero_div]
    have hLq : ((r : ℚ) + t) / (r * s * t) = 0 := by
      have : (r : ℚ) + t = 0 := by exact_mod_cast hrt
      rw [this, zero_div]
    refine ⟨fun n => -5 / (2 * ((n : ℚ) + 1)), ?_, ?_, ?_⟩
    · intro n
      have h := family (-2) ((n : ℤ) + 1) 1 ((n : ℤ) + 1) 1 (by norm_num)
        (by positivity) (by positivity)
      convert h using 2
      push_cast
      field_simp
      ring
    · intro n
      rw [hLq]
      have : (0 : ℚ) < 2 * ((n : ℚ) + 1) := by positivity
      exact div_ne_zero (by norm_num) this.ne'
    · rw [hL]
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (-5 / 2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds h1
      refine h2.congr (fun n => ?_)
      push_cast
      field_simp
  · -- the words `b^(-(r+t)) a^N b^r a^(-s) b^t` with `N → ∞`
    set c : ℤ := s ^ 2 * t ^ 2 with hc
    have hc0 : 0 ≤ c := by positivity
    have hst : s * t ^ 2 ≤ c := by
      have : s ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1), Int.one_le_abs hs, sq_abs s]
      nlinarith [sq_nonneg t]
    have hrt2 : 1 ≤ (r + t) ^ 2 := by nlinarith [Int.one_le_abs hrt, sq_abs (r + t)]
    refine ⟨fun n => (r + t) / (r * s * t) - t / (((n : ℚ) + 1 + c) * r * (r + t)), ?_, ?_, ?_⟩
    · intro n
      have hN : (0 : ℤ) < (n : ℤ) + 1 + c := by positivity
      have hK : -s * t ^ 2 + (-(r + t)) ^ 2 * ((n : ℤ) + 1 + c) ≠ 0 := by
        nlinarith
      have hP : -(r + t) * ((n : ℤ) + 1 + c) * r * -s * t ≠ 0 := by
        have : (n : ℤ) + 1 + c ≠ 0 := hN.ne'
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hrt) this) hr)
          (neg_ne_zero.mpr hs)) ht
      have h := family (-(r + t)) ((n : ℤ) + 1 + c) r (-s) t (by ring) hP hK
      convert h using 2
      have hrq : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      have hsq : (s : ℝ) ≠ 0 := by exact_mod_cast hs
      have htq : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      have hrtq : (r : ℝ) + t ≠ 0 := by exact_mod_cast hrt
      have hNq : (n : ℝ) + 1 + c ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) + 1 + c := by exact_mod_cast hN
        exact this.ne'
      push_cast
      field_simp
      ring
    · intro n
      have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
      have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht
      have hrtq : (r : ℚ) + t ≠ 0 := by exact_mod_cast hrt
      have hNq : (0 : ℚ) < (n : ℚ) + 1 + c := by
        have : (0 : ℤ) < (n : ℤ) + 1 + c := by positivity
        exact_mod_cast this
      intro h
      have : t / (((n : ℚ) + 1 + c) * r * (r + t)) = 0 := by linarith
      rw [div_eq_zero_iff] at this
      rcases this with h1 | h1
      · exact htq h1
      · exact mul_ne_zero (mul_ne_zero hNq.ne' hrq) hrtq h1
    · have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1 + c) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ => ((t : ℝ) / (r * (r + t))) / ((n : ℝ) + 1 + c)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds h1
      have h3 := (tendsto_const_nhds (x := ((r : ℝ) + t) / (r * s * t))).sub h2
      rw [sub_zero] at h3
      refine h3.congr (fun n => ?_)
      have hrq : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      have hrtq : (r : ℝ) + t ≠ 0 := by exact_mod_cast hrt
      have hNq : (n : ℝ) + 1 + c ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) + 1 + c := by
          have : (0 : ℤ) < (n : ℤ) + 1 + c := by positivity
          exact_mod_cast this
        exact this.ne'
      push_cast
      field_simp

end OMA.KimKoberda

open OMA.KimKoberda in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_10422.main := kk_main
