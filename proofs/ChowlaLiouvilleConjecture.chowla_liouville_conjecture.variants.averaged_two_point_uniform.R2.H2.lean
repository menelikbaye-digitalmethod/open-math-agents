import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2

-- Step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2.H2: hypothesis H2 of reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2
-- Credit: @sonyafarmer54-art
-- H2 := a deterministic Fourier-energy inequality for a block of shifts
--
-- Proof. Let c h be the sign of the h-th shift correlation and K x = sum_{h < m} c h * g (b + x + h + 1),
-- so the left side is sum_{x < N} f (x + 1) * K x. Moving the window of x by y < m changes this sum by
-- at most 2 y m; averaging over y < m costs at most m ^ 2. By Cauchy-Schwarz the averaged sum is at most
-- (1 / m) * sqrt (m N) * sqrt (sum_{x, y} K (x + y) ^ 2). For fixed x the numbers K (x + y), y < m, are
-- coefficients of the product of the polynomial with coefficients g (b + x + r + 1), r < 2 m, and the
-- polynomial with the reversed signs; the product has degree below 3 m. Parseval at the 3 m-th roots
-- of unity bounds 3 m * sum_y K (x + y) ^ 2 by the sum over k < 3 m of the product of the two squared
-- moduli at frequency k / (3 m). Summing over x, the hypothesis at each of these frequencies and
-- Parseval for the sign polynomial give sum_{x, y} K (x + y) ^ 2 <= e m ^ 3 N.

/-- Orthogonality of the powers of a primitive root of unity of norm one. -/
theorem OMA.orth (L : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) (hn : ‖ζ‖ = 1) (n n' : ℕ)
    (h1 : n < L) (h2 : n' < L) :
    ∑ k ∈ Finset.range L, (ζ ^ n * (starRingEnd ℂ) ζ ^ n') ^ k =
      if n = n' then (L : ℂ) else 0 := by
  have hconj : ζ * (starRingEnd ℂ) ζ = 1 := by
    rw [Complex.mul_conj', hn]
    norm_num
  have hcL : (starRingEnd ℂ) ζ ^ L = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  by_cases hnn : n = n'
  · subst hnn
    rw [if_pos rfl, ← mul_pow, hconj, one_pow]
    simp
  · rw [if_neg hnn]
    have hwL : (ζ ^ n * (starRingEnd ℂ) ζ ^ n') ^ L = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n L, mul_comm n' L, pow_mul, pow_mul,
        hζ.pow_eq_one, hcL, one_pow, one_pow, mul_one]
    have hw1 : ζ ^ n * (starRingEnd ℂ) ζ ^ n' ≠ 1 := by
      rcases Nat.lt_or_gt_of_ne hnn with h | h
      · have e : ζ ^ n * (starRingEnd ℂ) ζ ^ n' = (starRingEnd ℂ) (ζ ^ (n' - n)) := by
          have hs : n' = n + (n' - n) := by omega
          rw [map_pow]
          conv_lhs => rw [hs, pow_add, ← mul_assoc, ← mul_pow, hconj, one_pow, one_mul]
        rw [e]
        intro h1'
        have h2' : ζ ^ (n' - n) = 1 := by
          have h3 := congrArg (starRingEnd ℂ) h1'
          simpa using h3
        exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) h2'
      · have e : ζ ^ n * (starRingEnd ℂ) ζ ^ n' = ζ ^ (n - n') := by
          have hs : n = (n - n') + n' := by omega
          conv_lhs => rw [hs, pow_add, mul_assoc, ← mul_pow, hconj, one_pow, mul_one]
        rw [e]
        exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hg := geom_sum_mul (ζ ^ n * (starRingEnd ℂ) ζ ^ n') L
    rw [hwL, sub_self] at hg
    rcases mul_eq_zero.mp hg with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hw1

/-- Parseval for a finite sequence, sampled at the powers of a primitive root of unity. -/
theorem OMA.parseval (L : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) (hn : ‖ζ‖ = 1) (a : ℕ → ℂ) :
    ∑ k ∈ Finset.range L, ‖∑ n ∈ Finset.range L, a n * (ζ ^ k) ^ n‖ ^ 2 =
      (L : ℝ) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := by
  have key : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * (starRingEnd ℂ) z :=
    fun z => (Complex.mul_conj' z).symm
  have expand : ∀ k : ℕ, (∑ n ∈ Finset.range L, a n * (ζ ^ k) ^ n) *
        (starRingEnd ℂ) (∑ n ∈ Finset.range L, a n * (ζ ^ k) ^ n) =
      ∑ n ∈ Finset.range L, ∑ n' ∈ Finset.range L,
        (a n * (starRingEnd ℂ) (a n')) * (ζ ^ n * (starRingEnd ℂ) ζ ^ n') ^ k := by
    intro k
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun n' _ => ?_))
    rw [map_mul, map_pow, map_pow]
    ring
  have inner : ∀ n ∈ Finset.range L, (∑ k ∈ Finset.range L, ∑ n' ∈ Finset.range L,
        (a n * (starRingEnd ℂ) (a n')) * (ζ ^ n * (starRingEnd ℂ) ζ ^ n') ^ k) =
      (L : ℂ) * (a n * (starRingEnd ℂ) (a n)) := by
    intro n hn'
    rw [Finset.sum_comm]
    have hin : ∀ n' ∈ Finset.range L, (∑ k ∈ Finset.range L,
        (a n * (starRingEnd ℂ) (a n')) * (ζ ^ n * (starRingEnd ℂ) ζ ^ n') ^ k) =
        if n = n' then (L : ℂ) * (a n * (starRingEnd ℂ) (a n')) else 0 := by
      intro n' hn''
      rw [← Finset.mul_sum,
        OMA.orth L ζ hζ hn n n' (Finset.mem_range.mp hn') (Finset.mem_range.mp hn'')]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hin,
      Finset.sum_ite_eq (Finset.range L) n (fun n' => (L : ℂ) * (a n * (starRingEnd ℂ) (a n'))),
      if_pos hn']
  apply Complex.ofReal_injective
  push_cast
  simp only [key, expand]
  rw [Finset.sum_comm, Finset.sum_congr rfl inner, Finset.mul_sum]

/-- Parseval for a polynomial of degree below `L`. -/
theorem OMA.parsevalPoly (L : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) (hn : ‖ζ‖ = 1)
    (P : Polynomial ℂ) (hP : P.natDegree < L) :
    ∑ k ∈ Finset.range L, ‖P.eval (ζ ^ k)‖ ^ 2 =
      (L : ℝ) * ∑ n ∈ Finset.range L, ‖P.coeff n‖ ^ 2 := by
  rw [← OMA.parseval L ζ hζ hn (fun n => P.coeff n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.eval_eq_sum_range' hP]

/-- The polynomial with the first `p` values of `u` as coefficients. -/
noncomputable def OMA.poly (u : ℕ → ℂ) (p : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range p, Polynomial.monomial r (u r)

theorem OMA.poly_coeff (u : ℕ → ℂ) (p n : ℕ) :
    (OMA.poly u p).coeff n = if n < p then u n else 0 := by
  unfold OMA.poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

theorem OMA.poly_eval (u : ℕ → ℂ) (p : ℕ) (z : ℂ) :
    (OMA.poly u p).eval z = ∑ r ∈ Finset.range p, u r * z ^ r := by
  unfold OMA.poly
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

theorem OMA.poly_natDegree (u : ℕ → ℂ) (p : ℕ) : (OMA.poly u p).natDegree ≤ p - 1 := by
  unfold OMA.poly
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range p) _ (fun r hr => ?_)
  have hr' := Finset.mem_range.mp hr
  exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)

/-- Squared modulus of the trigonometric sum with the first `p` real coefficients of `w`. -/
noncomputable def OMA.trig (w : ℕ → ℝ) (p : ℕ) (z : ℂ) : ℝ :=
  ‖∑ r ∈ Finset.range p, (w r : ℂ) * z ^ r‖ ^ 2

theorem OMA.trig_nonneg (w : ℕ → ℝ) (p : ℕ) (z : ℂ) : 0 ≤ OMA.trig w p z := by
  unfold OMA.trig
  positivity

/-- A coefficient of the product of a polynomial of degree below `m` and one of degree below `2 m`. -/
theorem OMA.coeff_prod (u v : ℕ → ℂ) (m y : ℕ) (hm : 0 < m) (hy : y < m) :
    (OMA.poly v m * OMA.poly u (2 * m)).coeff ((m - 1) + y) =
      ∑ j ∈ Finset.range m, v j * u ((m - 1) + y - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  show ∑ k ∈ Finset.range (m - 1 + y).succ,
    (OMA.poly v m).coeff k * (OMA.poly u (2 * m)).coeff (m - 1 + y - k) = _
  have e : (m - 1 + y).succ = m + y := by omega
  rw [e, Finset.sum_range_add]
  have z2 : ∑ x ∈ Finset.range y, (OMA.poly v m).coeff (m + x) *
      (OMA.poly u (2 * m)).coeff (m - 1 + y - (m + x)) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [OMA.poly_coeff, if_neg (by omega), zero_mul]
  rw [z2, add_zero]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [OMA.poly_coeff, OMA.poly_coeff, if_pos hj', if_pos (by omega)]

theorem OMA.coeffEnergy (L m : ℕ) (hL : (m - 1) + m ≤ L) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ y ∈ Finset.range m, F ((m - 1) + y) ≤ ∑ n ∈ Finset.range L, F n := by
  have hsplit := Finset.sum_range_add F (m - 1) m
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL) (f := F)
    (fun n _ _ => hF n)
  have h0 : 0 ≤ ∑ n ∈ Finset.range (m - 1), F n := Finset.sum_nonneg (fun n _ => hF n)
  linarith

/-- Energy of a window of convolution values, bounded through Parseval for the product. -/
theorem OMA.window (L m : ℕ) (hm : 0 < m) (hL : L = 3 * m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L)
    (hn : ‖ζ‖ = 1) (u v : ℕ → ℝ) :
    (L : ℝ) * ∑ y ∈ Finset.range m, (∑ j ∈ Finset.range m, v j * u ((m - 1) + y - j)) ^ 2 ≤
      ∑ k ∈ Finset.range L, OMA.trig v m (ζ ^ k) * OMA.trig u (2 * m) (ζ ^ k) := by
  obtain ⟨P, hPdef⟩ : ∃ P : Polynomial ℂ,
      P = OMA.poly (fun j => (v j : ℂ)) m * OMA.poly (fun r => (u r : ℂ)) (2 * m) := ⟨_, rfl⟩
  have hP : P.natDegree < L := by
    have h1 := OMA.poly_natDegree (fun j => (v j : ℂ)) m
    have h2 := OMA.poly_natDegree (fun r => (u r : ℂ)) (2 * m)
    have h3 : P.natDegree ≤ (OMA.poly (fun j => (v j : ℂ)) m).natDegree +
        (OMA.poly (fun r => (u r : ℂ)) (2 * m)).natDegree := by
      rw [hPdef]
      exact Polynomial.natDegree_mul_le
    omega
  have hpar := OMA.parsevalPoly L ζ hζ hn P hP
  have hev : ∀ k ∈ Finset.range L,
      OMA.trig v m (ζ ^ k) * OMA.trig u (2 * m) (ζ ^ k) = ‖P.eval (ζ ^ k)‖ ^ 2 := by
    intro k _
    unfold OMA.trig
    rw [hPdef, Polynomial.eval_mul, OMA.poly_eval, OMA.poly_eval, norm_mul, mul_pow]
  have hc : ∀ y ∈ Finset.range m, (∑ j ∈ Finset.range m, v j * u ((m - 1) + y - j)) ^ 2 =
      ‖P.coeff ((m - 1) + y)‖ ^ 2 := by
    intro y hy
    have hcf : P.coeff ((m - 1) + y) =
        ((∑ j ∈ Finset.range m, v j * u ((m - 1) + y - j) : ℝ) : ℂ) := by
      rw [hPdef, OMA.coeff_prod _ _ m y hm (Finset.mem_range.mp hy)]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hcf, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hen := OMA.coeffEnergy L m (by omega) (fun n => ‖P.coeff n‖ ^ 2) (fun n => by positivity)
  rw [Finset.sum_congr rfl hev, hpar, Finset.sum_congr rfl hc]
  exact mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg L)

/-- Total energy of a trigonometric sum with `m` coefficients of modulus at most one. -/
theorem OMA.energyB (L m : ℕ) (hm : 0 < m) (hL : L = 3 * m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L)
    (hn : ‖ζ‖ = 1) (v : ℕ → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    ∑ k ∈ Finset.range L, OMA.trig v m (ζ ^ k) ≤ (L : ℝ) * (m : ℝ) := by
  have hP : (OMA.poly (fun j => (v j : ℂ)) m).natDegree < L := by
    have h1 := OMA.poly_natDegree (fun j => (v j : ℂ)) m
    omega
  have hpar := OMA.parsevalPoly L ζ hζ hn _ hP
  simp only [OMA.poly_eval] at hpar
  unfold OMA.trig
  rw [hpar]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
  have e : L = m + 2 * m := by omega
  rw [e, Finset.sum_range_add]
  have s1 : ∑ n ∈ Finset.range m, ‖(OMA.poly (fun j => (v j : ℂ)) m).coeff n‖ ^ 2 ≤ (m : ℝ) := by
    calc ∑ n ∈ Finset.range m, ‖(OMA.poly (fun j => (v j : ℂ)) m).coeff n‖ ^ 2
        ≤ ∑ _n ∈ Finset.range m, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun n hn' => ?_)
          rw [OMA.poly_coeff, if_pos (Finset.mem_range.mp hn'), Complex.norm_real,
            Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hv n)
      _ = (m : ℝ) := by simp
  have s2 : ∑ x ∈ Finset.range (2 * m),
      ‖(OMA.poly (fun j => (v j : ℂ)) m).coeff (m + x)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [OMA.poly_coeff, if_neg (by omega)]
    simp
  linarith

/-- Shifting the summation window by `y < m` changes a sum of terms bounded by `M` by at most
`2 y M`; on average over `y < m` the total error is at most `m ^ 2 * M`. -/
theorem OMA.shift (F : ℕ → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M) (N m : ℕ) :
    (m : ℝ) * ∑ x ∈ Finset.range N, F x ≤
      (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, F (y + x)) + (m : ℝ) ^ 2 * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hF 0)
  have one : ∀ y : ℕ, ∑ x ∈ Finset.range N, F x ≤
      (∑ x ∈ Finset.range N, F (y + x)) + 2 * (y : ℝ) * M := by
    intro y
    have e1 := Finset.sum_range_add F y N
    have e2 := Finset.sum_range_add F N y
    rw [Nat.add_comm N y] at e2
    have b1 : ∑ x ∈ Finset.range y, F x ≤ (y : ℝ) * M := by
      calc ∑ x ∈ Finset.range y, F x ≤ ∑ _x ∈ Finset.range y, M :=
            Finset.sum_le_sum (fun x _ => (abs_le.mp (hF x)).2)
        _ = (y : ℝ) * M := by simp
    have b2 : -((y : ℝ) * M) ≤ ∑ x ∈ Finset.range y, F (N + x) := by
      calc -((y : ℝ) * M) = ∑ _x ∈ Finset.range y, (-M) := by simp
        _ ≤ ∑ x ∈ Finset.range y, F (N + x) :=
            Finset.sum_le_sum (fun x _ => (abs_le.mp (hF (N + x))).1)
    linarith
  have gauss : ∀ n : ℕ, ∑ y ∈ Finset.range n, (2 * (y : ℝ) * M) ≤ (n : ℝ) ^ 2 * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih, hM, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hM]
  have tot := Finset.sum_le_sum (fun y (_ : y ∈ Finset.range m) => one y)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at tot
  linarith [gauss m]

/-- Cauchy-Schwarz for a double sum against coefficients of modulus at most one. -/
theorem OMA.cs (a K : ℕ → ℕ → ℝ) (ha : ∀ y x, |a y x| ≤ 1) (m N : ℕ) (Q : ℝ)
    (hQ : ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, K y x ^ 2 ≤ Q) :
    (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, a y x * K y x) ^ 2 ≤
      (m : ℝ) * (N : ℝ) * Q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m ×ˢ Finset.range N)
    (fun p : ℕ × ℕ => a p.1 p.2) (fun p : ℕ × ℕ => K p.1 p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
  have ha2 : ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, a y x ^ 2 ≤ (m : ℝ) * (N : ℝ) := by
    calc ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, a y x ^ 2
        ≤ ∑ _y ∈ Finset.range m, ∑ _x ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun x _ => by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (ha y x)))
      _ = (m : ℝ) * (N : ℝ) := by simp
  have hQ0 : 0 ≤ ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, K y x ^ 2 :=
    Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun x _ => sq_nonneg _))
  calc (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, a y x * K y x) ^ 2
      ≤ (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, a y x ^ 2) *
          ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, K y x ^ 2 := h
    _ ≤ (m : ℝ) * (N : ℝ) * Q := mul_le_mul ha2 hQ hQ0 (by positivity)

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2.H2 := by
  intro f g hf hg N m b e hm hmN he hyp
  have hL0 : 3 * m ≠ 0 := by omega
  -- a primitive root of unity of order 3 m, and the frequencies k / (3 m)
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ,
      ζ = Complex.exp (2 * Real.pi * Complex.I / ((3 * m : ℕ) : ℂ)) := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ (3 * m) := by
    rw [hζdef]
    exact Complex.isPrimitiveRoot_exp (3 * m) hL0
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hL0
  have hexp : ∀ k r : ℕ, Complex.exp
      (((2 * Real.pi * ((k : ℝ) / ((3 * m : ℕ) : ℝ)) * (r : ℝ) : ℝ) : ℂ) * Complex.I) =
        (ζ ^ k) ^ r := by
    intro k r
    rw [hζdef, ← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  have hk : ∀ k : ℕ, ∑ x ∈ Finset.range N,
      OMA.trig (fun r => g (b + x + r + 1)) (2 * m) (ζ ^ k) ≤ e * (m : ℝ) ^ 2 * (N : ℝ) := by
    intro k
    have h := hyp ((k : ℝ) / ((3 * m : ℕ) : ℝ))
    simp only [hexp] at h
    unfold OMA.trig
    exact h
  -- signs of the shift correlations
  obtain ⟨c, hcabs, hcC⟩ : ∃ c : ℕ → ℝ, (∀ h, |c h| ≤ 1) ∧
      ∀ h, |∑ x ∈ Finset.range N, f (x + 1) * g (b + x + h + 1)| =
        c h * ∑ x ∈ Finset.range N, f (x + 1) * g (b + x + h + 1) := by
    refine ⟨fun h => if 0 ≤ ∑ x ∈ Finset.range N, f (x + 1) * g (b + x + h + 1) then 1 else -1,
      fun h => ?_, fun h => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [abs_of_neg (not_le.mp h0)]
        ring
  -- the signed block sums
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ → ℝ,
      ∀ x, K x = ∑ h ∈ Finset.range m, c h * g (b + x + h + 1) :=
    ⟨fun x => ∑ h ∈ Finset.range m, c h * g (b + x + h + 1), fun x => rfl⟩
  have hKabs : ∀ x, |K x| ≤ (m : ℝ) := by
    intro x
    rw [hKdef]
    calc |∑ h ∈ Finset.range m, c h * g (b + x + h + 1)|
        ≤ ∑ h ∈ Finset.range m, |c h * g (b + x + h + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum (fun h _ => by
          rw [abs_mul]
          exact mul_le_one₀ (hcabs h) (abs_nonneg _) (hg _))
      _ = (m : ℝ) := by simp
  have hFabs : ∀ x, |f (x + 1) * K x| ≤ (m : ℝ) := by
    intro x
    rw [abs_mul]
    calc |f (x + 1)| * |K x| ≤ 1 * (m : ℝ) :=
          mul_le_mul (hf _) (hKabs x) (abs_nonneg _) zero_le_one
      _ = (m : ℝ) := one_mul _
  -- the energy of the block sums, through Parseval
  have hQ : ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, (K (y + x)) ^ 2 ≤
      e * (m : ℝ) ^ 3 * (N : ℝ) := by
    rw [Finset.sum_comm]
    have hwin : ∀ x ∈ Finset.range N,
        ((3 * m : ℕ) : ℝ) * ∑ y ∈ Finset.range m, (K (y + x)) ^ 2 ≤
        ∑ k ∈ Finset.range (3 * m), OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k) *
          OMA.trig (fun r => g (b + x + r + 1)) (2 * m) (ζ ^ k) := by
      intro x _
      have hw := OMA.window (3 * m) m hm rfl ζ hζ hζn (fun r => g (b + x + r + 1))
        (fun j => c (m - 1 - j))
      have hK : ∀ y ∈ Finset.range m, (K (y + x)) ^ 2 =
          (∑ j ∈ Finset.range m, c (m - 1 - j) * g (b + x + (m - 1 + y - j) + 1)) ^ 2 := by
        intro y hy
        congr 1
        rw [hKdef, ← Finset.sum_range_reflect (fun h => c h * g (b + (y + x) + h + 1)) m]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' := Finset.mem_range.mp hj
        have hy' := Finset.mem_range.mp hy
        have e' : b + (y + x) + (m - 1 - j) + 1 = b + x + (m - 1 + y - j) + 1 := by omega
        rw [e']
      rw [Finset.sum_congr rfl hK]
      exact hw
    have hkk : ∀ k ∈ Finset.range (3 * m), (∑ x ∈ Finset.range N,
        OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k) *
          OMA.trig (fun r => g (b + x + r + 1)) (2 * m) (ζ ^ k)) ≤
        OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k) * (e * (m : ℝ) ^ 2 * (N : ℝ)) := by
      intro k _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hk k) (OMA.trig_nonneg _ _ _)
    have hB := OMA.energyB (3 * m) m hm rfl ζ hζ hζn (fun j => c (m - 1 - j))
      (fun j => hcabs _)
    have hE : 0 ≤ e * (m : ℝ) ^ 2 * (N : ℝ) := by positivity
    have h3 : ((3 * m : ℕ) : ℝ) * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range m, (K (y + x)) ^ 2 ≤
        ((3 * m : ℕ) : ℝ) * (e * (m : ℝ) ^ 3 * (N : ℝ)) := by
      calc ((3 * m : ℕ) : ℝ) * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range m, (K (y + x)) ^ 2
          = ∑ x ∈ Finset.range N,
              ((3 * m : ℕ) : ℝ) * ∑ y ∈ Finset.range m, (K (y + x)) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ Finset.range N, ∑ k ∈ Finset.range (3 * m),
              OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k) *
                OMA.trig (fun r => g (b + x + r + 1)) (2 * m) (ζ ^ k) := Finset.sum_le_sum hwin
        _ = ∑ k ∈ Finset.range (3 * m), ∑ x ∈ Finset.range N,
              OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k) *
                OMA.trig (fun r => g (b + x + r + 1)) (2 * m) (ζ ^ k) := Finset.sum_comm
        _ ≤ ∑ k ∈ Finset.range (3 * m),
              OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k) * (e * (m : ℝ) ^ 2 * (N : ℝ)) :=
            Finset.sum_le_sum hkk
        _ = (∑ k ∈ Finset.range (3 * m), OMA.trig (fun j => c (m - 1 - j)) m (ζ ^ k)) *
              (e * (m : ℝ) ^ 2 * (N : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((3 * m : ℕ) : ℝ) * (m : ℝ) * (e * (m : ℝ) ^ 2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hB hE
        _ = ((3 * m : ℕ) : ℝ) * (e * (m : ℝ) ^ 3 * (N : ℝ)) := by ring
    have hLpos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * m)
    exact le_of_mul_le_mul_left h3 hLpos
  -- average over the shift of the window, then Cauchy-Schwarz
  have hshift := OMA.shift (fun x => f (x + 1) * K x) (m : ℝ) hFabs N m
  have hcs := OMA.cs (fun y x => f (y + x + 1)) (fun y x => K (y + x)) (fun y x => hf _) m N _ hQ
  have hroot : (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, f (y + x + 1) * K (y + x)) ≤
      Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, f (y + x + 1) * K (y + x)) ^ 2
        ≤ (m : ℝ) * (N : ℝ) * (e * (m : ℝ) ^ 3 * (N : ℝ)) := hcs
      _ = (Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt he]
          ring
  have hLHS : ∑ h ∈ Finset.range m, |∑ x ∈ Finset.range N, f (x + 1) * g (b + x + h + 1)| =
      ∑ x ∈ Finset.range N, f (x + 1) * K x := by
    calc ∑ h ∈ Finset.range m, |∑ x ∈ Finset.range N, f (x + 1) * g (b + x + h + 1)|
        = ∑ h ∈ Finset.range m, ∑ x ∈ Finset.range N,
            c h * (f (x + 1) * g (b + x + h + 1)) := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [← Finset.mul_sum]
          exact hcC h
      _ = ∑ x ∈ Finset.range N, ∑ h ∈ Finset.range m,
            c h * (f (x + 1) * g (b + x + h + 1)) := Finset.sum_comm
      _ = ∑ x ∈ Finset.range N, f (x + 1) * K x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hKdef, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun h _ => by ring)
  rw [hLHS]
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfin : (m : ℝ) * ∑ x ∈ Finset.range N, f (x + 1) * K x ≤
      (m : ℝ) * (Real.sqrt e * (m : ℝ) * (N : ℝ) + (m : ℝ) ^ 2) := by
    calc (m : ℝ) * ∑ x ∈ Finset.range N, f (x + 1) * K x
        ≤ (∑ y ∈ Finset.range m, ∑ x ∈ Finset.range N, f (y + x + 1) * K (y + x)) +
            (m : ℝ) ^ 2 * (m : ℝ) := hshift
      _ ≤ Real.sqrt e * (m : ℝ) ^ 2 * (N : ℝ) + (m : ℝ) ^ 2 * (m : ℝ) := by linarith [hroot]
      _ = (m : ℝ) * (Real.sqrt e * (m : ℝ) * (N : ℝ) + (m : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left hfin hmpos
