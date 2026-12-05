import OMAStatements.S_mo_312462

namespace OMA.P312462

theorem step (a b1 b2 b3 b4 : ℂ) (M : ℝ) (ha : Complex.normSq a = M)
    (h1 : Complex.normSq b1 ≤ M) (h2 : Complex.normSq b2 ≤ M) (h3 : Complex.normSq b3 ≤ M)
    (h4 : Complex.normSq b4 ≤ M) (h : 4 * a + b1 + b2 + b3 + b4 = 0) : b2 = -a := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  rw [Complex.normSq_apply] at ha h1 h2 h3 h4
  have e : ((b1.re + a.re) ^ 2 + (b1.im + a.im) ^ 2) + ((b2.re + a.re) ^ 2 + (b2.im + a.im) ^ 2)
      + ((b3.re + a.re) ^ 2 + (b3.im + a.im) ^ 2) + ((b4.re + a.re) ^ 2 + (b4.im + a.im) ^ 2)
      = (b1.re * b1.re + b1.im * b1.im) + (b2.re * b2.re + b2.im * b2.im)
        + (b3.re * b3.re + b3.im * b3.im) + (b4.re * b4.re + b4.im * b4.im)
        - 4 * (a.re * a.re + a.im * a.im) := by
    linear_combination (2 * a.re) * hre + (2 * a.im) * him
  have q1 : 0 ≤ (b1.re + a.re) ^ 2 + (b1.im + a.im) ^ 2 := by positivity
  have q3 : 0 ≤ (b3.re + a.re) ^ 2 + (b3.im + a.im) ^ 2 := by positivity
  have q4 : 0 ≤ (b4.re + a.re) ^ 2 + (b4.im + a.im) ^ 2 := by positivity
  have r1 : 0 ≤ (b2.re + a.re) ^ 2 := by positivity
  have r2 : 0 ≤ (b2.im + a.im) ^ 2 := by positivity
  have s1 : (b2.re + a.re) ^ 2 = 0 := by linarith
  have s2 : (b2.im + a.im) ^ 2 = 0 := by linarith
  have t1 : b2.re + a.re = 0 := by simpa using s1
  have t2 : b2.im + a.im = 0 := by simpa using s2
  apply Complex.ext
  · simp; linarith
  · simp; linarith

theorem core {G : Type} [Group G] (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (x y : G) (f : G → ℂ) (hfin : (Function.support f).Finite)
    (h : ∀ g, 4 * f g + f (g * x⁻¹) + f (g * x) + f (g * y⁻¹) + f (g * y) = 0) :
    ∀ g, f g = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨g1, hg1⟩ := hne
  have hmem : g1 ∈ hfin.toFinset := by simpa using hg1
  obtain ⟨g0, hg0, hmax⟩ :=
    Finset.exists_max_image hfin.toFinset (fun g => Complex.normSq (f g)) ⟨g1, hmem⟩
  have hbound : ∀ g, Complex.normSq (f g) ≤ Complex.normSq (f g0) := by
    intro g
    by_cases hg : f g = 0
    · rw [hg, map_zero]; exact Complex.normSq_nonneg _
    · exact hmax g (by simpa using hg)
  have hf0 : f g0 ≠ 0 := by simpa using hg0
  have key : ∀ g, Complex.normSq (f g) = Complex.normSq (f g0) → f (g * x) = - f g := by
    intro g hg
    exact step (f g) _ _ _ _ _ hg (hbound _) (hbound _) (hbound _) (hbound _) (h g)
  have orbit : ∀ n : ℕ, f (g0 * x ^ n) = (-1) ^ n * f g0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : Complex.normSq (f (g0 * x ^ n)) = Complex.normSq (f g0) := by
        rw [ih, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow, one_mul]
      rw [pow_succ, ← mul_assoc, key _ hn, ih]; ring
  by_cases hx : x = 1
  · have := orbit 1
    rw [hx, pow_one, mul_one] at this
    apply hf0
    linear_combination this / 2
  · have hinj : Function.Injective (fun n : ℕ => g0 * x ^ n) := by
      have hfo : ¬ IsOfFinOrder x := by
        rw [isOfFinOrder_iff_pow_eq_one]
        rintro ⟨n, hn, hpow⟩
        exact hx (htf x n hn hpow)
      have := injective_pow_iff_not_isOfFinOrder.2 hfo
      intro m n hmn
      exact this (mul_left_cancel hmn)
    have hinf : (Function.support f).Infinite := by
      apply Set.infinite_of_injective_forall_mem hinj
      intro n
      simp only [Function.mem_support, orbit n]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hf0
    exact hinf hfin

end OMA.P312462

theorem OMA.solution : type_of% @OMA.S_mo_312462.main := by
  intro G _ htf x y
  dsimp only
  intro s hs
  rcases hs with hs | hs
  · have hc : ∀ g, 4 * s.coeff g + s.coeff (g * x⁻¹) + s.coeff (g * x) + s.coeff (g * y⁻¹)
        + s.coeff (g * y) = 0 := by
      intro g
      have := congrArg (fun t : MonoidAlgebra ℂ G => t.coeff g) hs
      have h4 : (4 : MonoidAlgebra ℂ G) = MonoidAlgebra.single 1 4 := rfl
      simp only [h4, mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one, inv_inv,
        MonoidAlgebra.coeff_zero, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
        Pi.zero_apply] at this
      linear_combination this
    have hz := OMA.P312462.core htf x y (fun g => s.coeff g) (s.coeff.support.finite_toSet.subset (by intro g hg; simpa using hg)) hc
    ext g
    simp [hz g]
  · have hc : ∀ g, 4 * s.coeff g⁻¹ + s.coeff (g * x⁻¹)⁻¹ + s.coeff (g * x)⁻¹
        + s.coeff (g * y⁻¹)⁻¹ + s.coeff (g * y)⁻¹ = 0 := by
      intro g
      have := congrArg (fun t : MonoidAlgebra ℂ G => t.coeff g⁻¹) hs
      have h4 : (4 : MonoidAlgebra ℂ G) = MonoidAlgebra.single 1 4 := rfl
      simp only [h4, add_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul, inv_inv,
        MonoidAlgebra.coeff_zero, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
        Pi.zero_apply, mul_inv_rev] at this
      simp only [mul_inv_rev, inv_inv]
      linear_combination this
    have hfin : (Function.support (fun g => s.coeff g⁻¹)).Finite := by
      apply ((s.coeff.support.finite_toSet).preimage inv_injective.injOn).subset
      intro g hg
      simpa using hg
    have hz := OMA.P312462.core htf x y (fun g => s.coeff g⁻¹) hfin hc
    ext g
    simpa using hz g⁻¹
