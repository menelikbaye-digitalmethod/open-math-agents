import OMAStatements.S_mo_63936
import Mathlib

open OMA.S_mo_63936

/-! The answer's map `F(x,y) = (x³ - x - 2xy², x² + (3x² - 1)y²)` is a counterexample. It
factors as `G(x, y²)` with `G(x,t) = (x³ - x - 2xt, x² + (3x² - 1)t)`, and `G(a) - G(b)` is a
matrix `M(a,b)` times `a - b` whose determinant is positive near the diagonal for `t ≥ 0`,
so `F` is locally at most 2-to-1. It is proper by an explicit bound, and the value `(0, 113)`
has the four preimages `(±3, ±2)`. -/

/-- If both coordinates of `F(x,y)` are at most `R` in absolute value, then `x` and `y` are
bounded in terms of `R`. -/
theorem mo63936_bound (x y R : ℝ) (hR : 0 ≤ R) (hf : |x ^ 3 - x - 2 * x * y ^ 2| ≤ R)
    (hg : |x ^ 2 + (3 * x ^ 2 - 1) * y ^ 2| ≤ R) : y ^ 2 ≤ 2 * R + 2 ∧ x ^ 2 ≤ 3 * R + 2 := by
  obtain ⟨hg1, hg2⟩ := abs_le.mp hg
  have hf2 : (x ^ 3 - x - 2 * x * y ^ 2) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf 2
  set t := y ^ 2 with ht
  have t0 : 0 ≤ t := sq_nonneg y
  have e : x ^ 2 * (1 + 3 * t) = x ^ 2 + (3 * x ^ 2 - 1) * y ^ 2 + t := by rw [ht]; ring
  have x0 : 0 ≤ x ^ 2 := sq_nonneg x
  have tb : t ≤ 2 * R + 2 := by
    by_contra hc
    have hc : 2 * R + 2 < t := lt_of_not_ge hc
    have h2 : 1 / 8 ≤ x ^ 2 := by nlinarith
    have h3 : x ^ 2 ≤ 1 := by nlinarith
    have h4 : (x ^ 3 - x - 2 * x * y ^ 2) ^ 2 = x ^ 2 * (1 + 2 * t - x ^ 2) ^ 2 := by rw [ht]; ring
    have h5 : 2 * t ≤ 1 + 2 * t - x ^ 2 := by linarith
    have h6 : (2 * t) ^ 2 ≤ (1 + 2 * t - x ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
    have h7 : 1 / 8 * (2 * t) ^ 2 ≤ x ^ 2 * (1 + 2 * t - x ^ 2) ^ 2 :=
      mul_le_mul h2 h6 (sq_nonneg _) x0
    nlinarith
  refine ⟨tb, ?_⟩
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_63936.main) := by
  intro h
  set F : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 ^ 3 - p.1 - 2 * p.1 * p.2 ^ 2, p.1 ^ 2 + (3 * p.1 ^ 2 - 1) * p.2 ^ 2) with hF
  have hcont : Continuous F := by fun_prop
  have hpoly : IsPolynomialMap F := by
    refine ⟨MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 0 ^ 2 + (3 * MvPolynomial.X 0 ^ 2 - 1) * MvPolynomial.X 1 ^ 2, ?_⟩
    intro x y
    simp [F]
  have hprop : IsProper F := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    apply Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hcont)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨3 * max R 0 + 3, fun p hp => ?_⟩
    have hq := (norm_prod_le_iff.mp ((hR _ hp).trans (le_max_left R 0)))
    simp only [F, Real.norm_eq_abs] at hq
    obtain ⟨b1, b2⟩ := mo63936_bound p.1 p.2 (max R 0) (le_max_right R 0) hq.1 hq.2
    rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    have m0 := le_max_right R 0
    constructor
    · nlinarith [sq_abs p.1, sq_nonneg (|p.1| - 1 / 2)]
    · nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1 / 2)]
  have hloc : LocallyAtMost 2 F := by
    intro p
    let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w =>
      (w.1.1 ^ 2 + w.1.1 * w.2.1 + w.2.1 ^ 2 - 1 - 2 * w.1.2 ^ 2) * (3 * w.2.1 ^ 2 - 1) +
        2 * w.2.1 * ((w.1.1 + w.2.1) * (1 + 3 * w.1.2 ^ 2))
    have hD : Continuous D := by fun_prop
    have hpos : 0 < D (p, p) := by
      simp only [D]
      nlinarith [sq_nonneg p.2, sq_nonneg (p.1 ^ 2 - 1 / 9), sq_nonneg p.1,
        mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]
    have hev : ∀ᶠ w in nhds (p, p), 0 < D w :=
      continuousAt_const.eventually_lt hD.continuousAt hpos
    rw [nhds_prod_eq] at hev
    obtain ⟨U, hU, hUU⟩ := Filter.eventually_prod_self_iff'.mp hev
    refine ⟨U, hU, fun q => ?_⟩
    rcases (U ∩ F ⁻¹' {q}).eq_empty_or_nonempty with he | ⟨u, huU, huq⟩
    · simp [he]
    · have hsub : U ∩ F ⁻¹' {q} ⊆ {u, (u.1, -u.2)} := by
        rintro v ⟨hvU, hvq⟩
        have hd := hUU u huU v hvU
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at huq hvq
        have hfv := hvq.trans huq.symm
        simp only [F, Prod.mk.injEq] at hfv
        obtain ⟨e1, e2⟩ := hfv
        simp only [D] at hd
        have h1 : ((u.1 ^ 2 + u.1 * v.1 + v.1 ^ 2 - 1 - 2 * u.2 ^ 2) * (3 * v.1 ^ 2 - 1) +
            2 * v.1 * ((u.1 + v.1) * (1 + 3 * u.2 ^ 2))) * (u.1 - v.1) = 0 := by
          linear_combination (-(3 * v.1 ^ 2 - 1)) * e1 + (-2 * v.1) * e2
        have h2 : ((u.1 ^ 2 + u.1 * v.1 + v.1 ^ 2 - 1 - 2 * u.2 ^ 2) * (3 * v.1 ^ 2 - 1) +
            2 * v.1 * ((u.1 + v.1) * (1 + 3 * u.2 ^ 2))) * (u.2 ^ 2 - v.2 ^ 2) = 0 := by
          linear_combination (-(u.1 ^ 2 + u.1 * v.1 + v.1 ^ 2 - 1 - 2 * u.2 ^ 2)) * e2 +
            ((u.1 + v.1) * (1 + 3 * u.2 ^ 2)) * e1
        have hx : v.1 = u.1 := by
          have := (mul_eq_zero.mp h1).resolve_left hd.ne'; linarith
        have hy : v.2 = u.2 ∨ v.2 = -u.2 := by
          have := (mul_eq_zero.mp h2).resolve_left hd.ne'
          exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
        rcases hy with hy | hy
        · left; exact Prod.ext hx hy
        · right; exact Prod.ext hx hy
      calc (U ∩ F ⁻¹' {q}).encard ≤ ({u, (u.1, -u.2)} : Set (ℝ × ℝ)).encard :=
            Set.encard_le_encard hsub
        _ ≤ ({(u.1, -u.2)} : Set (ℝ × ℝ)).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; rfl
  have h4 := h F hpoly hprop hloc (0, 113)
  have hsub : ({(3, 2), (3, -2), (-3, 2)} : Set (ℝ × ℝ)) ⊆ F ⁻¹' {(0, 113)} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [F, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq] <;> norm_num
  have h3 : ({(3, 2), (3, -2), (-3, 2)} : Set (ℝ × ℝ)).encard = 3 := by
    rw [Set.encard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simp only [ne_eq, Prod.mk.injEq] <;> norm_num
  have := (Set.encard_le_encard hsub).trans h4
  rw [h3] at this
  exact absurd this (by decide)

