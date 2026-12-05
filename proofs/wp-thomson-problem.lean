import OMAStatements.S_wp_thomson_problem

/-!
# Thomson problem for N = 2, 3, 4

Proof of the minimum Coulomb energy of N distinct unit charges on the unit sphere in ℝ³ for
N = 2 (1/2), N = 3 (√3), and N = 4 (3√6/2).

Lower bounds:
* For N = 2, the triangle inequality gives dist(x₀, x₁) ≤ ‖x₀‖ + ‖x₁‖ = 2.
* For N = 3, 4, summing squared pairwise distances yields ∑_{i<j} dist(xᵢ, xⱼ)² = N² - ‖∑ xᵢ‖² ≤ N²,
  combined with the tangent-line lower bound 3/(2d₀) - d²/(2d₀³) ≤ 1/d for d, d₀ > 0.

Upper bounds: explicit antipodal, equilateral triangle, and regular tetrahedron configurations.
-/

namespace OMA.Thomson234

open OMA.S_wp_thomson_problem

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma inv_ge_tangent {d d₀ : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀) :
    3 / (2 * d₀) - d ^ 2 / (2 * d₀ ^ 3) ≤ 1 / d := by
  rw [← sub_nonneg]
  have h : 1 / d - (3 / (2 * d₀) - d ^ 2 / (2 * d₀ ^ 3)) =
      (d - d₀) ^ 2 * (d + 2 * d₀) / (2 * d * d₀ ^ 3) := by
    field_simp
    ring
  rw [h]
  positivity

private lemma sum_lt_dist_sq_le {N : ℕ} (x : Fin N → E3) (hx : ∀ i, ‖x i‖ = 1) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then dist (x i) (x j) ^ 2 else 0) ≤ (N : ℝ) ^ 2 := by
  have hdouble : 2 * (∑ i : Fin N, ∑ j : Fin N, if i < j then dist (x i) (x j) ^ 2 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, dist (x i) (x j) ^ 2 := by
    have hsplit : ∀ i j : Fin N, dist (x i) (x j) ^ 2 =
        (if i < j then dist (x i) (x j) ^ 2 else 0) +
        (if j < i then dist (x j) (x i) ^ 2 else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · rw [if_pos h, if_neg (not_lt_of_gt h), add_zero]
      · rw [dist_self, zero_pow (by norm_num), if_neg (lt_irrefl _), add_zero]
      · rw [if_neg (not_lt_of_gt h), if_pos h, zero_add, dist_comm]
    have hsplit_sum : (∑ i : Fin N, ∑ j : Fin N, dist (x i) (x j) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((if i < j then dist (x i) (x j) ^ 2 else 0) +
           (if j < i then dist (x j) (x i) ^ 2 else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    rw [hsplit_sum]
    simp_rw [Finset.sum_add_distrib]
    have hcomm : (∑ i : Fin N, ∑ j : Fin N, if j < i then dist (x j) (x i) ^ 2 else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then dist (x i) (x j) ^ 2 else 0 :=
      Finset.sum_comm
    linarith
  have hsq : (∑ i : Fin N, ∑ j : Fin N, dist (x i) (x j) ^ 2) =
      2 * (N : ℝ) ^ 2 - 2 * ‖∑ i : Fin N, x i‖ ^ 2 := by
    have hterm : ∀ i j : Fin N, dist (x i) (x j) ^ 2 = 2 - 2 * inner ℝ (x i) (x j) := by
      intro i j
      rw [dist_eq_norm, norm_sub_sq_real, hx i, hx j]
      change (1 : ℝ) ^ 2 - 2 * inner ℝ (x i) (x j) + (1 : ℝ) ^ 2 = 2 - 2 * inner ℝ (x i) (x j)
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hnorm : ‖∑ i : Fin N, x i‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, inner ℝ (x i) (x j) := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (∑ i : Fin N, x i) (∑ j : Fin N, x j) = _
      simp_rw [sum_inner, inner_sum]
    rw [hnorm]
    ring
  have hnonneg : 0 ≤ ‖∑ i : Fin N, x i‖ ^ 2 := sq_nonneg _
  linarith

private lemma energy_lower_bound {N : ℕ} (x : Fin N → E3) (hx : IsConfig x)
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    (3 / (2 * d₀)) * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) -
        (N : ℝ) ^ 2 / (2 * d₀ ^ 3) ≤ energy x := by
  have hpair : ∀ i j : Fin N,
      (if i < j then 3 / (2 * d₀) - dist (x i) (x j) ^ 2 / (2 * d₀ ^ 3) else 0) ≤
        (if i < j then 1 / dist (x i) (x j) else 0) := by
    intro i j
    split_ifs with h
    · exact inv_ge_tangent (dist_pos.mpr (hx.1.ne h.ne)) hd₀
    · exact le_rfl
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then 3 / (2 * d₀) - dist (x i) (x j) ^ 2 / (2 * d₀ ^ 3) else 0) ≤
      energy x := by
    unfold energy
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hrew : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then 3 / (2 * d₀) - dist (x i) (x j) ^ 2 / (2 * d₀ ^ 3) else 0) =
      (3 / (2 * d₀)) * (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) -
        (∑ i : Fin N, ∑ j : Fin N, if i < j then dist (x i) (x j) ^ 2 else 0) /
          (2 * d₀ ^ 3) := by
    have hsplit : ∀ i j : Fin N,
        (if i < j then 3 / (2 * d₀) - dist (x i) (x j) ^ 2 / (2 * d₀ ^ 3) else 0) =
          (3 / (2 * d₀)) * (if i < j then (1 : ℝ) else 0) -
            (if i < j then dist (x i) (x j) ^ 2 else 0) / (2 * d₀ ^ 3) := by
      intro i j
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hle := sum_lt_dist_sq_le x hx.2
  have hden : 0 < 2 * d₀ ^ 3 := by positivity
  have hdiv : (∑ i : Fin N, ∑ j : Fin N, if i < j then dist (x i) (x j) ^ 2 else 0) /
      (2 * d₀ ^ 3) ≤ (N : ℝ) ^ 2 / (2 * d₀ ^ 3) :=
    div_le_div_of_nonneg_right hle hden.le
  linarith

private lemma isConfig_of_pairwise_dist {N : ℕ} (x : Fin N → E3)
    (hnorm : ∀ i, ‖x i‖ = 1) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ i j, i < j → dist (x i) (x j) = d) : IsConfig x := by
  refine ⟨fun i j hij => ?_, hnorm⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hdist i j h
    rw [hij, dist_self] at h1
    linarith
  · have h1 := hdist j i h
    rw [hij, dist_self] at h1
    linarith

private lemma norm_toLp_eq_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : E3)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : E3)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [Fin.sum_univ_three] using h.trans (by norm_num)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma dist_toLp_eq (a₁ b₁ c₁ a₂ b₂ c₂ d : ℝ) (hd : 0 ≤ d)
    (h : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 = d ^ 2) :
    dist (WithLp.toLp 2 ![a₁, b₁, c₁] : E3) (WithLp.toLp 2 ![a₂, b₂, c₂] : E3) = d := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd, EuclideanSpace.real_norm_sq_eq]
  simpa [Fin.sum_univ_three] using h

private lemma minEnergy_2 : IsMinEnergy 2 (1 / 2) := by
  let x : Fin 2 → E3 := ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0]]
  have h01 : dist (x 0) (x 1) = 2 :=
    dist_toLp_eq 1 0 0 (-1) 0 0 2 (by norm_num) (by norm_num)
  constructor
  · refine ⟨x, isConfig_of_pairwise_dist x ?_ (by norm_num : (0 : ℝ) < 2) ?_, ?_⟩
    · intro i
      fin_cases i
      · exact norm_toLp_eq_one 1 0 0 (by norm_num)
      · exact norm_toLp_eq_one (-1) 0 0 (by norm_num)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact h01
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · unfold energy
      simp only [Fin.sum_univ_two, Fin.isValue]
      rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]
      rw [h01]
      norm_num
  · intro y hy
    unfold energy
    simp only [Fin.sum_univ_two, Fin.isValue]
    rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [add_zero, zero_add]
    have hpos : 0 < dist (y 0) (y 1) := dist_pos.mpr (hy.1.ne (by decide))
    have hle : dist (y 0) (y 1) ≤ 2 := by
      calc dist (y 0) (y 1)
          = ‖y 0 - y 1‖ := dist_eq_norm _ _
        _ ≤ ‖y 0‖ + ‖y 1‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [hy.2 0, hy.2 1]
        _ = 2 := by norm_num
    exact one_div_le_one_div_of_le hpos hle

private lemma minEnergy_3 : IsMinEnergy 3 (Real.sqrt 3) := by
  let x : Fin 3 → E3 :=
    ![WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2, 0],
      WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2), 0]]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h01 : dist (x 0) (x 1) = Real.sqrt 3 :=
    dist_toLp_eq 1 0 0 (-(1 / 2)) (Real.sqrt 3 / 2) 0 (Real.sqrt 3) (Real.sqrt_nonneg _) (by
      have h : (1 - -(1 / 2 : ℝ)) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 + (0 - 0) ^ 2 =
          9 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      rw [h, hs3]
      norm_num)
  have h02 : dist (x 0) (x 2) = Real.sqrt 3 :=
    dist_toLp_eq 1 0 0 (-(1 / 2)) (-(Real.sqrt 3 / 2)) 0 (Real.sqrt 3) (Real.sqrt_nonneg _) (by
      have h : (1 - -(1 / 2 : ℝ)) ^ 2 + (0 - -(Real.sqrt 3 / 2)) ^ 2 + (0 - 0) ^ 2 =
          9 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      rw [h, hs3]
      norm_num)
  have h12 : dist (x 1) (x 2) = Real.sqrt 3 :=
    dist_toLp_eq (-(1 / 2)) (Real.sqrt 3 / 2) 0 (-(1 / 2)) (-(Real.sqrt 3 / 2)) 0
      (Real.sqrt 3) (Real.sqrt_nonneg _) (by
      have h : (-(1 / 2 : ℝ) - -(1 / 2)) ^ 2 + (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 +
          (0 - 0) ^ 2 = Real.sqrt 3 ^ 2 := by ring
      exact h)
  have hdist : ∀ i j : Fin 3, i < j → dist (x i) (x j) = Real.sqrt 3 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact h01
    · exact h02
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  constructor
  · refine ⟨x, isConfig_of_pairwise_dist x ?_ (Real.sqrt_pos.mpr (by norm_num)) hdist, ?_⟩
    · intro i
      fin_cases i
      · exact norm_toLp_eq_one 1 0 0 (by norm_num)
      · exact norm_toLp_eq_one (-(1 / 2)) (Real.sqrt 3 / 2) 0 (by
          have h : (-(1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 =
              1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
          rw [h, hs3]; norm_num)
      · exact norm_toLp_eq_one (-(1 / 2)) (-(Real.sqrt 3 / 2)) 0 (by
          have h : (-(1 / 2 : ℝ)) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 + 0 ^ 2 =
              1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
          rw [h, hs3]; norm_num)
    · unfold energy
      simp only [Fin.sum_univ_three, Fin.isValue]
      rw [if_neg (by decide), if_pos (by decide), if_pos (by decide),
        if_neg (by decide), if_neg (by decide), if_pos (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      rw [h01, h02, h12]
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
      linarith [hs3]
  · intro y hy
    have hlb := energy_lower_bound y hy (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 3)
    have hcnt_nat : (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (1 : ℕ) else 0) = 3 := by decide
    have hcnt : (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (1 : ℝ) else 0) = 3 := by
      simpa [Nat.cast_sum, apply_ite Nat.cast] using congrArg (Nat.cast (R := ℝ)) hcnt_nat
    rw [hcnt] at hlb
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have heq : 3 / (2 * Real.sqrt 3) * 3 - (3 : ℝ) ^ 2 / (2 * Real.sqrt 3 ^ 3) = Real.sqrt 3 := by
      have hpow : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hs3]
      rw [hpow]
      field_simp
      linarith [hs3]
    linarith

private lemma minEnergy_4 : IsMinEnergy 4 (3 * Real.sqrt 6 / 2) := by
  let s : ℝ := Real.sqrt (1 / 3)
  let d₀ : ℝ := Real.sqrt (8 / 3)
  have hs2 : s ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hd₀2 : d₀ ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)
  have hd₀pos : 0 < d₀ := Real.sqrt_pos.mpr (by norm_num)
  let x : Fin 4 → E3 :=
    ![WithLp.toLp 2 ![s, s, s],
      WithLp.toLp 2 ![s, -s, -s],
      WithLp.toLp 2 ![-s, s, -s],
      WithLp.toLp 2 ![-s, -s, s]]
  have h01 : dist (x 0) (x 1) = d₀ :=
    dist_toLp_eq s s s s (-s) (-s) d₀ hd₀pos.le (by
      have h : (s - s) ^ 2 + (s - -s) ^ 2 + (s - -s) ^ 2 = 8 * s ^ 2 := by ring
      rw [h, hs2, hd₀2]; norm_num)
  have h02 : dist (x 0) (x 2) = d₀ :=
    dist_toLp_eq s s s (-s) s (-s) d₀ hd₀pos.le (by
      have h : (s - -s) ^ 2 + (s - s) ^ 2 + (s - -s) ^ 2 = 8 * s ^ 2 := by ring
      rw [h, hs2, hd₀2]; norm_num)
  have h03 : dist (x 0) (x 3) = d₀ :=
    dist_toLp_eq s s s (-s) (-s) s d₀ hd₀pos.le (by
      have h : (s - -s) ^ 2 + (s - -s) ^ 2 + (s - s) ^ 2 = 8 * s ^ 2 := by ring
      rw [h, hs2, hd₀2]; norm_num)
  have h12 : dist (x 1) (x 2) = d₀ :=
    dist_toLp_eq s (-s) (-s) (-s) s (-s) d₀ hd₀pos.le (by
      have h : (s - -s) ^ 2 + (-s - s) ^ 2 + (-s - -s) ^ 2 = 8 * s ^ 2 := by ring
      rw [h, hs2, hd₀2]; norm_num)
  have h13 : dist (x 1) (x 3) = d₀ :=
    dist_toLp_eq s (-s) (-s) (-s) (-s) s d₀ hd₀pos.le (by
      have h : (s - -s) ^ 2 + (-s - -s) ^ 2 + (-s - s) ^ 2 = 8 * s ^ 2 := by ring
      rw [h, hs2, hd₀2]; norm_num)
  have h23 : dist (x 2) (x 3) = d₀ :=
    dist_toLp_eq (-s) s (-s) (-s) (-s) s d₀ hd₀pos.le (by
      have h : (-s - -s) ^ 2 + (s - -s) ^ 2 + (-s - s) ^ 2 = 8 * s ^ 2 := by ring
      rw [h, hs2, hd₀2]; norm_num)
  have hdist : ∀ i j : Fin 4, i < j → dist (x i) (x j) = d₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact h01
    · exact h02
    · exact h03
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h12
    · exact h13
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h23
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  have h6d : 6 * (1 / d₀) = 3 * Real.sqrt 6 / 2 := by
    have hpos1 : 0 < 6 * (1 / d₀) := by positivity
    have hpos2 : 0 < 3 * Real.sqrt 6 / 2 := by positivity
    rw [← sq_eq_sq₀ hpos1.le hpos2.le]
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hd₀ne : d₀ ≠ 0 := hd₀pos.ne'
    have h1 : (6 * (1 / d₀)) ^ 2 = 36 / d₀ ^ 2 := by ring
    have h2 : (3 * Real.sqrt 6 / 2) ^ 2 = 9 * Real.sqrt 6 ^ 2 / 4 := by ring
    rw [h1, h2, hd₀2, hs6]
    norm_num
  constructor
  · refine ⟨x, isConfig_of_pairwise_dist x ?_ hd₀pos hdist, ?_⟩
    · intro i
      fin_cases i
      · exact norm_toLp_eq_one s s s (by
          have h : s ^ 2 + s ^ 2 + s ^ 2 = 3 * s ^ 2 := by ring
          rw [h, hs2]; norm_num)
      · exact norm_toLp_eq_one s (-s) (-s) (by
          have h : s ^ 2 + (-s) ^ 2 + (-s) ^ 2 = 3 * s ^ 2 := by ring
          rw [h, hs2]; norm_num)
      · exact norm_toLp_eq_one (-s) s (-s) (by
          have h : (-s) ^ 2 + s ^ 2 + (-s) ^ 2 = 3 * s ^ 2 := by ring
          rw [h, hs2]; norm_num)
      · exact norm_toLp_eq_one (-s) (-s) s (by
          have h : (-s) ^ 2 + (-s) ^ 2 + s ^ 2 = 3 * s ^ 2 := by ring
          rw [h, hs2]; norm_num)
    · unfold energy
      simp only [Fin.sum_univ_four, Fin.isValue]
      rw [if_neg (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide),
        if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      rw [h01, h02, h03, h12, h13, h23]
      linarith
  · intro y hy
    have hlb := energy_lower_bound y hy hd₀pos
    have hcnt_nat : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (1 : ℕ) else 0) = 6 := by decide
    have hcnt : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (1 : ℝ) else 0) = 6 := by
      simpa [Nat.cast_sum, apply_ite Nat.cast] using congrArg (Nat.cast (R := ℝ)) hcnt_nat
    rw [hcnt] at hlb
    have heq : 3 / (2 * d₀) * 6 - (4 : ℝ) ^ 2 / (2 * d₀ ^ 3) = 6 * (1 / d₀) := by
      have hpow : d₀ ^ 3 = (8 / 3) * d₀ := by
        calc d₀ ^ 3 = d₀ ^ 2 * d₀ := by ring
          _ = (8 / 3) * d₀ := by rw [hd₀2]
      have hne : d₀ ≠ 0 := hd₀pos.ne'
      rw [hpow]
      field_simp
      ring
    linarith

end OMA.Thomson234

theorem OMA.solution : type_of% @OMA.S_wp_thomson_problem.main :=
  ⟨OMA.Thomson234.minEnergy_2, OMA.Thomson234.minEnergy_3, OMA.Thomson234.minEnergy_4⟩
