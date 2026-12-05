import OMAStatements.S_mo_383820

/-!
# Refutation of MO 383820

We refute `OMA.S_mo_383820.main` in `ℝ^3` (`n = 3`) using the compact convex body
`K = {(x, y, z) | x^2 ≤ 2 ∧ L(x, y) ≤ z ∧ z ≤ U(x, y)}` where
`L(x, y) = x^2 + y^2 - 2` and `U(x, y) = -(max 0 (x^2 - 1))^2 - y^2 / (4 - x^2)`.
Let `S = [-1, 1] × {0} × {0} ⊆ ∂K` and `A = (∂K \ S) ∪ {(0, 0, 0)}`.
- Every point of `∂K \ S` has an explicit supporting linear functional over `K`,
  and any nonzero functional supporting `K` at a point of `S` must be `(0, 0, c)` with `c > 0`,
  whose intersection with `A` on `S` is only `(0, 0, 0)`. Thus (1) and (2) hold.
- Every interior point `{x^2 < 2 ∧ L(x, y) < z < U(x, y)}` lies in `convexHull ℝ A` and
  `S ⊆ closure A`, so `frontier (convexHull ℝ A) ⊆ ∂K ⊆ closure A`, giving (3).
- Yet `(1, 0, 0) ∈ closure A \ A`, so `A` is not closed.
-/

namespace Mo383820Disproof

private noncomputable def L (x y : ℝ) : ℝ := x ^ 2 + y ^ 2 - 2

private noncomputable def U (x y : ℝ) : ℝ :=
  -(max 0 (x ^ 2 - 1)) ^ 2 - y ^ 2 / (4 - x ^ 2)

private def K : Set (Fin 3 → ℝ) :=
  {p | p 0 ^ 2 ≤ 2 ∧ L (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ U (p 0) (p 1)}

private def S : Set (Fin 3 → ℝ) :=
  {p | p 0 ^ 2 ≤ 1 ∧ p 1 = 0 ∧ p 2 = 0}

private def bdryK : Set (Fin 3 → ℝ) :=
  {p ∈ K | p 2 = L (p 0) (p 1) ∨ p 2 = U (p 0) (p 1)}

private def A : Set (Fin 3 → ℝ) :=
  (bdryK \ S) ∪ {![0, 0, 0]}

private lemma S_sub_bdryK : S ⊆ bdryK := by
  rintro p ⟨hx, hy, hz⟩
  have hx2 : p 0 ^ 2 ≤ 2 := by linarith
  have hL : L (p 0) (p 1) ≤ p 2 := by
    rw [L, hy, hz]
    linarith
  have hm : max 0 (p 0 ^ 2 - 1) = 0 := max_eq_left (by linarith)
  have hU0 : U (p 0) (p 1) = 0 := by
    rw [U, hy, hm]
    simp
  exact ⟨⟨hx2, hL, by rw [hz, hU0]⟩, Or.inr (by rw [hz, hU0])⟩

private lemma A_sub_K : A ⊆ K := by
  rintro p (⟨hp, _⟩ | rfl)
  · exact hp.1
  · exact (S_sub_bdryK ⟨by norm_num, rfl, rfl⟩).1

private lemma x_sq_lt_two_of_K {p : Fin 3 → ℝ} (hp : p ∈ K) : p 0 ^ 2 < 2 := by
  rcases lt_or_eq_of_le hp.1 with hlt | heq
  · exact hlt
  · exfalso
    have hL : 0 ≤ L (p 0) (p 1) := by rw [L, heq]; linarith [sq_nonneg (p 1)]
    have hU : U (p 0) (p 1) ≤ -1 := by
      rw [U, heq]
      have hdiv : 0 ≤ p 1 ^ 2 / (4 - 2) := by positivity
      have hm : max 0 ((2 : ℝ) - 1) = 1 := by norm_num
      rw [hm]
      linarith
    linarith [hp.2.1, hp.2.2]

private lemma isClosed_K : IsClosed K := by
  have hKeq : K = {p : Fin 3 → ℝ | p 0 ^ 2 ≤ 2} ∩ {p | L (p 0) (p 1) ≤ p 2} ∩
      {p | (4 - p 0 ^ 2) * (p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2) + p 1 ^ 2 ≤ 0} := by
    ext p
    simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hL, hU⟩
      have hw : 0 < 4 - p 0 ^ 2 := by linarith
      refine ⟨⟨hx, hL⟩, ?_⟩
      simp only [U] at hU
      have h1 : p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2 ≤ -(p 1 ^ 2 / (4 - p 0 ^ 2)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hw.le
      have h3 : (4 - p 0 ^ 2) * -(p 1 ^ 2 / (4 - p 0 ^ 2)) = -p 1 ^ 2 := by
        field_simp [hw.ne']
      linarith
    · rintro ⟨⟨hx, hL⟩, hU⟩
      have hw : 0 < 4 - p 0 ^ 2 := by linarith
      refine ⟨hx, hL, ?_⟩
      simp only [U]
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hw]
      linarith
  rw [hKeq]
  have h1 : IsClosed {p : Fin 3 → ℝ | p 0 ^ 2 ≤ 2} :=
    isClosed_le ((continuous_apply 0).pow 2) continuous_const
  have h2 : IsClosed {p : Fin 3 → ℝ | L (p 0) (p 1) ≤ p 2} :=
    isClosed_le ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sub
      continuous_const) (continuous_apply 2)
  have h3 : IsClosed {p : Fin 3 → ℝ |
      (4 - p 0 ^ 2) * (p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2) + p 1 ^ 2 ≤ 0} := by
    have hc : Continuous (fun p : Fin 3 → ℝ =>
        (4 - p 0 ^ 2) * (p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2) + p 1 ^ 2) :=
      ((continuous_const.sub ((continuous_apply 0).pow 2)).mul
        ((continuous_apply 2).add
          ((continuous_const.max (((continuous_apply 0).pow 2).sub continuous_const)).pow 2))).add
        ((continuous_apply 1).pow 2)
    exact isClosed_le hc continuous_const
  exact (h1.inter h2).inter h3

private lemma isCompact_K : IsCompact K := by
  have hsub : K ⊆ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-2 : ℝ) 2) := by
    intro p hp i _
    have hx : p 0 ^ 2 ≤ 2 := hp.1
    have hL : p 0 ^ 2 + p 1 ^ 2 - 2 ≤ p 2 := hp.2.1
    have hU : p 2 ≤ 0 := by
      have hm : 0 ≤ (max 0 (p 0 ^ 2 - 1)) ^ 2 := sq_nonneg _
      have hw : 0 < 4 - p 0 ^ 2 := by linarith
      have hd : 0 ≤ p 1 ^ 2 / (4 - p 0 ^ 2) := div_nonneg (sq_nonneg _) hw.le
      have hU' := hp.2.2
      simp only [U] at hU'
      linarith
    have hy : p 1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p 0)]
    have hp0 : -2 ≤ p 0 ∧ p 0 ≤ 2 := by constructor <;> nlinarith
    have hp1 : -2 ≤ p 1 ∧ p 1 ≤ 2 := by constructor <;> nlinarith
    have hp2 : -2 ≤ p 2 ∧ p 2 ≤ 2 := by
      constructor
      · linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      · linarith
    fin_cases i <;> simp [hp0, hp1, hp2]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_K hsub

private lemma L_comb {x₀ y₀ x₁ y₁ a b : ℝ} (hab : a + b = 1) :
    L (a * x₀ + b * x₁) (a * y₀ + b * y₁) =
      a * L x₀ y₀ + b * L x₁ y₁ - a * b * ((x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2) := by
  simp only [L]
  have ha : a = 1 - b := by linarith
  subst ha
  ring

private lemma U_comb_le {x₀ y₀ x₁ y₁ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₀ : x₀ ^ 2 < 2) (hx₁ : x₁ ^ 2 < 2) :
    a * U x₀ y₀ + b * U x₁ y₁ ≤ U (a * x₀ + b * x₁) (a * y₀ + b * y₁) := by
  set w₀ : ℝ := 4 - x₀ ^ 2
  set w₁ : ℝ := 4 - x₁ ^ 2
  set xm : ℝ := a * x₀ + b * x₁
  set ym : ℝ := a * y₀ + b * y₁
  set wm : ℝ := 4 - xm ^ 2
  have hw₀ : 0 < w₀ := by simp only [w₀]; linarith
  have hw₁ : 0 < w₁ := by simp only [w₁]; linarith
  have hwm_id : wm = a * w₀ + b * w₁ + a * b * (x₀ - x₁) ^ 2 := by
    simp only [wm, xm, w₀, w₁]
    have ha' : a = 1 - b := by linarith
    subst ha'
    ring
  have hwab : 0 < a * w₀ + b * w₁ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hw₁
    · linarith [mul_pos ha_pos hw₀, mul_nonneg hb hw₁.le]
  have hwm_pos : 0 < wm := by linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₀ - x₁))]
  have hfrac1 : ym ^ 2 / wm ≤ ym ^ 2 / (a * w₀ + b * w₁) := by
    apply div_le_div_of_nonneg_left (sq_nonneg ym) hwab
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₀ - x₁))]
  have hfrac2 : ym ^ 2 / (a * w₀ + b * w₁) ≤ a * (y₀ ^ 2 / w₀) + b * (y₁ ^ 2 / w₁) := by
    have hsum : a * (y₀ ^ 2 / w₀) + b * (y₁ ^ 2 / w₁) =
        (a * y₀ ^ 2 * w₁ + b * y₁ ^ 2 * w₀) / (w₀ * w₁) := by
      field_simp
    rw [hsum, div_le_div_iff₀ hwab (by positivity)]
    have hdiff : (a * y₀ ^ 2 * w₁ + b * y₁ ^ 2 * w₀) * (a * w₀ + b * w₁) -
        (a * y₀ + b * y₁) ^ 2 * (w₀ * w₁) = a * b * (y₀ * w₁ - y₁ * w₀) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      subst ha'
      ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y₀ * w₁ - y₁ * w₀))]
  have hphi : (max 0 (xm ^ 2 - 1)) ^ 2 ≤
      a * (max 0 (x₀ ^ 2 - 1)) ^ 2 + b * (max 0 (x₁ ^ 2 - 1)) ^ 2 := by
    set u₀ := max 0 (x₀ ^ 2 - 1)
    set u₁ := max 0 (x₁ ^ 2 - 1)
    have hu₀ : 0 ≤ u₀ := le_max_left _ _
    have hu₁ : 0 ≤ u₁ := le_max_left _ _
    have hxm : xm ^ 2 - 1 ≤ a * u₀ + b * u₁ := by
      have hx_le : xm ^ 2 ≤ a * x₀ ^ 2 + b * x₁ ^ 2 := by
        have hdiff : a * x₀ ^ 2 + b * x₁ ^ 2 - xm ^ 2 = a * b * (x₀ - x₁) ^ 2 := by
          simp only [xm]
          have ha' : a = 1 - b := by linarith
          subst ha'
          ring
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₀ - x₁))]
      have h1 : a * (x₀ ^ 2 - 1) + b * (x₁ ^ 2 - 1) ≤ a * u₀ + b * u₁ := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_right _ _
      linarith
    have hmax : max 0 (xm ^ 2 - 1) ≤ a * u₀ + b * u₁ :=
      max_le (by positivity) hxm
    have hsq1 : (max 0 (xm ^ 2 - 1)) ^ 2 ≤ (a * u₀ + b * u₁) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax 2
    have hsq2 : (a * u₀ + b * u₁) ^ 2 ≤ a * u₀ ^ 2 + b * u₁ ^ 2 := by
      have hdiff : a * u₀ ^ 2 + b * u₁ ^ 2 - (a * u₀ + b * u₁) ^ 2 = a * b * (u₀ - u₁) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'
        ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₀ - u₁))]
    exact hsq1.trans hsq2
  simp only [U]
  change a * (-(max 0 (x₀ ^ 2 - 1)) ^ 2 - y₀ ^ 2 / w₀) +
      b * (-(max 0 (x₁ ^ 2 - 1)) ^ 2 - y₁ ^ 2 / w₁) ≤ _
  linarith

private lemma convex_K : Convex ℝ K := by
  intro p₀ hp₀ p₁ hp₁ a b ha hb hab
  have hx₀ := x_sq_lt_two_of_K hp₀
  have hx₁ := x_sq_lt_two_of_K hp₁
  have hxm : (a * p₀ 0 + b * p₁ 0) ^ 2 ≤ 2 := by
    have hdiff : a * p₀ 0 ^ 2 + b * p₁ 0 ^ 2 - (a * p₀ 0 + b * p₁ 0) ^ 2 =
        a * b * (p₀ 0 - p₁ 0) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      subst ha'
      ring
    have hle : (a * p₀ 0 + b * p₁ 0) ^ 2 ≤ a * p₀ 0 ^ 2 + b * p₁ 0 ^ 2 := by
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₀ 0 - p₁ 0))]
    nlinarith [hp₀.1, hp₁.1]
  have hL : L (a * p₀ 0 + b * p₁ 0) (a * p₀ 1 + b * p₁ 1) ≤ a * p₀ 2 + b * p₁ 2 := by
    rw [L_comb hab]
    have h1 : a * L (p₀ 0) (p₀ 1) ≤ a * p₀ 2 := mul_le_mul_of_nonneg_left hp₀.2.1 ha
    have h2 : b * L (p₁ 0) (p₁ 1) ≤ b * p₁ 2 := mul_le_mul_of_nonneg_left hp₁.2.1 hb
    have h3 : 0 ≤ a * b * ((p₀ 0 - p₁ 0) ^ 2 + (p₀ 1 - p₁ 1) ^ 2) := by positivity
    linarith
  have hU : a * p₀ 2 + b * p₁ 2 ≤ U (a * p₀ 0 + b * p₁ 0) (a * p₀ 1 + b * p₁ 1) := by
    have h1 : a * p₀ 2 ≤ a * U (p₀ 0) (p₀ 1) := mul_le_mul_of_nonneg_left hp₀.2.2 ha
    have h2 : b * p₁ 2 ≤ b * U (p₁ 0) (p₁ 1) := mul_le_mul_of_nonneg_left hp₁.2.2 hb
    exact (add_le_add h1 h2).trans (U_comb_le ha hb hab hx₀ hx₁)
  exact ⟨hxm, hL, hU⟩

private lemma midpoint_eq_of_L {p₀ p₁ : Fin 3 → ℝ} (hp₀ : p₀ ∈ K) (hp₁ : p₁ ∈ K)
    (hm : (p₀ 2 + p₁ 2) / 2 = L ((p₀ 0 + p₁ 0) / 2) ((p₀ 1 + p₁ 1) / 2)) : p₀ = p₁ := by
  have hL0 := L_comb (x₀ := p₀ 0) (y₀ := p₀ 1) (x₁ := p₁ 0) (y₁ := p₁ 1)
    (a := 1 / 2) (b := 1 / 2) (by norm_num)
  have hL : L ((p₀ 0 + p₁ 0) / 2) ((p₀ 1 + p₁ 1) / 2) =
      (L (p₀ 0) (p₀ 1) + L (p₁ 0) (p₁ 1)) / 2 -
        ((p₀ 0 - p₁ 0) ^ 2 + (p₀ 1 - p₁ 1) ^ 2) / 4 := by
    convert hL0 using 1 <;> ring
  have hsum_sq : (p₀ 0 - p₁ 0) ^ 2 + (p₀ 1 - p₁ 1) ^ 2 = 0 := by
    linarith [hp₀.2.1, hp₁.2.1, sq_nonneg (p₀ 0 - p₁ 0), sq_nonneg (p₀ 1 - p₁ 1)]
  have hx : p₀ 0 = p₁ 0 := by
    have : (p₀ 0 - p₁ 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p₀ 0 - p₁ 0), sq_nonneg (p₀ 1 - p₁ 1)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hy : p₀ 1 = p₁ 1 := by
    have : (p₀ 1 - p₁ 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p₀ 0 - p₁ 0), sq_nonneg (p₀ 1 - p₁ 1)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hz0 : p₀ 2 = L (p₀ 0) (p₀ 1) := by linarith [hp₀.2.1, hp₁.2.1, hx, hy]
  have hz1 : p₁ 2 = L (p₁ 0) (p₁ 1) := by linarith [hp₀.2.1, hp₁.2.1, hx, hy]
  ext i
  fin_cases i <;> simp [hx, hy, hz0, hz1]

private lemma phi_midpoint_eq {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁)
    (heq : (max 0 (((x₀ + x₁) / 2) ^ 2 - 1)) ^ 2 =
      ((max 0 (x₀ ^ 2 - 1)) ^ 2 + (max 0 (x₁ ^ 2 - 1)) ^ 2) / 2) :
    x₀ ^ 2 ≤ 1 ∧ x₁ ^ 2 ≤ 1 := by
  by_contra hnot
  set a := max 0 (x₀ ^ 2 - 1)
  set b := max 0 (x₁ ^ 2 - 1)
  have hab_pos : 0 < a + b := by
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hgt | hgt
    · have : 0 < a := lt_max_of_lt_right (by linarith)
      linarith [le_max_left (0 : ℝ) (x₁ ^ 2 - 1)]
    · have : 0 < b := lt_max_of_lt_right (by linarith)
      linarith [le_max_left (0 : ℝ) (x₀ ^ 2 - 1)]
  have hxm_lt : ((x₀ + x₁) / 2) ^ 2 - 1 < (a + b) / 2 := by
    have ha1 : x₀ ^ 2 - 1 ≤ a := le_max_right _ _
    have hb1 : x₁ ^ 2 - 1 ≤ b := le_max_right _ _
    have hpos : 0 < (x₀ - x₁) ^ 2 / 4 :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num)
    have hsq : ((x₀ + x₁) / 2) ^ 2 = (x₀ ^ 2 + x₁ ^ 2) / 2 - (x₀ - x₁) ^ 2 / 4 := by ring
    linarith
  have hmax_lt : max 0 (((x₀ + x₁) / 2) ^ 2 - 1) < (a + b) / 2 :=
    max_lt (half_pos hab_pos) hxm_lt
  have hsq_lt : (max 0 (((x₀ + x₁) / 2) ^ 2 - 1)) ^ 2 < ((a + b) / 2) ^ 2 :=
    pow_lt_pow_left₀ hmax_lt (le_max_left _ _) (by norm_num)
  have hsq2 : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have hfinal := hsq_lt.trans_le hsq2
  have heq' : (max 0 (((x₀ + x₁) / 2) ^ 2 - 1)) ^ 2 = (a ^ 2 + b ^ 2) / 2 := heq
  linarith [hfinal, heq']

private lemma midpoint_eq_or_S_of_U {p₀ p₁ : Fin 3 → ℝ} (hp₀ : p₀ ∈ K) (hp₁ : p₁ ∈ K)
    (hm : (p₀ 2 + p₁ 2) / 2 = U ((p₀ 0 + p₁ 0) / 2) ((p₀ 1 + p₁ 1) / 2)) :
    p₀ = p₁ ∨ (p₀ ∈ S ∧ p₁ ∈ S) := by
  have hx₀ := x_sq_lt_two_of_K hp₀
  have hx₁ := x_sq_lt_two_of_K hp₁
  set x₀ := p₀ 0; set y₀ := p₀ 1; set x₁ := p₁ 0; set y₁ := p₁ 1
  set w₀ : ℝ := 4 - x₀ ^ 2
  set w₁ : ℝ := 4 - x₁ ^ 2
  set xm : ℝ := (x₀ + x₁) / 2
  set ym : ℝ := (y₀ + y₁) / 2
  set wm : ℝ := 4 - xm ^ 2
  have hw₀ : 0 < w₀ := by simp only [w₀]; linarith
  have hw₁ : 0 < w₁ := by simp only [w₁]; linarith
  have hwm_id : wm = (w₀ + w₁) / 2 + (x₀ - x₁) ^ 2 / 4 := by
    simp only [wm, xm, w₀, w₁]
    ring
  have hwm_pos : 0 < wm := by linarith [sq_nonneg (x₀ - x₁)]
  have hUm := U_comb_le (x₀ := x₀) (y₀ := y₀) (x₁ := x₁) (y₁ := y₁)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hx₀ hx₁
  have hUeq : (U x₀ y₀ + U x₁ y₁) / 2 = U xm ym := by
    have h1 : (p₀ 2 + p₁ 2) / 2 ≤ (U x₀ y₀ + U x₁ y₁) / 2 := by
      linarith [hp₀.2.2, hp₁.2.2]
    have h2 : (U x₀ y₀ + U x₁ y₁) / 2 ≤ U xm ym := by
      convert hUm using 1
      · ring
      · simp only [xm, ym]
        congr 1 <;> ring
    linarith
  have hz0 : p₀ 2 = U x₀ y₀ := by linarith [hp₀.2.2, hp₁.2.2]
  have hz1 : p₁ 2 = U x₁ y₁ := by linarith [hp₀.2.2, hp₁.2.2]
  have hphi_le : (max 0 (xm ^ 2 - 1)) ^ 2 ≤
      ((max 0 (x₀ ^ 2 - 1)) ^ 2 + (max 0 (x₁ ^ 2 - 1)) ^ 2) / 2 := by
    set a := max 0 (x₀ ^ 2 - 1)
    set b := max 0 (x₁ ^ 2 - 1)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb0 : 0 ≤ b := le_max_left _ _
    have hxm : xm ^ 2 - 1 ≤ (a + b) / 2 := by
      have ha1 : x₀ ^ 2 - 1 ≤ a := le_max_right _ _
      have hb1 : x₁ ^ 2 - 1 ≤ b := le_max_right _ _
      have hsq : xm ^ 2 ≤ (x₀ ^ 2 + x₁ ^ 2) / 2 := by
        simp only [xm]
        nlinarith [sq_nonneg (x₀ - x₁)]
      linarith
    exact (pow_le_pow_left₀ (le_max_left _ _) (max_le (by linarith) hxm) 2).trans
      (by nlinarith [sq_nonneg (a - b)])
  have hfrac1 : ym ^ 2 / wm ≤ ym ^ 2 / ((w₀ + w₁) / 2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg ym) (by linarith)
    linarith [sq_nonneg (x₀ - x₁)]
  have hfrac2 : ym ^ 2 / ((w₀ + w₁) / 2) ≤ (y₀ ^ 2 / w₀ + y₁ ^ 2 / w₁) / 2 := by
    have hmul : (y₀ ^ 2 / w₀ + y₁ ^ 2 / w₁) / 2 =
        (y₀ ^ 2 * w₁ + y₁ ^ 2 * w₀) / (2 * (w₀ * w₁)) := by
      field_simp
    rw [hmul, div_le_div_iff₀ (by linarith) (by positivity)]
    have hid : (y₀ ^ 2 * w₁ + y₁ ^ 2 * w₀) * ((w₀ + w₁) / 2) -
        ym ^ 2 * (2 * (w₀ * w₁)) = (y₀ * w₁ - y₁ * w₀) ^ 2 / 2 := by
      simp only [ym]
      ring
    linarith [sq_nonneg (y₀ * w₁ - y₁ * w₀)]
  have hU_expand : U xm ym = -(max 0 (xm ^ 2 - 1)) ^ 2 - ym ^ 2 / wm := rfl
  have hU0_expand : U x₀ y₀ = -(max 0 (x₀ ^ 2 - 1)) ^ 2 - y₀ ^ 2 / w₀ := rfl
  have hU1_expand : U x₁ y₁ = -(max 0 (x₁ ^ 2 - 1)) ^ 2 - y₁ ^ 2 / w₁ := rfl
  have hphi_eq : (max 0 (xm ^ 2 - 1)) ^ 2 =
      ((max 0 (x₀ ^ 2 - 1)) ^ 2 + (max 0 (x₁ ^ 2 - 1)) ^ 2) / 2 := by linarith
  have hfrac1_eq : ym ^ 2 / wm = ym ^ 2 / ((w₀ + w₁) / 2) := by linarith
  have hfrac2_eq : ym ^ 2 / ((w₀ + w₁) / 2) = (y₀ ^ 2 / w₀ + y₁ ^ 2 / w₁) / 2 := by linarith
  have hyw : y₀ * w₁ = y₁ * w₀ := by
    have hmul : (y₀ ^ 2 / w₀ + y₁ ^ 2 / w₁) / 2 =
        (y₀ ^ 2 * w₁ + y₁ ^ 2 * w₀) / (2 * (w₀ * w₁)) := by
      field_simp
    rw [hmul, div_eq_div_iff (by linarith) (by positivity)] at hfrac2_eq
    have hid : (y₀ ^ 2 * w₁ + y₁ ^ 2 * w₀) * ((w₀ + w₁) / 2) -
        ym ^ 2 * (2 * (w₀ * w₁)) = (y₀ * w₁ - y₁ * w₀) ^ 2 / 2 := by
      simp only [ym]
      ring
    have hsq0 : (y₀ * w₁ - y₁ * w₀) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hxm_or : ym = 0 ∨ x₀ = x₁ := by
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨hym0, hx01⟩
    have hlt_w : (w₀ + w₁) / 2 < wm := by
      have hpos : 0 < (x₀ - x₁) ^ 2 / 4 := by
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx01)) (by norm_num)
      linarith
    have hym_pos : 0 < ym ^ 2 := sq_pos_of_ne_zero hym0
    have hstrict : ym ^ 2 / wm < ym ^ 2 / ((w₀ + w₁) / 2) :=
      div_lt_div_of_pos_left hym_pos (by linarith) hlt_w
    linarith
  rcases hxm_or with hym0 | hx01
  · have hy0 : y₀ = 0 := by
      have hy01 : y₀ + y₁ = 0 := by simp only [ym] at hym0; linarith
      have : y₀ * (w₀ + w₁) = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    have hy1 : y₁ = 0 := by simp only [ym] at hym0; linarith
    rcases eq_or_ne x₀ x₁ with hx01 | hx01
    · left
      ext i
      fin_cases i <;> dsimp
      · exact hx01
      · exact hy0.trans hy1.symm
      · rw [hz0, hz1, hx01, hy0, hy1]
    · right
      have hx_le1 : x₀ ^ 2 ≤ 1 ∧ x₁ ^ 2 ≤ 1 := phi_midpoint_eq hx01 hphi_eq
      refine ⟨⟨hx_le1.1, hy0, ?_⟩, ⟨hx_le1.2, hy1, ?_⟩⟩
      · have h0 : U x₀ 0 = 0 := by
          rw [U, max_eq_left (sub_nonpos.mpr hx_le1.1)]
          ring
        rw [hz0, hy0, h0]
      · have h1 : U x₁ 0 = 0 := by
          rw [U, max_eq_left (sub_nonpos.mpr hx_le1.2)]
          ring
        rw [hz1, hy1, h1]
  · left
    have hw_eq : w₀ = w₁ := by simp only [w₀, w₁, hx01]
    have hy01 : y₀ = y₁ := by
      have : (y₀ - y₁) * w₀ = 0 := by rw [sub_mul, ← hyw, ← hw_eq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hw₀.ne')
    ext i
    fin_cases i <;> dsimp
    · exact hx01
    · exact hy01
    · rw [hz0, hz1, hx01, hy01]

private lemma linear_fin3_eq (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : Fin 3 → ℝ) :
    φ p = φ ![1, 0, 0] * p 0 + φ ![0, 1, 0] * p 1 + φ ![0, 0, 1] * p 2 := by
  have hp : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

private lemma lin_vec (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (x y z : ℝ) :
    φ ![x, y, z] = φ ![1, 0, 0] * x + φ ![0, 1, 0] * y + φ ![0, 0, 1] * z := by
  rw [linear_fin3_eq]
  simp

private lemma support_at_S {φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {q : Fin 3 → ℝ} (hq : q ∈ S)
    (hmax : ∀ p ∈ K, φ p ≤ φ q) :
    φ ![1, 0, 0] = 0 ∧ φ ![0, 1, 0] = 0 ∧ 0 < φ ![0, 0, 1] := by
  set a := φ ![1, 0, 0]
  set b := φ ![0, 1, 0]
  set c := φ ![0, 0, 1]
  have hφ_eval : ∀ p, φ p = a * p 0 + b * p 1 + c * p 2 := fun p => linear_fin3_eq φ p
  have hφ_vec : ∀ x y z, φ ![x, y, z] = a * x + b * y + c * z := fun x y z => lin_vec φ x y z
  have h1S : (![1, 0, 0] : Fin 3 → ℝ) ∈ K := (S_sub_bdryK ⟨by norm_num, rfl, rfl⟩).1
  have hm1S : (![-1, 0, 0] : Fin 3 → ℝ) ∈ K := (S_sub_bdryK ⟨by norm_num, rfl, rfl⟩).1
  have h0S : (![0, 0, 0] : Fin 3 → ℝ) ∈ K := (S_sub_bdryK ⟨by norm_num, rfl, rfl⟩).1
  have hbot : (![0, 0, -1] : Fin 3 → ℝ) ∈ K := by
    refine ⟨by norm_num, by simp [L], ?_⟩
    simp [U]
  have hq1 : q 1 = 0 := hq.2.1
  have hq2 : q 2 = 0 := hq.2.2
  have hc_nonneg : 0 ≤ c := by
    have hq_bot : (![q 0, 0, -1] : Fin 3 → ℝ) ∈ K := by
      refine ⟨by simp; linarith [hq.1], by simp [L]; linarith [hq.1], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, U]
      rw [max_eq_left (sub_nonpos.mpr hq.1)]
      norm_num
    have hbot_q := hmax ![q 0, 0, -1] hq_bot
    rw [hφ_vec, hφ_eval q, hq1, hq2] at hbot_q
    linarith
  have hpos_curve : ∀ t : ℝ, 0 < t → t < 1 / 10 → (![1 + t, 0, -5 * t ^ 2] : Fin 3 → ℝ) ∈ K := by
    intro t ht0 ht1
    refine ⟨by simp; nlinarith, ?_, ?_⟩
    · simp [L]; nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, U]
      rw [max_eq_right (by nlinarith), zero_pow (by norm_num), zero_div, sub_zero]
      have h5t : ((1 + t) ^ 2 - 1) ^ 2 ≤ 5 * t ^ 2 := by
        have h1 : 5 * t ^ 2 - ((1 + t) ^ 2 - 1) ^ 2 = t ^ 2 * (1 - 4 * t - t ^ 2) := by ring
        have h2 : 0 ≤ 1 - 4 * t - t ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      linarith
  have hneg_curve : ∀ t : ℝ, 0 < t → t < 1 / 10 → (![-1 - t, 0, -5 * t ^ 2] : Fin 3 → ℝ) ∈ K := by
    intro t ht0 ht1
    refine ⟨by simp; nlinarith, ?_, ?_⟩
    · simp [L]; nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, U]
      rw [max_eq_right (by nlinarith), zero_pow (by norm_num), zero_div, sub_zero]
      have h5t : ((-1 - t) ^ 2 - 1) ^ 2 ≤ 5 * t ^ 2 := by
        have h1 : 5 * t ^ 2 - ((-1 - t) ^ 2 - 1) ^ 2 = t ^ 2 * (1 - 4 * t - t ^ 2) := by ring
        have h2 : 0 ≤ 1 - 4 * t - t ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      linarith
  have ha0 : a = 0 := by
    have ha_le : a ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set t := min (1 / 20 : ℝ) (a / (10 * (c + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos (by linarith))
      have ht1 : t < 1 / 10 := (min_le_left _ _).trans_lt (by norm_num)
      have hle := hmax ![1 + t, 0, -5 * t ^ 2] (hpos_curve t ht0 ht1)
      rw [hφ_vec, hφ_eval q, hq1, hq2] at hle
      have hq0_le1 : q 0 ≤ 1 := by nlinarith [hq.1]
      have hat : a * t ≤ 5 * c * t ^ 2 := by nlinarith
      have ha_t : a ≤ 5 * c * t := by nlinarith
      have ht2 : t ≤ a / (10 * (c + 1)) := min_le_right _ _
      have h5c : 5 * c * t ≤ 5 * (c + 1) * (a / (10 * (c + 1))) := by
        have hle1 : 5 * c * t ≤ 5 * (c + 1) * t := by nlinarith
        have hle2 : 5 * (c + 1) * t ≤ 5 * (c + 1) * (a / (10 * (c + 1))) :=
          mul_le_mul_of_nonneg_left ht2 (by linarith)
        exact hle1.trans hle2
      have hhalf : 5 * (c + 1) * (a / (10 * (c + 1))) = a / 2 := by
        have hc1 : c + 1 ≠ 0 := by linarith
        field_simp [hc1]
        ring
      linarith
    have ha_ge : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      set t := min (1 / 20 : ℝ) ((-a) / (10 * (c + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) (by linarith))
      have ht1 : t < 1 / 10 := (min_le_left _ _).trans_lt (by norm_num)
      have hle := hmax ![-1 - t, 0, -5 * t ^ 2] (hneg_curve t ht0 ht1)
      rw [hφ_vec, hφ_eval q, hq1, hq2] at hle
      have hq0_ge : -1 ≤ q 0 := by nlinarith [hq.1]
      have hat : (-a) * t ≤ 5 * c * t ^ 2 := by nlinarith
      have ha_t : -a ≤ 5 * c * t := by nlinarith
      have ht2 : t ≤ (-a) / (10 * (c + 1)) := min_le_right _ _
      have h5c : 5 * c * t ≤ 5 * (c + 1) * ((-a) / (10 * (c + 1))) := by
        have hle1 : 5 * c * t ≤ 5 * (c + 1) * t := by nlinarith
        have hle2 : 5 * (c + 1) * t ≤ 5 * (c + 1) * ((-a) / (10 * (c + 1))) :=
          mul_le_mul_of_nonneg_left ht2 (by linarith)
        exact hle1.trans hle2
      have hhalf : 5 * (c + 1) * ((-a) / (10 * (c + 1))) = (-a) / 2 := by
        have hc1 : c + 1 ≠ 0 := by linarith
        field_simp [hc1]
        ring
      linarith
    linarith
  have hy_curve : ∀ s : ℝ, -1 / 10 < s → s < 1 / 10 → (![q 0, s, -s ^ 2] : Fin 3 → ℝ) ∈ K := by
    intro s hs0 hs1
    refine ⟨by simp; linarith [hq.1], ?_, ?_⟩
    · simp [L]; nlinarith [hq.1]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, U]
      rw [max_eq_left (sub_nonpos.mpr hq.1)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_sub]
      have hdiv : s ^ 2 / (4 - q 0 ^ 2) ≤ s ^ 2 := by
        rw [div_le_iff₀ (by linarith [hq.1])]
        nlinarith [sq_nonneg s, hq.1]
      linarith
  have hb0 : b = 0 := by
    by_contra hbne
    set t := min (1 / 20 : ℝ) (|b| / (2 * (c + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (abs_pos.mpr hbne) (by linarith))
    have ht1 : t < 1 / 10 := (min_le_left _ _).trans_lt (by norm_num)
    have hlep := hmax ![q 0, t, -t ^ 2] (hy_curve t (by linarith) ht1)
    have hlem := hmax ![q 0, -t, -(-t) ^ 2] (hy_curve (-t) (by linarith) (by linarith))
    rw [hφ_vec, hφ_eval q, hq1, hq2, ha0] at hlep hlem
    have hbt : |b| * t ≤ c * t ^ 2 := by
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb]; linarith
      · rw [abs_of_neg hb]; linarith
    have hb_le : |b| ≤ c * t := by nlinarith
    have ht2 : t ≤ |b| / (2 * (c + 1)) := min_le_right _ _
    have hct : c * t ≤ (c + 1) * (|b| / (2 * (c + 1))) := by
      have h1 : c * t ≤ (c + 1) * t := by nlinarith
      have h2 : (c + 1) * t ≤ (c + 1) * (|b| / (2 * (c + 1))) :=
        mul_le_mul_of_nonneg_left ht2 (by linarith)
      exact h1.trans h2
    have hhalf : (c + 1) * (|b| / (2 * (c + 1))) = |b| / 2 := by
      have hc1 : c + 1 ≠ 0 := by linarith
      field_simp [hc1]
    linarith [abs_pos.mpr hbne]
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
    · exfalso
      apply hφ
      refine LinearMap.ext fun p => ?_
      simp [hφ_eval, ha0, hb0, ← hc0]
    · exact hc_pos
  exact ⟨ha0, hb0, hc_pos⟩

private def intK : Set (Fin 3 → ℝ) :=
  {p | p 0 ^ 2 < 2 ∧ L (p 0) (p 1) < p 2 ∧ p 2 < U (p 0) (p 1)}

private lemma isOpen_intK : IsOpen intK := by
  have ho1 : IsOpen {p : Fin 3 → ℝ | p 0 ^ 2 < 2} :=
    isOpen_lt ((continuous_apply 0).pow 2) continuous_const
  have ho2 : IsOpen {p : Fin 3 → ℝ | L (p 0) (p 1) < p 2} :=
    isOpen_lt ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sub
      continuous_const) (continuous_apply 2)
  have ho3 : IsOpen {p : Fin 3 → ℝ |
      (4 - p 0 ^ 2) * (p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2) + p 1 ^ 2 < 0} := by
    have hc : Continuous (fun p : Fin 3 → ℝ =>
        (4 - p 0 ^ 2) * (p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2) + p 1 ^ 2) :=
      ((continuous_const.sub ((continuous_apply 0).pow 2)).mul
        ((continuous_apply 2).add
          ((continuous_const.max (((continuous_apply 0).pow 2).sub continuous_const)).pow 2))).add
        ((continuous_apply 1).pow 2)
    exact isOpen_lt hc continuous_const
  have heq : intK =
      {p | p 0 ^ 2 < 2} ∩ {p | L (p 0) (p 1) < p 2} ∩
        {p | (4 - p 0 ^ 2) * (p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2) + p 1 ^ 2 < 0} := by
    ext p
    simp only [intK, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx', hL', hU'⟩
      have hw : 0 < 4 - p 0 ^ 2 := by linarith
      refine ⟨⟨hx', hL'⟩, ?_⟩
      simp only [U] at hU'
      have h1 : p 2 + (max 0 (p 0 ^ 2 - 1)) ^ 2 < -(p 1 ^ 2 / (4 - p 0 ^ 2)) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hw
      have h3 : (4 - p 0 ^ 2) * -(p 1 ^ 2 / (4 - p 0 ^ 2)) = -p 1 ^ 2 := by
        field_simp [hw.ne']
      linarith
    · rintro ⟨⟨hx', hL'⟩, hU'⟩
      have hw : 0 < 4 - p 0 ^ 2 := by linarith
      refine ⟨hx', hL', ?_⟩
      simp only [U]
      rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hw]
      linarith
  rw [heq]
  exact (ho1.inter ho2).inter ho3

private lemma max_mem_bdryK {φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {q : Fin 3 → ℝ} (hq : q ∈ K)
    (hmax : ∀ p ∈ K, φ p ≤ φ q) : q ∈ bdryK := by
  refine ⟨hq, ?_⟩
  by_contra hnot
  push Not at hnot
  have hL : L (q 0) (q 1) < q 2 := lt_of_le_of_ne hq.2.1 (Ne.symm hnot.1)
  have hU : q 2 < U (q 0) (q 1) := lt_of_le_of_ne hq.2.2 hnot.2
  have hx : q 0 ^ 2 < 2 := x_sq_lt_two_of_K hq
  have hq_mem : q ∈ intK := ⟨hx, hL, hU⟩
  have hopen := isOpen_intK
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hr0, hr⟩ := hopen q hq_mem
  apply hφ
  refine LinearMap.ext fun p => ?_
  rw [linear_fin3_eq φ p]
  have hbasis : ∀ v : Fin 3 → ℝ, ‖v‖ = 1 → φ v = 0 := by
    intro v hv
    have hp_mem : q + (r / 2) • v ∈ K := by
      have hdist : dist (q + (r / 2) • v) q < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), hv,
          mul_one]
        linarith
      have hsub := hr hdist
      exact ⟨hsub.1.le, hsub.2.1.le, hsub.2.2.le⟩
    have hm_mem : q - (r / 2) • v ∈ K := by
      have hdist : dist (q - (r / 2) • v) q < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by linarith), hv, mul_one]
        linarith
      have hsub := hr hdist
      exact ⟨hsub.1.le, hsub.2.1.le, hsub.2.2.le⟩
    have h1 := hmax _ hp_mem
    have h2 := hmax _ hm_mem
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1 h2
    nlinarith
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hn0 : ‖(![1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [Pi.norm_def, hu]
    simp
  have hn1 : ‖(![0, 1, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [Pi.norm_def, hu]
    simp
  have hn2 : ‖(![0, 0, 1] : Fin 3 → ℝ)‖ = 1 := by
    rw [Pi.norm_def, hu]
    simp
  rw [hbasis _ hn0, hbasis _ hn1, hbasis _ hn2]
  simp only [zero_mul, add_zero, LinearMap.zero_apply]

private noncomputable def lin (a b c : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun p := a * p 0 + b * p 1 + c * p 2
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' r p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma hyp1 :
    ∀ φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 → ∃! x, x ∈ A ∧ ∀ y ∈ A, φ y ≤ φ x := by
  intro φ hφ
  have hKne : K.Nonempty := ⟨![0, 0, -1], by
    refine ⟨by simp, by simp [L], ?_⟩
    simp [U]⟩
  obtain ⟨q₀, hq₀K, hq₀_max⟩ :=
    isCompact_K.exists_isMaxOn hKne φ.continuous_of_finiteDimensional.continuousOn
  have hq₀_max' : ∀ p ∈ K, φ p ≤ φ q₀ := fun p hp => isMaxOn_iff.mp hq₀_max p hp
  have hq₀B : q₀ ∈ bdryK := max_mem_bdryK hφ hq₀K hq₀_max'
  by_cases hq₀S : q₀ ∈ S
  · obtain ⟨ha, hb, hc⟩ := support_at_S hφ hq₀S hq₀_max'
    refine ⟨![0, 0, 0], ⟨Or.inr rfl, fun y hy => ?_⟩, fun x ⟨hxA, hxMax⟩ => ?_⟩
    · have hyK := A_sub_K hy
      have hy2 : y 2 ≤ 0 := by
        have hm : 0 ≤ (max 0 (y 0 ^ 2 - 1)) ^ 2 := sq_nonneg _
        have hw : 0 < 4 - y 0 ^ 2 := by linarith [hyK.1]
        have hd : 0 ≤ y 1 ^ 2 / (4 - y 0 ^ 2) := div_nonneg (sq_nonneg _) hw.le
        have hU' := hyK.2.2
        simp only [U] at hU'
        linarith
      rw [linear_fin3_eq φ y, lin_vec φ 0 0 0, ha, hb]
      nlinarith
    · have h0A : (![0, 0, 0] : Fin 3 → ℝ) ∈ A := Or.inr rfl
      have hx0 := hxMax ![0, 0, 0] h0A
      rw [linear_fin3_eq φ x, lin_vec φ 0 0 0, ha, hb] at hx0
      have hxK := A_sub_K hxA
      have hx2_nonpos : x 2 ≤ 0 := by
        have hm : 0 ≤ (max 0 (x 0 ^ 2 - 1)) ^ 2 := sq_nonneg _
        have hw : 0 < 4 - x 0 ^ 2 := by linarith [hxK.1]
        have hd : 0 ≤ x 1 ^ 2 / (4 - x 0 ^ 2) := div_nonneg (sq_nonneg _) hw.le
        have hU' := hxK.2.2
        simp only [U] at hU'
        linarith
      have hx2 : x 2 = 0 := by nlinarith
      have hxS : x ∈ S := by
        have hxU := hxK.2.2
        rw [hx2, U] at hxU
        have hw : 0 < 4 - x 0 ^ 2 := by linarith [hxK.1]
        have hm : 0 ≤ (max 0 (x 0 ^ 2 - 1)) ^ 2 := sq_nonneg _
        have hd : 0 ≤ x 1 ^ 2 / (4 - x 0 ^ 2) := div_nonneg (sq_nonneg _) hw.le
        have hm0 : max 0 (x 0 ^ 2 - 1) = 0 := by
          have : (max 0 (x 0 ^ 2 - 1)) ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp this
        have hx1_0 : x 1 ^ 2 / (4 - x 0 ^ 2) = 0 := by linarith
        have hy0 : x 1 = 0 := by
          rcases div_eq_zero_iff.mp hx1_0 with hnum | hden
          · exact sq_eq_zero_iff.mp hnum
          · linarith
        have hx0_1 : x 0 ^ 2 ≤ 1 := by
          have := max_eq_left_iff.mp hm0
          linarith
        exact ⟨hx0_1, hy0, hx2⟩
      rcases hxA with ⟨_, hxNotS⟩ | hEq0
      · exact (hxNotS hxS).elim
      · exact hEq0
  · have hq₀A : q₀ ∈ A := Or.inl ⟨hq₀B, hq₀S⟩
    refine ⟨q₀, ⟨hq₀A, fun y hy => hq₀_max' y (A_sub_K hy)⟩, fun q₁ ⟨hq₁A, hq₁_max⟩ => ?_⟩
    have hq₁K : q₁ ∈ K := A_sub_K hq₁A
    have heqφ : φ q₁ = φ q₀ := le_antisymm (hq₀_max' q₁ hq₁K) (hq₁_max q₀ hq₀A)
    let m : Fin 3 → ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
    have hmK : m ∈ K := convex_K hq₀K hq₁K (by norm_num) (by norm_num) (by norm_num)
    have hm_max : ∀ p ∈ K, φ p ≤ φ m := fun p hp => by
      have : φ m = (1 / 2) * φ q₀ + (1 / 2) * φ q₁ := by
        simp only [m, map_add, map_smul, smul_eq_mul]
      linarith [hq₀_max' p hp]
    have hmB : m ∈ bdryK := max_mem_bdryK hφ hmK hm_max
    rcases hmB.2 with hmL | hmU
    · have hmL' : (q₀ 2 + q₁ 2) / 2 = L ((q₀ 0 + q₁ 0) / 2) ((q₀ 1 + q₁ 1) / 2) := by
        simpa [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_add] using hmL
      exact (midpoint_eq_of_L hq₀K hq₁K hmL').symm
    · have hmU' : (q₀ 2 + q₁ 2) / 2 = U ((q₀ 0 + q₁ 0) / 2) ((q₀ 1 + q₁ 1) / 2) := by
        simpa [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_add] using hmU
      rcases midpoint_eq_or_S_of_U hq₀K hq₁K hmU' with hEq | ⟨hS0, _⟩
      · exact hEq.symm
      · exact (hq₀S hS0).elim

private lemma hyp2 : ∀ x ∈ A, ∃ φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ y ∈ A, φ y ≤ φ x := by
  intro q hq
  rcases hq with ⟨⟨hqK, hqL | hqU⟩, _⟩ | rfl
  · refine ⟨lin (2 * q 0) (2 * q 1) (-1), ?_, ?_⟩
    · intro h0
      have := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => f ![0, 0, 1]) h0
      simp [lin] at this
    · intro y hy
      have hyK := A_sub_K hy
      have hyL : y 0 ^ 2 + y 1 ^ 2 - 2 ≤ y 2 := hyK.2.1
      have hqL' : q 2 = q 0 ^ 2 + q 1 ^ 2 - 2 := hqL
      simp only [lin, LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [sq_nonneg (y 0 - q 0), sq_nonneg (y 1 - q 1)]
  · set x₀ := q 0
    set y₀ := q 1
    have hx₀ := x_sq_lt_two_of_K hqK
    set w₀ := 4 - x₀ ^ 2
    have hw₀ : 0 < w₀ := by simp only [w₀]; linarith
    set r := y₀ / w₀
    set m := max 0 (x₀ ^ 2 - 1)
    refine ⟨lin (4 * x₀ * m + 2 * x₀ * r ^ 2) (2 * r) 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => f ![0, 0, 1]) h0
      simp [lin] at this
    · intro y hy
      have hyK := A_sub_K hy
      have hx := x_sq_lt_two_of_K hyK
      set w := 4 - y 0 ^ 2
      have hw : 0 < w := by simp only [w]; linarith
      have hyU : y 2 ≤ -(max 0 (y 0 ^ 2 - 1)) ^ 2 - y 1 ^ 2 / w := hyK.2.2
      have hqU' : q 2 = -m ^ 2 - r ^ 2 * w₀ := by
        rw [hqU, U]
        have hr : r ^ 2 * w₀ = y₀ ^ 2 / w₀ := by
          simp only [r]
          field_simp [hw₀.ne']
        rw [hr]
      have hm_le : 4 * x₀ * m * (y 0 - x₀) ≤ (max 0 (y 0 ^ 2 - 1)) ^ 2 - m ^ 2 := by
        set a := max 0 (y 0 ^ 2 - 1)
        have ha0 : 0 ≤ a := le_max_left _ _
        have hm0 : 0 ≤ m := le_max_left _ _
        have ha1 : y 0 ^ 2 - 1 ≤ a := le_max_right _ _
        have hm1 : x₀ ^ 2 - 1 ≤ m := le_max_right _ _
        have hdiff_m : (y 0 ^ 2 - 1) - (x₀ ^ 2 - 1) = (y 0 - x₀) ^ 2 + 2 * x₀ * (y 0 - x₀) := by
          ring
        have hstep1 : 2 * m * (2 * x₀ * (y 0 - x₀)) ≤ 2 * m * (a - m) := by
          have h1 : 2 * x₀ * (y 0 - x₀) ≤ y 0 ^ 2 - x₀ ^ 2 := by nlinarith [sq_nonneg (y 0 - x₀)]
          have h2 : x₀ ^ 2 - 1 = m ∨ x₀ ^ 2 - 1 < 0 := by
            rcases le_or_gt 0 (x₀ ^ 2 - 1) with h | h
            · left; exact (max_eq_right h).symm
            · right; exact h
          rcases h2 with heq | hlt
          · have : 2 * x₀ * (y 0 - x₀) ≤ a - m := by linarith
            exact mul_le_mul_of_nonneg_left this (by linarith)
          · have hm_eq0 : m = 0 := max_eq_left hlt.le
            rw [hm_eq0]
            simp
        have hstep2 : 2 * m * (a - m) ≤ a ^ 2 - m ^ 2 := by nlinarith [sq_nonneg (a - m)]
        linarith
      have hfrac_le : 2 * x₀ * r ^ 2 * (y 0 - x₀) + 2 * r * (y 1 - y₀) ≤
          y 1 ^ 2 / w - r ^ 2 * w₀ := by
        have hw_id : 2 * x₀ * (y 0 - x₀) = w₀ - w - (y 0 - x₀) ^ 2 := by
          simp only [w₀, w]; ring
        have hdiv_nonneg : 0 ≤ (y 1 - r * w) ^ 2 / w := div_nonneg (sq_nonneg _) hw.le
        have hy0_eq : y₀ = r * w₀ := by simp only [r]; field_simp [hw₀.ne']
        have halg : y 1 ^ 2 / w - r ^ 2 * w₀ -
            (r ^ 2 * (w₀ - w - (y 0 - x₀) ^ 2) + 2 * r * (y 1 - y₀)) =
            (y 1 - r * w) ^ 2 / w + r ^ 2 * (y 0 - x₀) ^ 2 := by
          rw [hy0_eq]
          field_simp [hw.ne']
          ring
        have hr_nonneg : 0 ≤ r ^ 2 * (y 0 - x₀) ^ 2 := by positivity
        have hmul_id : 2 * x₀ * r ^ 2 * (y 0 - x₀) = r ^ 2 * (w₀ - w - (y 0 - x₀) ^ 2) := by
          rw [← hw_id]
          ring
        rw [hmul_id]
        linarith
      have hlin_diff : (4 * x₀ * m + 2 * x₀ * r ^ 2) * y 0 + (2 * r) * y 1 + y 2 -
          ((4 * x₀ * m + 2 * x₀ * r ^ 2) * x₀ + (2 * r) * y₀ + (-m ^ 2 - r ^ 2 * w₀)) =
          (y 2 + m ^ 2 + r ^ 2 * w₀) +
            (4 * x₀ * m * (y 0 - x₀) + 2 * x₀ * r ^ 2 * (y 0 - x₀) + 2 * r * (y 1 - y₀)) := by ring
      have hq0 : q 0 = x₀ := rfl
      have hq1 : q 1 = y₀ := rfl
      simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [hq0, hq1, hqU']
      linarith only [hlin_diff, hyU, hm_le, hfrac_le]
  · refine ⟨lin 0 0 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => f ![0, 0, 1]) h0
      simp [lin] at this
    · intro y hy
      have hyK := A_sub_K hy
      have hw : 0 < 4 - y 0 ^ 2 := by linarith [hyK.1]
      have hd : 0 ≤ y 1 ^ 2 / (4 - y 0 ^ 2) := div_nonneg (sq_nonneg _) hw.le
      have hm : 0 ≤ (max 0 (y 0 ^ 2 - 1)) ^ 2 := sq_nonneg _
      have hyU := hyK.2.2
      simp only [U] at hyU
      simp [lin]
      linarith

private lemma intK_nonempty_diff_mem_convA {p : Fin 3 → ℝ} (hp : p ∈ intK)
    (hnot : ¬ (p 0 ^ 2 ≤ 1 ∧ p 1 = 0)) : p ∈ convexHull ℝ A := by
  have hL : L (p 0) (p 1) < p 2 := hp.2.1
  have hU : p 2 < U (p 0) (p 1) := hp.2.2
  have hx : p 0 ^ 2 ≤ 2 := hp.1.le
  let pL : Fin 3 → ℝ := ![p 0, p 1, L (p 0) (p 1)]
  let pU : Fin 3 → ℝ := ![p 0, p 1, U (p 0) (p 1)]
  have hpL_A : pL ∈ A := by
    refine Or.inl ⟨⟨⟨hx, le_rfl, hL.le.trans hU.le⟩, Or.inl rfl⟩, ?_⟩
    intro hS
    apply hnot
    exact ⟨hS.1, hS.2.1⟩
  have hpU_A : pU ∈ A := by
    refine Or.inl ⟨⟨⟨hx, hL.le.trans hU.le, le_rfl⟩, Or.inr rfl⟩, ?_⟩
    intro hS
    apply hnot
    exact ⟨hS.1, hS.2.1⟩
  have hden : 0 < U (p 0) (p 1) - L (p 0) (p 1) := by linarith
  set t : ℝ := (p 2 - L (p 0) (p 1)) / (U (p 0) (p 1) - L (p 0) (p 1))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) • pL + t • pU = p := by
    ext i
    fin_cases i
    · simp [pL, pU]; ring
    · simp [pL, pU]; ring
    · simp [pL, pU]
      dsimp only [t]
      field_simp [hden.ne']
      ring
  rw [← hcomb]
  exact (convex_convexHull ℝ A) (subset_convexHull ℝ A hpL_A) (subset_convexHull ℝ A hpU_A)
    (by linarith) ht0 (by linarith)

private lemma intK_sub_convA : intK ⊆ convexHull ℝ A := by
  intro p hp
  by_cases hnot : p 0 ^ 2 ≤ 1 ∧ p 1 = 0
  · have hL : p 0 ^ 2 - 2 < p 2 := by
      have := hp.2.1
      rw [L, hnot.2] at this
      linarith
    have hU : p 2 < 0 := by
      have := hp.2.2
      rw [U, hnot.2, max_eq_left (by linarith [hnot.1])] at this
      simp at this
      exact this
    set δ : ℝ := min (1 / 4 : ℝ) (min ((p 2 - (p 0 ^ 2 - 2)) / 2) (-p 2 / 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    set ε : ℝ := min (1 / 2 : ℝ) δ
    have hε_pos : 0 < ε := lt_min (by norm_num) hδ_pos
    have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have hε_L : ε ^ 2 < p 2 - (p 0 ^ 2 - 2) := by
      have h1 : ε ≤ (p 2 - (p 0 ^ 2 - 2)) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hε_U : ε ^ 2 < -p 2 := by
      have h1 : ε ≤ -p 2 / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    let pp : Fin 3 → ℝ := ![p 0, ε, p 2]
    let pm : Fin 3 → ℝ := ![p 0, -ε, p 2]
    have hw : 3 ≤ 4 - p 0 ^ 2 := by linarith [hnot.1]
    have hpp_int : pp ∈ intK := by
      refine ⟨by simp [pp]; linarith [hnot.1], ?_, ?_⟩
      · simp [pp, L]; linarith
      · simp only [pp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, U]
        rw [max_eq_left (by linarith [hnot.1])]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_sub]
        have hd : ε ^ 2 / (4 - p 0 ^ 2) ≤ ε ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg ε]
        linarith
    have hpm_int : pm ∈ intK := by
      refine ⟨by simp [pm]; linarith [hnot.1], ?_, ?_⟩
      · simp [pm, L]; linarith
      · simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, U]
        rw [max_eq_left (by linarith [hnot.1])]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_sub]
        have hd : (-ε) ^ 2 / (4 - p 0 ^ 2) ≤ ε ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg ε]
        linarith
    have hpp_conv := intK_nonempty_diff_mem_convA hpp_int (by intro ⟨_, h1⟩; simp [pp] at h1; linarith)
    have hpm_conv := intK_nonempty_diff_mem_convA hpm_int (by intro ⟨_, h1⟩; simp [pm] at h1; linarith)
    have hmid : (1 / 2 : ℝ) • pp + (1 / 2 : ℝ) • pm = p := by
      ext i
      fin_cases i <;> simp [pp, pm, hnot.2] <;> ring
    rw [← hmid]
    exact (convex_convexHull ℝ A) hpp_conv hpm_conv (by norm_num) (by norm_num) (by norm_num)
  · exact intK_nonempty_diff_mem_convA hp hnot

private lemma S_sub_closure_A : S ⊆ closure A := by
  rintro q ⟨hx1, hy0, hz0⟩
  let seq : ℕ → Fin 3 → ℝ :=
    fun k => ![q 0, 1 / ((k : ℝ) + 2), U (q 0) (1 / ((k : ℝ) + 2))]
  have hseq_A : ∀ k : ℕ, seq k ∈ A := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hw : 3 ≤ 4 - q 0 ^ 2 := by linarith
    have hU_val : U (q 0) (1 / ((k : ℝ) + 2)) = -(1 / ((k : ℝ) + 2)) ^ 2 / (4 - q 0 ^ 2) := by
      rw [U, max_eq_left (by linarith)]
      ring
    have hL_le : L (q 0) (1 / ((k : ℝ) + 2)) ≤ U (q 0) (1 / ((k : ℝ) + 2)) := by
      rw [L, hU_val, neg_div]
      have h1 : (1 / ((k : ℝ) + 2)) ^ 2 ≤ 1 / 4 := by nlinarith
      have h2 : (1 / ((k : ℝ) + 2)) ^ 2 / (4 - q 0 ^ 2) ≤ 1 / 12 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    refine Or.inl ⟨⟨⟨by simp [seq]; linarith, hL_le, le_rfl⟩, Or.inr rfl⟩, ?_⟩
    intro hS
    have : (1 / ((k : ℝ) + 2) : ℝ) = 0 := hS.2.1
    linarith
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds q) := by
    rw [tendsto_pi_nhds]
    intro i
    have ht0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := ht.comp (Filter.tendsto_add_atTop_nat 1)
      convert hcomp using 1
      ext k
      simp only [Function.comp_apply]
      push_cast
      ring
    have hU_eq : (fun k : ℕ => U (q 0) (1 / ((k : ℝ) + 2))) =
        fun k : ℕ => -(1 / ((k : ℝ) + 2)) ^ 2 / (4 - q 0 ^ 2) := by
      ext k
      rw [U, max_eq_left (sub_nonpos.mpr hx1)]
      ring
    have hlim : Filter.Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 2)) ^ 2 / (4 - q 0 ^ 2))
        Filter.atTop (nhds (-0 ^ 2 / (4 - q 0 ^ 2))) :=
      ((ht0.pow 2).neg).div_const (4 - q 0 ^ 2)
    have hlim0 : Filter.Tendsto (fun k : ℕ => U (q 0) (1 / ((k : ℝ) + 2))) Filter.atTop (nhds 0) := by
      rw [hU_eq]
      simpa using hlim
    fin_cases i
    · change Filter.Tendsto (fun _ : ℕ => q 0) Filter.atTop (nhds (q 0))
      exact tendsto_const_nhds
    · change Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (q 1))
      rw [hy0]
      exact ht0
    · change Filter.Tendsto (fun k : ℕ => U (q 0) (1 / ((k : ℝ) + 2))) Filter.atTop (nhds (q 2))
      rw [hz0]
      exact hlim0
  exact mem_closure_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_A)

private lemma hyp3 : frontier (convexHull ℝ A) ⊆ closure A := by
  intro p hp
  have hp_cl : p ∈ closure (convexHull ℝ A) := hp.1
  have hp_not_int : p ∉ interior (convexHull ℝ A) := hp.2
  have hpK : p ∈ K := (isClosed_K.closure_subset_iff.mpr (convexHull_min A_sub_K convex_K)) hp_cl
  have hp_not_intK : p ∉ intK := fun h => hp_not_int (interior_maximal intK_sub_convA isOpen_intK h)
  have hpB : p ∈ bdryK := by
    refine ⟨hpK, ?_⟩
    by_contra hnot
    push Not at hnot
    exact hp_not_intK ⟨x_sq_lt_two_of_K hpK,
      lt_of_le_of_ne hpK.2.1 (Ne.symm hnot.1),
      lt_of_le_of_ne hpK.2.2 hnot.2⟩
  by_cases hS : p ∈ S
  · exact S_sub_closure_A hS
  · exact subset_closure (Or.inl ⟨hpB, hS⟩)

end Mo383820Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383820.main) := by
  intro hmain
  have hclosed := hmain 3 Mo383820Disproof.A Mo383820Disproof.hyp1
    Mo383820Disproof.hyp2 Mo383820Disproof.hyp3
  have h1_cl : (![1, 0, 0] : Fin 3 → ℝ) ∈ closure Mo383820Disproof.A :=
    Mo383820Disproof.S_sub_closure_A ⟨by norm_num, rfl, rfl⟩
  rw [hclosed.closure_eq] at h1_cl
  rcases h1_cl with ⟨_, hnotS⟩ | hEq0
  · exact hnotS ⟨by norm_num, rfl, rfl⟩
  · have := congrFun hEq0 0
    norm_num at this

