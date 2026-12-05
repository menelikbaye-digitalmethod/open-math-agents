import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The division-polynomial abscissas have a positive quadratic height limit.

The approximate parallelogram law and its coordinate formulas are from
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H1`. -/

namespace WeierstrassCurve.Affine

section AdditionFormulas
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]

lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end AdditionFormulas

namespace Point
section AffineCoordinates
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]

lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end AffineCoordinates
end Point

section FiniteFibers
variable {F : Type*} [Field F] {W : Affine F}
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_ofPred_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this

end FiniteFibers
end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1

    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight

noncomputable def Point.mwHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.mwHeight_eq_logHeight, Q.mwHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]

theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end NaiveHeight

section Northcott

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.mwHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.mwHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

end Northcott
end WeierstrassCurve.Affine

namespace SilvermanNaiveHeight

open Filter Topology Real

/-- Dyadic rescaling removes the bounded error in the parallelogram law. -/
private lemma quadratic_approximation {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (h₀ : h 0 = 0) (hpos : ∀ Q, 0 ≤ h Q) (C : ℝ)
    (hpar : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) :
    ∃ q : G → ℝ, (∀ Q, 0 ≤ q Q) ∧ (∀ Q, |h Q - q Q| ≤ C / 3) ∧
      ∀ Q (n : ℕ), q (n • Q) = (n : ℝ)^2 * q Q := by
  let a (Q : G) (k : ℕ) := h (2 ^ k • Q) / (4 : ℝ)^k
  have hpow (k : ℕ) : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hstep (Q : G) (k : ℕ) :
      dist (a Q k) (a Q (k + 1)) ≤ C / (4 : ℝ)^(k + 1) := by
    have H := hpar (2 ^ k • Q) (2 ^ k • Q)
    rw [sub_self, h₀, add_zero, ← two_nsmul, smul_smul, ← pow_succ'] at H
    rw [dist_comm, Real.dist_eq]
    have heq : a Q (k + 1) - a Q k =
        (h (2 ^ (k + 1) • Q) - 2 * (h (2 ^ k • Q) + h (2 ^ k • Q))) / (4 : ℝ)^(k + 1) := by
      dsimp [a]
      rw [pow_succ (4 : ℝ)]
      field_simp [hpow k]
      ring
    rw [heq, abs_div, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (k + 1))]
    exact div_le_div_of_nonneg_right H (by positivity)
  have heq (k : ℕ) : C / (4 : ℝ)^(k + 1) = C / 4 * (1 / 4 : ℝ)^k := by
    rw [one_div, inv_pow, pow_succ]
    field_simp [hpow k]
  have hg : HasSum (fun k : ℕ => (1 / 4 : ℝ)^k) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : HasSum (fun k : ℕ => C / (4 : ℝ)^(k + 1)) (C / 3) := by
    simp_rw [heq]
    have hc : (C / 4) * (1 - 1 / 4 : ℝ)⁻¹ = C / 3 := by
      norm_num
      field_simp
    exact hc ▸ hg.mul_left (C / 4)
  have hlim (Q : G) : ∃ c, Tendsto (a Q) atTop (𝓝 c) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (hstep Q) hs.summable)
  choose q hq using hlim
  have hq₀ : q 0 = 0 := by
    refine tendsto_nhds_unique (hq 0) ?_
    simp [a, h₀]
  have hqpar (P Q : G) : q (P + Q) + q (P - Q) = 2 * (q P + q Q) := by
    have hlim := (((hq (P + Q)).add (hq (P - Q))).sub
      (((hq P).add (hq Q)).const_mul 2)).abs
    have hzero : Tendsto (fun k : ℕ => C / (4 : ℝ)^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hz := le_of_tendsto_of_tendsto' hlim hzero (fun k => by
      dsimp only [Pi.add_apply, Pi.sub_apply, a]
      rw [← add_div, ← add_div, ← mul_div_assoc, ← sub_div, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ)^k), smul_add, smul_sub]
      exact div_le_div_of_nonneg_right (hpar _ _) (by positivity))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  refine ⟨q, fun Q => ge_of_tendsto' (hq Q) (fun k => div_nonneg (hpos _) (by positivity)),
    fun Q => ?_, fun Q n => ?_⟩
  · have hb := dist_le_tsum_of_dist_le_of_tendsto₀ _ (hstep Q) hs.summable (hq Q)
    simpa [Real.dist_eq, a, hs.tsum_eq] using hb
  · induction n using Nat.twoStepInduction with
    | zero => simp [hq₀]
    | one => simp
    | more n hn hs =>
      have he := hqpar ((n + 1) • Q) Q
      have ha : (n + 1) • Q + Q = (n + 2) • Q := by
        change (n + 1) • Q + Q = ((n + 1) + 1) • Q
        simp only [add_nsmul, one_nsmul]
      have hb : (n + 1) • Q - Q = n • Q := by rw [add_nsmul, one_nsmul, add_sub_cancel_right]
      rw [ha, hb, hn, hs] at he
      push_cast at he ⊢
      linarith

private lemma tendsto_height_ratio {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (h₀ : h 0 = 0) (hpos : ∀ Q, 0 ≤ h Q) [Northcott h]
    (C : ℝ) (hpar : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C)
    (P : G) (hinj : Function.Injective (fun n : ℕ => n • P)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => h (n • P) / (n : ℝ)^2) atTop (𝓝 c) := by
  obtain ⟨q, hq_nonneg, hq_bound, hq_mul⟩ := quadratic_approximation h h₀ hpos C hpar
  refine ⟨q P, lt_of_le_of_ne (hq_nonneg P) ?_, ?_⟩
  · intro hzero
    have hfinite := Northcott.finite_le (h := h) (C / 3)
    apply Set.infinite_range_of_injective hinj
    apply hfinite.subset
    rintro Q ⟨n, rfl⟩
    have hb := hq_bound (n • P)
    rw [hq_mul, ← hzero, mul_zero, sub_zero, abs_of_nonneg (hpos _)] at hb
    exact hb
  · have hsmall : Tendsto (fun n : ℕ => (C / 3) / (n : ℝ)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have hc : Tendsto (fun _ : ℕ => q P) atTop (𝓝 (q P)) := tendsto_const_nhds
    have hlow := hc.sub hsmall
    have hhigh := hc.add hsmall
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have h := (abs_le.mp (hq_bound (n • P))).1
      rw [hq_mul] at h
      have hn' : 0 < (n : ℝ)^2 := by positivity
      exact (le_div_iff₀ hn').2 (by field_simp [hn'.ne']; linarith)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have h := (abs_le.mp (hq_bound (n • P))).2
      rw [hq_mul] at h
      have hn' : 0 < (n : ℝ)^2 := by positivity
      exact (div_le_iff₀ hn').2 (by field_simp [hn'.ne']; linarith)

open WeierstrassCurve Affine.Point Polynomial

private noncomputable abbrev xCoord {E : WeierstrassCurve ℚ} (P : E.toAffine.Point) : ℚ := P.xRep 0

private def completedY {E : WeierstrassCurve ℚ} : E.toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

private def threeValue (E : WeierstrassCurve ℚ) (u : ℚ) : ℚ :=
  3 * u ^ 4 + E.b₂ * u ^ 3 + 3 * E.b₄ * u ^ 2 + 3 * E.b₆ * u + E.b₈

private lemma secant_formulas {E : WeierstrassCurve ℚ} {P Q : E.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : xCoord P ≠ xCoord Q) :
    P + Q ≠ 0 ∧ P - Q ≠ 0 ∧
    (xCoord (P - Q) - xCoord (P + Q)) * (xCoord P - xCoord Q)^2 =
      completedY P * completedY Q ∧
    (xCoord P - xCoord (P + Q)) * (xCoord (P - Q) - xCoord P) *
      (xCoord P - xCoord Q)^2 =
        threeValue E (xCoord P) + (xCoord Q - xCoord P) * (completedY P)^2 := by
  rcases P with _ | ⟨u, v, hu⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨s, t, hs⟩
  · exact (hQ rfl).elim
  change u ≠ s at hne
  have hp := xRep_add_of_X_ne hu hs hne
  have hm := xRep_sub_of_X_ne hu hs hne
  have hp1 := congrFun hp (1 : Fin 2)
  have hm1 := congrFun hm (1 : Fin 2)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hp1 hm1
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · rw [h, xRep_zero] at hp1
    norm_num at hp1
  · rw [h, xRep_zero] at hm1
    norm_num at hm1
  · simp only [xCoord, xRep_some, hp, hm, Matrix.cons_val_zero, completedY]
    field_simp [sub_ne_zero.mpr hne]
    ring
  · obtain ⟨c, _, hc⟩ := sym2x_add_sub_eq_addSubMap_sym2x (.some u v hu) (.some s t hs)
    rw [sym2x_eq, addSubMap_sym2x_some_some] at hc
    have hc2 : c = (u - s)^2 := by
      simpa [Pi.smul_apply, smul_eq_mul, hp1, hm1] using congrFun hc (2 : Fin 3)
    have hc0 : c * (xCoord (.some u v hu + .some s t hs) *
        xCoord (.some u v hu - .some s t hs)) =
        (u * s)^2 - E.b₄ * (u * s) - E.b₆ * (u + s) - E.b₈ := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc (0 : Fin 3)
    have hc1 : c * (xCoord (.some u v hu + .some s t hs) +
        xCoord (.some u v hu - .some s t hs)) =
        2 * (u + s) * (u * s) + E.b₂ * (u * s) + E.b₄ * (u + s) + E.b₆ := by
      simpa [Pi.smul_apply, smul_eq_mul, hp1, hm1] using congrFun hc (1 : Fin 3)
    rw [hc2] at hc0 hc1
    have hd := Affine.den_duplication_eq hu.1
    change 4 * u ^ 3 + E.b₂ * u ^ 2 + 2 * E.b₄ * u + E.b₆ =
      (2 * v + E.a₁ * u + E.a₃)^2 at hd
    change (u - _) * (_ - u) * (u - s)^2 =
      threeValue E u + (s - u) * (2 * v + E.a₁ * u + E.a₃)^2
    unfold threeValue
    linear_combination -hc0 + u * hc1 + (s - u) * hd

private lemma double_formulas {E : WeierstrassCurve ℚ} {P : E.toAffine.Point}
    (h : completedY P ≠ 0) :
    P + P ≠ 0 ∧
    xCoord (P + P) = xCoord P - threeValue E (xCoord P) / (completedY P)^2 ∧
    completedY (P + P) =
      ((6 * xCoord P ^ 2 + E.b₂ * xCoord P + E.b₄) * threeValue E (xCoord P) -
        (completedY P)^4) / (completedY P)^3 := by
  rcases P with _ | ⟨u, v, hu⟩
  · exact (h rfl).elim
  let d := 2 * v + E.a₁ * u + E.a₃
  change d ≠ 0 at h
  have hy : v ≠ E.toAffine.negY u v := by
    intro he
    rw [Affine.negY] at he
    apply h
    dsimp [d]
    linarith
  have hrep := xRep_add_self_of_Y_ne hu hy
  rw [Affine.den_duplication_eq hu.1] at hrep
  have hx : xCoord (.some u v hu + .some u v hu) = u - threeValue E u / d^2 := by
    rw [xCoord, hrep, Matrix.cons_val_zero]
    change (u^4 - E.b₄ * u^2 - 2 * E.b₆ * u - E.b₈) / d^2 = _
    have hd := Affine.den_duplication_eq hu.1
    change _ = d^2 at hd
    unfold threeValue
    field_simp [h]
    linear_combination u * hd
  refine ⟨fun he => ?_, hx, ?_⟩
  · have he' := congrFun hrep (1 : Fin 2)
    rw [he, xRep_zero] at he'
    norm_num at he'
  · let L := E.toAffine.slope u u v v
    let u' := E.toAffine.addX u u L
    have hL : 2 * L + E.a₁ = (6 * u^2 + E.b₂ * u + E.b₄) / d := by
      dsimp only [L]
      rw [Affine.slope_of_Y_ne rfl hy, Affine.negY]
      rw [show v - (-v - E.a₁ * u - E.a₃) = d by dsimp [d]; ring]
      field_simp [h]
      simp only [b₂, b₄, d]
      ring
    have hu' : u' = u - threeValue E u / d^2 := by
      simpa only [xCoord, add_self_of_Y_ne hy, xRep_some, Matrix.cons_val_zero] using hx
    rw [add_self_of_Y_ne hy]
    change 2 * E.toAffine.addY u u v L + E.a₁ * u' + E.a₃ =
      ((6 * u^2 + E.b₂ * u + E.b₄) * threeValue E u - d^4) / d^3
    have hline : 2 * E.toAffine.addY u u v L + E.a₁ * u' + E.a₃ =
        -((2 * L + E.a₁) * (u' - u) + d) := by
      simp only [d, u', Affine.addY, Affine.negAddY, Affine.negY]
      ring
    rw [hline, hL, hu']
    field_simp [h]
    ring

private lemma ψ_two_value (E : WeierstrassCurve ℚ) {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    (E.ψ 2).evalEval x y = completedY (.some x y h) := by
  rw [ψ_two, ψ₂]
  simp [Polynomial.evalEval, Affine.polynomialY, completedY]
  ring

private lemma ψ_three_value (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 3).evalEval x y = threeValue E x := by
  rw [ψ_three, Polynomial.evalEval_C, Ψ₃]
  simp [threeValue]

-- The polynomial identity for the fourth division polynomial is from
-- EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2.
private lemma ψ_four_value (E : WeierstrassCurve ℚ) {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    let d := completedY (.some x y h)
    (E.ψ 4).evalEval x y =
      d * ((6 * x^2 + E.b₂ * x + E.b₄) * threeValue E x - d^4) := by
  intro d
  have hd := Affine.den_duplication_eq h.1
  change _ = d^2 at hd
  have hb : E.b₂ * E.b₆ - E.b₄ ^ 2 = 4 * E.b₈ := by
    simp only [b₂, b₄, b₆, b₈]
    ring
  have hpre :
      (6 * x^2 + E.b₂ * x + E.b₄) * threeValue E x - d^4 =
        2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
          10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x +
          (E.b₄ * E.b₈ - E.b₆ ^ 2) := by
    rw [show d^4 = (d^2)^2 by ring, ← hd, threeValue]
    linear_combination x^2 * hb
  rw [ψ_four, evalEval_mul, evalEval_C, ← ψ_two, ψ_two_value E h, hpre, preΨ₄]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- The odd recurrence expresses the odd-indexed terms through differences of
consecutive abscissas. The even recurrence expresses the even-indexed terms
through the completed ordinates. The secant and tangent formulas then recover
the abscissas of the multiples. -/
private lemma division_abscissa (E : WeierstrassCurve ℚ) (x y : ℚ)
    (h : E.toAffine.Nonsingular x y)
    (hnz : ∀ i : ℤ, i ≠ 0 → (E.ψ i).evalEval x y ≠ 0) :
    let P : E.toAffine.Point := .some x y h
    ∀ n : ℕ, n ≠ 0 →
      n • P ≠ 0 ∧ xCoord (n • P) =
        (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2 := by
  intro P
  let w (k : ℤ) : ℚ := (E.ψ k).evalEval x y
  let D (k : ℤ) : ℚ := x - w (k + 1) * w (k - 1) / (w k)^2
  let A (k : ℤ) : E.toAffine.Point := k • P
  let Good (k : ℤ) : Prop := A k ≠ 0 ∧ xCoord (A k) = D k
  have hw (k : ℤ) (hk : k ≠ 0) : w k ≠ 0 := hnz k hk
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hw2 : w 2 = completedY P := ψ_two_value E h
  have hw3 : w 3 = threeValue E x := ψ_three_value E x y
  have hP : P ≠ 0 := by simp [P, zero_def]
  have hPx : xCoord P = x := rfl
  have hA1 : A 1 = P := one_zsmul P
  have hA2 : A 2 = P + P := two_zsmul P
  have hadd (i j : ℤ) : A (i + j) = A i + A j := add_zsmul P i j
  have hsub (i j : ℤ) : A (i - j) = A i - A j := sub_zsmul P i j
  have hφ (k : ℤ) (hk : k ≠ 0) :
      (E.φ k).evalEval x y / (w k)^2 = D k := by
    rw [WeierstrassCurve.φ, evalEval_sub, evalEval_mul, evalEval_mul, evalEval_pow,
      evalEval_C, Polynomial.eval_X]
    change (x * (w k)^2 - w (k + 1) * w (k - 1)) / (w k)^2 = _
    rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hw k hk))]
  have hprod (k : ℤ) (hk : k ≠ 0) : w (k + 1) * w (k - 1) = (x - D k) * (w k)^2 := by
    dsimp only [D]
    rw [sub_sub_cancel, div_mul_cancel₀ _ (pow_ne_zero 2 (hw k hk))]
  have hodd (k : ℤ) (hk : 1 ≤ k) :
      w (2 * k + 1) = (D k - D (k + 1)) * (w k)^2 * (w (k + 1))^2 := by
    have hp := hprod (k + 1) (by omega)
    rw [show k + 1 + 1 = k + 2 by omega, add_sub_cancel_right] at hp
    have hr := congrArg (Polynomial.evalEval x y) (E.ψ_odd k)
    simp only [evalEval_sub, evalEval_mul, evalEval_pow] at hr
    change w (2 * k + 1) = w (k + 2) * (w k)^3 - w (k - 1) * (w (k + 1))^3 at hr
    calc
      w (2 * k + 1) =
          (w (k + 2) * w k) * (w k)^2 -
          (w (k + 1) * w (k - 1)) * (w (k + 1))^2 := by rw [hr]; ring
      _ = _ := by rw [hp, hprod k (by omega)]; ring
  have hDne (k : ℤ) (hk : 2 ≤ k) : D k ≠ x := by
    intro he
    have hz : w (k + 1) * w (k - 1) / (w k)^2 = 0 := sub_eq_self.mp he
    exact div_ne_zero (mul_ne_zero (hw _ (by omega)) (hw _ (by omega)))
      (pow_ne_zero 2 (hw k (by omega))) hz
  have hg1 : Good 1 := by
    change A 1 ≠ 0 ∧ xCoord (A 1) = D 1
    simp [hA1, hP, hPx, D, hw0]
  have ht : completedY P ≠ 0 := hw2 ▸ hw 2 (by decide)
  have hd := double_formulas ht
  have hg2 : Good 2 := by
    change A 2 ≠ 0 ∧ xCoord (A 2) = D 2
    rw [hA2]
    refine ⟨hd.1, ?_⟩
    have hx := hd.2.1
    rw [hPx, ← hw2] at hx
    simpa [D, hw1, hw3] using hx
  have h4 : w 4 = (w 2)^4 * completedY (A 2) := by
    change (E.ψ 4).evalEval x y = _
    rw [ψ_four_value E h, hA2, hd.2.2, hPx, hw2]
    change completedY P * _ = _
    field_simp [ht]
    ring
  have hsecant (k : ℤ) (hk : 2 ≤ k) (hm : Good (k - 1)) (h0 : Good k) (hp : Good (k + 1)) :
      (D (k - 1) - D (k + 1)) * (D k - x)^2 = completedY (A k) * w 2 ∧
      (D k - D (k + 1)) * (D (k - 1) - D k) * (D k - x)^2 =
        threeValue E (D k) + (x - D k) * (completedY (A k))^2 := by
    have hx : xCoord (A 1) = x := by rw [hA1, hPx]
    have hn : xCoord (A k) ≠ xCoord (A 1) := by rw [h0.2, hx]; exact hDne k hk
    have hs := (secant_formulas h0.1 hg1.1 hn).2.2
    rw [← hadd, ← hsub, hx, h0.2, hp.2, hm.2, hA1, ← hw2] at hs
    exact hs
  have heven (k : ℤ) (hk : 2 ≤ k) (hm : Good (k - 1)) (h0 : Good k) (hp : Good (k + 1)) :
      w (2 * k) = (w k)^4 * completedY (A k) := by
    have hf := (hsecant k hk hm h0 hp).1
    have hm' := hprod (k - 1) (by omega)
    rw [sub_add_cancel, show k - 1 - 1 = k - 2 by omega] at hm'
    have hp' := hprod (k + 1) (by omega)
    rw [show k + 1 + 1 = k + 2 by omega, add_sub_cancel_right] at hp'
    have hr := congrArg (Polynomial.evalEval x y) (E.ψ_even k)
    simp only [evalEval_mul, evalEval_sub, evalEval_pow, ← ψ_two] at hr
    change w (2 * k) * w 2 =
      (w (k - 1))^2 * w k * w (k + 2) - w (k - 2) * w k * (w (k + 1))^2 at hr
    apply mul_right_cancel₀ (hw 2 (by decide))
    calc
      w (2 * k) * w 2 =
          (w (k + 2) * w k) * (w (k - 1))^2 -
          (w k * w (k - 2)) * (w (k + 1))^2 := by rw [hr]; ring
      _ = (D (k - 1) - D (k + 1)) * (w (k + 1) * w (k - 1))^2 := by
        rw [hm', hp']
        ring
      _ = (w k)^4 * ((D (k - 1) - D (k + 1)) * (D k - x)^2) := by
        rw [hprod k (by omega)]
        ring
      _ = _ := by rw [hf, mul_assoc]
  have heven' (k : ℤ) (hk : 1 ≤ k)
      (hg : 3 ≤ k → Good (k - 1) ∧ Good k ∧ Good (k + 1)) :
      w (2 * k) = (w k)^4 * completedY (A k) := by
    by_cases h1 : k = 1
    · subst k
      norm_num [hw1, hA1, hw2]
    by_cases h2 : k = 2
    · subst k
      exact h4
    obtain ⟨hm, h0, hp⟩ := hg (by omega)
    exact heven k (by omega) hm h0 hp
  suffices hall : ∀ n : ℕ, n ≠ 0 → Good (n : ℤ) by
    intro n hn
    obtain ⟨hnp, hx⟩ := hall n hn
    change A (n : ℤ) ≠ 0 ∧ xCoord (A (n : ℤ)) = _
    exact ⟨hnp, hx.trans (hφ n (by omega)).symm⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsmall (j : ℤ) (hj : 1 ≤ j) (hj' : j < (n : ℤ)) : Good j := by
      have hjc : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      rw [← hjc]
      exact ih _ (by omega) (by omega)
    by_cases h1 : n = 1
    · subst n
      exact hg1
    by_cases h2 : n = 2
    · subst n
      exact hg2
    obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, (n : ℤ) = 2 * k ∨ (n : ℤ) = 2 * k + 1 :=
      ⟨(n : ℤ) / 2, by omega⟩
    · rw [hk]
      have hkm := hsmall (k - 1) (by omega) (by omega)
      have hg := hsmall k (by omega) (by omega)
      have hkp := hsmall (k + 1) (by omega) (by omega)
      have hwe := heven k (by omega) hkm hg hkp
      have hty : completedY (A k) ≠ 0 := by
        intro hz
        exact hw (2 * k) (by omega) (by rw [hwe, hz, mul_zero])
      have hdup := double_formulas hty
      rw [← hadd, show k + k = 2 * k by omega, hg.2] at hdup
      refine ⟨hdup.1, hdup.2.1.trans ?_⟩
      have hm := hodd (k - 1) (by omega)
      rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega, sub_add_cancel] at hm
      have hp := hodd k (by omega)
      have hb := (hsecant k (by omega) hkm hg hkp).2
      have hnum : w (2 * k + 1) * w (2 * k - 1) =
          (threeValue E (D k) + (x - D k) * (completedY (A k))^2) * (w k)^8 := by
        rw [hm, hp]
        calc
          _ = (D k - D (k + 1)) * (D (k - 1) - D k) *
                (w (k + 1) * w (k - 1))^2 * (w k)^4 := by ring
          _ = (D k - D (k + 1)) * (D (k - 1) - D k) * (D k - x)^2 * (w k)^8 := by
            rw [hprod k (by omega)]
            ring
          _ = _ := by rw [hb]
      change _ = x - w (2 * k + 1) * w (2 * k - 1) / (w (2 * k))^2
      rw [hnum, hwe]
      field_simp [hw k (by omega), hty]
      ring
    · rw [hk]
      have hg := hsmall k (by omega) (by omega)
      have hp := hsmall (k + 1) (by omega) (by omega)
      have hwo := hodd k (by omega)
      have hne : D k ≠ D (k + 1) := by
        intro hz
        exact hw (2 * k + 1) (by omega) (by rw [hwo, hz, sub_self, zero_mul, zero_mul])
      have hx : xCoord (A (k + 1)) ≠ xCoord (A k) := by
        rw [hp.2, hg.2]
        exact hne.symm
      have hs := secant_formulas hp.1 hg.1 hx
      rw [← hadd, ← hsub, show k + 1 + k = 2 * k + 1 by omega,
        show k + 1 - k = 1 by omega, hp.2, hg.2, hA1, hPx] at hs
      have hwm := heven' k (by omega) (fun hk' =>
        ⟨hsmall _ (by omega) (by omega), hg, hp⟩)
      have hwp := heven' (k + 1) (by omega) (fun hk' =>
        ⟨by simpa only [add_sub_cancel_right] using hg, hp, hsmall _ (by omega) (by omega)⟩)
      refine ⟨hs.1, ?_⟩
      have HF := (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))).2 hs.2.2.1
      calc
        xCoord (A (2 * k + 1)) =
            x - (completedY (A (k + 1)) * completedY (A k)) / (D (k + 1) - D k)^2 := by
          linarith
        _ = D (2 * k + 1) := by
          change _ = x - w (2 * k + 1 + 1) * w (2 * k + 1 - 1) / (w (2 * k + 1))^2
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, add_sub_cancel_right, hwm, hwp, hwo]
          field_simp [hw k (by omega), hw (k + 1) (by omega), sub_ne_zero.mpr hne,
            sub_ne_zero.mpr hne.symm]
          ring

end SilvermanNaiveHeight

open SilvermanNaiveHeight WeierstrassCurve Filter Topology Real in
theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro E x y hΔ hE hnz
  dsimp only
  let hns : E.toAffine.Nonsingular x y :=
    (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hE
  let P : E.toAffine.Point := .some x y hns
  have hcoords := division_abscissa E x y hns hnz
  have hinj : Function.Injective (fun n : ℕ => n • P) := by
    intro m n hmn
    wlog hle : m ≤ n generalizing m n
    · exact (this hmn.symm (by omega)).symm
    by_contra hne
    have hz : (n - m) • P = 0 := by
      apply add_right_cancel (b := m • P)
      simpa only [← add_nsmul, Nat.sub_add_cancel hle, zero_add] using hmn.symm
    exact (hcoords (n - m) (by omega)).1 hz
  let : E.toAffine.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law E.toAffine
  obtain ⟨c, hc, hlim⟩ :=
    tendsto_height_ratio Affine.Point.mwHeight (by simp [Affine.Point.mwHeight])
      (fun Q => Height.logHeight_nonneg Q.xRep) C hC P hinj
  refine ⟨c, hc, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Affine.Point.mwHeight_eq_logHeight₁]
  change Height.logHeight₁ (xCoord (n • P)) / (n : ℝ)^2 = _
  rw [(hcoords n hn.ne').2, Rat.logHeight₁_eq_log_max]
  have hAbs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [Nat.cast_max, hAbs]
