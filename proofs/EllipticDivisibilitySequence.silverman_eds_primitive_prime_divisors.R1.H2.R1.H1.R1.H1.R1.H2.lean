import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The archimedean height of the abscissa of a rational elliptic-curve multiple is subquadratic. -/

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]


-- adapted from `addX_of_X_ne` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]


-- adapted from `den_duplication_eq` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


-- adapted from `den_duplication_eq_zero_iff` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


-- adapted from `den_duplication_ne_zero_or_num_duplication_ne_zero` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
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


-- adapted from `addX_self_of_Y_ne` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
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


end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]


-- adapted from `xRep_add_self_of_Y_ne` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]


-- adapted from `xRep_add_of_X_ne` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]


-- adapted from `xRep_sub_of_X_ne` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end MLPoint
end Point


end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

-- adapted from `sym2x_eq` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)


open Nat in
-- adapted from `sym2x_self_eq_addSubMap` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}


-- adapted from `addSubMap_sym2x_some_some` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring


-- adapted from `addSubMap_sym2x_some_self` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]


-- adapted from `sym2x_add_self_zero` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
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


-- adapted from `sym2x_add_sub_eq_addSubMap_sym2x` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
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

-- adapted from `Point.mwHeight_eq_logHeight` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

-- adapted from `Point.mwHeight_eq_logHeight₁` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

-- adapted from `abs_logHeight_sym2x_sub_le` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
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


-- adapted from `approx_parallelogram_law` in WeierstrassCurve.Affine.NumberField.weakBSD.R1.H1.lean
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

end WeierstrassCurve.Affine
open WeierstrassCurve.Affine in
private lemma height_bound {E : WeierstrassCurve ℚ} [E.IsElliptic] (P : E.toAffine.Point) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n • P).mwHeight ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨D, hD⟩ := approx_parallelogram_law E.toAffine
  let h (n : ℕ) : ℝ := (n • P).mwHeight
  let C := max 1 (P.mwHeight + |D|)
  have hC : 0 < C := (zero_lt_one : (0:ℝ) < 1).trans_le (le_max_left _ _)
  have hc : P.mwHeight + |D| ≤ C := le_max_right _ _
  have hd : D ≤ |D| := le_abs_self D
  have h0 : h 0 = 0 := by simp [h, Point.mwHeight_eq_logHeight₁]
  have h1 : h 1 = P.mwHeight := by simp [h]
  have step (n : ℕ) : h (n + 2) + h n - 2 * h (n + 1) ≤ 2 * C := by
    have plus : (n + 1) • P + P = (n + 2) • P := (succ_nsmul P (n+1)).symm
    have minus : (n + 1) • P - P = n • P := by simp [succ_nsmul]
    have hh := (le_abs_self _).trans (hD ((n + 1) • P) P)
    rw [plus, minus] at hh
    change h (n + 2) + h n - 2 * (h (n + 1) + P.mwHeight) ≤ D at hh
    linarith [abs_nonneg D]
  have diff (n : ℕ) : h (n + 1) - h n ≤ C * (2 * (n : ℝ) + 1) := by
    induction n with
    | zero => rw [h0, h1]; simp; linarith [abs_nonneg D]
    | succ n ih =>
      push_cast
      linarith [step n]
  refine ⟨C, hC, ?_⟩
  intro n
  change h n ≤ _
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast
    nlinarith [diff n]

namespace ArchimedeanEDS

private lemma ward_aux_even (a b c d e f g u v : ℚ)
    (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) (hu : u ≠ 0)
    (ha : e * a = d * b * u ^ 2 - v * c ^ 2)
    (hf : f * b = e * c * u ^ 2 - v * d ^ 2)
    (hg : g * c = f * d * u ^ 2 - v * e ^ 2) :
    ((d ^ 2 * e * g - c * e * f ^ 2) / u) *
        ((b ^ 2 * c * e - a * c * d ^ 2) / u) =
      (f * d ^ 3 - c * e ^ 3) * (e * c ^ 3 - b * d ^ 3) * u ^ 2 -
        v * ((c ^ 2 * d * f - b * d * e ^ 2) / u) ^ 2 := by
  rw [show a = _ from (eq_div_iff he).mpr (by simpa [mul_comm] using ha),
      show g = _ from (eq_div_iff hc).mpr hg, show f = _ from (eq_div_iff hb).mpr hf]
  field_simp
  ring

private lemma ward_aux_odd (b c d e f g u v : ℚ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0)
    (hf : f * b = e * c * u ^ 2 - v * d ^ 2)
    (hg : g * c = f * d * u ^ 2 - v * e ^ 2) :
    (g * e ^ 3 - d * f ^ 3) * (e * c ^ 3 - b * d ^ 3) =
      ((d ^ 2 * e * g - c * e * f ^ 2) / u) *
        ((c ^ 2 * d * f - b * d * e ^ 2) / u) * u ^ 2 -
        v * (f * d ^ 3 - c * e ^ 3) ^ 2 := by
  rw [show g = _ from (eq_div_iff hc).mpr hg, show f = _ from (eq_div_iff hb).mpr hf]
  field_simp
  ring

private lemma ward_two (w : ℤ → ℚ) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (hneg : ∀ i, w (-i) = -w i) (hnz : ∀ i, i ≠ 0 → w i ≠ 0)
    (hev : ∀ k, w (2 * k) * w 2 =
      w (k - 1) ^ 2 * w k * w (k + 2) - w (k - 2) * w k * w (k + 1) ^ 2)
    (hod : ∀ k, w (2 * k + 1) =
      w (k + 2) * w k ^ 3 - w (k - 1) * w (k + 1) ^ 3) :
    ∀ n : ℕ, w ((n : ℤ) + 2) * w ((n : ℤ) - 2) =
      w ((n : ℤ) + 1) * w ((n : ℤ) - 1) * w 2 ^ 2 - w 3 * w n ^ 2 := by
  let R (n : ℤ) : Prop := w (n + 2) * w (n - 2) =
    w (n + 1) * w (n - 1) * w 2 ^ 2 - w 3 * w n ^ 2
  change ∀ n : ℕ, R n
  have hu := hnz 2 (by decide)
  have hE (k : ℤ) : w (2 * k) =
      (w (k - 1) ^ 2 * w k * w (k + 2) - w (k - 2) * w k * w (k + 1) ^ 2) / w 2 :=
    (eq_div_iff hu).mpr (hev k)
  have h5 : w 5 = w 4 * w 2 ^ 3 - w 3 ^ 3 := by simpa [h1] using hod 2
  have h6 : w 6 = (w 2 ^ 2 * w 3 * w 5 - w 3 * w 4 ^ 2) / w 2 := by
    simpa [h1] using hE 3
  have h7 : w 7 = w 5 * w 3 ^ 3 - w 2 * w 4 ^ 3 := by simpa using hod 3
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 6
    · interval_cases n
      · norm_num [R, hneg, h0, h1]
        ring
      · norm_num [R, hneg, h0, h1]
      · norm_num [R, h0, h1]
      · norm_num [R, h1, h5]
        ring
      · norm_num [R, h1, h6]
        field_simp
      · norm_num [R, h6, h7]
        field_simp
        rw [h5]
        ring
    · let k : ℕ := n / 2
      let j : ℤ := k
      have hk : 3 ≤ k := by omega
      have hj : (3 : ℤ) ≤ j := by dsimp [j]; exact_mod_cast hk
      have hm : R (j - 1) := by
        convert ih (k - 1) (by omega) using 1
        exact (Int.ofNat_sub (by omega : 1 ≤ k)).symm
      have hM : R j := ih k (by omega)
      have hp : R (j + 1) := by simpa [j, Nat.cast_add] using ih (k + 1) (by omega)
      have ha : w (j + 1) * w (j - 3) =
          w j * w (j - 2) * w 2 ^ 2 - w 3 * w (j - 1) ^ 2 := by
        simpa only [R, show j - 1 + 2 = j + 1 by ring,
          show j - 1 - 2 = j - 3 by ring, show j - 1 + 1 = j by ring,
          show j - 1 - 1 = j - 2 by ring] using hm
      have hg : w (j + 3) * w (j - 1) =
          w (j + 2) * w j * w 2 ^ 2 - w 3 * w (j + 1) ^ 2 := by
        simpa only [R, show j + 1 + 2 = j + 3 by ring,
          show j + 1 - 2 = j - 1 by ring, show j + 1 + 1 = j + 2 by ring,
          show j + 1 - 1 = j by ring] using hp
      have hb := hnz (j - 2) (by omega)
      have hc := hnz (j - 1) (by omega)
      have he := hnz (j + 1) (by omega)
      have prevE := hE (j - 1)
      have prevO := hod (j - 1)
      have nextE := hE (j + 1)
      have nextO := hod (j + 1)
      simp only [show j - 1 - 1 = j - 2 by ring, show j - 1 + 2 = j + 1 by ring,
        show j - 1 - 2 = j - 3 by ring, show j - 1 + 1 = j by ring,
        show 2 * (j - 1) = 2 * j - 2 by ring] at prevE prevO
      rw [show 2 * j - 2 + 1 = 2 * j - 1 by ring] at prevO
      simp only [show j + 1 - 1 = j by ring, show j + 1 + 2 = j + 3 by ring,
        show j + 1 - 2 = j - 1 by ring, show j + 1 + 1 = j + 2 by ring,
        show 2 * (j + 1) = 2 * j + 2 by ring] at nextE nextO
      rw [show 2 * j + 2 + 1 = 2 * j + 3 by ring] at nextO
      rcases (show (n : ℤ) = 2 * j ∨ (n : ℤ) = 2 * j + 1 by omega) with hn | hn
      · rw [hn]
        dsimp only [R]
        rw [nextE, prevE, hod j, prevO, hE j]
        exact ward_aux_even _ _ _ _ _ _ _ _ _ hb hc he hu ha hM hg
      · rw [hn]
        dsimp only [R]
        rw [show 2 * j + 1 + 2 = 2 * j + 3 by ring,
            show 2 * j + 1 - 2 = 2 * j - 1 by ring,
            show 2 * j + 1 + 1 = 2 * j + 2 by ring,
            show 2 * j + 1 - 1 = 2 * j by ring,
            nextO, prevO, nextE, hE j, hod j]
        exact ward_aux_odd _ _ _ _ _ _ _ _ hb hc hu hM hg
-- adapted from `evalEval_ψ_two` in EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2.lean
private lemma evalEval_ψ_two (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 2).evalEval x y = 2 * y + E.a₁ * x + E.a₃ := by
  rw [WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂]
  simp [Polynomial.evalEval, WeierstrassCurve.Affine.polynomialY]
  ring

-- adapted from `evalEval_ψ_three` in EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2.lean
private lemma evalEval_ψ_three (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 3).evalEval x y =
      3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
  rw [WeierstrassCurve.ψ_three, Polynomial.evalEval_C, WeierstrassCurve.Ψ₃]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat]

-- adapted from `evalEval_ψ_four` in EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2.lean
private lemma evalEval_ψ_four (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 4).evalEval x y =
      (2 * y + E.a₁ * x + E.a₃) *
        (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
          10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) := by
  rw [WeierstrassCurve.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂]
  simp [Polynomial.evalEval, WeierstrassCurve.Affine.polynomialY,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

-- adapted from `nsmul_coords` in EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2.lean
private lemma nsmul_coords {W : ℤ → ℚ}
    (hward : ∀ n : ℕ, W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
      W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W n ^ 2)
    (h1 : W 1 = 1) (h0 : W 0 = 0) (hneg : ∀ m : ℤ, W (-m) = -W m)
    (hWq : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hΔ : E.Δ ≠ 0) (hEq : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n) = (E.ψ n).evalEval x y) :
    let hns : E.toAffine.Nonsingular x y :=
      (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    let P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y hns
    ∀ n : ℕ, 1 ≤ n →
      ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
        n • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
        xn = x - ((W ((n : ℤ) + 1)) * (W ((n : ℤ) - 1))) / (W (n : ℤ)) ^ 2 ∧
        2 * yn + E.a₁ * xn + E.a₃ =
          ((W ((n : ℤ) + 2)) * (W ((n : ℤ) - 1)) ^ 2 -
            (W ((n : ℤ) - 2)) * (W ((n : ℤ) + 1)) ^ 2) /
          ((W 2) * (W (n : ℤ)) ^ 3) := by
  intro hns P
  have hW2 : (W 2) = 2 * y + E.a₁ * x + E.a₃ := by
    rw [hψ 2, evalEval_ψ_two]
  have hW3 : (W 3) = 3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
    rw [hψ 3, evalEval_ψ_three]
  have hW4 : (W 4) = (2 * y + E.a₁ * x + E.a₃) *
      (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
        10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) := by
    rw [hψ 4, evalEval_ψ_four]
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  have hW2_ne : (W 2) ≠ 0 := hWq 2 (by decide)
  have hy_ne_neg : y ≠ E.toAffine.negY x y := by
    intro h
    rw [WeierstrassCurve.Affine.negY] at h
    apply hW2_ne
    rw [hW2]
    linarith
  have hbase1 : ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
      (1 : ℕ) • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
      xn = x - ((W ((1 : ℤ) + 1)) * (W ((1 : ℤ) - 1))) / (W (1 : ℤ)) ^ 2 ∧
      2 * yn + E.a₁ * xn + E.a₃ =
        ((W ((1 : ℤ) + 2)) * (W ((1 : ℤ) - 1)) ^ 2 -
          (W ((1 : ℤ) - 2)) * (W ((1 : ℤ) + 1)) ^ 2) /
        ((W 2) * (W (1 : ℤ)) ^ 3) := by
    refine ⟨x, y, hns, one_smul ℕ P, ?_, ?_⟩
    · norm_num [h0, h1]
    · have hm1 : W (-1) = -1 := by rw [hneg 1, h1]
      norm_num [h0, h1, hm1]
      field_simp [hW2_ne]
      linarith [hW2]
  have hbase2 : ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
      (2 : ℕ) • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
      xn = x - ((W ((2 : ℤ) + 1)) * (W ((2 : ℤ) - 1))) / (W (2 : ℤ)) ^ 2 ∧
      2 * yn + E.a₁ * xn + E.a₃ =
        ((W ((2 : ℤ) + 2)) * (W ((2 : ℤ) - 1)) ^ 2 -
          (W ((2 : ℤ) - 2)) * (W ((2 : ℤ) + 1)) ^ 2) /
        ((W 2) * (W (2 : ℤ)) ^ 3) := by
    have h2P : (2 : ℕ) • P = P + P := two_nsmul P
    rw [h2P, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · have hL : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (W 2) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hW2]
        congr 1; ring
      simp only [WeierstrassCurve.Affine.addX, hL]
      norm_num [h1]
      field_simp [hW2_ne]
      rw [hW3, hW2]
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination
        -(E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * hEq'
    · have hL : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (W 2) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hW2]
        congr 1; ring
      have hx2 : E.toAffine.addX x x (E.toAffine.slope x x y y) - x = -(W 3) / (W 2) ^ 2 := by
        simp only [WeierstrassCurve.Affine.addX, hL]
        field_simp [hW2_ne]
        rw [hW3, hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * hEq'
      have hline2 :
          2 * E.toAffine.addY x x y (E.toAffine.slope x x y y) +
            E.a₁ * E.toAffine.addX x x (E.toAffine.slope x x y y) + E.a₃ =
          -(2 * E.toAffine.slope x x y y + E.a₁) *
            (E.toAffine.addX x x (E.toAffine.slope x x y y) - x) - (W 2) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hW2]
        ring
      rw [hline2, hx2, hL]
      norm_num [h0, h1]
      field_simp [hW2_ne]
      have h2A : 2 * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) + E.a₁ * (W 2) =
          6 * x ^ 2 + E.b₂ * x + E.b₄ := by
        rw [hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        ring
      have hW2sq : (W 2) ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
        rw [hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        linear_combination 4 * hEq'
      have hb_rel : E.b₂ * E.b₆ - E.b₄ ^ 2 = 4 * E.b₈ := by
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      have hpre4 : (6 * x ^ 2 + E.b₂ * x + E.b₄) * (W 3) - (W 2) ^ 4 =
          2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
            10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2) := by
        rw [hW3, show (W 2) ^ 4 = ((W 2) ^ 2) ^ 2 by ring, hW2sq]
        linear_combination x ^ 2 * hb_rel
      rw [hW4, ← hW2, ← hpre4]
      linear_combination (W 2) * (W 3) * h2A
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact hbase1
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · exact hbase2

    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk2 : 2 ≤ k := by omega
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ := ih k (by omega) (by omega)
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ := ih (k - 1) (by omega) (by omega)
    have hWk_ne : (W (k : ℤ)) ≠ 0 := hWq k (by omega)
    have hWkp1_ne : (W ((k : ℤ) + 1)) ≠ 0 := hWq ((k : ℤ) + 1) (by omega)
    have hWkm1_ne : (W ((k : ℤ) - 1)) ≠ 0 := hWq ((k : ℤ) - 1) (by omega)
    have hxk_ne : xk ≠ x := by
      rw [hxk]
      intro h
      have hzero : ((W ((k : ℤ) + 1)) * (W ((k : ℤ) - 1))) / (W (k : ℤ)) ^ 2 = 0 := by
        linarith
      have := div_eq_zero_iff.mp hzero
      rcases this with hnum | hden
      · rcases mul_eq_zero.mp hnum with h1' | h2'
        · exact hWkp1_ne h1'
        · exact hWkm1_ne h2'
      · exact pow_ne_zero 2 hWk_ne hden
    have hPkp1 : (k + 1) • P = k • P + P := add_nsmul P k 1
    rw [hPkp1, hPk, WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · -- Compute x_{k+1} via x(Q + P) - x(Q - P) = -W(2)*(2y_k + a1 x_k + a3)/(x_k - x)^2
      clear hbase1 hbase2 ih
      have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
        have hksub : (k - 1) + 1 = k := by omega
        calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
          _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
          _ = (k - 1) • P := by abel
      rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
      have hxkm1_add : E.toAffine.addX xk x (E.toAffine.slope xk x yk (E.toAffine.negY x y)) = xkm1 := by
        exact (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
      let Lp := E.toAffine.slope xk x yk y
      let Lm := E.toAffine.slope xk x yk (E.toAffine.negY x y)
      have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hLm : Lm = (yk - E.toAffine.negY x y) / (xk - x) :=
        WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hdiff : E.toAffine.addX xk x Lp - xkm1 =
          -(W 2) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add]
        change E.toAffine.addX xk x Lp - E.toAffine.addX xk x Lm = _
        simp only [WeierstrassCurve.Affine.addX, hLp, hLm, WeierstrassCurve.Affine.negY, hW2]
        have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
        field_simp [hsub_ne]
        ring
      have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hxkm1' : xkm1 = x - ((W (k : ℤ)) * (W ((k : ℤ) - 2))) / (W ((k : ℤ) - 1)) ^ 2 := by
        rw [hxkm1, hcast_km1]
        have h1' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have h2' : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        rw [h1', h2']
      have hcast_kp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast_kp1]
      have h1' : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have h2' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [h1', h2']
      have hsub_eq : xk - x = -((W ((k : ℤ) + 1)) * (W ((k : ℤ) - 1))) / (W (k : ℤ)) ^ 2 := by
        rw [hxk]; ring
      have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
      have hgoal : E.toAffine.addX xk x Lp = xkm1 - (W 2) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
        rw [neg_mul, neg_div] at hdiff
        linarith [hdiff]
      change E.toAffine.addX xk x Lp = _
      rw [hgoal, hxkm1', hyk, hsub_eq]
      field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
      ring
    · -- Compute 2 y_{k+1} + a1 x_{k+1} + a3 using the chord line and two Ward relations
      clear hbase1 hbase2 ih
      let Lp := E.toAffine.slope xk x yk y
      let xkp1 := E.toAffine.addX xk x Lp
      have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
        have hksub : (k - 1) + 1 = k := by omega
        calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
          _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
          _ = (k - 1) • P := by abel
      rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
      have hxkm1_add : E.toAffine.addX xk x (E.toAffine.slope xk x yk (E.toAffine.negY x y)) = xkm1 :=
        (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
      have hLm : E.toAffine.slope xk x yk (E.toAffine.negY x y) =
          (yk - E.toAffine.negY x y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
      have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hxkm1' : xkm1 = x - ((W (k : ℤ)) * (W ((k : ℤ) - 2))) / (W ((k : ℤ) - 1)) ^ 2 := by
        rw [hxkm1, hcast_km1]
        have h1' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have h2' : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        rw [h1', h2']
      have hxkp1 : xkp1 = x - ((W ((k : ℤ) + 2)) * (W (k : ℤ))) / (W ((k : ℤ) + 1)) ^ 2 := by
        have hdiff : xkp1 - xkm1 = -(W 2) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
          dsimp only [xkp1]
          rw [← hxkm1_add, hLm, hLp]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hW2]
          field_simp [hsub_ne]
          ring
        have hsub_eq : xk - x = -((W ((k : ℤ) + 1)) * (W ((k : ℤ) - 1))) / (W (k : ℤ)) ^ 2 := by
          rw [hxk]; ring
        have hgoal : xkp1 = xkm1 - (W 2) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
          rw [neg_mul, neg_div] at hdiff
          linarith [hdiff]
        rw [hgoal, hxkm1', hyk, hsub_eq]
        field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
        ring
      have hcast_kp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast_kp1]
      have h3' : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
      have h4' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have h5' : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
      have h6' : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [h3', h4', h5', h6']
      have hline : 2 * E.toAffine.addY xk x yk Lp + E.a₁ * xkp1 + E.a₃ =
          -((2 * yk + E.a₁ * xk + E.a₃ - (W 2)) / (xk - x) * (xkp1 - x) + (W 2)) := by
        dsimp only [xkp1]
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hLp, hW2]
        field_simp [hsub_ne]
        ring
      rw [hline, hyk]
      have hsubk : xk - x = -((W ((k : ℤ) + 1)) * (W ((k : ℤ) - 1))) / (W (k : ℤ)) ^ 2 := by
        rw [hxk]; ring
      have hsubkp1 : xkp1 - x = -((W ((k : ℤ) + 2)) * (W (k : ℤ))) / (W ((k : ℤ) + 1)) ^ 2 := by
        rw [hxkp1]; ring
      rw [hsubk, hsubkp1]
      have hR1 : (W ((k : ℤ) + 2)) * (W ((k : ℤ) - 2)) =
          (W ((k : ℤ) + 1)) * (W ((k : ℤ) - 1)) * (W 2) ^ 2 -
            (W 3) * (W (k : ℤ)) ^ 2 := by
        exact hward k
      have hR2 : (W ((k : ℤ) + 3)) * (W ((k : ℤ) - 1)) =
          (W ((k : ℤ) + 2)) * (W (k : ℤ)) * (W 2) ^ 2 -
            (W 3) * (W ((k : ℤ) + 1)) ^ 2 := by
        have r := hward (k + 1)
        rw [Nat.cast_add, Nat.cast_one, h3', h4', h5', h6'] at r
        exact r
      field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
      linear_combination
        (W ((k : ℤ) + 1)) ^ 2 * hR1 - (W (k : ℤ)) ^ 2 * hR2


end ArchimedeanEDS

namespace ArchimedeanEDS

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter Real
open scoped Topology Polynomial

private lemma polynomial_coordinates (E : WeierstrassCurve ℚ) (x y : ℚ) (hΔ : E.Δ ≠ 0)
    (hEq : E.toAffine.Equation x y)
    (hnz : ∀ i : ℤ, i ≠ 0 → (E.ψ i).evalEval x y ≠ 0) :
    let h := (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    let P : E.toAffine.Point := Point.some x y h
    ∀ n : ℕ, 0 < n → ∃ (v : ℚ) (hv : E.toAffine.Nonsingular
      ((E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2) v),
      n • P = Point.some _ v hv := by
  intro h P n hn
  let w (i : ℤ) : ℚ := (E.ψ i).evalEval x y
  have h0 : w 0 = 0 := by simp [w]
  have h1 : w 1 = 1 := by simp [w]
  have hneg (i : ℤ) : w (-i) = -w i := by simp [w]
  have hev (k : ℤ) : w (2 * k) * w 2 =
      w (k - 1) ^ 2 * w k * w (k + 2) - w (k - 2) * w k * w (k + 1) ^ 2 := by
    have he := congrArg (fun p => Polynomial.evalEval x y p) (E.ψ_even k)
    simpa only [w, evalEval_mul, evalEval_sub, evalEval_pow, ψ_two] using he
  have hod (k : ℤ) : w (2 * k + 1) =
      w (k + 2) * w k ^ 3 - w (k - 1) * w (k + 1) ^ 3 := by
    have ho := congrArg (fun p => Polynomial.evalEval x y p) (E.ψ_odd k)
    simpa only [w, evalEval_mul, evalEval_sub, evalEval_pow] using ho
  have hward := ward_two w h0 h1 hneg hnz hev hod
  obtain ⟨a, b, hab, he, hx, _⟩ :=
    nsmul_coords hward h1 h0 hneg hnz E x y hΔ hEq (fun _ => rfl) n hn
  have hx' : a = (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2 := by
    rw [hx, WeierstrassCurve.φ]
    simp only [evalEval_sub, evalEval_mul, evalEval_pow, evalEval_C, eval_X]
    change x - w ((n : ℤ) + 1) * w ((n : ℤ) - 1) / w n^2 =
      (x * w n^2 - w ((n : ℤ) + 1) * w ((n : ℤ) - 1)) / w n^2
    have hw := hnz (n : ℤ) (by omega)
    change w n ≠ 0 at hw
    field_simp
  clear hx
  subst a
  exact ⟨b, hab, he⟩

end ArchimedeanEDS
namespace ArchimedeanEDS

open Polynomial WeierstrassCurve
open WeierstrassCurve.Affine (Point)
open scoped Polynomial

private def branch {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b : R) : R :=
  4 * a ^ 3 + E.b₂ * a ^ 2 * b + 2 * E.b₄ * a * b ^ 2 + E.b₆ * b ^ 3

private def dupNum {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b : R) : R :=
  a ^ 4 - E.b₄ * a ^ 2 * b ^ 2 - 2 * E.b₆ * a * b ^ 3 - E.b₈ * b ^ 4

private def dupStep {R : Type*} [CommRing R] (E : WeierstrassCurve R) (p : R × R) : R × R :=
  (dupNum E p.1 p.2, p.2 * branch E p.1 p.2)

private def dupIter {R : Type*} [CommRing R] (E : WeierstrassCurve R) (p : R × R) :
    ℕ → R × R
  | 0 => p
  | k + 1 => dupStep E (dupIter E p k)

private lemma map_dupIter {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : WeierstrassCurve R) (p : R × R) (k : ℕ) :
    (f (dupIter E p k).1, f (dupIter E p k).2) =
      dupIter (E.map f) (f p.1, f p.2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dupIter, dupIter, ← ih]
    simp [dupStep, dupNum, branch, map_ofNat]

private lemma dupStep_scale {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b s : R) :
    dupStep E (s*a,s*b) = (s^4 * (dupStep E (a,b)).1, s^4 * (dupStep E (a,b)).2) := by
  simp only [dupStep, dupNum, branch, Prod.mk.injEq]
  constructor <;> ring

private lemma dupStep_nonzero {F : Type*} [Field F] (E : WeierstrassCurve F) (hΔ : E.Δ ≠ 0)
    [CharZero F] (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    (dupStep E (a,b)).1 ≠ 0 ∨ (dupStep E (a,b)).2 ≠ 0 := by
  classical
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not_intro hb)
    left
    simp [dupStep, dupNum, hb, ha]
  have hr := dupStep_scale E (a/b) 1 b
  rw [mul_div_cancel₀ a hb, mul_one] at hr
  rw [hr]
  simp only [ne_eq, mul_eq_zero, pow_ne_zero 4 hb, false_or]
  let x := a / b
  let y := -(E.a₁ * x + E.a₃) / 2
  by_cases hbr : branch E x 1 = 0
  · have hEq : E.toAffine.Equation x y := by
      rw [Affine.equation_iff]
      dsimp [y]
      simp only [branch, b₂, b₄, b₆, one_pow, mul_one] at hbr
      change y ^ 2 + E.a₁ * x * y + E.a₃ * y =
        x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
      dsimp [y]
      linear_combination - hbr / 4
    have hns := (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    have h := Affine.den_duplication_ne_zero_or_num_duplication_ne_zero hns
    simp only [branch, one_pow, mul_one] at hbr
    exact Or.inl (by simpa [dupStep, dupNum, x] using h.resolve_left (not_not_intro hbr))
  · exact Or.inr (by simpa [dupStep, x] using hbr)

private lemma dupIter_nonzero {F : Type*} [Field F] [CharZero F] (E : WeierstrassCurve F)
    (hΔ : E.Δ ≠ 0) (p : F × F) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) (k : ℕ) :
    (dupIter E p k).1 ≠ 0 ∨ (dupIter E p k).2 ≠ 0 := by
  induction k with
  | zero => exact hp
  | succ k ih => exact dupStep_nonzero E hΔ _ _ ih

private lemma dupStep_xRep {E : WeierstrassCurve ℚ} (P : E.toAffine.Point) :
    ∃ s : ℚ, s ≠ 0 ∧
      dupStep E (P.xRep 0,P.xRep 1) =
        (s * (P+P).xRep 0, s * (P+P).xRep 1) := by
  cases P with
  | zero => exact ⟨1, one_ne_zero, by norm_num [dupStep, dupNum, branch, ← Point.zero_def]⟩
  | some x y h =>
    by_cases hy : y = E.toAffine.negY x y
    · have hbr : branch E x 1 = 0 := by
        simpa [branch] using (Affine.den_duplication_eq_zero_iff h.1).mpr hy
      have hnum : dupNum E x 1 ≠ 0 := by
        simpa [dupNum] using
          (Affine.den_duplication_ne_zero_or_num_duplication_ne_zero h).resolve_left
            (not_not_intro (by simpa [branch] using hbr))
      refine ⟨dupNum E x 1, hnum, ?_⟩
      simp [Point.add_self_of_Y_eq hy, dupStep, hbr]
    · have hbr : branch E x 1 ≠ 0 := by
        simpa [branch] using (Affine.den_duplication_eq_zero_iff h.1).not.mpr hy
      refine ⟨branch E x 1, hbr, ?_⟩
      have hh := Point.xRep_add_self_of_Y_ne h hy
      have hh' : (Point.some x y h + Point.some x y h).xRep =
          ![dupNum E x 1 / branch E x 1, 1] := by
        simpa [dupNum, branch] using hh
      simp [hh', dupStep, mul_div_cancel₀ _ hbr]

private lemma dupIter_xRep {E : WeierstrassCurve ℚ} (P : E.toAffine.Point)
    (s : ℚ) (hs : s ≠ 0) (k : ℕ) :
    ∃ t : ℚ, t ≠ 0 ∧
      dupIter E (s * P.xRep 0,s * P.xRep 1) k =
        (t * (((2:ℕ)^k) • P).xRep 0, t * (((2:ℕ)^k) • P).xRep 1) := by
  induction k with
  | zero => exact ⟨s, hs, by simp [dupIter]⟩
  | succ k ih =>
    let Q := ((2:ℕ)^k) • P
    obtain ⟨t, ht, heq⟩ := ih
    obtain ⟨u, hu, hequ⟩ := dupStep_xRep Q
    refine ⟨t^4 * u, mul_ne_zero (pow_ne_zero _ ht) hu, ?_⟩
    have hh : (2:ℕ)^(k+1) • P = Q + Q := by
      rw [pow_succ', mul_smul, two_nsmul]
    rw [dupIter, heq, dupStep_scale, hh]
    change (t^4 * (dupStep E (Q.xRep 0,Q.xRep 1)).1,
      t^4 * (dupStep E (Q.xRep 0,Q.xRep 1)).2) = _
    simp [hequ, mul_assoc]

private def dupJac {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b : R) : R :=
  (4*a^3 - 2*E.b₄*a*b^2 - 2*E.b₆*b^3) * branch E a b -
    dupNum E a b * (12*a^2 + 2*E.b₂*a*b + 2*E.b₄*b^2)

private lemma dupJac_sq {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b : R) :
    dupJac E a b ^ 2 = 4 * branch E (dupStep E (a,b)).1 (dupStep E (a,b)).2 := by
  have h : E.b₂ * E.b₆ - E.b₄ ^ 2 - 4 * E.b₈ = 0 := by
    simp only [b₂, b₄, b₆, b₈]
    ring
  simp only [dupJac, dupStep, dupNum, branch]
  linear_combination
    -4 * (E.b₂*a^3*b + 3*E.b₄*a^2*b^2 + 3*E.b₆*a*b^3 + E.b₈*b^4 + 3*a^4)^2 * b^4 * h

private noncomputable def wronskian {R : Type*} [CommRing R] (p : R[X] × R[X]) : R[X] :=
  p.1.derivative * p.2 - p.1 * p.2.derivative

private lemma wronskian_dupStep {R : Type*} [CommRing R] (E : WeierstrassCurve R)
    (p : R[X] × R[X]) :
    wronskian (dupStep (E.map C) p) = wronskian p * dupJac (E.map C) p.1 p.2 := by
  simp only [wronskian, dupStep, dupJac, dupNum, branch, derivative_mul, derivative_sub,
    derivative_add, derivative_pow, map_b₂, map_b₄, map_b₆, map_b₈, derivative_C,
    derivative_ofNat, zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]
  ring

private lemma wronskian_dupIter (E : WeierstrassCurve ℝ) (p : ℝ[X] × ℝ[X])
    (hw : ∀ z : ℝ, (wronskian p).eval z ≠ 0) (k : ℕ) (z : ℝ) :
    let ab := dupIter (E.map C) p k
    ab.2.eval z ≠ 0 → branch E (ab.1.eval z) (ab.2.eval z) ≠ 0 →
      (wronskian ab).eval z ≠ 0 := by
  induction k with
  | zero => exact fun _ _ => hw z
  | succ k ih =>
    dsimp only [dupIter]
    intro hd hc
    rw [wronskian_dupStep, eval_mul]
    apply mul_ne_zero
    · have hd' : (dupIter (E.map C) p k).2.eval z *
          branch E ((dupIter (E.map C) p k).1.eval z)
            ((dupIter (E.map C) p k).2.eval z) ≠ 0 := by
        simpa [dupStep, branch] using hd
      exact ih (mul_ne_zero_iff.mp hd').1 (mul_ne_zero_iff.mp hd').2
    · let v := dupIter (E.map C) p k
      have eqj : (dupJac (E.map C) v.1 v.2).eval z =
          dupJac E (v.1.eval z) (v.2.eval z) := by simp [dupJac, dupNum, branch]
      rw [eqj]
      intro hh
      have he := dupJac_sq E (v.1.eval z) (v.2.eval z)
      rw [hh, zero_pow (by decide : (2:ℕ) ≠ 0), eq_comm, mul_eq_zero] at he
      apply hc
      simpa [v, dupStep, dupNum, branch] using he.resolve_left (by norm_num)

end ArchimedeanEDS
namespace ArchimedeanEDS

open Polynomial WeierstrassCurve
open scoped Polynomial

private noncomputable def chartBase {R : Type*} [CommRing R] (rev : Bool) : R[X] × R[X] :=
  if rev then (1, X) else (X, 1)

private noncomputable def dupChart {R : Type*} [CommRing R] (E : WeierstrassCurve R)
    (rev : Bool) (k : ℕ) : R[X] × R[X] :=
  dupIter (E.map C) (chartBase rev) k

private lemma map_dupChart {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : WeierstrassCurve R) (rev : Bool) (k : ℕ) :
    ((dupChart E rev k).1.map f, (dupChart E rev k).2.map f) = dupChart (E.map f) rev k := by
  have he : (E.map C).map (mapRingHom f) = (E.map f).map C := by
    ext <;> simp [WeierstrassCurve.map]
  have h := map_dupIter (mapRingHom f) (E.map C) (chartBase rev) k
  rw [he] at h
  have hb : ((chartBase (R := R) rev).1.map f, (chartBase (R := R) rev).2.map f) =
      chartBase (R := S) rev := by cases rev <;> simp [chartBase]
  change _ = dupIter _ ((chartBase rev).1.map f, (chartBase rev).2.map f) k at h
  rw [hb] at h
  exact h

private lemma eval_dupChart {R : Type*} [CommRing R] (E : WeierstrassCurve R)
    (rev : Bool) (k : ℕ) (z : R) :
    ((dupChart E rev k).1.eval z, (dupChart E rev k).2.eval z) =
      dupIter E (if rev then (1,z) else (z,1)) k := by
  have he : (E.map C).map (evalRingHom z) = E := by
    ext <;> simp [WeierstrassCurve.map]
  have h := map_dupIter (evalRingHom z) (E.map C) (chartBase rev) k
  rw [he] at h
  have hb : ((chartBase rev).1.eval z, (chartBase rev).2.eval z) =
      (if rev then (1,z) else (z,1)) := by cases rev <;> simp [chartBase]
  change _ = dupIter _ ((chartBase rev).1.eval z, (chartBase rev).2.eval z) k at h
  rw [hb] at h
  exact h

private lemma chart_simple (E : WeierstrassCurve ℝ) (hΔ : E.Δ ≠ 0)
    (rev : Bool) (k : ℕ) (t : ℝ) (ht : branch E t 1 ≠ 0) (z : ℝ)
    (hzero : ((dupChart E rev k).1 - C t * (dupChart E rev k).2).eval z = 0) :
    ((dupChart E rev k).1 - C t * (dupChart E rev k).2).derivative.eval z ≠ 0 := by
  let ab := dupChart E rev k
  have hzero' : ab.1.eval z = t * ab.2.eval z := by simpa [ab, sub_eq_zero] using hzero
  have hab : ab.1.eval z ≠ 0 ∨ ab.2.eval z ≠ 0 := by
    have h := dupIter_nonzero E hΔ (if rev then (1,z) else (z,1))
      (by cases rev <;> simp) k
    have he := eval_dupChart E rev k z
    dsimp only [ab]
    rw [← congrArg Prod.fst he, ← congrArg Prod.snd he] at h
    exact h
  have hb : ab.2.eval z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hzero'
    exact (hab.resolve_left (not_not_intro hzero')) h
  have hbr : branch E (ab.1.eval z) (ab.2.eval z) ≠ 0 := by
    rw [hzero', show branch E (t * ab.2.eval z) (ab.2.eval z) =
        (ab.2.eval z)^3 * branch E t 1 by simp [branch]; ring]
    exact mul_ne_zero (pow_ne_zero _ hb) ht
  have hw : (wronskian ab).eval z ≠ 0 := by
    apply wronskian_dupIter E (chartBase rev) _ k z hb hbr
    intro x
    cases rev <;> simp [wronskian, chartBase]
  intro hh
  apply hw
  change (ab.1 - C t * ab.2).derivative.eval z = 0 at hh
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_sub, eval_mul, eval_C, sub_eq_zero] at hh
  simp only [wronskian, eval_sub, eval_mul, sub_eq_zero, hzero', hh]
  ring

end ArchimedeanEDS
-- adapted from `finite_of_divisible_approximations` in Erdos891.erdos_891.variants.schinzel.lean

open scoped BigOperators

section

namespace MathlibExt.NumberTheory.RothAuxiliary

open scoped BigOperators nonZeroDivisors Polynomial

local instance {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R] : SeminormedAddCommGroup (Matrix m n R) := Matrix.seminormedAddCommGroup

private abbrev RothMultiIndex (m : ℕ) := Fin m → ℕ

private abbrev RothBox {m : ℕ} (r : Fin m → ℕ) := ∀ h, Fin (r h + 1)

private abbrev RothCoeff {m : ℕ} (r : Fin m → ℕ) := RothBox r → ℤ

private abbrev RothMvIndex (m : ℕ) := Fin m →₀ ℕ

private noncomputable def rothMvHasse {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  (AddMonoidAlgebra.coeff P).sum fun j c ↦
    MvPolynomial.monomial (j - i) ((∏ h, (Nat.choose (j h) (i h) : R)) * c)

private theorem rothMvHasse_monomial {m : ℕ} {R : Type*} [CommSemiring R]
    (i j : RothMvIndex m) (c : R) :
    rothMvHasse i (MvPolynomial.monomial j c) =
      MvPolynomial.monomial (j - i) ((∏ h, (Nat.choose (j h) (i h) : R)) * c) := by
  simp [rothMvHasse]

private theorem rothMvHasse_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) : rothMvHasse i (0 : MvPolynomial (Fin m) R) = 0 := by
  simp [rothMvHasse]

private theorem rothMvHasse_zero_index {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) : rothMvHasse 0 P = P := by
  classical
  unfold rothMvHasse
  calc
    _ = (AddMonoidAlgebra.coeff P).sum (fun j c ↦ MvPolynomial.monomial j c) := by
      apply Finsupp.sum_congr
      intro j _hj
      congr 2
      · ext h
        simp
      · simp
    _ = P := by
      rw [Finsupp.sum]
      simpa only [MvPolynomial.support, MvPolynomial.coeff] using MvPolynomial.support_sum_monomial_coeff P

private theorem rothMvHasse_coeff {m : ℕ} {R : Type*} [CommSemiring R]
    (i k : RothMvIndex m) (P : MvPolynomial (Fin m) R) :
    (rothMvHasse i P).coeff k =
      (∏ h, (Nat.choose ((k + i) h) (i h) : R)) * P.coeff (k + i) := by
  classical
  unfold rothMvHasse
  rw [Finsupp.sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (k + i)]
  · have hki : k + i - i = k := by
      ext h
      simp
    simp only [hki, ite_true, MvPolynomial.coeff]
  · intro j hj hne
    split_ifs with heq
    · by_cases hle : i ≤ j
      · exfalso
        apply hne
        ext h
        have heqh := congrArg (fun x : RothMvIndex m ↦ x h) heq
        have hleh := hle h
        simp only [Finsupp.add_apply]
        exact (tsub_eq_iff_eq_add_of_le hleh).mp heqh
      · obtain ⟨h, hh⟩ := not_forall.mp hle
        push Not at hh
        have hz : (Nat.choose (j h) (i h) : R) = 0 := by
          simp [Nat.choose_eq_zero_of_lt hh]
        rw [Finset.prod_eq_zero (Finset.mem_univ h) hz, zero_mul]
    · simp
  · intro hnot
    rw [Finsupp.notMem_support_iff.mp hnot]
    simp

private theorem rothMvHasse_eval_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (i : RothMvIndex m) :
    MvPolynomial.eval (0 : Fin m → R) (rothMvHasse i P) = P.coeff i := by
  rw [MvPolynomial.eval_zero]
  change (rothMvHasse i P).coeff 0 = P.coeff i
  rw [rothMvHasse_coeff]
  simp

private theorem roth_choose_comp (l i j : ℕ) :
    (l + j).choose j * (l + j + i).choose i =
      (i + j).choose i * (l + (i + j)).choose (i + j) := by
  have h := Nat.choose_mul (n := l + j + i) (k := i + j) (s := i)
    (Nat.le_add_right i j)
  have hsub : l + j + i - i = l + j := by omega
  rw [hsub] at h
  have hk : i + j - i = j := by omega
  rw [hk] at h
  have htotal : l + j + i = l + (i + j) := by omega
  rw [htotal] at h
  rw [htotal]
  simpa only [mul_comm] using h.symm

private theorem rothMvHasse_comp {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (i j : RothMvIndex m) :
    rothMvHasse j (rothMvHasse i P) =
      (∏ h, (Nat.choose ((i + j) h) (i h) : R)) • rothMvHasse (i + j) P := by
  ext l
  rw [rothMvHasse_coeff, rothMvHasse_coeff]
  rw [MvPolynomial.coeff_smul, rothMvHasse_coeff]
  rw [smul_eq_mul]
  have hprod :
      (∏ h, (Nat.choose ((l + j) h) (j h) : R)) *
          (∏ h, (Nat.choose ((l + j + i) h) (i h) : R)) =
        (∏ h, (Nat.choose ((i + j) h) (i h) : R)) *
          (∏ h, (Nat.choose ((l + (i + j)) h) ((i + j) h) : R)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro h _hh
    simp only [Finsupp.add_apply]
    rw [← Nat.cast_mul, ← Nat.cast_mul, roth_choose_comp]
  have hindex : l + j + i = l + (i + j) := by
    ext h
    simp only [Finsupp.add_apply]
    omega
  rw [hindex] at hprod
  rw [hindex, ← mul_assoc, ← mul_assoc, hprod]

private theorem rothMvHasse_add {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) (P Q : MvPolynomial (Fin m) R) :
    rothMvHasse i (P + Q) = rothMvHasse i P + rothMvHasse i Q := by
  ext k
  simp only [rothMvHasse_coeff, MvPolynomial.coeff_add,
    mul_add]

private theorem rothMvHasse_smul {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) (c : R) (P : MvPolynomial (Fin m) R) :
    rothMvHasse i (c • P) = c • rothMvHasse i P := by
  ext k
  simp only [rothMvHasse_coeff, MvPolynomial.coeff_smul, smul_eq_mul]
  ring

private theorem rothMvHasse_map {m : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (i : RothMvIndex m)
    (P : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (rothMvHasse i P) =
      rothMvHasse i (MvPolynomial.map f P) := by
  ext k
  rw [MvPolynomial.coeff_map, rothMvHasse_coeff, rothMvHasse_coeff,
    MvPolynomial.coeff_map, map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro h _hh
  simp

private theorem rothMvHasse_finset_sum {m : ℕ} {R : Type*} [CommSemiring R]
    {ι : Type*} (s : Finset ι) (i : RothMvIndex m)
    (P : ι → MvPolynomial (Fin m) R) :
    rothMvHasse i (∑ a ∈ s, P a) = ∑ a ∈ s, rothMvHasse i (P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rothMvHasse_zero]
  | @insert a s ha ih => simp [ha, rothMvHasse_add, ih]

private noncomputable def rothTranslate {R : Type*} [CommRing R] :
    (m : ℕ) → (Fin m → R) →
      MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) R
  | 0, _ => RingHom.id _
  | n + 1, x =>
      (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv.toRingHom.comp
        ((Polynomial.mapRingHom (rothTranslate n (fun h ↦ x h.succ))).comp
          ((Polynomial.taylorAlgHom (R := MvPolynomial (Fin n) R)
              (MvPolynomial.C (x 0))).toRingHom.comp
            (MvPolynomial.finSuccEquiv R n).toRingEquiv.toRingHom))

private theorem rothTranslate_C {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (x : Fin m → R) (c : R),
      rothTranslate m x (MvPolynomial.C c) = MvPolynomial.C c := by
  intro m
  induction m with
  | zero => simp [rothTranslate]
  | succ n ih =>
      intro x c
      have hC : MvPolynomial.finSuccEquiv R n (MvPolynomial.C c) =
          Polynomial.C (MvPolynomial.C c) := by
        change (MvPolynomial.finSuccEquiv R n) (algebraMap R _ c) =
          Polynomial.C (algebraMap R _ c)
        exact (MvPolynomial.finSuccEquiv R n).commutes c
      apply (MvPolynomial.finSuccEquiv R n).injective
      simp [rothTranslate, hC, ih]

private theorem rothTranslate_finSuccEquiv {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n + 1) → R) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.finSuccEquiv R n (rothTranslate (n + 1) x P) =
      Polynomial.map (rothTranslate n (fun h ↦ x h.succ))
        (Polynomial.taylor (MvPolynomial.C (x 0))
          (MvPolynomial.finSuccEquiv R n P)) := by
  simp only [rothTranslate, AlgEquiv.symm_toRingEquiv, RingEquiv.symm_mk,
    AlgEquiv.toEquiv_eq_coe, AlgEquiv.symm_toEquiv_eq_symm, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
    RingHom.coe_coe, RingEquiv.coe_mk, EquivLike.coe_coe, Function.comp_apply,
    Polynomial.taylorAlgHom_apply, AlgEquiv.apply_symm_apply]
  change Polynomial.map (rothTranslate n (fun h ↦ x h.succ))
      (Polynomial.taylor (MvPolynomial.C (x 0)) (MvPolynomial.finSuccEquiv R n P)) = _
  rfl

private theorem rothTranslate_coeff_cons {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n + 1) → R) (P : MvPolynomial (Fin (n + 1)) R)
    (a : ℕ) (i : RothMvIndex n) :
    (rothTranslate (n + 1) x P).coeff (i.cons a) =
      (rothTranslate n (fun h ↦ x h.succ)
        ((Polynomial.taylor (MvPolynomial.C (x 0))
          (MvPolynomial.finSuccEquiv R n P)).coeff a)).coeff i := by
  rw [← MvPolynomial.finSuccEquiv_coeff_coeff i (rothTranslate (n + 1) x P) a]
  simp only [rothTranslate, AlgEquiv.symm_toRingEquiv, RingEquiv.symm_mk,
    AlgEquiv.toEquiv_eq_coe, AlgEquiv.symm_toEquiv_eq_symm, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
    RingHom.coe_coe, RingEquiv.coe_mk, EquivLike.coe_coe, Polynomial.coe_mapRingHom,
    Function.comp_apply, Polynomial.taylorAlgHom_apply, Polynomial.map_taylor,
    AlgEquiv.apply_symm_apply]
  rw [← Polynomial.map_taylor, Polynomial.coeff_map]

private theorem rothMvHasse_finSucc_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin (n + 1)) R) (a k : ℕ) (i : RothMvIndex n) :
    ((MvPolynomial.finSuccEquiv R n) (rothMvHasse (i.cons a) P)).coeff k =
      rothMvHasse i
        ((Polynomial.hasseDeriv a ((MvPolynomial.finSuccEquiv R n) P)).coeff k) := by
  ext l
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  rw [show (i.cons a : RothMvIndex (n + 1)) = Finsupp.cons a i from rfl]
  rw [show (l.cons k : RothMvIndex (n + 1)) = Finsupp.cons k l from rfl]
  rw [rothMvHasse_coeff, rothMvHasse_coeff, Polynomial.hasseDeriv_coeff]
  simp only [Fin.prod_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ,
    Finsupp.add_apply]
  rw [show (↑((k + a).choose a) : MvPolynomial (Fin n) R) =
    MvPolynomial.C ((k + a).choose a : R) by simp]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff]
  have hcons : Finsupp.cons k l + Finsupp.cons a i = Finsupp.cons (k + a) (l + i) := by
    ext h
    refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp
  rw [hcons]
  ac_rfl

private theorem rothTranslate_eval_coeff {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (p : Polynomial (MvPolynomial (Fin m) R)) (y : R)
    (i : RothMvIndex m) :
    (rothTranslate m x (Polynomial.eval (MvPolynomial.C y) p)).coeff i =
      ∑ k ∈ p.support, (rothTranslate m x (p.coeff k)).coeff i * y ^ k := by
  rw [Polynomial.eval_eq_sum]
  rw [Polynomial.sum_def, map_sum, MvPolynomial.coeff_sum]
  congr with k
  rw [map_mul, map_pow, rothTranslate_C]
  rw [← MvPolynomial.C_pow, mul_comm, MvPolynomial.coeff_C_mul]
  ac_rfl

private theorem rothTranslate_coeff_eq_eval_hasse {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (x : Fin m → R) (P : MvPolynomial (Fin m) R) (i : RothMvIndex m),
      (rothTranslate m x P).coeff i = MvPolynomial.eval x (rothMvHasse i P) := by
  intro m
  induction m with
  | zero =>
      intro x P i
      have hx : x = 0 := Subsingleton.elim _ _
      have hi : i = 0 := Subsingleton.elim _ _
      subst x
      subst i
      rw [rothMvHasse_zero_index]
      change P.coeff 0 = MvPolynomial.eval (0 : Fin 0 → R) P
      rw [MvPolynomial.eval_zero]
      rfl
  | succ n ih =>
      intro x P i
      let a : ℕ := i 0
      let it : RothMvIndex n := i.tail
      let xt : Fin n → R := fun h ↦ x h.succ
      let p : Polynomial (MvPolynomial (Fin n) R) := MvPolynomial.finSuccEquiv R n P
      let A : Polynomial (MvPolynomial (Fin n) R) := Polynomial.hasseDeriv a p
      let B : Polynomial (MvPolynomial (Fin n) R) :=
        MvPolynomial.finSuccEquiv R n (rothMvHasse (it.cons a) P)
      have hi : it.cons a = i := by
        simp [a, it]
      rw [← hi, rothTranslate_coeff_cons]
      change
        (rothTranslate n xt
          ((Polynomial.taylor (MvPolynomial.C (x 0)) p).coeff a)).coeff it = _
      rw [Polynomial.taylor_coeff]
      change (rothTranslate n xt (Polynomial.eval (MvPolynomial.C (x 0)) A)).coeff it = _
      rw [rothTranslate_eval_coeff]
      have hx : x = Fin.cons (x 0) xt := by
        ext h
        refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp [xt]
      rw [hx, MvPolynomial.eval_eq_eval_mv_eval']
      change (∑ k ∈ A.support, (rothTranslate n xt (A.coeff k)).coeff it * x 0 ^ k) =
        Polynomial.eval (x 0) (Polynomial.map (MvPolynomial.eval xt) B)
      have hBA : B.support ⊆ A.support := by
        intro k hk
        by_contra hkA
        have hAk : A.coeff k = 0 := Polynomial.notMem_support_iff.mp hkA
        have hBk := rothMvHasse_finSucc_coeff P a k it
        change B.coeff k = rothMvHasse it (A.coeff k) at hBk
        rw [hAk, rothMvHasse_zero] at hBk
        exact (Polynomial.mem_support_iff.mp hk) hBk
      have hmap : (Polynomial.map (MvPolynomial.eval xt) B).support ⊆ A.support :=
        (Polynomial.support_map_subset (MvPolynomial.eval xt) B).trans hBA
      rw [Polynomial.eval_eq_sum]
      rw [Polynomial.sum_eq_of_subset (fun e c ↦ c * x 0 ^ e) (by simp) hmap]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Polynomial.coeff_map]
      have hBk := rothMvHasse_finSucc_coeff P a k it
      change B.coeff k = rothMvHasse it (A.coeff k) at hBk
      rw [hBk, ← ih xt (A.coeff k) it]

private theorem rothTranslate_eval {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (x y : Fin m → R) (P : MvPolynomial (Fin m) R),
      MvPolynomial.eval y (rothTranslate m x P) =
        MvPolynomial.eval (fun h ↦ y h + x h) P := by
  intro m
  induction m with
  | zero =>
      intro x y P
      change MvPolynomial.eval y P = MvPolynomial.eval (fun h ↦ y h + x h) P
      exact congrArg (fun z : Fin 0 → R ↦ MvPolynomial.eval z P)
        (Subsingleton.elim _ _)
  | succ n ih =>
      intro x y P
      let xt : Fin n → R := fun h ↦ x h.succ
      let yt : Fin n → R := fun h ↦ y h.succ
      let p : Polynomial (MvPolynomial (Fin n) R) := MvPolynomial.finSuccEquiv R n P
      have hy : y = Fin.cons (y 0) yt := by
        ext h
        refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp [yt]
      have hxy : (fun h ↦ y h + x h) =
          Fin.cons (y 0 + x 0) (fun h ↦ yt h + xt h) := by
        ext h
        refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp [xt, yt]
      rw [hxy, hy]
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      rw [rothTranslate_finSuccEquiv]
      change Polynomial.eval (y 0)
        (Polynomial.map (MvPolynomial.eval yt)
          (Polynomial.map (rothTranslate n xt)
            (Polynomial.taylor (MvPolynomial.C (x 0)) p))) = _
      rw [Polynomial.map_map]
      have hhom :
          (MvPolynomial.eval yt).comp (rothTranslate n xt) =
            MvPolynomial.eval (fun h ↦ yt h + xt h) := by
        apply DFunLike.ext _ _
        intro Q
        exact ih xt yt Q
      rw [hhom, Polynomial.map_taylor]
      rw [Polynomial.taylor_eval]
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      simp only [MvPolynomial.eval_C, Fin.cons_zero]
      rfl

private noncomputable def rothMvWeight {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) : ℝ :=
  ∑ h, (i h : ℝ) / r h

private theorem rothMvWeight_add {m : ℕ} (r : Fin m → ℕ) (i j : RothMvIndex m) :
    rothMvWeight r (i + j) = rothMvWeight r i + rothMvWeight r j := by
  simp only [rothMvWeight, Finsupp.add_apply, Nat.cast_add, add_div,
    Finset.sum_add_distrib]

private theorem rothMvWeight_nonneg {m : ℕ} (r : Fin m → ℕ) (i : RothMvIndex m) :
    0 ≤ rothMvWeight r i := by
  unfold rothMvWeight
  positivity

private theorem rothMvWeight_mul {m k : ℕ} (r : Fin m → ℕ) (i : RothMvIndex m)
    (hk : 0 < k) (hr : ∀ h, 0 < r h) :
    rothMvWeight (fun h ↦ k * r h) i = rothMvWeight r i / k := by
  unfold rothMvWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _hh
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hrR : (r h : ℝ) ≠ 0 := by exact_mod_cast (hr h).ne'
  push_cast
  field_simp

private noncomputable def rothRidoutComplement {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) : RothMvIndex m :=
  Finsupp.equivFunOnFinite.symm fun h ↦ r h - i h

private theorem rothRidoutComplement_apply {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) (h : Fin m) :
    rothRidoutComplement r i h = r h - i h := by
  simp [rothRidoutComplement]

private theorem roth_ridout_weight_complement {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) (hr : ∀ h, 0 < r h) (hi : ∀ h, i h ≤ r h) :
    rothMvWeight r (rothRidoutComplement r i) = m - rothMvWeight r i := by
  calc
    rothMvWeight r (rothRidoutComplement r i) =
        ∑ h, (1 - (i h : ℝ) / r h) := by
      apply Finset.sum_congr rfl
      intro h _hh
      rw [rothRidoutComplement_apply, Nat.cast_sub (hi h)]
      have hr0 : (r h : ℝ) ≠ 0 := by exact_mod_cast (hr h).ne'
      field_simp
    _ = (m : ℝ) - rothMvWeight r i := by
      rw [Finset.sum_sub_distrib]
      simp [rothMvWeight]

private def rothMvVanishesBelow {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (x : Fin m → R) (r : Fin m → ℕ) (t : ℝ) : Prop :=
  ∀ i, rothMvWeight r i < t → (rothTranslate m x P).coeff i = 0

private theorem rothMvVanishesBelow_hasse {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (i : RothMvIndex m) :
    rothMvVanishesBelow (rothMvHasse i P) x r (t - rothMvWeight r i) := by
  intro j hj
  rw [rothTranslate_coeff_eq_eval_hasse, rothMvHasse_comp]
  have hw : rothMvWeight r (i + j) < t := by
    rw [rothMvWeight_add]
    linarith
  have hz := hP (i + j) hw
  rw [rothTranslate_coeff_eq_eval_hasse] at hz
  simp [hz]

private theorem rothMvVanishesBelow_mul {m : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
    (hP : rothMvVanishesBelow P x r a) (hQ : rothMvVanishesBelow Q x r b) :
    rothMvVanishesBelow (P * Q) x r (a + b) := by
  classical
  intro i hi
  rw [map_mul, ← MvPolynomial.notMem_support_iff]
  intro himem
  have hadd := MvPolynomial.support_mul
    (rothTranslate m x P) (rothTranslate m x Q) himem
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hadd
  have hPu : (rothTranslate m x P).coeff u ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hu
  have hQv : (rothTranslate m x Q).coeff v ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hv
  have hwu : a ≤ rothMvWeight r u := by
    by_contra hnot
    exact hPu (hP u (lt_of_not_ge hnot))
  have hwv : b ≤ rothMvWeight r v := by
    by_contra hnot
    exact hQv (hQ v (lt_of_not_ge hnot))
  rw [← huv, rothMvWeight_add] at hi
  linarith

private theorem rothMvVanishesBelow_zero {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin m → R) (r : Fin m → ℕ) (t : ℝ) :
  rothMvVanishesBelow (0 : MvPolynomial (Fin m) R) x r t := by
  intro i _hi
  simp

private theorem rothMvVanishesBelow_nonpos {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (x : Fin m → R) (r : Fin m → ℕ)
    {t : ℝ} (ht : t ≤ 0) : rothMvVanishesBelow P x r t := by
  intro i hi
  exact (not_lt_of_ge (rothMvWeight_nonneg r i) (hi.trans_le ht)).elim

private theorem rothMvVanishesBelow_add {m : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (hQ : rothMvVanishesBelow Q x r t) :
  rothMvVanishesBelow (P + Q) x r t := by
  intro i hi
  rw [map_add, MvPolynomial.coeff_add, hP i hi, hQ i hi, add_zero]

private theorem rothMvVanishesBelow_neg {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) :
    rothMvVanishesBelow (-P) x r t := by
  intro i hi
  rw [map_neg, MvPolynomial.coeff_neg, hP i hi, neg_zero]

private theorem rothMvVanishesBelow_smul {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (c : R) :
    rothMvVanishesBelow (c • P) x r t := by
  rw [MvPolynomial.smul_eq_C_mul]
  intro i hi
  rw [map_mul, rothTranslate_C]
  simp [hP i hi]

private theorem rothMvVanishesBelow_mono {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
    (hP : rothMvVanishesBelow P x r a) (hba : b ≤ a) :
    rothMvVanishesBelow P x r b := by
  intro i hi
  exact hP i (hi.trans_le hba)

private theorem rothMvVanishesBelow_max {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
    (ha : rothMvVanishesBelow P x r a) (hb : rothMvVanishesBelow P x r b) :
    rothMvVanishesBelow P x r (max a b) := by
  rcases le_total a b with hab | hba
  · simpa [max_eq_right hab] using hb
  · simpa [max_eq_left hba] using ha

private theorem rothMvVanishesBelow_mul_weights {m k : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (hk : 0 < k) (hr : ∀ h, 0 < r h) :
    rothMvVanishesBelow P x (fun h ↦ k * r h) (t / k) := by
  intro i hi
  apply hP i
  rw [rothMvWeight_mul r i hk hr] at hi
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hk)).mp hi

private theorem rothMvVanishesBelow_finset_sum {m : ℕ} {R : Type*} [CommRing R]
    {J : Type*} (s : Finset J) {P : J → MvPolynomial (Fin m) R}
    {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : ∀ j ∈ s, rothMvVanishesBelow (P j) x r t) :
    rothMvVanishesBelow (∑ j ∈ s, P j) x r t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rothMvVanishesBelow_zero x r t
  | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      exact rothMvVanishesBelow_add (hP j (Finset.mem_insert_self _ _))
        (ih fun k hk ↦ hP k (Finset.mem_insert_of_mem hk))

private theorem rothMvVanishesBelow_finset_prod {m : ℕ} {R : Type*} [CommRing R]
    {J : Type*} (s : Finset J) (P : J → MvPolynomial (Fin m) R)
    (a : J → ℝ) {x : Fin m → R} {r : Fin m → ℕ}
    (hP : ∀ j ∈ s, rothMvVanishesBelow (P j) x r (a j)) :
    rothMvVanishesBelow (∏ j ∈ s, P j) x r (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro i hi
      simp only [Finset.prod_empty, map_one]
      have hneg : rothMvWeight r i < 0 := hi
      have hnonneg : 0 ≤ rothMvWeight r i := by
        unfold rothMvWeight
        positivity
      exact (not_lt_of_ge hnonneg hneg).elim
  | @insert j s hjs ih =>
      rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
      exact rothMvVanishesBelow_mul (hP j (Finset.mem_insert_self _ _))
        (ih fun k hk ↦ hP k (Finset.mem_insert_of_mem hk))

private noncomputable def rothHasseDet {m k : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (u v : Fin k → RothMvIndex m) :
    MvPolynomial (Fin m) R :=
  Matrix.det fun s t ↦ rothMvHasse (u s + v t) P

private theorem rothHasseDet_map {m k : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin m) R) (u v : Fin k → RothMvIndex m) :
    MvPolynomial.map f (rothHasseDet P u v) =
      rothHasseDet (MvPolynomial.map f P) u v := by
  classical
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u s + v t) P
  unfold rothHasseDet
  change MvPolynomial.map f M.det = _
  rw [RingHom.map_det]
  congr 1
  funext s t
  exact rothMvHasse_map f (u s + v t) P

private theorem rothHasseDet_vanishesBelow {m k : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {T : ℝ}
    (hP : rothMvVanishesBelow P x r T) (u v : Fin k → RothMvIndex m) :
    rothMvVanishesBelow (rothHasseDet P u v) x r
      ((k : ℝ) * T - ∑ s, rothMvWeight r (u s) - ∑ t, rothMvWeight r (v t)) := by
  classical
  unfold rothHasseDet
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u s + v t) P
  change rothMvVanishesBelow M.det x r _
  rw [Matrix.det_apply M]
  apply rothMvVanishesBelow_finset_sum
  intro σ _hσ
  have hprod := rothMvVanishesBelow_finset_prod Finset.univ
    (fun s : Fin k ↦ rothMvHasse (u (σ s) + v s) P)
    (fun s : Fin k ↦ T - rothMvWeight r (u (σ s) + v s))
    (fun s _hs ↦ rothMvVanishesBelow_hasse hP (u (σ s) + v s))
  have hprod' : rothMvVanishesBelow (∏ s, M (σ s) s) x r
      ((k : ℝ) * T - ∑ s, rothMvWeight r (u s) -
        ∑ t, rothMvWeight r (v t)) := by
    apply rothMvVanishesBelow_mono hprod
    simp only [rothMvWeight_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : (∑ s, rothMvWeight r (u (σ s))) = ∑ s, rothMvWeight r (u s) :=
      Equiv.sum_comp σ (fun s ↦ rothMvWeight r (u s))
    rw [hsum]
    linarith
  obtain hsign | hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [hsign] using hprod'
  · simpa [hsign] using rothMvVanishesBelow_neg hprod'

private theorem rothHasseDet_vanishesBelow_of_rowWeight_le
    {m k : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {T ρ : ℝ}
    (hP : rothMvVanishesBelow P x r T) (u v : Fin k → RothMvIndex m)
    (hu : ∀ s, rothMvWeight r (u s) ≤ ρ) :
    rothMvVanishesBelow (rothHasseDet P u v) x r
      (∑ t, max 0 (T - ρ - rothMvWeight r (v t))) := by
  classical
  unfold rothHasseDet
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u s + v t) P
  change rothMvVanishesBelow M.det x r _
  rw [Matrix.det_apply M]
  apply rothMvVanishesBelow_finset_sum
  intro σ _hσ
  have hentry : ∀ s : Fin k,
      rothMvVanishesBelow (rothMvHasse (u (σ s) + v s) P) x r
        (max 0 (T - ρ - rothMvWeight r (v s))) := by
    intro s
    have hder := rothMvVanishesBelow_hasse hP (u (σ s) + v s)
    have hzero := rothMvVanishesBelow_nonpos
      (rothMvHasse (u (σ s) + v s) P) x r (le_refl 0)
    apply rothMvVanishesBelow_mono (rothMvVanishesBelow_max hzero hder)
    rw [rothMvWeight_add]
    exact max_le_max le_rfl (by linarith [hu (σ s)])
  have hprod := rothMvVanishesBelow_finset_prod Finset.univ
    (fun s : Fin k ↦ rothMvHasse (u (σ s) + v s) P)
    (fun s ↦ max 0 (T - ρ - rothMvWeight r (v s)))
    (fun s _hs ↦ hentry s)
  obtain hsign | hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [M, hsign] using hprod
  · simpa [M, hsign] using rothMvVanishesBelow_neg hprod

private theorem roth_exists_row_det_ne_zero_of_mem_span {k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin k) (Fin k) K) (i : Fin k) (S : Set (Fin k → K))
    (hA : A.det ≠ 0) (hi : A i ∈ Submodule.span K S) :
    ∃ v ∈ S, (A.updateRow i v).det ≠ 0 := by
  classical
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hall : ∀ v ∈ Submodule.span K S, (A.updateRow i v).det = 0 := by
    intro v hv
    apply Submodule.span_induction (R := K) (s := S)
      (p := fun v _ ↦ (A.updateRow i v).det = 0)
    · intro v hv
      exact h v hv
    · apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp [Matrix.updateRow_apply]
    · intro u v _hu _hv hu hv
      rw [Matrix.det_updateRow_add, hu, hv, add_zero]
    · intro c v _hv hv
      rw [Matrix.det_updateRow_smul, hv, mul_zero]
    · exact hv
  have := hall (A i) hi
  rw [Matrix.updateRow_eq_self] at this
  exact hA this

private theorem roth_exists_nonsingular_rows_of_mem_span {k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin k) (Fin k) K) (S : Fin k → Set (Fin k → K))
    (hA : A.det ≠ 0) (hspan : ∀ i, A i ∈ Submodule.span K (S i)) :
    ∃ B : Matrix (Fin k) (Fin k) K, B.det ≠ 0 ∧ ∀ i, B i ∈ S i := by
  classical
  have aux : ∀ s : Finset (Fin k),
      ∃ B : Matrix (Fin k) (Fin k) K, B.det ≠ 0 ∧
        (∀ i ∈ s, B i ∈ S i) ∧ (∀ i ∉ s, B i = A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨A, hA, by simp, by simp⟩
    | @insert i s his ih =>
        obtain ⟨B, hB, hBs, hBout⟩ := ih
        have hBi : B i ∈ Submodule.span K (S i) := by
          rw [hBout i his]
          exact hspan i
        obtain ⟨v, hv, hBv⟩ :=
          roth_exists_row_det_ne_zero_of_mem_span B i (S i) hB hBi
        refine ⟨B.updateRow i v, hBv, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · simpa using hv
          · have hji : j ≠ i := by
              intro hji
              subst j
              exact his hjs
            rw [Matrix.updateRow_ne hji]
            exact hBs j hjs
        · intro j hj
          have hji : j ≠ i := by
            intro hji
            subst j
            exact hj (Finset.mem_insert_self i s)
          rw [Matrix.updateRow_ne hji]
          exact hBout j (fun hjs ↦ hj (Finset.mem_insert_of_mem hjs))
  obtain ⟨B, hB, hrows, _⟩ := aux Finset.univ
  exact ⟨B, hB, fun i ↦ hrows i (Finset.mem_univ i)⟩

private theorem roth_wronskian_ne_zero_of_natDegree_ne {K : Type*} [Field K] [CharZero K]
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree ≠ g.natDegree) :
    Polynomial.wronskian f g ≠ 0 := by
  intro hw
  unfold Polynomial.wronskian at hw
  by_cases hfdeg : f.natDegree = 0
  · have hgdeg : g.natDegree ≠ 0 := by aesop
    have hfd : f.derivative = 0 := Polynomial.derivative_eq_zero.mpr hfdeg
    rw [hfd, zero_mul, sub_zero] at hw
    exact mul_ne_zero hf (Polynomial.derivative_ne_zero.mpr hgdeg) hw
  · by_cases hgdeg : g.natDegree = 0
    · have hgd : g.derivative = 0 := Polynomial.derivative_eq_zero.mpr hgdeg
      rw [hgd, mul_zero, zero_sub] at hw
      exact neg_ne_zero.mpr (mul_ne_zero (Polynomial.derivative_ne_zero.mpr hfdeg) hg) hw
    · have hfd : f.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hfdeg
      have hgd : g.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hgdeg
      have hdegrees : (f * g.derivative).degree = (f.derivative * g).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hf hgd),
          Polynomial.degree_eq_natDegree (mul_ne_zero hfd hg),
          Polynomial.natDegree_mul hf hgd, Polynomial.natDegree_mul hfd hg,
          Polynomial.natDegree_derivative, Polynomial.natDegree_derivative]
        norm_cast
        omega
      have hlc : (f * g.derivative).leadingCoeff ≠
          (f.derivative * g).leadingCoeff := by
        simp only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_derivative]
        intro heq
        have hflc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
        have hglc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
        apply hdeg
        apply Nat.cast_injective (R := K)
        have heq' : f.leadingCoeff * g.leadingCoeff * (g.natDegree : K) =
            f.leadingCoeff * g.leadingCoeff * (f.natDegree : K) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using heq
        exact (mul_left_cancel₀ (mul_ne_zero hflc hglc)) heq'.symm
      have hlead := Polynomial.leadingCoeff_sub_of_degree_eq hdegrees hlc
      rw [hw, Polynomial.leadingCoeff_zero] at hlead
      exact sub_ne_zero.mpr hlc hlead.symm

private theorem roth_wronskian_eq_zero_imp_eq_smul {K : Type*} [Field K] [CharZero K]
    {f g : K[X]} (hf : f ≠ 0) (hw : Polynomial.wronskian f g = 0) :
    ∃ c : K, g = c • f := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  have hdeg : f.natDegree = g.natDegree := by
    by_contra hne
    exact roth_wronskian_ne_zero_of_natDegree_ne hf hg hne hw
  let c := g.leadingCoeff / f.leadingCoeff
  let h := g - c • f
  have hdegree : h.degree < f.degree := by
    have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
      (Polynomial.leadingCoeff_ne_zero.mpr hf)
    have hcf : c • f ≠ 0 := smul_ne_zero hc hf
    have hlt : h.degree < g.degree := by
      apply Polynomial.degree_sub_lt_left
      · rw [Polynomial.degree_eq_natDegree hg, Polynomial.degree_eq_natDegree hcf]
        rw [Polynomial.natDegree_smul f hc]
        exact_mod_cast hdeg.symm
      · exact hg
      · dsimp [c]
        rw [Polynomial.leadingCoeff_smul_of_smul_regular f
          (IsSMulRegular.of_ne_zero hc : IsSMulRegular K c)]
        simp only [smul_eq_mul]
        exact (div_mul_cancel₀ g.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hf)).symm
    simpa [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree hg, hdeg] using hlt
  have hwr : Polynomial.wronskian f h = 0 := by
    dsimp [h]
    unfold Polynomial.wronskian
    simp only [Polynomial.derivative_sub, Polynomial.derivative_smul]
    unfold Polynomial.wronskian at hw
    simp only [Polynomial.smul_eq_C_mul]
    calc
      f * (g.derivative - Polynomial.C c * f.derivative) -
          f.derivative * (g - Polynomial.C c * f) =
          f * g.derivative - f.derivative * g := by ring
      _ = 0 := hw
  have hh : h = 0 := by
    by_contra hh
    have hnd : f.natDegree ≠ h.natDegree := by
      intro heq
      have := hdegree
      rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree hh, heq] at this
      exact lt_irrefl _ this
    exact roth_wronskian_ne_zero_of_natDegree_ne hf hh hnd hwr
  exact ⟨c, sub_eq_zero.mp hh⟩

private noncomputable def rothPolyDerivativeRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) (n : ℕ) : Fin k → K[X] :=
  fun j ↦ Polynomial.derivative^[n] (f j)

private def rothPolyJetRows {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) (s : ℕ) : Set (Fin k → K[X]) :=
  {v | ∃ n ≤ s, v = rothPolyDerivativeRow f n}

private noncomputable def rothPolyRowDerivative {k : ℕ} {K : Type*} [Field K]
    (v : Fin k → K[X]) : Fin k → K[X] :=
  fun j ↦ (v j).derivative

private theorem rothPolyJetRows_mono {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) {s t : ℕ} (hst : s ≤ t) :
    rothPolyJetRows f s ⊆ rothPolyJetRows f t := by
  rintro v ⟨n, hn, rfl⟩
  exact ⟨n, hn.trans hst, rfl⟩

private theorem rothPolyRowDerivative_derivativeRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) (n : ℕ) :
    rothPolyRowDerivative (rothPolyDerivativeRow f n) = rothPolyDerivativeRow f (n + 1) := by
  ext j
  simp only [rothPolyRowDerivative, rothPolyDerivativeRow]
  rw [Function.iterate_succ_apply']

private theorem rothPolyRowDerivative_mem_span {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) {s : ℕ} {v : Fin k → K[X]}
    (hv : v ∈ Submodule.span K[X] (rothPolyJetRows f s)) :
    rothPolyRowDerivative v ∈ Submodule.span K[X] (rothPolyJetRows f (s + 1)) := by
  let T := Submodule.span K[X] (rothPolyJetRows f (s + 1))
  have hold : Submodule.span K[X] (rothPolyJetRows f s) ≤ T :=
    Submodule.span_mono (rothPolyJetRows_mono f (Nat.le_succ s))
  apply Submodule.span_induction (R := K[X]) (s := rothPolyJetRows f s)
    (p := fun v _ ↦ rothPolyRowDerivative v ∈ T)
  · rintro _ ⟨n, hn, rfl⟩
    rw [rothPolyRowDerivative_derivativeRow]
    exact Submodule.subset_span ⟨n + 1, Nat.add_le_add_right hn 1, rfl⟩
  · have hz : rothPolyRowDerivative (0 : Fin k → K[X]) = 0 := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hz]
    exact T.zero_mem
  · intro u w hu hw hu' hw'
    have hadd : rothPolyRowDerivative (u + w) =
        rothPolyRowDerivative u + rothPolyRowDerivative w := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hadd]
    exact T.add_mem hu' hw'
  · intro c w hw hw'
    have hwT : w ∈ T := hold hw
    have hsum : Polynomial.derivative c • w + c • rothPolyRowDerivative w ∈ T :=
      T.add_mem (T.smul_mem _ hwT) (T.smul_mem _ hw')
    convert hsum using 1
    ext j
    simp [rothPolyRowDerivative, Polynomial.derivative_mul]
  · exact hv

private noncomputable def rothPolyWronskianRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) : Fin (k + 1) → K[X] :=
  fun j ↦ Polynomial.wronskian (f 0) (f j)

private noncomputable def rothPolyWronskianDerivativeRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) (n : ℕ) : Fin (k + 1) → K[X] :=
  fun j ↦ Polynomial.derivative^[n] (Polynomial.wronskian (f 0) (f j))

private theorem rothPolyWronskianDerivativeRow_zero {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) (n : ℕ) :
    rothPolyWronskianDerivativeRow f n 0 = 0 := by
  change Polynomial.derivative^[n] (Polynomial.wronskian (f 0) (f 0)) = 0
  rw [Polynomial.wronskian_self_eq_zero]
  simp

private theorem rothPolyWronskianRow_mem_span {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) :
    rothPolyWronskianRow f ∈ Submodule.span K[X] (rothPolyJetRows f 1) := by
  have h0 : rothPolyDerivativeRow f 0 ∈
      Submodule.span K[X] (rothPolyJetRows f 1) :=
    Submodule.subset_span ⟨0, by omega, rfl⟩
  have h1 : rothPolyDerivativeRow f 1 ∈
      Submodule.span K[X] (rothPolyJetRows f 1) :=
    Submodule.subset_span ⟨1, le_rfl, rfl⟩
  have hmem := (Submodule.span K[X] (rothPolyJetRows f 1)).sub_mem
    ((Submodule.span K[X] (rothPolyJetRows f 1)).smul_mem (f 0) h1)
    ((Submodule.span K[X] (rothPolyJetRows f 1)).smul_mem (f 0).derivative h0)
  convert hmem using 1
  ext j
  simp [rothPolyWronskianRow, rothPolyDerivativeRow, Polynomial.wronskian]

private theorem rothPolyWronskianDerivativeRow_mem_span {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) (n : ℕ) :
    rothPolyWronskianDerivativeRow f n ∈
      Submodule.span K[X] (rothPolyJetRows f (n + 1)) := by
  induction n with
  | zero =>
      change rothPolyWronskianRow f ∈ Submodule.span K[X] (rothPolyJetRows f 1)
      exact rothPolyWronskianRow_mem_span f
  | succ n ih =>
      have hder := rothPolyRowDerivative_mem_span f ih
      convert hder using 1
      · ext j
        simp only [rothPolyRowDerivative, rothPolyWronskianDerivativeRow]
        rw [Function.iterate_succ_apply']

private theorem rothPolyWronskian_tail_linearIndependent {k : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : Fin (k + 1) → K[X]) (hf : LinearIndependent K f) :
    LinearIndependent K (fun j : Fin k ↦ Polynomial.wronskian (f 0) (f j.succ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let h : K[X] := ∑ j, c j • f j.succ
  have hwr : Polynomial.wronskian (f 0) h = 0 := by
    calc
      Polynomial.wronskian (f 0) h =
          ∑ j, c j • Polynomial.wronskian (f 0) (f j.succ) := by
        simp [h, ← Polynomial.wronskianBilin_apply]
      _ = 0 := hc
  obtain ⟨a, ha⟩ := roth_wronskian_eq_zero_imp_eq_smul (hf.ne_zero 0) hwr
  let d : Fin (k + 1) → K := Fin.cons (-a) (fun i ↦ c i)
  have hrel : ∑ i, d i • f i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d, Fin.cons_zero, Fin.cons_succ]
    change (-a) • f 0 + h = 0
    rw [ha]
    simp
  have hz := Fintype.linearIndependent_iff.mp hf d hrel j.succ
  simpa [d] using hz

private theorem roth_exists_poly_adapted_matrix {K : Type*} [Field K] [CharZero K] :
    ∀ {k : ℕ} (f : Fin k → K[X]), LinearIndependent K f →
      ∃ A : Matrix (Fin k) (Fin k) K[X], A.det ≠ 0 ∧
        ∀ s : Fin k, A s ∈ Submodule.span K[X] (rothPolyJetRows f s) := by
  intro k
  induction k with
  | zero =>
      intro f _hf
      refine ⟨0, by simp, ?_⟩
      exact fun s ↦ Fin.elim0 s
  | succ k ih =>
      intro f hf
      let g : Fin k → K[X] :=
        fun j ↦ Polynomial.wronskian (f 0) (f j.succ)
      have hg : LinearIndependent K g := by
        exact rothPolyWronskian_tail_linearIndependent f hf
      obtain ⟨A, hA, hArows⟩ := ih g hg
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] :=
        Fin.cases f (fun s ↦ Fin.cons 0 (A s))
      have hBdet : B.det = f 0 * A.det := by
        rw [Matrix.det_succ_column_zero]
        rw [Fin.sum_univ_succ]
        simp [B, Matrix.submatrix, hf.ne_zero 0]
        rfl
      have hB : B.det ≠ 0 := by
        rw [hBdet]
        exact mul_ne_zero (hf.ne_zero 0) hA
      refine ⟨B, hB, ?_⟩
      intro s
      refine Fin.cases ?_ (fun t ↦ ?_) s
      · change f ∈ Submodule.span K[X] (rothPolyJetRows f 0)
        apply Submodule.subset_span
        refine ⟨0, le_rfl, ?_⟩
        ext j
        simp [rothPolyDerivativeRow]
      · change Fin.cons 0 (A t) ∈
          Submodule.span K[X] (rothPolyJetRows f t.succ)
        let T := Submodule.span K[X] (rothPolyJetRows f t.succ)
        apply Submodule.span_induction (R := K[X]) (s := rothPolyJetRows g t)
          (p := fun v _ ↦ Fin.cons 0 v ∈ T)
        · rintro _ ⟨n, hn, rfl⟩
          have heq : Fin.cons 0 (rothPolyDerivativeRow g n) =
              rothPolyWronskianDerivativeRow f n := by
            ext j
            refine Fin.cases ?_ (fun u ↦ ?_) j
            · simp [rothPolyWronskianDerivativeRow_zero]
            · simp [rothPolyDerivativeRow, rothPolyWronskianDerivativeRow, g]
          rw [heq]
          exact Submodule.span_mono (rothPolyJetRows_mono f (Nat.add_le_add_right hn 1))
            (rothPolyWronskianDerivativeRow_mem_span f n)
        · have hz : (Fin.cons (0 : K[X]) (0 : Fin k → K[X]) :
              Fin (k + 1) → K[X]) = 0 := by
            ext j
            refine Fin.cases (by simp) (fun w ↦ by simp) j
          rw [hz]
          exact T.zero_mem
        · intro u v _hu _hv hu hv
          have hadd : (Fin.cons (0 : K[X]) (u + v) : Fin (k + 1) → K[X]) =
              Fin.cons 0 u + Fin.cons 0 v := by
            ext j
            refine Fin.cases (by simp) (fun w ↦ by simp) j
          rw [hadd]
          exact T.add_mem hu hv
        · intro c v _hv hv
          have hsmul : (Fin.cons (0 : K[X]) (c • v) : Fin (k + 1) → K[X]) =
              c • Fin.cons 0 v := by
            ext j
            refine Fin.cases (by simp) (fun w ↦ by simp) j
          rw [hsmul]
          exact T.smul_mem c hv
        · exact hArows t

private theorem roth_exists_poly_wronskian_orders {k : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : Fin k → K[X]) (hf : LinearIndependent K f) :
    ∃ n : Fin k → ℕ, (∀ s, n s ≤ s) ∧
      (Matrix.det fun s j ↦ Polynomial.derivative^[n s] (f j)) ≠ 0 := by
  classical
  obtain ⟨A, hA, hArows⟩ := roth_exists_poly_adapted_matrix f hf
  obtain ⟨B, hB, hBrows⟩ :=
    roth_exists_nonsingular_rows_of_mem_span A (fun s ↦ rothPolyJetRows f s)
      hA hArows
  choose n hn hrow using hBrows
  refine ⟨n, hn, ?_⟩
  have hBeq : B = fun s j ↦ Polynomial.derivative^[n s] (f j) := by
    ext s j
    rw [hrow s]
    rfl
  rwa [← hBeq]

private theorem roth_poly_wronskian_ne_zero {k : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : Fin k → K[X]) (hf : LinearIndependent K f) :
    (Matrix.det fun s j ↦ Polynomial.derivative^[s.val] (f j)) ≠ 0 := by
  obtain ⟨n, hn, hdet⟩ := roth_exists_poly_wronskian_orders f hf
  have hninj : Function.Injective n := by
    intro s t hst
    by_contra hne
    apply hdet
    apply Matrix.det_zero_of_row_eq hne
    ext j
    rw [hst]
  have hnid : ∀ s : Fin k, n s = s.val := by
    cases k with
    | zero => exact fun s ↦ Fin.elim0 s
    | succ k =>
        have hprefix : ∀ s : Fin (k + 1), ∀ t : Fin (k + 1), t.val ≤ s.val → n t = t.val := by
          intro s
          induction s using Fin.induction with
          | zero =>
              intro t ht
              have htval : t.val = 0 := Nat.eq_zero_of_le_zero (by simpa using ht)
              have ht0 : t = 0 := Fin.eq_of_val_eq htval
              subst t
              exact Nat.eq_zero_of_le_zero (hn 0)
          | succ s ih =>
              intro t ht
              by_cases hts : t = s.succ
              · subst t
                apply Nat.le_antisymm (hn s.succ)
                by_contra hnot
                have hlt : n s.succ < s.succ.val := Nat.lt_of_not_ge hnot
                let u : Fin (k + 1) := ⟨n s.succ, hlt.trans s.succ.isLt⟩
                have hu : u.val ≤ s.castSucc.val := by
                  dsimp [u]
                  simpa using Nat.le_pred_of_lt hlt
                have hnu := ih u hu
                have hcollision : n u = n s.succ := by simpa [u] using hnu
                have hus := hninj hcollision
                have := congrArg Fin.val hus
                simp [u] at this
                omega
              · apply ih t
                have hlt : t.val < s.succ.val := lt_of_le_of_ne ht (by
                  intro heq
                  apply hts
                  exact Fin.eq_of_val_eq heq)
                simpa using Nat.le_pred_of_lt hlt
        exact fun s ↦ hprefix s s le_rfl
  simpa only [hnid] using hdet

private theorem roth_poly_hasse_wronskian_ne_zero {k : ℕ}
    (f : Fin k → ℚ[X]) (hf : LinearIndependent ℚ f) :
    (Matrix.det fun s j ↦ Polynomial.hasseDeriv s.val (f j)) ≠ 0 := by
  let A : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun s j ↦ Polynomial.derivative^[s.val] (f j)
  let H : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun s j ↦ Polynomial.hasseDeriv s.val (f j)
  have hder : A.det ≠ 0 := roth_poly_wronskian_ne_zero f hf
  intro hhasse
  apply hder
  have hhasse' : H.det = 0 := hhasse
  have heq : A.det =
      Polynomial.C (∏ s : Fin k, (s.val.factorial : ℚ)) * H.det := by
    classical
    rw [Matrix.det_apply A, Matrix.det_apply H, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _hσ
    have hprod : ∏ s, A (σ s) s =
        Polynomial.C (∏ s : Fin k, (s.val.factorial : ℚ)) * ∏ s, H (σ s) s := by
      have hfactor : (∏ s : Fin k, ((σ s).val.factorial : ℚ)) =
          ∏ s : Fin k, (s.val.factorial : ℚ) :=
        Equiv.prod_comp σ (fun s : Fin k ↦ (s.val.factorial : ℚ))
      dsimp [A, H]
      rw [← hfactor, map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro s _hs
      have hfac :=
        congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℚ) (σ s).val) (f s)
      simpa [smul_eq_mul] using hfac.symm
    rw [hprod]
    obtain hsign | hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
    · simp [hsign]
    · simp [hsign]
  rw [heq, hhasse', mul_zero]

private def rothKroneckerEncode {m : ℕ} (D : ℕ) (i : Fin m → ℕ) : ℕ :=
  ∑ h : Fin m, i h * D ^ (h : ℕ)

private theorem rothKroneckerEncode_succ {m D : ℕ} (i : Fin (m + 1) → ℕ) :
    rothKroneckerEncode D i =
      i 0 + D * rothKroneckerEncode D (fun h ↦ i h.succ) := by
  rw [rothKroneckerEncode, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, rothKroneckerEncode, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _hh
  simp [mul_left_comm, mul_comm]

private theorem rothKroneckerEncode_injective : ∀ {m D : ℕ}, 1 < D →
    ∀ {i j : Fin m → ℕ}, (∀ h, i h < D) → (∀ h, j h < D) →
      rothKroneckerEncode D i = rothKroneckerEncode D j → i = j := by
  intro m
  induction m with
  | zero =>
      intro D _hD i j _hi _hj _heq
      funext h
      exact Fin.elim0 h
  | succ m ih =>
      intro D hD i j hi hj heq
      rw [rothKroneckerEncode_succ, rothKroneckerEncode_succ] at heq
      have hzero : i 0 = j 0 := by
        have hmod := congrArg (fun n ↦ n % D) heq
        simpa [Nat.mod_eq_of_lt (hi 0), Nat.mod_eq_of_lt (hj 0)] using hmod
      have htailEq : rothKroneckerEncode D (fun (h : Fin m) ↦ i h.succ) =
          rothKroneckerEncode D (fun (h : Fin m) ↦ j h.succ) := by
        rw [hzero] at heq
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hD) (Nat.add_left_cancel heq)
      have htail : (fun (h : Fin m) ↦ i h.succ) = fun (h : Fin m) ↦ j h.succ :=
        ih hD (fun (h : Fin m) ↦ hi h.succ) (fun (h : Fin m) ↦ hj h.succ) htailEq
      funext h
      refine Fin.cases hzero (fun t ↦ ?_) h
      exact congrFun htail t

private noncomputable def rothKronecker {m : ℕ} {K : Type*} [Field K] (D : ℕ) :
    MvPolynomial (Fin m) K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun h ↦ Polynomial.X ^ D ^ (h : ℕ))

private theorem rothKronecker_monomial {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (i : Fin m →₀ ℕ) (c : K) :
    rothKronecker D (MvPolynomial.monomial i c) =
      Polynomial.monomial (rothKroneckerEncode D fun h ↦ i h) c := by
  rw [rothKronecker, MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  congr 1
  unfold rothKroneckerEncode
  calc
    ∑ a ∈ i.support, D ^ (a : ℕ) * i a =
        ∑ a : Fin m, D ^ (a : ℕ) * i a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ha hnot
      have hai : i a = 0 := by simpa using hnot
      simp [hai]
    _ = ∑ a : Fin m, i a * D ^ (a : ℕ) := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact Nat.mul_comm _ _

private theorem rothKronecker_eq_sum {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (P : MvPolynomial (Fin m) K) :
    rothKronecker D P = ∑ i ∈ P.support,
      Polynomial.monomial (rothKroneckerEncode D fun h ↦ i h) (P.coeff i) := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [rothKronecker_monomial]

private def rothKroneckerBounded {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (P : MvPolynomial (Fin m) K) : Prop :=
  ∀ i ∈ P.support, ∀ h, i h < D

private theorem rothKronecker_ne_zero_of_bounded {m : ℕ} {K : Type*} [Field K] {D : ℕ}
    (hD : 1 < D) {P : MvPolynomial (Fin m) K} (hP : P ≠ 0)
    (hb : rothKroneckerBounded D P) : rothKronecker D P ≠ 0 := by
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr hP
  have hci : P.coeff i ≠ 0 := MvPolynomial.mem_support_iff.mp hi
  have hcoeff : (rothKronecker D P).coeff (rothKroneckerEncode D fun h ↦ i h) =
      P.coeff i := by
    rw [rothKronecker_eq_sum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have henc : rothKroneckerEncode D (fun h ↦ j h) ≠
          rothKroneckerEncode D (fun h ↦ i h) := by
        intro heq
        apply hji
        apply Finsupp.ext
        intro h
        exact congrFun (rothKroneckerEncode_injective hD (hb j hj) (hb i hi) heq) h
      simp [henc]
    · exact fun hnot ↦ (hnot hi).elim
  intro hz
  have := congrArg (fun Q : K[X] ↦ Q.coeff (rothKroneckerEncode D fun h ↦ i h)) hz
  rw [hcoeff, Polynomial.coeff_zero] at this
  exact hci this

private theorem rothKroneckerBounded_finset_sum {m : ℕ} {K : Type*} [Field K] {D : ℕ}
    {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin m) K)
    (hP : ∀ a ∈ s, rothKroneckerBounded D (P a)) :
    rothKroneckerBounded D (∑ a ∈ s, P a) := by
  intro i hi h
  by_contra hnot
  have hz : (∑ a ∈ s, P a).coeff i = 0 := by
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finsupp.notMem_support_iff.mp
    exact fun hia ↦ hnot (hP a ha i hia h)
  exact (MvPolynomial.mem_support_iff.mp hi) hz

private theorem rothKronecker_linearIndependent {m k : ℕ} {K : Type*} [Field K]
    {D : ℕ} (hD : 1 < D) (f : Fin k → MvPolynomial (Fin m) K)
    (hf : LinearIndependent K f) (hb : ∀ j, rothKroneckerBounded D (f j)) :
    LinearIndependent K (fun j ↦ rothKronecker D (f j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P := ∑ a, c a • f a
  have hmap : rothKronecker D P = 0 := by
    dsimp [P]
    rw [map_sum]
    simpa [Algebra.smul_def, rothKronecker] using hc
  have hPb : rothKroneckerBounded D P := by
    dsimp [P]
    apply rothKroneckerBounded_finset_sum Finset.univ
    intro a _ha i hi h
    by_cases hca : c a = 0
    · simp [hca] at hi
    · have hsupp : (c a • f a).support = (f a).support :=
        MvPolynomial.support_smul_eq hca (f a)
      rw [hsupp] at hi
      exact hb a i hi h
  have hPzero : P = 0 := by
    by_contra hP
    exact rothKronecker_ne_zero_of_bounded hD hP hPb hmap
  exact Fintype.linearIndependent_iff.mp hf c hPzero j

private theorem rothKronecker_X {m : ℕ} {K : Type*} [Field K] (D : ℕ) (h : Fin m) :
    rothKronecker D (MvPolynomial.X h : MvPolynomial (Fin m) K) =
      Polynomial.X ^ D ^ (h : ℕ) := by
  simp [rothKronecker]

private theorem rothKronecker_derivative {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (P : MvPolynomial (Fin m) K) :
    (rothKronecker D P).derivative = ∑ h : Fin m,
      Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
        rothKronecker D (MvPolynomial.pderiv h P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [rothKronecker]
  | add P Q hP hQ =>
      simp only [map_add, hP, hQ]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _hh
      ring
  | mul_X P n hP =>
      have hsecond : (∑ h : Fin m,
          Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
            ((rothKronecker D P) *
              rothKronecker D (MvPolynomial.pderiv h (MvPolynomial.X n)))) =
          Polynomial.C (D ^ (n : ℕ) : K) * Polynomial.X ^ (D ^ (n : ℕ) - 1) *
            rothKronecker D P := by
        rw [Finset.sum_eq_single n]
        · simp [mul_assoc, mul_comm]
        · intro h _hh hne
          rw [MvPolynomial.pderiv_X_of_ne hne.symm]
          simp
        · simp
      rw [map_mul, rothKronecker_X, Polynomial.derivative_mul, hP,
        Polynomial.derivative_X_pow]
      symm
      calc
        (∑ h : Fin m,
            Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
              rothKronecker D (MvPolynomial.pderiv h (P * MvPolynomial.X n))) =
            ∑ h : Fin m,
              (Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
                  rothKronecker D (MvPolynomial.pderiv h P) *
                    Polynomial.X ^ D ^ (n : ℕ) +
                Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
                  ((rothKronecker D P) *
                    rothKronecker D (MvPolynomial.pderiv h (MvPolynomial.X n)))) := by
          apply Finset.sum_congr rfl
          intro h _hh
          rw [MvPolynomial.pderiv_mul]
          simp only [map_add, map_mul, rothKronecker_X]
          ring
        _ = (∑ h : Fin m,
                Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
                  rothKronecker D (MvPolynomial.pderiv h P) *
                    Polynomial.X ^ D ^ (n : ℕ)) +
              ∑ h : Fin m,
                Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
                  ((rothKronecker D P) *
                    rothKronecker D (MvPolynomial.pderiv h (MvPolynomial.X n))) :=
          Finset.sum_add_distrib
        _ = (∑ h : Fin m,
                Polynomial.C (D ^ (h : ℕ) : K) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
                  rothKronecker D (MvPolynomial.pderiv h P)) *
                Polynomial.X ^ D ^ (n : ℕ) +
              Polynomial.C (D ^ (n : ℕ) : K) * Polynomial.X ^ (D ^ (n : ℕ) - 1) *
                rothKronecker D P := by
          rw [← Finset.sum_mul, hsecond]
        _ = _ := by
          push_cast
          ring

private theorem rothMvHasse_single_one {m : ℕ} (h : Fin m)
    (P : MvPolynomial (Fin m) ℚ) :
    rothMvHasse (Finsupp.single h 1) P = MvPolynomial.pderiv h P := by
  ext i
  rw [rothMvHasse_coeff, MvPolynomial.coeff_pderiv]
  have hprod :
      (∏ b : Fin m,
          (Nat.choose ((i + (Finsupp.single h 1 : RothMvIndex m)) b)
            ((Finsupp.single h 1 : RothMvIndex m) b) : ℚ)) =
        (i h + 1 : ℚ) := by
    rw [Finset.prod_eq_single h]
    · simp
    · intro b _hb hbh
      simp [hbh]
    · simp
  rw [hprod]
  ring

private theorem roth_pderiv_hasse {m : ℕ} (h : Fin m) (i : RothMvIndex m)
    (P : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.pderiv h (rothMvHasse i P) =
      (i h + 1 : ℚ) • rothMvHasse (i + Finsupp.single h 1) P := by
  rw [← rothMvHasse_single_one, rothMvHasse_comp]
  have hprod :
      (∏ b : Fin m,
          (Nat.choose ((i + (Finsupp.single h 1 : RothMvIndex m)) b) (i b) : ℚ)) =
        (i h + 1 : ℚ) := by
    rw [Finset.prod_eq_single h]
    · simp
    · intro b _hb hbh
      simp [hbh]
    · simp
  rw [hprod]

private def rothMvOrder {m : ℕ} (i : RothMvIndex m) : ℕ :=
  ∑ h, i h

private theorem rothMvOrder_add {m : ℕ} (i j : RothMvIndex m) :
    rothMvOrder (i + j) = rothMvOrder i + rothMvOrder j := by
  simp [rothMvOrder, Finset.sum_add_distrib]

private theorem rothMvOrder_single {m : ℕ} (h : Fin m) (n : ℕ) :
    rothMvOrder (Finsupp.single h n) = n := by
  simp [rothMvOrder]

private theorem rothMvOrder_add_single_one {m : ℕ} (i : RothMvIndex m) (h : Fin m) :
    rothMvOrder (i + Finsupp.single h 1) = rothMvOrder i + 1 := by
  rw [rothMvOrder_add, rothMvOrder_single]

private noncomputable def rothKronHasseRow {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (i : RothMvIndex m) : Fin k → ℚ[X] :=
  fun j ↦ rothKronecker D (rothMvHasse i (f j))

private def rothKronHasseJetRows {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (s : ℕ) : Set (Fin k → ℚ[X]) :=
  {v | ∃ i : RothMvIndex m, rothMvOrder i ≤ s ∧ v = rothKronHasseRow D f i}

private theorem rothKronHasseJetRows_mono {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) {s t : ℕ} (hst : s ≤ t) :
    rothKronHasseJetRows D f s ⊆ rothKronHasseJetRows D f t := by
  rintro v ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans hst, rfl⟩

private theorem rothKronHasseRow_derivative {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (i : RothMvIndex m) :
    rothPolyRowDerivative (rothKronHasseRow D f i) =
      ∑ h : Fin m,
        (Polynomial.C (D ^ (h : ℕ) : ℚ) * Polynomial.X ^ (D ^ (h : ℕ) - 1) *
          Polynomial.C (i h + 1 : ℚ)) •
            rothKronHasseRow D f (i + Finsupp.single h 1) := by
  funext j
  simp only [rothPolyRowDerivative, rothKronHasseRow, Pi.smul_apply,
    Finset.sum_apply]
  rw [rothKronecker_derivative]
  apply Finset.sum_congr rfl
  intro h _hh
  rw [roth_pderiv_hasse]
  simp only [Algebra.smul_def, map_mul]
  simp [rothKronecker]
  ring

private theorem rothKronHasseRowDerivative_mem_span {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) {s : ℕ} {v : Fin k → ℚ[X]}
    (hv : v ∈ Submodule.span ℚ[X] (rothKronHasseJetRows D f s)) :
    rothPolyRowDerivative v ∈
      Submodule.span ℚ[X] (rothKronHasseJetRows D f (s + 1)) := by
  let T := Submodule.span ℚ[X] (rothKronHasseJetRows D f (s + 1))
  have hold : Submodule.span ℚ[X] (rothKronHasseJetRows D f s) ≤ T :=
    Submodule.span_mono (rothKronHasseJetRows_mono D f (Nat.le_succ s))
  apply Submodule.span_induction (R := ℚ[X]) (s := rothKronHasseJetRows D f s)
    (p := fun v _ ↦ rothPolyRowDerivative v ∈ T)
  · rintro _ ⟨i, hi, rfl⟩
    rw [rothKronHasseRow_derivative]
    apply Submodule.sum_mem
    intro h _hh
    apply T.smul_mem
    apply Submodule.subset_span
    refine ⟨i + Finsupp.single h 1, ?_, rfl⟩
    rw [rothMvOrder_add_single_one]
    omega
  · have hz : rothPolyRowDerivative (0 : Fin k → ℚ[X]) = 0 := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hz]
    exact T.zero_mem
  · intro u w _hu _hw hu hw
    have hadd : rothPolyRowDerivative (u + w) =
        rothPolyRowDerivative u + rothPolyRowDerivative w := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hadd]
    exact T.add_mem hu hw
  · intro c w hw hw'
    have hwT : w ∈ T := hold hw
    have hsum : Polynomial.derivative c • w + c • rothPolyRowDerivative w ∈ T :=
      T.add_mem (T.smul_mem _ hwT) (T.smul_mem _ hw')
    convert hsum using 1
    ext j
    simp [rothPolyRowDerivative, Polynomial.derivative_mul]
  · exact hv

private theorem rothPolyDerivativeRow_mem_kronHasse_span {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (s : ℕ) :
    rothPolyDerivativeRow (fun j ↦ rothKronecker D (f j)) s ∈
      Submodule.span ℚ[X] (rothKronHasseJetRows D f s) := by
  induction s with
  | zero =>
      apply Submodule.subset_span
      refine ⟨0, by simp [rothMvOrder], ?_⟩
      ext j
      simp [rothPolyDerivativeRow, rothKronHasseRow, rothMvHasse_zero_index]
  | succ s ih =>
      have hder := rothKronHasseRowDerivative_mem_span D f ih
      rw [rothPolyRowDerivative_derivativeRow] at hder
      simpa [Nat.succ_eq_add_one] using hder

private theorem roth_exists_generalized_wronskian_of_bounded {m k D : ℕ}
    (hD : 1 < D) (f : Fin k → MvPolynomial (Fin m) ℚ)
    (hf : LinearIndependent ℚ f) (hb : ∀ j, rothKroneckerBounded D (f j)) :
    ∃ i : Fin k → RothMvIndex m,
      (∀ s, rothMvOrder (i s) ≤ s) ∧
        (Matrix.det fun s j ↦ rothMvHasse (i s) (f j)) ≠ 0 := by
  classical
  let g : Fin k → ℚ[X] := fun j ↦ rothKronecker D (f j)
  have hg : LinearIndependent ℚ g :=
    rothKronecker_linearIndependent hD f hf hb
  let A : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun s j ↦ Polynomial.derivative^[s.val] (g j)
  have hA : A.det ≠ 0 := roth_poly_wronskian_ne_zero g hg
  have hArows : ∀ s : Fin k,
      A s ∈ Submodule.span ℚ[X] (rothKronHasseJetRows D f s) := by
    intro s
    exact rothPolyDerivativeRow_mem_kronHasse_span D f s
  obtain ⟨B, hB, hBrows⟩ :=
    roth_exists_nonsingular_rows_of_mem_span A
      (fun s ↦ rothKronHasseJetRows D f s) hA hArows
  choose i hi hrow using hBrows
  refine ⟨i, hi, ?_⟩
  let C : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℚ) :=
    fun s j ↦ rothMvHasse (i s) (f j)
  have hBC : B = (rothKronecker D).mapMatrix C := by
    ext s j
    rw [hrow s]
    rfl
  have hmapdet : rothKronecker D C.det = B.det := by
    rw [RingHom.map_det, ← hBC]
  intro hC
  apply hB
  rw [← hmapdet, hC, map_zero]

private def rothFinsuppL1 {α : Type*} (f : α →₀ ℤ) : ℕ :=
  ∑ a ∈ f.support, (f a).natAbs

private theorem rothFinsuppL1_sum_superset {α : Type*} (f : α →₀ ℤ) (s : Finset α)
    (hfs : f.support ⊆ s) :
    rothFinsuppL1 f = ∑ a ∈ s, (f a).natAbs := by
  unfold rothFinsuppL1
  apply Finset.sum_subset hfs
  intro a ha hnot
  rw [Finsupp.notMem_support_iff.mp hnot]
  simp

private theorem rothFinsuppL1_add {α : Type*} (f g : α →₀ ℤ) :
    rothFinsuppL1 (f + g) ≤ rothFinsuppL1 f + rothFinsuppL1 g := by
  classical
  let s := f.support ∪ g.support
  rw [rothFinsuppL1_sum_superset (f + g) s Finsupp.support_add]
  rw [rothFinsuppL1_sum_superset f s Finset.subset_union_left]
  rw [rothFinsuppL1_sum_superset g s Finset.subset_union_right]
  rw [← Finset.sum_add_distrib]
  gcongr with a ha
  exact Int.natAbs_add_le _ _

private theorem rothFinsuppL1_neg {α : Type*} (f : α →₀ ℤ) :
    rothFinsuppL1 (-f) = rothFinsuppL1 f := by
  classical
  unfold rothFinsuppL1
  rw [Finsupp.support_neg]
  congr with a
  exact Int.natAbs_neg _

private theorem rothFinsuppL1_sub {α : Type*} (f g : α →₀ ℤ) :
    rothFinsuppL1 (f - g) ≤ rothFinsuppL1 f + rothFinsuppL1 g := by
  rw [sub_eq_add_neg]
  simpa [rothFinsuppL1_neg] using rothFinsuppL1_add f (-g)

private theorem rothFinsuppL1_single {α : Type*} (a : α) (c : ℤ) :
    rothFinsuppL1 (Finsupp.single a c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, rothFinsuppL1]
  · simp [rothFinsuppL1, hc]

private theorem rothFinsuppL1_finset_sum {α ι : Type*} (s : Finset ι)
    (f : ι → α →₀ ℤ) :
    rothFinsuppL1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, rothFinsuppL1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rothFinsuppL1]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (rothFinsuppL1_add _ _).trans (Nat.add_le_add_left ih _)

private theorem rothAddMonoidAlgebraL1_mul {M : Type*} [Add M]
    (f g : AddMonoidAlgebra ℤ M) :
    rothFinsuppL1 (f * g).coeff ≤
      rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff := by
  classical
  rw [AddMonoidAlgebra.mul_def, Finsupp.sum, AddMonoidAlgebra.coeff_sum]
  calc
    rothFinsuppL1 (∑ a ∈ f.coeff.support,
        (g.coeff.sum fun b d ↦ AddMonoidAlgebra.single (a + b) (f.coeff a * d)).coeff)
        ≤ ∑ a ∈ f.coeff.support,
          rothFinsuppL1 ((g.coeff.sum fun b d ↦
            AddMonoidAlgebra.single (a + b) (f.coeff a * d)).coeff) :=
      rothFinsuppL1_finset_sum f.coeff.support _
    _ = ∑ a ∈ f.coeff.support,
          rothFinsuppL1 (g.coeff.sum fun b d ↦
            Finsupp.single (a + b) (f.coeff a * d)) := by
      congr with a
      rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum]
      rfl
    _ = ∑ a ∈ f.coeff.support,
          rothFinsuppL1 (∑ b ∈ g.coeff.support,
            Finsupp.single (a + b) (f.coeff a * g.coeff b)) := by
      congr with a
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
          rothFinsuppL1 (Finsupp.single (a + b) (f.coeff a * g.coeff b)) := by
      gcongr with a ha
      exact rothFinsuppL1_finset_sum g.coeff.support _
    _ = ∑ a ∈ f.coeff.support,
          (f.coeff a).natAbs * rothFinsuppL1 g.coeff := by
      congr with a
      simp only [rothFinsuppL1_single, Int.natAbs_mul]
      unfold rothFinsuppL1
      rw [Finset.mul_sum]
    _ = rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff := by
      unfold rothFinsuppL1
      rw [Finset.sum_mul]

private theorem rothFinsuppL1_apply_le {α : Type*} (f : α →₀ ℤ) (a : α) :
    (f a).natAbs ≤ rothFinsuppL1 f := by
  classical
  by_cases ha : f a = 0
  · simp [ha]
  · exact Finset.single_le_sum (fun b _hb ↦ Nat.zero_le (f b).natAbs)
      (Finsupp.mem_support_iff.mpr ha)

private def rothMvL1 {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  rothFinsuppL1 (AddMonoidAlgebra.coeff P)

private theorem rothMvL1_coeff_le {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (i : RothMvIndex m) : (P.coeff i).natAbs ≤ rothMvL1 P :=
  rothFinsuppL1_apply_le (AddMonoidAlgebra.coeff P) i

private theorem rothMvL1_eq_sum {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    rothMvL1 P = ∑ i ∈ P.support, (P.coeff i).natAbs := by
  unfold rothMvL1 rothFinsuppL1
  rfl

private theorem rothMvL1_monomial {m : ℕ} (i : RothMvIndex m) (c : ℤ) :
    rothMvL1 (MvPolynomial.monomial i c) = c.natAbs := by
  change rothFinsuppL1 (Finsupp.single i c) = c.natAbs
  exact rothFinsuppL1_single i c

private theorem rothMvL1_add {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    rothMvL1 (P + Q) ≤ rothMvL1 P + rothMvL1 Q :=
  rothFinsuppL1_add (AddMonoidAlgebra.coeff P) (AddMonoidAlgebra.coeff Q)

private theorem rothMvL1_neg {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    rothMvL1 (-P) = rothMvL1 P :=
  rothFinsuppL1_neg (AddMonoidAlgebra.coeff P)

private theorem rothMvL1_sub {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    rothMvL1 (P - Q) ≤ rothMvL1 P + rothMvL1 Q :=
  rothFinsuppL1_sub (AddMonoidAlgebra.coeff P) (AddMonoidAlgebra.coeff Q)

private theorem rothMvL1_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin m) ℤ) :
    rothMvL1 (∑ a ∈ s, P a) ≤ ∑ a ∈ s, rothMvL1 (P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rothMvL1, rothFinsuppL1]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (rothFinsuppL1_add _ _).trans (Nat.add_le_add_left ih _)

private theorem rothMvL1_mul {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    rothMvL1 (P * Q) ≤ rothMvL1 P * rothMvL1 Q := by
  classical
  rw [MvPolynomial.mul_def, Finsupp.sum]
  calc
    rothMvL1 (∑ a ∈ P.support,
        (AddMonoidAlgebra.coeff Q).sum fun b d ↦ MvPolynomial.monomial (a + b) (P.coeff a * d))
        ≤ ∑ a ∈ P.support,
          rothMvL1 ((AddMonoidAlgebra.coeff Q).sum fun b d ↦
            MvPolynomial.monomial (a + b) (P.coeff a * d)) :=
      rothMvL1_finset_sum P.support _
    _ = ∑ a ∈ P.support,
          rothMvL1 (∑ b ∈ Q.support,
            MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) := by
      congr with a
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          rothMvL1 (MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) := by
      gcongr with a ha
      exact rothMvL1_finset_sum Q.support _
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs * rothMvL1 Q := by
      congr with a
      simp_rw [rothMvL1_monomial, Int.natAbs_mul]
      unfold rothMvL1 rothFinsuppL1
      rw [← MvPolynomial.finsupp_support_eq_support, ← Finset.mul_sum] <;> rfl
    _ = rothMvL1 P * rothMvL1 Q := by
      unfold rothMvL1 rothFinsuppL1
      rw [← MvPolynomial.finsupp_support_eq_support, Finset.sum_mul] <;> rfl

private theorem rothMvL1_one {m : ℕ} :
    rothMvL1 (1 : MvPolynomial (Fin m) ℤ) = 1 := by
  rw [show (1 : MvPolynomial (Fin m) ℤ) = MvPolynomial.monomial 0 1 by simp,
    rothMvL1_monomial]
  norm_num

private theorem rothMvL1_finset_prod {m : ℕ} {J : Type*}
    (s : Finset J) (P : J → MvPolynomial (Fin m) ℤ) :
    rothMvL1 (∏ j ∈ s, P j) ≤ ∏ j ∈ s, rothMvL1 (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rothMvL1_one]
  | @insert j s hjs ih =>
      simp only [Finset.prod_insert hjs]
      exact (rothMvL1_mul _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem rothMvL1_det_le {m k B : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    (hM : ∀ s t, rothMvL1 (M s t) ≤ B) :
    rothMvL1 M.det ≤ k.factorial * B ^ k := by
  classical
  rw [Matrix.det_apply]
  calc
    rothMvL1 (∑ σ, Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤
        ∑ σ ∈ Finset.univ,
          rothMvL1 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
      rothMvL1_finset_sum Finset.univ _
    _ = ∑ σ : Equiv.Perm (Fin k), rothMvL1 (∏ i, M (σ i) i) := by
      apply Finset.sum_congr rfl
      intro σ _hσ
      obtain hsign | hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
      · simp [hsign]
      · simp [hsign, rothMvL1_neg]
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
      gcongr with σ
      calc
        rothMvL1 (∏ i, M (σ i) i) ≤ ∏ i, rothMvL1 (M (σ i) i) :=
          rothMvL1_finset_prod Finset.univ _
        _ ≤ ∏ _i : Fin k, B := by
          gcongr with i
          exact hM (σ i) i
        _ = B ^ k := by simp
    _ = k.factorial * B ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl

private theorem rothMvL1_pos {m : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0) :
    0 < rothMvL1 P := by
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr hP
  exact (Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hi)).trans_le
    (rothMvL1_coeff_le P i)

private def rothDegreeBound {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (r : Fin m → ℕ) : Prop :=
  ∀ j ∈ P.support, ∀ h, j h ≤ r h

private def rothDegreeBoundOver {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (r : Fin m → ℕ) : Prop :=
  ∀ j ∈ P.support, ∀ h, j h ≤ r h

private theorem rothDegreeBound_add {m : ℕ}
    {P Q : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) (hQ : rothDegreeBound Q r) :
    rothDegreeBound (P + Q) r := by
  intro i hi h
  rcases Finset.mem_union.mp (MvPolynomial.support_add hi) with hiP | hiQ
  · exact hP i hiP h
  · exact hQ i hiQ h

private theorem rothDegreeBound_mul {m : ℕ}
    {P Q : MvPolynomial (Fin m) ℤ} {r s : Fin m → ℕ}
    (hP : rothDegreeBound P r) (hQ : rothDegreeBound Q s) :
    rothDegreeBound (P * Q) (fun h ↦ r h + s h) := by
  intro i hi h
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hi)
  rw [← huv, Finsupp.add_apply]
  exact Nat.add_le_add (hP u hu h) (hQ v hv h)

private theorem rothDegreeBound_neg {m : ℕ}
    {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) : rothDegreeBound (-P) r := by
  intro i hi h
  rw [MvPolynomial.support_neg] at hi
  exact hP i hi h

private theorem rothDegreeBound_smul {m : ℕ}
    {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) (c : ℤ) : rothDegreeBound (c • P) r := by
  intro i hi h
  exact hP i (MvPolynomial.support_smul hi) h

private theorem rothDegreeBound_finset_sum {m : ℕ} {J : Type*}
    (s : Finset J) {P : J → MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : ∀ j ∈ s, rothDegreeBound (P j) r) :
    rothDegreeBound (∑ j ∈ s, P j) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rothDegreeBound]
  | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      exact rothDegreeBound_add (hP j (Finset.mem_insert_self _ _))
        (ih fun t ht ↦ hP t (Finset.mem_insert_of_mem ht))

private theorem rothDegreeBound_finset_prod {m : ℕ} {J : Type*}
    (s : Finset J) {P : J → MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : ∀ j ∈ s, rothDegreeBound (P j) r) :
    rothDegreeBound (∏ j ∈ s, P j) (fun h ↦ s.card * r h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro i hi h
      simp only [Finset.card_empty, zero_mul]
      rw [Finset.prod_empty, MvPolynomial.support_one] at hi
      rw [Finset.mem_singleton.mp hi]
      simp
  | @insert j s hjs ih =>
      rw [Finset.prod_insert hjs]
      have hmul := rothDegreeBound_mul
        (hP j (Finset.mem_insert_self _ _))
        (ih fun t ht ↦ hP t (Finset.mem_insert_of_mem ht))
      simpa [Finset.card_insert_of_notMem hjs, Nat.add_mul, add_comm] using hmul

private theorem rothDegreeBound_det {m k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    (r : Fin m → ℕ) (hM : ∀ s t, rothDegreeBound (M s t) r) :
    rothDegreeBound M.det (fun h ↦ k * r h) := by
  classical
  rw [Matrix.det_apply]
  apply rothDegreeBound_finset_sum Finset.univ
  intro σ _hσ
  apply rothDegreeBound_smul
  simpa using rothDegreeBound_finset_prod Finset.univ
    (fun t _ht ↦ hM (σ t) t)

private theorem rothDegreeBoundOver_hasse {m : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ} (hP : rothDegreeBoundOver P r)
    (i : RothMvIndex m) :
    rothDegreeBoundOver (rothMvHasse i P) r := by
  intro k hk h
  have hcoeff := MvPolynomial.mem_support_iff.mp hk
  rw [rothMvHasse_coeff] at hcoeff
  have hPk : P.coeff (k + i) ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hz, mul_zero])
  have hmem : k + i ∈ P.support := MvPolynomial.mem_support_iff.mpr hPk
  exact (Nat.le_add_right (k h) (i h)).trans (hP (k + i) hmem h)

private theorem rothHasseDet_degreeBound {m k : ℕ}
    {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) (u v : Fin k → RothMvIndex m) :
    rothDegreeBound (rothHasseDet P u v) (fun h ↦ k * r h) := by
  apply rothDegreeBound_det
  intro s t
  exact rothDegreeBoundOver_hasse hP (u s + v t)

private theorem rothMvHasse_eq_zero_of_exponent_gt {m : ℕ} {R : Type*}
    [CommSemiring R] {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
    (hP : rothDegreeBoundOver P r) {i : RothMvIndex m} {h : Fin m}
    (hi : r h < i h) : rothMvHasse i P = 0 := by
  ext k
  rw [rothMvHasse_coeff, MvPolynomial.coeff_zero]
  have hnot : k + i ∉ P.support := by
    intro hmem
    have := hP (k + i) hmem h
    simp only [Finsupp.add_apply] at this
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]

private theorem rothDegreeBoundOver_map {m : ℕ} {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ} (hP : rothDegreeBoundOver P r) :
    rothDegreeBoundOver (MvPolynomial.map f P) r := by
  intro k hk h
  exact hP k (MvPolynomial.support_map_subset f P hk) h

private theorem roth_exists_generalized_wronskian {m k : ℕ}
    (f : Fin k → MvPolynomial (Fin m) ℚ) (r : Fin m → ℕ)
    (hf : LinearIndependent ℚ f) (hdeg : ∀ j, rothDegreeBoundOver (f j) r) :
    ∃ i : Fin k → RothMvIndex m,
      (∀ s, rothMvOrder (i s) ≤ s) ∧
        (Matrix.det fun s j ↦ rothMvHasse (i s) (f j)) ≠ 0 := by
  classical
  let D := 2 + ∑ h, r h
  have hD : 1 < D := by
    dsimp [D]
    omega
  have hb : ∀ j, rothKroneckerBounded D (f j) := by
    intro j i hi h
    have hir := hdeg j i hi h
    have hrsum : r h ≤ ∑ t, r t := by
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
    dsimp [D]
    omega
  exact roth_exists_generalized_wronskian_of_bounded hD f hf hb

private noncomputable def rothLastEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R finSuccEquivLast).trans
    (MvPolynomial.optionEquivLeft R (Fin n))

private theorem roth_equivMapDomain_symm {A B M : Type*} [Zero M]
    (e : A ≃ B) (d : B →₀ M) :
    Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm d) = d := by
  ext b
  simp [Finsupp.equivMapDomain_apply]

private noncomputable def rothLastIndex {n : ℕ} (i : RothMvIndex n) (a : ℕ) :
    RothMvIndex (n + 1) :=
  (Finsupp.equivCongrLeft finSuccEquivLast).symm (Finsupp.optionElim a i)

private theorem rothLastIndex_castSucc {n : ℕ} (i : RothMvIndex n) (a : ℕ)
    (h : Fin n) : rothLastIndex i a h.castSucc = i h := by
  have heq : (Finsupp.equivCongrLeft finSuccEquivLast) (rothLastIndex i a) =
      Finsupp.optionElim a i := by
    simpa [rothLastIndex, Finsupp.equivCongrLeft_apply] using
      roth_equivMapDomain_symm finSuccEquivLast (Finsupp.optionElim a i)
  have := congrArg (fun d : Option (Fin n) →₀ ℕ ↦ d (some h)) heq
  simpa [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain] using this

private theorem rothLastIndex_last {n : ℕ} (i : RothMvIndex n) (a : ℕ) :
    rothLastIndex i a (Fin.last n) = a := by
  have heq : (Finsupp.equivCongrLeft finSuccEquivLast) (rothLastIndex i a) =
      Finsupp.optionElim a i := by
    simpa [rothLastIndex, Finsupp.equivCongrLeft_apply] using
      roth_equivMapDomain_symm finSuccEquivLast (Finsupp.optionElim a i)
  have := congrArg (fun d : Option (Fin n) →₀ ℕ ↦ d none) heq
  simpa [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain] using this

private noncomputable def rothLastTail {n : ℕ} (d : RothMvIndex (n + 1)) :
    RothMvIndex n :=
  ((Finsupp.equivCongrLeft finSuccEquivLast) d).some

private theorem rothLastTail_apply {n : ℕ} (d : RothMvIndex (n + 1)) (h : Fin n) :
    rothLastTail d h = d h.castSucc := by
  simp [rothLastTail, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]

private theorem rothLastIndex_eta {n : ℕ} (d : RothMvIndex (n + 1)) :
    rothLastIndex (rothLastTail d) (d (Fin.last n)) = d := by
  ext h
  refine Fin.lastCases ?_ (fun j ↦ ?_) h
  · rw [rothLastIndex_last]
  · rw [rothLastIndex_castSucc, rothLastTail_apply]

private theorem rothLastIndex_left_injective {n : ℕ} (a : ℕ) :
    Function.Injective (fun i : RothMvIndex n ↦ rothLastIndex i a) := by
  intro i j hij
  ext h
  have := congrArg (fun d : RothMvIndex (n + 1) ↦ d h.castSucc) hij
  simpa [rothLastIndex_castSucc] using this

private theorem rothLastIndex_add {n : ℕ} (i j : RothMvIndex n) (a b : ℕ) :
    rothLastIndex (i + j) (a + b) = rothLastIndex i a + rothLastIndex j b := by
  ext h
  refine Fin.lastCases ?_ (fun t ↦ ?_) h
  · simp [rothLastIndex_last]
  · simp [rothLastIndex_castSucc]

private theorem rothMvWeight_lastIndex {n : ℕ} (r : Fin (n + 1) → ℕ)
    (i : RothMvIndex n) (a : ℕ) :
    rothMvWeight r (rothLastIndex i a) =
      rothMvWeight (fun h ↦ r h.castSucc) i + (a : ℝ) / r (Fin.last n) := by
  unfold rothMvWeight
  rw [Fin.sum_univ_castSucc]
  simp only [rothLastIndex_castSucc, rothLastIndex_last]

private theorem rothLastEquiv_coeff_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin (n + 1)) R) (a : ℕ) (i : RothMvIndex n) :
    ((rothLastEquiv R n P).coeff a).coeff i = P.coeff (rothLastIndex i a) := by
  let d := rothLastIndex i a
  have hmap : Finsupp.mapDomain finSuccEquivLast d = Finsupp.optionElim a i := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    change (Finsupp.equivCongrLeft finSuccEquivLast) d = _
    simpa [d, rothLastIndex, Finsupp.equivCongrLeft_apply] using
      roth_equivMapDomain_symm finSuccEquivLast (Finsupp.optionElim a i)
  unfold rothLastEquiv
  rw [AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_coeff_coeff]
  rw [← hmap, MvPolynomial.renameEquiv_apply,
    MvPolynomial.coeff_rename_mapDomain finSuccEquivLast finSuccEquivLast.injective]

private theorem rothLastEquiv_natDegree_le {n : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin (n + 1)) R} {r : Fin (n + 1) → ℕ}
    (hP : rothDegreeBoundOver P r) :
    (rothLastEquiv R n P).natDegree ≤ r (Fin.last n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr hne
  have hcoeff : P.coeff (rothLastIndex i a) ≠ 0 := by
    rw [← rothLastEquiv_coeff_coeff]
    exact MvPolynomial.mem_support_iff.mp hi
  have hmem : rothLastIndex i a ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff
  have := hP (rothLastIndex i a) hmem (Fin.last n)
  rw [rothLastIndex_last] at this
  omega

private theorem rothLastEquiv_coeff_degreeBound {n : ℕ} {R : Type*}
    [CommSemiring R] {P : MvPolynomial (Fin (n + 1)) R}
    {r : Fin (n + 1) → ℕ} (hP : rothDegreeBoundOver P r) (a : ℕ) :
    rothDegreeBoundOver ((rothLastEquiv R n P).coeff a)
      (fun h ↦ r h.castSucc) := by
  intro i hi h
  have hcoeff : P.coeff (rothLastIndex i a) ≠ 0 := by
    rw [← rothLastEquiv_coeff_coeff]
    exact MvPolynomial.mem_support_iff.mp hi
  simpa [rothLastIndex_castSucc] using
    hP (rothLastIndex i a) (MvPolynomial.mem_support_iff.mpr hcoeff) h.castSucc

private theorem rothLastEquiv_map {n : ℕ} {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial (Fin (n + 1)) R) :
    rothLastEquiv S n (MvPolynomial.map f P) =
      Polynomial.map (MvPolynomial.map f) (rothLastEquiv R n P) := by
  ext a i
  rw [rothLastEquiv_coeff_coeff, MvPolynomial.coeff_map, Polynomial.coeff_map,
    MvPolynomial.coeff_map, rothLastEquiv_coeff_coeff]

private theorem rothMvL1_lastEquiv_coeff_le {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) :
    rothMvL1 ((rothLastEquiv ℤ n P).coeff a) ≤ rothMvL1 P := by
  classical
  let Q := (rothLastEquiv ℤ n P).coeff a
  let f : RothMvIndex n → RothMvIndex (n + 1) := fun i ↦ rothLastIndex i a
  have hf : Function.Injective f := rothLastIndex_left_injective a
  have hsubset : Q.support.image f ⊆ P.support := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    apply MvPolynomial.mem_support_iff.mpr
    rw [← rothLastEquiv_coeff_coeff]
    exact MvPolynomial.mem_support_iff.mp hi
  rw [rothMvL1_eq_sum, rothMvL1_eq_sum]
  calc
    ∑ i ∈ Q.support, (Q.coeff i).natAbs =
        ∑ d ∈ Q.support.image f, (P.coeff d).natAbs := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i _hi
        rw [rothLastEquiv_coeff_coeff]
      · exact fun _i _hi _j _hj hij ↦ hf hij
    _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ ↦ Nat.zero_le _)

private theorem rothLastEquiv_eval {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (y : R) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval (Fin.lastCases y x) P =
      Polynomial.eval y
        (Polynomial.map (MvPolynomial.eval x) (rothLastEquiv R n P)) := by
  have h := MvPolynomial.optionEquivLeft_elim_eval R (Fin n) x y
    ((MvPolynomial.renameEquiv R finSuccEquivLast) P)
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename] at h
  change MvPolynomial.eval _ P = _ at h
  have hfun : (fun z : Fin (n + 1) ↦ Fin.lastCases y x z) =
      (fun z : Option (Fin n) ↦ z.elim y x) ∘ finSuccEquivLast := by
    funext z
    refine Fin.lastCases ?_ (fun j ↦ ?_) z <;> simp
  rw [hfun]
  simpa [rothLastEquiv] using h

private noncomputable def rothLastSlice {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (i : RothMvIndex n) : ℤ[X] :=
  ∑ a ∈ (rothLastEquiv ℤ n P).support,
    Polynomial.monomial a (((rothLastEquiv ℤ n P).coeff a).coeff i)

private theorem rothLastSlice_coeff {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (i : RothMvIndex n) (a : ℕ) :
    (rothLastSlice P i).coeff a = P.coeff (rothLastIndex i a) := by
  classical
  rw [rothLastSlice, Polynomial.finsetSum_coeff]
  by_cases ha : a ∈ (rothLastEquiv ℤ n P).support
  · rw [Finset.sum_eq_single a]
    · simp [rothLastEquiv_coeff_coeff]
    · intro b hb hba
      simp [Polynomial.coeff_monomial, hba]
    · exact fun hnot ↦ (hnot ha).elim
  · rw [Finset.sum_eq_zero]
    · rw [← rothLastEquiv_coeff_coeff]
      simpa using (congrArg (fun Q : MvPolynomial (Fin n) ℤ ↦ Q.coeff i)
        (Polynomial.notMem_support_iff.mp ha)).symm
    · intro b hb
      have hba : b ≠ a := fun hba ↦ ha (hba ▸ hb)
      simp [Polynomial.coeff_monomial, hba]

private theorem rothLastSlice_map_eq_C_mul_of_factorization {n : ℕ}
    (U : MvPolynomial (Fin (n + 1)) ℤ) (V : MvPolynomial (Fin n) ℤ)
    (W : ℚ[X]) (i : RothMvIndex n)
    (hfactor :
      rothLastEquiv ℚ n (MvPolynomial.map (algebraMap ℤ ℚ) U) =
        Polynomial.C (MvPolynomial.map (algebraMap ℤ ℚ) V) *
          Polynomial.map MvPolynomial.C W) :
    Polynomial.map (algebraMap ℤ ℚ) (rothLastSlice U i) =
      Polynomial.C ((V.coeff i : ℤ) : ℚ) * W := by
  ext a
  have hcoeff := congrArg
    (fun Q : Polynomial (MvPolynomial (Fin n) ℚ) ↦ (Q.coeff a).coeff i) hfactor
  rw [Polynomial.coeff_map, rothLastSlice_coeff]
  rw [rothLastEquiv_coeff_coeff, MvPolynomial.coeff_map] at hcoeff
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
  simpa [mul_comm] using hcoeff

private theorem rothLastEquiv_hasse_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin (n + 1)) R) (i : RothMvIndex n) (a b : ℕ) :
    (rothLastEquiv R n (rothMvHasse (rothLastIndex i a) P)).coeff b =
      rothMvHasse i ((Polynomial.hasseDeriv a (rothLastEquiv R n P)).coeff b) := by
  ext j
  rw [rothLastEquiv_coeff_coeff, rothMvHasse_coeff, rothMvHasse_coeff,
    Polynomial.hasseDeriv_coeff, ← MvPolynomial.C_eq_coe_nat,
    MvPolynomial.coeff_C_mul, rothLastEquiv_coeff_coeff]
  rw [Fin.prod_univ_castSucc]
  simp only [rothLastIndex_add, rothLastIndex_castSucc, rothLastIndex_last,
    Finsupp.add_apply]
  ring

private theorem rothLastEquiv_hasse_of_tensor_decomposition {n k : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ))
    (phi : Fin k → MvPolynomial (Fin n) ℚ) (psi : Fin k → ℚ[X])
    (hQ : Q = ∑ j, Polynomial.C (phi j) * Polynomial.map MvPolynomial.C (psi j))
    (i : RothMvIndex n) (a : ℕ) :
    rothLastEquiv ℚ n
        (rothMvHasse (rothLastIndex i a) ((rothLastEquiv ℚ n).symm Q)) =
      ∑ j, Polynomial.C (rothMvHasse i (phi j)) *
        Polynomial.map MvPolynomial.C (Polynomial.hasseDeriv a (psi j)) := by
  ext b l
  rw [rothLastEquiv_hasse_coeff, AlgEquiv.apply_symm_apply,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff]
  rw [hQ, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  rw [← MvPolynomial.C_eq_coe_nat, ← MvPolynomial.smul_eq_C_mul,
    rothMvHasse_smul, rothMvHasse_finset_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_sum]
  rw [Finset.smul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show phi j * MvPolynomial.C ((psi j).coeff (b + a)) =
      (psi j).coeff (b + a) • phi j by
        rw [MvPolynomial.smul_eq_C_mul]
        ring,
    rothMvHasse_smul, MvPolynomial.coeff_smul]
  simp only [smul_eq_mul]
  rw [mul_comm (rothMvHasse i (phi j)), MvPolynomial.coeff_C_mul,
    Polynomial.hasseDeriv_coeff]
  ring

private theorem roth_exists_tensor_decomposition {n : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ)) (hQ : Q ≠ 0) :
    ∃ (k : ℕ) (phi : Fin k → MvPolynomial (Fin n) ℚ) (psi : Fin k → ℚ[X]),
      0 < k ∧ k ≤ Q.natDegree + 1 ∧
        (∀ j, ∃ a ∈ Q.support, phi j = Q.coeff a) ∧
        (∀ j, (psi j).natDegree ≤ Q.natDegree) ∧
        LinearIndependent ℚ phi ∧ LinearIndependent ℚ psi ∧
        Q = ∑ j, Polynomial.C (phi j) * Polynomial.map MvPolynomial.C (psi j) := by
  classical
  let S : Set (MvPolynomial (Fin n) ℚ) :=
    Set.range fun a : Q.support ↦ Q.coeff a
  let _ : Module.Finite ℚ (Submodule.span ℚ S) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let k := Module.finrank ℚ (Submodule.span ℚ S)
  have hspanNontrivial : Nontrivial (Submodule.span ℚ S) := by
    obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr hQ
    have hbne : Q.coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
    have hbmem : Q.coeff b ∈ Submodule.span ℚ S :=
      Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    rw [nontrivial_iff]
    refine ⟨⟨Q.coeff b, hbmem⟩, 0, ?_⟩
    intro heq
    apply hbne
    exact congrArg Subtype.val heq
  have hkPos : 0 < k := Module.finrank_pos_iff.mpr hspanNontrivial
  obtain ⟨phi, hphiS, hphiSpan, hphi⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hcoeffSpan : ∀ a : ℕ, Q.coeff a ∈ Submodule.span ℚ (Set.range phi) := by
    intro a
    rw [hphiSpan]
    by_cases ha : a ∈ Q.support
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · rw [Polynomial.notMem_support_iff.mp ha]
      exact Submodule.zero_mem _
  have hcoordExists : ∀ a : ℕ, ∃ c : Fin k → ℚ,
      ∑ j, c j • phi j = Q.coeff a := by
    intro a
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hcoeffSpan a)
  choose c hc using hcoordExists
  let psi : Fin k → ℚ[X] := fun j ↦
    ∑ a ∈ Q.support, Polynomial.monomial a (c a j)
  have hcZero {a : ℕ} (ha : a ∉ Q.support) : ∀ j, c a j = 0 := by
    have hsum : ∑ j, c a j • phi j = 0 := by
      rw [hc a, Polynomial.notMem_support_iff.mp ha]
    exact Fintype.linearIndependent_iff.mp hphi (c a) hsum
  have hpsiCoeff : ∀ (j : Fin k) (a : ℕ), (psi j).coeff a = c a j := by
    intro j a
    dsimp [psi]
    rw [Polynomial.finsetSum_coeff]
    by_cases ha : a ∈ Q.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hba
        simp [Polynomial.coeff_monomial, hba]
      · exact fun hnot ↦ (hnot ha).elim
    · rw [Finset.sum_eq_zero]
      · exact (hcZero ha j).symm
      · intro b hb
        have hba : b ≠ a := fun hba ↦ ha (hba ▸ hb)
        simp [Polynomial.coeff_monomial, hba]
  choose a ha using hphiS
  have haCoeff : ∀ j, phi j = Q.coeff (a j) := fun j ↦ (ha j).symm
  have haInjective : Function.Injective a := by
    intro i j hij
    apply hphi.injective
    rw [haCoeff i, haCoeff j, hij]
  have hkSupport : k ≤ Q.support.card := by
    simpa using Fintype.card_le_of_injective a haInjective
  have hsupportDegree : Q.support.card ≤ Q.natDegree + 1 := by
    simpa using Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ
  have hkDegree : k ≤ Q.natDegree + 1 := hkSupport.trans hsupportDegree
  have hcSelected : ∀ (j t : Fin k), c (a j) t = if t = j then 1 else 0 := by
    intro j
    let e : Fin k → ℚ := fun t ↦ if t = j then 1 else 0
    have heSum : ∑ t, e t • phi t = phi j := by
      simp [e]
    have hdiff : ∑ t, (c (a j) t - e t) • phi t = 0 := by
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib]
      rw [hc (a j), ← haCoeff j, heSum, sub_self]
    have hz := Fintype.linearIndependent_iff.mp hphi
      (fun t ↦ c (a j) t - e t) hdiff
    intro t
    exact sub_eq_zero.mp (hz t)
  have hpsi : LinearIndependent ℚ psi := by
    rw [Fintype.linearIndependent_iff]
    intro d hd j
    have hcoeff := congrArg (fun P : ℚ[X] ↦ P.coeff (a j)) hd
    have hcoeff' : ∑ t, d t * (psi t).coeff (a j) = 0 := by
      simpa using hcoeff
    have hcoeff'' : ∑ t, d t * c (a j) t = 0 := by
      calc
        ∑ t, d t * c (a j) t = ∑ t, d t * (psi t).coeff (a j) := by
          apply Finset.sum_congr rfl
          intro t _ht
          rw [hpsiCoeff]
        _ = 0 := hcoeff'
    simpa [hcSelected j] using hcoeff''
  have hpsiDegree : ∀ j, (psi j).natDegree ≤ Q.natDegree := by
    intro j
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro b hb
    rw [hpsiCoeff]
    apply hcZero
    intro hmem
    exact (not_le_of_gt hb) (Polynomial.le_natDegree_of_mem_supp b hmem)
  have hdecomp : Q =
      ∑ j, Polynomial.C (phi j) * Polynomial.map MvPolynomial.C (psi j) := by
    apply Polynomial.ext
    intro b
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, hpsiCoeff]
    simpa [Algebra.smul_def, mul_comm] using (hc b).symm
  exact ⟨k, phi, psi, hkPos, hkDegree,
    fun j ↦ ⟨a j, (a j).property, haCoeff j⟩, hpsiDegree, hphi, hpsi, hdecomp⟩

private theorem rothHasseDet_lastEquiv_factorization {n k : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℚ)
    (phi : Fin k → MvPolynomial (Fin n) ℚ) (psi : Fin k → ℚ[X])
    (hP : rothLastEquiv ℚ n P =
      ∑ j, Polynomial.C (phi j) * Polynomial.map MvPolynomial.C (psi j))
    (i : Fin k → RothMvIndex n) :
    rothLastEquiv ℚ n
        (rothHasseDet P
          (fun s ↦ rothLastIndex (i s) 0)
          (fun t ↦ rothLastIndex 0 t.val)) =
      Polynomial.C (Matrix.det fun s j ↦ rothMvHasse (i s) (phi j)) *
        Polynomial.map MvPolynomial.C
          (Matrix.det fun t j ↦ Polynomial.hasseDeriv t.val (psi j)) := by
  classical
  let V : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℚ) :=
    fun s j ↦ rothMvHasse (i s) (phi j)
  let H : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun t j ↦ Polynomial.hasseDeriv t.val (psi j)
  let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + 1)) ℚ) :=
    fun s t ↦ rothMvHasse
      (rothLastIndex (i s) 0 + rothLastIndex 0 t.val) P
  let A : Matrix (Fin k) (Fin k) (Polynomial (MvPolynomial (Fin n) ℚ)) :=
    fun s t ↦ rothLastEquiv ℚ n
      (rothMvHasse (rothLastIndex (i s) t.val) P)
  let VC : Matrix (Fin k) (Fin k) (Polynomial (MvPolynomial (Fin n) ℚ)) :=
    fun s j ↦ Polynomial.C (V s j)
  let HC : Matrix (Fin k) (Fin k) (Polynomial (MvPolynomial (Fin n) ℚ)) :=
    fun j t ↦ Polynomial.map MvPolynomial.C (H t j)
  have hA : A = VC * HC := by
    funext s t
    rw [Matrix.mul_apply]
    dsimp [A, VC, HC, V, H]
    simpa using rothLastEquiv_hasse_of_tensor_decomposition
      (rothLastEquiv ℚ n P) phi psi hP (i s) t.val
  have hleft : rothLastEquiv ℚ n
        (rothHasseDet P
          (fun s ↦ rothLastIndex (i s) 0)
          (fun t ↦ rothLastIndex 0 t.val)) = A.det := by
    unfold rothHasseDet
    change rothLastEquiv ℚ n B.det = A.det
    calc
      rothLastEquiv ℚ n B.det =
          ((rothLastEquiv ℚ n).toRingHom.mapMatrix B).det :=
        RingHom.map_det (rothLastEquiv ℚ n).toRingHom B
      _ = A.det := by
        apply congrArg Matrix.det
        apply Matrix.ext
        intro s t
        change rothLastEquiv ℚ n (rothMvHasse (rothLastIndex (i s) 0 + rothLastIndex 0 t.val) P) = rothLastEquiv ℚ n (rothMvHasse (rothLastIndex (i s) t.val) P)
        rw [← rothLastIndex_add]
        simp
  rw [hleft, hA, Matrix.det_mul]
  have hVC : VC.det = Polynomial.C V.det := by
    have hmatrix : VC = V.map Polynomial.C := by
      funext s j
      rfl
    rw [hmatrix]
    exact (RingHom.map_det
      (Polynomial.C : MvPolynomial (Fin n) ℚ →+* Polynomial (MvPolynomial (Fin n) ℚ)) V).symm
  have hHC : HC.det = Polynomial.map MvPolynomial.C H.det := by
    let f : ℚ[X] →+* Polynomial (MvPolynomial (Fin n) ℚ) :=
      Polynomial.mapRingHom MvPolynomial.C
    have hmatrix : HC = f.mapMatrix H.transpose := by
      ext j t
      rfl
    have hmapMatrix : f.mapMatrix H.transpose = H.transpose.map f := by
      rfl
    calc
      HC.det = (f.mapMatrix H.transpose).det := congrArg Matrix.det hmatrix
      _ = (H.transpose.map f).det := congrArg Matrix.det hmapMatrix
      _ = f H.transpose.det := (RingHom.map_det f H.transpose).symm
      _ = f H.det := by rw [Matrix.det_transpose]
      _ = Polynomial.map MvPolynomial.C H.det := rfl
  rw [hVC, hHC]

private theorem rothMvHasse_eval_last_of_factorization {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℚ) (V : MvPolynomial (Fin n) ℚ)
    (W : ℚ[X])
    (hfactor : rothLastEquiv ℚ n P =
      Polynomial.C V * Polynomial.map MvPolynomial.C W)
    (x : Fin n → ℚ) (y : ℚ) (i : RothMvIndex n) (a : ℕ) :
    MvPolynomial.eval (Fin.lastCases y x)
        (rothMvHasse (rothLastIndex i a) P) =
      MvPolynomial.eval x (rothMvHasse i V) *
        (Polynomial.hasseDeriv a W).eval y := by
  let phi : Fin 1 → MvPolynomial (Fin n) ℚ := fun _ ↦ V
  let psi : Fin 1 → ℚ[X] := fun _ ↦ W
  have hdecomp : rothLastEquiv ℚ n P =
      ∑ j, Polynomial.C (phi j) * Polynomial.map MvPolynomial.C (psi j) := by
    rw [hfactor]
    simp [phi, psi]
  have hhasse := rothLastEquiv_hasse_of_tensor_decomposition
    (rothLastEquiv ℚ n P) phi psi hdecomp i a
  have hhasse' :
      rothLastEquiv ℚ n (rothMvHasse (rothLastIndex i a) P) =
        Polynomial.C (rothMvHasse i V) *
          Polynomial.map MvPolynomial.C (Polynomial.hasseDeriv a W) := by
    simpa [phi, psi] using hhasse
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℚ := by
    ext z
    simp
  rw [rothLastEquiv_eval, hhasse', Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map, hcomp, Polynomial.map_id, Polynomial.eval_mul,
    Polynomial.eval_C]

private theorem rothLastSlice_hasse_eval {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (i : RothMvIndex n)
    (a : ℕ) (y : ℚ) :
    MvPolynomial.eval (Fin.lastCases y (fun _ ↦ 0))
        (rothMvHasse (rothLastIndex i a)
          (MvPolynomial.map (algebraMap ℤ ℚ) P)) =
      (Polynomial.hasseDeriv a
        (Polynomial.map (algebraMap ℤ ℚ) (rothLastSlice P i))).eval y := by
  rw [rothLastEquiv_eval]
  congr 1
  apply Polynomial.ext
  intro b
  rw [Polynomial.coeff_map, rothLastEquiv_hasse_coeff]
  change MvPolynomial.eval (0 : Fin n → ℚ) _ = _
  rw [rothMvHasse_eval_zero]
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]
  rw [rothLastSlice_coeff]
  rw [← MvPolynomial.C_eq_coe_nat, ← MvPolynomial.smul_eq_C_mul,
    MvPolynomial.coeff_smul]
  rw [rothLastEquiv_coeff_coeff, MvPolynomial.coeff_map]
  simp [smul_eq_mul]

private theorem rothMvL1_hasse_le {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (i : RothMvIndex m) (r : Fin m → ℕ) (hdeg : rothDegreeBound P r) :
    rothMvL1 (rothMvHasse i P) ≤ 2 ^ (∑ h, r h) * rothMvL1 P := by
  classical
  unfold rothMvHasse
  rw [Finsupp.sum]
  calc
    rothMvL1 (∑ j ∈ P.support,
        MvPolynomial.monomial (j - i)
          ((∏ h, (Nat.choose (j h) (i h) : ℤ)) * P.coeff j))
        ≤ ∑ j ∈ P.support, rothMvL1
          (MvPolynomial.monomial (j - i)
            ((∏ h, (Nat.choose (j h) (i h) : ℤ)) * P.coeff j)) :=
      rothMvL1_finset_sum P.support _
    _ = ∑ j ∈ P.support, (∏ h, Nat.choose (j h) (i h)) * (P.coeff j).natAbs := by
      congr with j
      rw [rothMvL1_monomial, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast]
    _ ≤ ∑ j ∈ P.support, 2 ^ (∑ h, r h) * (P.coeff j).natAbs := by
      gcongr with j hj
      calc
        ∏ h, Nat.choose (j h) (i h) ≤ ∏ h, 2 ^ j h := by
          gcongr with h
          exact Nat.choose_le_two_pow (j h) (i h)
        _ ≤ ∏ h, 2 ^ r h := by
          gcongr with h
          all_goals first | decide | exact hdeg j hj h
        _ = 2 ^ (∑ h, r h) := Finset.prod_pow_eq_pow_sum Finset.univ r 2
    _ = 2 ^ (∑ h, r h) * rothMvL1 P := by
      unfold rothMvL1 rothFinsuppL1
      rw [← MvPolynomial.finsupp_support_eq_support, Finset.mul_sum] <;> rfl

private theorem rothHasseDet_l1_le {m k : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r) (u v : Fin k → RothMvIndex m) :
    rothMvL1 (rothHasseDet P u v) ≤
      k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ k := by
  apply rothMvL1_det_le
  intro s t
  exact rothMvL1_hasse_le P (u s + v t) r hP

private structure RothDeterminantData {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (r : Fin (n + 1) → ℕ) where
  k : ℕ
  k_pos : 0 < k
  k_le : k ≤ r (Fin.last n) + 1
  row : Fin k → RothMvIndex n
  row_order : ∀ s, rothMvOrder (row s) ≤ s
  V : MvPolynomial (Fin n) ℤ
  W : ℚ[X]
  U : MvPolynomial (Fin (n + 1)) ℤ
  V_ne : V ≠ 0
  W_ne : W ≠ 0
  U_def : U = rothHasseDet P
    (fun s ↦ rothLastIndex (row s) 0)
    (fun t ↦ rothLastIndex 0 t.val)
  factorization :
    rothLastEquiv ℚ n (MvPolynomial.map (algebraMap ℤ ℚ) U) =
      Polynomial.C (MvPolynomial.map (algebraMap ℤ ℚ) V) *
        Polynomial.map MvPolynomial.C W
  V_degree : rothDegreeBound V (fun h ↦ k * r h.castSucc)
  U_degree : rothDegreeBound U (fun h ↦ k * r h)
  V_l1 : rothMvL1 V ≤
    k.factorial * (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ k
  U_l1 : rothMvL1 U ≤
    k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ k

private theorem roth_exists_determinant_data {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (r : Fin (n + 1) → ℕ)
    (hPne : P ≠ 0) (hPdeg : rothDegreeBound P r) :
    Nonempty (RothDeterminantData P r) := by
  classical
  let castQ : ℤ →+* ℚ := algebraMap ℤ ℚ
  let PQ := MvPolynomial.map castQ P
  let Q := rothLastEquiv ℚ n PQ
  have hPQne : PQ ≠ 0 := by
    simpa [PQ] using (MvPolynomial.map_injective castQ Int.cast_injective).ne hPne
  have hQne : Q ≠ 0 := (rothLastEquiv ℚ n).injective.ne hPQne
  obtain ⟨k, phi, psi, hk, hkQ, hphi, hpsiDeg, hphiLI, hpsiLI, hdecomp⟩ :=
    roth_exists_tensor_decomposition Q hQne
  have hPQdeg : rothDegreeBoundOver PQ r :=
    rothDegreeBoundOver_map castQ hPdeg
  have hQdeg : Q.natDegree ≤ r (Fin.last n) :=
    rothLastEquiv_natDegree_le hPQdeg
  have hkR : k ≤ r (Fin.last n) + 1 := hkQ.trans (Nat.add_le_add_right hQdeg 1)
  choose a haQ hphiCoeff using hphi
  let phiZ : Fin k → MvPolynomial (Fin n) ℤ :=
    fun j ↦ (rothLastEquiv ℤ n P).coeff (a j)
  have hphiMap : ∀ j, MvPolynomial.map castQ (phiZ j) = phi j := by
    intro j
    have hmap := congrArg (fun F : Polynomial (MvPolynomial (Fin n) ℚ) ↦
      F.coeff (a j)) (rothLastEquiv_map castQ P)
    rw [Polynomial.coeff_map] at hmap
    exact hmap.symm.trans (hphiCoeff j).symm
  have hphiZdeg : ∀ j, rothDegreeBound (phiZ j) (fun h ↦ r h.castSucc) := by
    intro j
    exact rothLastEquiv_coeff_degreeBound hPdeg (a j)
  have hphiDeg : ∀ j, rothDegreeBoundOver (phi j) (fun h ↦ r h.castSucc) := by
    intro j
    rw [← hphiMap j]
    exact rothDegreeBoundOver_map castQ (hphiZdeg j)
  obtain ⟨row, hrowOrder, hrowDet⟩ :=
    roth_exists_generalized_wronskian phi (fun h ↦ r h.castSucc) hphiLI hphiDeg
  let V : MvPolynomial (Fin n) ℤ :=
    Matrix.det fun s j ↦ rothMvHasse (row s) (phiZ j)
  let W : ℚ[X] := Matrix.det fun t j ↦ Polynomial.hasseDeriv t.val (psi j)
  let U : MvPolynomial (Fin (n + 1)) ℤ := rothHasseDet P
    (fun s ↦ rothLastIndex (row s) 0)
    (fun t ↦ rothLastIndex 0 t.val)
  have hVmap : MvPolynomial.map castQ V =
      Matrix.det fun s j ↦ rothMvHasse (row s) (phi j) := by
    let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℤ) :=
      fun s j ↦ rothMvHasse (row s) (phiZ j)
    change MvPolynomial.map castQ A.det = _
    rw [RingHom.map_det]
    congr 1
    funext s j
    change MvPolynomial.map castQ (rothMvHasse (row s) (phiZ j)) = _
    rw [rothMvHasse_map, hphiMap]
  have hVne : V ≠ 0 := by
    intro hzero
    apply hrowDet
    rw [← hVmap, hzero, map_zero]
  have hWne : W ≠ 0 := roth_poly_hasse_wronskian_ne_zero psi hpsiLI
  have hfactor : rothLastEquiv ℚ n (MvPolynomial.map castQ U) =
      Polynomial.C (MvPolynomial.map castQ V) * Polynomial.map MvPolynomial.C W := by
    rw [show MvPolynomial.map castQ U = rothHasseDet PQ
        (fun s ↦ rothLastIndex (row s) 0)
        (fun t ↦ rothLastIndex 0 t.val) by
      dsimp [U, PQ]
      exact rothHasseDet_map castQ P _ _]
    rw [hVmap]
    exact rothHasseDet_lastEquiv_factorization PQ phi psi hdecomp row
  have hVdegree : rothDegreeBound V (fun h ↦ k * r h.castSucc) := by
    dsimp [V]
    apply rothDegreeBound_det
    intro s j
    exact rothDegreeBoundOver_hasse (hphiZdeg j) (row s)
  have hUdegree : rothDegreeBound U (fun h ↦ k * r h) := by
    dsimp [U]
    exact rothHasseDet_degreeBound hPdeg _ _
  have hVl1 : rothMvL1 V ≤
      k.factorial * (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ k := by
    dsimp [V]
    apply rothMvL1_det_le
    intro s j
    calc
      rothMvL1 (rothMvHasse (row s) (phiZ j)) ≤
          2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 (phiZ j) :=
        rothMvL1_hasse_le (phiZ j) (row s) _ (hphiZdeg j)
      _ ≤ 2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P := by
        gcongr
        exact rothMvL1_lastEquiv_coeff_le P (a j)
  have hUl1 : rothMvL1 U ≤
      k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ k := by
    dsimp [U]
    exact rothHasseDet_l1_le P r hPdeg _ _
  exact ⟨{
    k := k
    k_pos := hk
    k_le := hkR
    row := row
    row_order := hrowOrder
    V := V
    W := W
    U := U
    V_ne := hVne
    W_ne := hWne
    U_def := rfl
    factorization := hfactor
    V_degree := hVdegree
    U_degree := hUdegree
    V_l1 := hVl1
    U_l1 := hUl1
  }⟩

private def rothPolyL1 (P : ℤ[X]) : ℕ :=
  rothFinsuppL1 P.toFinsupp.coeff

private theorem rothPolyL1_coeff_le (P : ℤ[X]) (n : ℕ) :
    (P.coeff n).natAbs ≤ rothPolyL1 P := by
  exact rothFinsuppL1_apply_le P.toFinsupp.coeff n

private theorem rothPolyL1_add (P Q : ℤ[X]) :
    rothPolyL1 (P + Q) ≤ rothPolyL1 P + rothPolyL1 Q := by
  simpa [rothPolyL1, Polynomial.toFinsupp_add] using
    rothFinsuppL1_add P.toFinsupp.coeff Q.toFinsupp.coeff

private theorem rothPolyL1_neg (P : ℤ[X]) : rothPolyL1 (-P) = rothPolyL1 P := by
  simpa [rothPolyL1, Polynomial.toFinsupp_neg] using
    rothFinsuppL1_neg P.toFinsupp.coeff

private theorem rothPolyL1_sub (P Q : ℤ[X]) :
    rothPolyL1 (P - Q) ≤ rothPolyL1 P + rothPolyL1 Q := by
  simpa [rothPolyL1, Polynomial.toFinsupp_sub] using
    rothFinsuppL1_sub P.toFinsupp.coeff Q.toFinsupp.coeff

private theorem rothPolyL1_mul (P Q : ℤ[X]) :
    rothPolyL1 (P * Q) ≤ rothPolyL1 P * rothPolyL1 Q := by
  simpa [rothPolyL1, Polynomial.toFinsupp_mul] using
    rothAddMonoidAlgebraL1_mul P.toFinsupp Q.toFinsupp

private theorem rothPolyL1_eq_sum (P : ℤ[X]) :
    rothPolyL1 P = ∑ n ∈ P.support, (P.coeff n).natAbs := by
  unfold rothPolyL1 rothFinsuppL1
  rw [Polynomial.support_toFinsupp]
  simp only [Polynomial.toFinsupp_apply]

private theorem rothPolyL1_le_natDegree_succ_mul (P : ℤ[X]) (H : ℕ)
    (hcoeff : ∀ n, (P.coeff n).natAbs ≤ H) :
    rothPolyL1 P ≤ (P.natDegree + 1) * H := by
  rw [rothPolyL1_eq_sum]
  calc
    ∑ n ∈ P.support, (P.coeff n).natAbs ≤ ∑ _n ∈ P.support, H := by
      gcongr with n
      exact hcoeff n
    _ = P.support.card * H := by simp
    _ ≤ (P.natDegree + 1) * H := by
      gcongr
      simpa using Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ

private theorem rothLastSlice_natDegree_le {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (hP : rothDegreeBound P r) (i : RothMvIndex n) :
    (rothLastSlice P i).natDegree ≤ r (Fin.last n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  rw [rothLastSlice_coeff]
  by_contra hne
  have hmem : rothLastIndex i a ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := hP (rothLastIndex i a) hmem (Fin.last n)
  rw [rothLastIndex_last] at hle
  omega

private theorem rothPolyL1_lastSlice_le {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (hP : rothDegreeBound P r) (i : RothMvIndex n) :
    rothPolyL1 (rothLastSlice P i) ≤
      (r (Fin.last n) + 1) * rothMvL1 P := by
  calc
    rothPolyL1 (rothLastSlice P i) ≤
        ((rothLastSlice P i).natDegree + 1) * rothMvL1 P :=
      rothPolyL1_le_natDegree_succ_mul _ _ fun a ↦ by
        rw [rothLastSlice_coeff]
        exact rothMvL1_coeff_le P (rothLastIndex i a)
    _ ≤ (r (Fin.last n) + 1) * rothMvL1 P := by
      gcongr
      exact rothLastSlice_natDegree_le hP i

private structure RothIntegralFactorData {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) where
  coeffIndex : RothMvIndex n
  coeff_ne : d.V.coeff coeffIndex ≠ 0
  WZ : ℤ[X]
  WZ_ne : WZ ≠ 0
  WZ_degree : WZ.natDegree ≤ d.k * r (Fin.last n)
  WZ_l1 : rothPolyL1 WZ ≤
    (d.k * r (Fin.last n) + 1) *
      (d.k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k)
  scaled_factorization :
    rothLastEquiv ℚ n
        (((d.V.coeff coeffIndex : ℤ) : ℚ) •
          MvPolynomial.map (algebraMap ℤ ℚ) d.U) =
      Polynomial.C (MvPolynomial.map (algebraMap ℤ ℚ) d.V) *
        Polynomial.map MvPolynomial.C
          (Polynomial.map (algebraMap ℤ ℚ) WZ)

private theorem roth_exists_integral_factor_data {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) :
    Nonempty (RothIntegralFactorData d) := by
  classical
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr d.V_ne
  have hcoeff : d.V.coeff i ≠ 0 := MvPolynomial.mem_support_iff.mp hi
  let WZ := rothLastSlice d.U i
  have hmapW : Polynomial.map (algebraMap ℤ ℚ) WZ =
      Polynomial.C ((d.V.coeff i : ℤ) : ℚ) * d.W := by
    exact rothLastSlice_map_eq_C_mul_of_factorization d.U d.V d.W i d.factorization
  have hcoeffQ : ((d.V.coeff i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcoeff
  have hWZne : WZ ≠ 0 := by
    intro hzero
    have hright : Polynomial.C ((d.V.coeff i : ℤ) : ℚ) * d.W = 0 := by
      rw [← hmapW, hzero, Polynomial.map_zero]
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hcoeffQ) d.W_ne) hright
  have hWZdegree : WZ.natDegree ≤ d.k * r (Fin.last n) := by
    exact rothLastSlice_natDegree_le d.U_degree i
  have hWZl1 : rothPolyL1 WZ ≤
      (d.k * r (Fin.last n) + 1) *
        (d.k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k) := by
    exact (rothPolyL1_lastSlice_le d.U_degree i).trans
      (Nat.mul_le_mul_left _ d.U_l1)
  have hscaled :
      rothLastEquiv ℚ n
          (((d.V.coeff i : ℤ) : ℚ) • MvPolynomial.map (algebraMap ℤ ℚ) d.U) =
        Polynomial.C (MvPolynomial.map (algebraMap ℤ ℚ) d.V) *
          Polynomial.map MvPolynomial.C
            (Polynomial.map (algebraMap ℤ ℚ) WZ) := by
    rw [map_smul, d.factorization, hmapW, Polynomial.map_mul,
      Polynomial.map_C]
    simp only [Algebra.smul_def]
    rw [show algebraMap ℚ (Polynomial (MvPolynomial (Fin n) ℚ))
      ((d.V.coeff i : ℤ) : ℚ) = Polynomial.C (MvPolynomial.C ((d.V.coeff i : ℤ) : ℚ)) by simp]
    ring
  exact ⟨{
    coeffIndex := i
    coeff_ne := hcoeff
    WZ := WZ
    WZ_ne := hWZne
    WZ_degree := hWZdegree
    WZ_l1 := hWZl1
    scaled_factorization := hscaled
  }⟩

private theorem rothPolyL1_C (c : ℤ) : rothPolyL1 (Polynomial.C c) = c.natAbs := by
  unfold rothPolyL1
  rw [Polynomial.toFinsupp_C]
  change rothFinsuppL1 (Finsupp.single (0 : ℕ) c) = c.natAbs
  exact rothFinsuppL1_single (0 : ℕ) c

private theorem rothPolyL1_X : rothPolyL1 (Polynomial.X : ℤ[X]) = 1 := by
  simpa [rothPolyL1, Polynomial.toFinsupp_X] using
    rothFinsuppL1_single (1 : ℕ) (1 : ℤ)

private noncomputable def rothBoxIndex {m : ℕ} {r : Fin m → ℕ}
    (j : RothBox r) : RothMvIndex m :=
  Finsupp.equivFunOnFinite.symm fun h ↦ j h

private theorem rothBoxIndex_apply {m : ℕ} {r : Fin m → ℕ} (j : RothBox r) (h : Fin m) :
    rothBoxIndex j h = j h := by
  simp [rothBoxIndex]

private theorem rothBoxIndex_injective {m : ℕ} {r : Fin m → ℕ} :
    Function.Injective (rothBoxIndex : RothBox r → RothMvIndex m) := by
  intro i j hij
  funext h
  apply Fin.ext
  simpa only [rothBoxIndex_apply] using congrArg (fun k : RothMvIndex m ↦ k h) hij

private noncomputable def rothMvOfCoeff {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r) :
    MvPolynomial (Fin m) ℤ :=
  ∑ j, MvPolynomial.monomial (rothBoxIndex j) (c j)

private theorem rothMvOfCoeff_coeff {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r)
    (j : RothBox r) :
    (rothMvOfCoeff c).coeff (rothBoxIndex j) = c j := by
  classical
  simp only [rothMvOfCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _hk hkj
    simp only [ite_eq_right_iff]
    intro hidx
    exact (hkj (rothBoxIndex_injective hidx)).elim
  · simp

private theorem rothMvOfCoeff_ne_zero {m : ℕ} {r : Fin m → ℕ} {c : RothCoeff r}
    (hc : c ≠ 0) : rothMvOfCoeff c ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  intro hzero
  have := congrArg (fun P : MvPolynomial (Fin m) ℤ ↦ P.coeff (rothBoxIndex j)) hzero
  rw [rothMvOfCoeff_coeff, MvPolynomial.coeff_zero] at this
  exact hj this

private theorem rothMvOfCoeff_degreeBound {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r) :
    rothDegreeBound (rothMvOfCoeff c) r := by
  classical
  intro i hi h
  by_contra hnot
  have hgt : r h < i h := Nat.lt_of_not_ge hnot
  have hcoeff : (rothMvOfCoeff c).coeff i ≠ 0 := MvPolynomial.mem_support_iff.mp hi
  apply hcoeff
  simp only [rothMvOfCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro j _hj
  have hne : rothBoxIndex j ≠ i := by
    intro heq
    have := congrArg (fun k : RothMvIndex m ↦ k h) heq
    simp only [rothBoxIndex_apply] at this
    have hjle : (j h : ℕ) ≤ r h := Nat.le_of_lt_succ (j h).isLt
    omega
  simp [hne]

private theorem rothMvL1_ofCoeff_le {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r) :
    rothMvL1 (rothMvOfCoeff c) ≤ ∑ j, (c j).natAbs := by
  classical
  unfold rothMvOfCoeff
  calc
    rothMvL1 (∑ j, MvPolynomial.monomial (rothBoxIndex j) (c j)) ≤
        ∑ j ∈ Finset.univ,
          rothMvL1 (MvPolynomial.monomial (rothBoxIndex j) (c j)) :=
      rothMvL1_finset_sum Finset.univ _
    _ = ∑ j, (c j).natAbs := by simp [rothMvL1_monomial]

private noncomputable def rothPowerCoord (g : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 =>
      Polynomial.X * rothPowerCoord g n -
        Polynomial.C ((rothPowerCoord g n).coeff (g.natDegree - 1)) * g

private theorem rothPolyL1_powerCoord_succ_le (g : ℤ[X]) (n : ℕ) :
    rothPolyL1 (rothPowerCoord g (n + 1)) ≤
      (rothPolyL1 g + 1) * rothPolyL1 (rothPowerCoord g n) := by
  let u := rothPowerCoord g n
  let c := u.coeff (g.natDegree - 1)
  rw [rothPowerCoord]
  calc
    rothPolyL1 (Polynomial.X * u - Polynomial.C c * g) ≤
        rothPolyL1 (Polynomial.X * u) + rothPolyL1 (Polynomial.C c * g) :=
      rothPolyL1_sub _ _
    _ ≤ rothPolyL1 Polynomial.X * rothPolyL1 u +
        rothPolyL1 (Polynomial.C c) * rothPolyL1 g := by
      exact Nat.add_le_add (rothPolyL1_mul _ _) (rothPolyL1_mul _ _)
    _ = rothPolyL1 u + c.natAbs * rothPolyL1 g := by
      rw [rothPolyL1_X, rothPolyL1_C, one_mul]
    _ ≤ rothPolyL1 u + rothPolyL1 u * rothPolyL1 g := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_right (rothPolyL1 g) (rothPolyL1_coeff_le u _)) _
    _ = (rothPolyL1 g + 1) * rothPolyL1 u := by
      rw [add_mul, one_mul]
      ac_rfl

private theorem rothPolyL1_powerCoord_le (g : ℤ[X]) (n : ℕ) :
    rothPolyL1 (rothPowerCoord g n) ≤ (rothPolyL1 g + 1) ^ n := by
  induction n with
  | zero =>
      rw [rothPowerCoord, show (1 : ℤ[X]) = Polynomial.C 1 by simp, rothPolyL1_C]
      simp
  | succ n ih =>
      calc
        rothPolyL1 (rothPowerCoord g (n + 1)) ≤
            (rothPolyL1 g + 1) * rothPolyL1 (rothPowerCoord g n) :=
          rothPolyL1_powerCoord_succ_le g n
        _ ≤ (rothPolyL1 g + 1) * (rothPolyL1 g + 1) ^ n :=
          Nat.mul_le_mul_left _ ih
        _ = (rothPolyL1 g + 1) ^ (n + 1) := by
          rw [pow_succ]
          ac_rfl

private theorem rothPowerCoord_degree_lt (g : ℤ[X]) (hg : g.Monic)
    (hd : 0 < g.natDegree) (n : ℕ) :
    (rothPowerCoord g n).degree < g.natDegree := by
  induction n with
  | zero =>
      rw [rothPowerCoord, Polynomial.degree_one]
      exact WithBot.coe_pos.mpr hd
  | succ n ih =>
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [rothPowerCoord, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
            Polynomial.coeff_C_mul]
          by_cases heq : k + 1 = g.natDegree
          · have hkpred : k = g.natDegree - 1 := by omega
            have hdsub : g.natDegree - 1 + 1 = g.natDegree := by omega
            rw [hkpred, hdsub, hg.coeff_natDegree]
            ring
          · have hgt : g.natDegree < k + 1 := lt_of_le_of_ne hk (Ne.symm heq)
            have hku : g.natDegree ≤ k := by omega
            rw [(Polynomial.degree_lt_iff_coeff_zero _ _).mp ih k hku,
              Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            ring

private theorem rothPowerCoord_eval₂ {R : Type*} [CommRing R] (f : ℤ →+* R)
    (g : ℤ[X]) (β : R) (hroot : Polynomial.eval₂ f β g = 0) (n : ℕ) :
    Polynomial.eval₂ f β (rothPowerCoord g n) = β ^ n := by
  induction n with
  | zero => simp [rothPowerCoord]
  | succ n ih =>
      simp [rothPowerCoord, ih, hroot, pow_succ']

private noncomputable def rothHasseEval {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (i : RothMultiIndex m) (x : Fin m → R) : R :=
  ∑ j, (c j : R) * ∏ h, (Nat.choose (j h) (i h) : R) * x h ^ (j h - i h)

private noncomputable def rothEval {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (x : Fin m → R) : R :=
  ∑ j, (c j : R) * ∏ h, x h ^ (j h : ℕ)

private noncomputable def rothWeight {m : ℕ} (r : Fin m → ℕ)
    (i : RothMultiIndex m) : ℝ :=
  ∑ h, (i h : ℝ) / r h

private def rothRidoutBoxComplement {m : ℕ} (r : Fin m → ℕ) (j : RothBox r) :
    RothBox r :=
  fun h ↦ ⟨r h - j h, Nat.lt_succ_iff.mpr (Nat.sub_le _ _)⟩

private theorem rothRidoutBoxComplement_apply {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) (h : Fin m) :
    ((rothRidoutBoxComplement r j) h : ℕ) = r h - j h := by
  rfl

private theorem rothRidoutBoxComplement_involutive {m : ℕ} (r : Fin m → ℕ) :
    Function.Involutive (rothRidoutBoxComplement r) := by
  intro j
  funext h
  apply Fin.ext
  rw [rothRidoutBoxComplement_apply, rothRidoutBoxComplement_apply]
  have hj : (j h : ℕ) ≤ r h := Nat.le_of_lt_succ (j h).isLt
  omega

private theorem roth_ridout_weight_box_complement {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) (hr : ∀ h, 0 < r h) :
    rothWeight r (fun h ↦ rothRidoutBoxComplement r j h) =
      (m : ℝ) - rothWeight r (fun h ↦ j h) := by
  calc
    rothWeight r (fun h ↦ rothRidoutBoxComplement r j h) =
        ∑ h, (1 - (j h : ℝ) / r h) := by
      unfold rothWeight
      apply Finset.sum_congr rfl
      intro h _hh
      change (((rothRidoutBoxComplement r j) h : ℕ) : ℝ) / r h =
        1 - (j h : ℝ) / r h
      rw [rothRidoutBoxComplement_apply,
        Nat.cast_sub (Nat.le_of_lt_succ (j h).isLt)]
      have hr0 : (r h : ℝ) ≠ 0 := by exact_mod_cast (hr h).ne'
      field_simp
    _ = (m : ℝ) - rothWeight r (fun h ↦ j h) := by
      rw [Finset.sum_sub_distrib]
      simp [rothWeight]

private theorem roth_ridout_hasse_support_weights {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (c : RothCoeff r) (T θ : ℝ)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (i k : RothMvIndex m) (hi : rothMvWeight r i ≤ θ)
    (hk : k ∈ (rothMvHasse i (rothMvOfCoeff c)).support) :
    T - θ ≤ rothMvWeight r k ∧
      T ≤ rothMvWeight r (rothRidoutComplement r k) := by
  have hcoeff := MvPolynomial.mem_support_iff.mp hk
  rw [rothMvHasse_coeff] at hcoeff
  have hsource : (rothMvOfCoeff c).coeff (k + i) ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hz, mul_zero])
  have hsourcemem : k + i ∈ (rothMvOfCoeff c).support :=
    MvPolynomial.mem_support_iff.mpr hsource
  have hkibound : ∀ h, (k + i) h ≤ r h :=
    rothMvOfCoeff_degreeBound c (k + i) hsourcemem
  let j : RothBox r := fun h ↦
    ⟨(k + i) h, Nat.lt_succ_iff.mpr (hkibound h)⟩
  have hindex : rothBoxIndex j = k + i := by
    ext h
    simp [j, rothBoxIndex_apply]
  have hc : c j ≠ 0 := by
    rw [← rothMvOfCoeff_coeff c j, hindex]
    exact hsource
  have hweight : rothWeight r (fun h ↦ j h) = rothMvWeight r (k + i) := by
    unfold rothWeight rothMvWeight
    apply Finset.sum_congr rfl
    intro h _hh
    simp [j]
  have hbal := hbalanced j hc
  rw [hweight, rothMvWeight_add] at hbal
  have hkbound : ∀ h, k h ≤ r h := by
    intro h
    exact (Nat.le_add_right (k h) (i h)).trans (hkibound h)
  constructor
  · linarith
  · rw [roth_ridout_weight_complement r k hr hkbound]
    linarith [rothMvWeight_nonneg r i]

private noncomputable def rothCentered {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) (h : Fin m) : ℝ :=
  (j h : ℝ) / r h - 1 / 2

private noncomputable def rothCenteredSum {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) : ℝ :=
  ∑ h, rothCentered r j h

private def rothFlip {m : ℕ} (r : Fin m → ℕ) (h : Fin m) (j : RothBox r) :
    RothBox r :=
  Function.update j h ⟨r h - j h, Nat.lt_succ_iff.mpr (Nat.sub_le _ _)⟩

private theorem rothFlip_apply_same {m : ℕ} (r : Fin m → ℕ) (h : Fin m)
    (j : RothBox r) :
    ((rothFlip r h j) h : ℕ) = r h - j h := by
  simp [rothFlip]

private theorem rothFlip_apply_ne {m : ℕ} (r : Fin m → ℕ) {h k : Fin m}
    (hhk : k ≠ h) (j : RothBox r) :
    rothFlip r h j k = j k := by
  simp [rothFlip, hhk]

private theorem rothFlip_involutive {m : ℕ} (r : Fin m → ℕ) (h : Fin m) :
    Function.Involutive (rothFlip r h) := by
  intro j
  funext k
  by_cases hkh : k = h
  · subst k
    apply Fin.ext
    rw [rothFlip_apply_same, rothFlip_apply_same]
    have hjle : (j h : ℕ) ≤ r h := Nat.le_of_lt_succ (j h).isLt
    omega
  · rw [rothFlip_apply_ne r hkh, rothFlip_apply_ne r hkh]

private noncomputable def rothFlipEquiv {m : ℕ} (r : Fin m → ℕ) (h : Fin m) :
    RothBox r ≃ RothBox r :=
  (rothFlip_involutive r h).toPerm (rothFlip r h)

private theorem rothCentered_flip_same {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (h : Fin m) (j : RothBox r) :
    rothCentered r (rothFlip r h j) h = -rothCentered r j h := by
  unfold rothCentered
  rw [rothFlip_apply_same]
  have hjle : (j h : ℕ) ≤ r h := Nat.le_of_lt_succ (j h).isLt
  rw [Nat.cast_sub hjle]
  have hrR : (0 : ℝ) < r h := by exact_mod_cast hr h
  field_simp
  ring

private theorem rothCentered_flip_ne {m : ℕ} {r : Fin m → ℕ}
    {h k : Fin m} (hhk : k ≠ h) (j : RothBox r) :
    rothCentered r (rothFlip r h j) k = rothCentered r j k := by
  simp only [rothCentered, rothFlip_apply_ne r hhk]

private theorem rothCentered_sq_le {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (j : RothBox r) (h : Fin m) :
    rothCentered r j h ^ 2 ≤ (1 : ℝ) / 4 := by
  have hjle : (j h : ℕ) ≤ r h := Nat.le_of_lt_succ (j h).isLt
  have hrR : (0 : ℝ) < r h := by exact_mod_cast hr h
  have hx0 : (0 : ℝ) ≤ (j h : ℝ) / r h := by positivity
  have hx1 : (j h : ℝ) / r h ≤ 1 := by
    exact (div_le_one hrR).2 (by exact_mod_cast hjle)
  have hleft : 0 ≤ rothCentered r j h + 1 / 2 := by
    unfold rothCentered
    linarith
  have hright : 0 ≤ 1 / 2 - rothCentered r j h := by
    unfold rothCentered
    linarith
  have hprod := mul_nonneg hleft hright
  nlinarith

private theorem rothCentered_cross_sum {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) {h k : Fin m} (hhk : h ≠ k) :
    ∑ j : RothBox r, rothCentered r j h * rothCentered r j k = 0 := by
  have hreindex := Equiv.sum_comp (rothFlipEquiv r h)
    (fun j : RothBox r ↦ rothCentered r j h * rothCentered r j k)
  have hkh : k ≠ h := Ne.symm hhk
  have hneg :
      (∑ j : RothBox r,
          rothCentered r (rothFlip r h j) h * rothCentered r (rothFlip r h j) k) =
        -(∑ j : RothBox r, rothCentered r j h * rothCentered r j k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [rothCentered_flip_same hr, rothCentered_flip_ne hkh]
    ring
  change
    (∑ j : RothBox r,
        rothCentered r (rothFlip r h j) h * rothCentered r (rothFlip r h j) k) =
      ∑ j : RothBox r, rothCentered r j h * rothCentered r j k at hreindex
  rw [hneg] at hreindex
  linarith

private theorem rothCentered_sq_sum_le {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (h : Fin m) :
    ∑ j : RothBox r, rothCentered r j h ^ 2 ≤
      (Fintype.card (RothBox r) : ℝ) / 4 := by
  calc
    (∑ j : RothBox r, rothCentered r j h ^ 2) ≤
        ∑ _j : RothBox r, (1 : ℝ) / 4 := by
      gcongr with j
      exact rothCentered_sq_le hr j h
    _ = (Fintype.card (RothBox r) : ℝ) / 4 := by
      simp [div_eq_mul_inv]

private theorem rothCentered_second_moment_le {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) :
    ∑ j : RothBox r, rothCenteredSum r j ^ 2 ≤
      (m : ℝ) * Fintype.card (RothBox r) / 4 := by
  have hexpand :
      (∑ j : RothBox r, rothCenteredSum r j ^ 2) =
        ∑ h : Fin m, ∑ k : Fin m, ∑ j : RothBox r,
          rothCentered r j h * rothCentered r j k := by
    calc
      (∑ j : RothBox r, rothCenteredSum r j ^ 2) =
          ∑ j : RothBox r, ∑ h : Fin m, ∑ k : Fin m,
            rothCentered r j h * rothCentered r j k := by
        apply Finset.sum_congr rfl
        intro j _hj
        unfold rothCenteredSum
        rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ h : Fin m, ∑ j : RothBox r, ∑ k : Fin m,
            rothCentered r j h * rothCentered r j k := Finset.sum_comm
      _ = ∑ h : Fin m, ∑ k : Fin m, ∑ j : RothBox r,
            rothCentered r j h * rothCentered r j k := by
        apply Finset.sum_congr rfl
        intro h _hh
        exact Finset.sum_comm
  rw [hexpand]
  calc
    (∑ h : Fin m, ∑ k : Fin m, ∑ j : RothBox r,
        rothCentered r j h * rothCentered r j k) ≤
        ∑ h : Fin m, ∑ k : Fin m,
          if h = k then (Fintype.card (RothBox r) : ℝ) / 4 else 0 := by
      gcongr with h k
      by_cases hhk : h = k
      · subst k
        simpa [pow_two] using rothCentered_sq_sum_le hr h
      · simp only [hhk, ↓reduceIte]
        rw [rothCentered_cross_sum hr hhk]
    _ = (m : ℝ) * Fintype.card (RothBox r) / 4 := by
      simp
      ring

private theorem rothWeight_eq_centeredSum_add {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) :
    rothWeight r (fun h ↦ j h) = rothCenteredSum r j + (m : ℝ) / 2 := by
  unfold rothWeight rothCenteredSum rothCentered
  rw [Finset.sum_sub_distrib]
  simp
  ring

private noncomputable def rothLowIndices {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :
    Finset (RothBox r) :=
  Finset.univ.filter fun i ↦
    rothWeight r (fun h ↦ i h) < (m : ℝ) * (1 / 2 - γ)

private theorem roth_low_indices_card_bound {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    (4 : ℝ) * m * γ ^ 2 * (rothLowIndices r γ).card ≤
      Fintype.card (RothBox r) := by
  let L := rothLowIndices r γ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpoint : ∀ j ∈ L,
      ((m : ℝ) * γ) ^ 2 ≤ rothCenteredSum r j ^ 2 := by
    intro j hj
    have hjlow := (Finset.mem_filter.mp hj).2
    rw [rothWeight_eq_centeredSum_add] at hjlow
    have hs : rothCenteredSum r j < -((m : ℝ) * γ) := by linarith
    have hmg : 0 < (m : ℝ) * γ := mul_pos hmR hγ
    nlinarith
  have hlow :
      (L.card : ℝ) * ((m : ℝ) * γ) ^ 2 ≤
        ∑ j ∈ L, rothCenteredSum r j ^ 2 := by
    calc
      (L.card : ℝ) * ((m : ℝ) * γ) ^ 2 =
          ∑ _j ∈ L, ((m : ℝ) * γ) ^ 2 := by simp
      _ ≤ ∑ j ∈ L, rothCenteredSum r j ^ 2 := by
        exact Finset.sum_le_sum fun j hj ↦ hpoint j hj
  have hsubset :
      (∑ j ∈ L, rothCenteredSum r j ^ 2) ≤
        ∑ j : RothBox r, rothCenteredSum r j ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro j _hj _hjL
      positivity
  have hmain :
      (L.card : ℝ) * ((m : ℝ) * γ) ^ 2 ≤
        (m : ℝ) * Fintype.card (RothBox r) / 4 :=
    hlow.trans (hsubset.trans (rothCentered_second_moment_le hr))
  have hmul :
      (m : ℝ) * ((4 : ℝ) * m * γ ^ 2 * L.card) ≤
        (m : ℝ) * Fintype.card (RothBox r) := by
    calc
      (m : ℝ) * ((4 : ℝ) * m * γ ^ 2 * L.card) =
          4 * ((L.card : ℝ) * ((m : ℝ) * γ) ^ 2) := by ring
      _ ≤ 4 * ((m : ℝ) * Fintype.card (RothBox r) / 4) := by
        gcongr
      _ = (m : ℝ) * Fintype.card (RothBox r) := by ring
  exact (mul_le_mul_iff_of_pos_left hmR).mp hmul

private abbrev RothLowIndex {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :=
  {i : RothBox r // i ∈ rothLowIndices r γ}

private theorem roth_low_equation_card_lt {m d : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (hparam : (d : ℝ) < 4 * m * γ ^ 2) :
    Fintype.card (RothLowIndex r γ × Fin d) < Fintype.card (RothBox r) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  by_cases hL : (rothLowIndices r γ).card = 0
  · simp only [hL, zero_mul]
    exact Fintype.card_pos_iff.mpr
      ⟨fun h ↦ ⟨0, Nat.succ_pos (r h)⟩⟩
  · have hLpos : (0 : ℝ) < (rothLowIndices r γ).card := by
      exact_mod_cast Nat.pos_of_ne_zero hL
    have hstrict :
        (d : ℝ) * (rothLowIndices r γ).card <
          (4 * m * γ ^ 2) * (rothLowIndices r γ).card :=
      mul_lt_mul_of_pos_right hparam hLpos
    have hbound := roth_low_indices_card_bound hr hm hγ
    have hreal :
        ((d * (rothLowIndices r γ).card : ℕ) : ℝ) <
          Fintype.card (RothBox r) := by
      norm_num only [Nat.cast_mul]
      exact hstrict.trans_le hbound
    have hnat : d * (rothLowIndices r γ).card < Fintype.card (RothBox r) := by
      exact_mod_cast hreal
    simpa [mul_comm] using hnat

private def rothZeroBox {m : ℕ} (r : Fin m → ℕ) : RothBox r :=
  fun h ↦ ⟨0, Nat.succ_pos (r h)⟩

private theorem rothZeroBox_mem_low {m : ℕ} (r : Fin m → ℕ) (hm : 0 < m)
    {γ : ℝ} (hγ : γ < 1 / 2) :
    rothZeroBox r ∈ rothLowIndices r γ := by
  simp only [rothLowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hprod : (0 : ℝ) < m * (1 / 2 - γ) := mul_pos hmR (sub_pos.mpr hγ)
  simpa [rothWeight, rothZeroBox] using hprod

private theorem roth_low_equation_card_pos {m d : ℕ} {r : Fin m → ℕ}
    (hm : 0 < m) (hd : 0 < d) {γ : ℝ} (hγ : γ < 1 / 2) :
    0 < Fintype.card (RothLowIndex r γ × Fin d) := by
  exact Fintype.card_pos_iff.mpr
    ⟨(⟨rothZeroBox r, rothZeroBox_mem_low r hm hγ⟩, ⟨0, hd⟩)⟩

private theorem roth_low_equation_twice_card_le {m d : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (hparam : (d : ℝ) ≤ 2 * m * γ ^ 2) :
    2 * Fintype.card (RothLowIndex r γ × Fin d) ≤ Fintype.card (RothBox r) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have hbound := roth_low_indices_card_bound hr hm hγ
  have hreal :
      ((2 * ((rothLowIndices r γ).card * d) : ℕ) : ℝ) ≤
        Fintype.card (RothBox r) := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    calc
      (2 : ℝ) * ((rothLowIndices r γ).card * d) =
          (2 * d) * (rothLowIndices r γ).card := by ring
      _ ≤ (4 * m * γ ^ 2) * (rothLowIndices r γ).card := by
        have hcoef : (2 : ℝ) * d ≤ 4 * m * γ ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ Fintype.card (RothBox r) := hbound
  exact_mod_cast hreal

private def rothVanishesBelow {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r)
    (x : Fin m → ℝ) (t : ℝ) : Prop :=
  ∀ i, rothWeight r i < t → rothHasseEval c i x = 0

private theorem roth_box_card {m : ℕ} (r : Fin m → ℕ) :
    Fintype.card (RothBox r) = ∏ h, (r h + 1) := by
  simp [RothBox, Fintype.card_pi]

private theorem roth_hasseEval_zero {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (x : Fin m → R) :
    rothHasseEval c 0 x = rothEval c x := by
  simp [rothHasseEval, rothEval]

private theorem rothMvHasse_eval_ofCoeff {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (i : RothBox r) (x : Fin m → R) :
    MvPolynomial.eval₂ (algebraMap ℤ R) x
        (rothMvHasse (rothBoxIndex i) (rothMvOfCoeff c)) =
      rothHasseEval c (fun h ↦ i h) x := by
  classical
  rw [rothMvOfCoeff, rothMvHasse_finset_sum Finset.univ]
  rw [MvPolynomial.eval₂_sum]
  unfold rothHasseEval
  apply Finset.sum_congr rfl
  intro j _hj
  rw [rothMvHasse_monomial, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype]
  · change
      (algebraMap ℤ R) ((∏ h, (Nat.choose (j h) (i h) : ℤ)) * c j) *
          ∏ h, x h ^ ((j h : ℕ) - (i h : ℕ)) = _
    rw [map_mul, map_prod]
    rw [algebraMap_int_eq, Int.coe_castRingHom]
    dsimp only
    simp only [Int.cast_natCast]
    change
      (∏ h, (Nat.choose (j h) (i h) : R)) * (c j : R) *
          ∏ h, x h ^ ((j h : ℕ) - (i h : ℕ)) = _
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · intro h
    simp

private theorem rothMvHasse_eval_ofCoeff_index {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (i : RothMvIndex m) (x : Fin m → R) :
    MvPolynomial.eval₂ (algebraMap ℤ R) x (rothMvHasse i (rothMvOfCoeff c)) =
      rothHasseEval c (fun h ↦ i h) x := by
  classical
  rw [rothMvOfCoeff, rothMvHasse_finset_sum Finset.univ]
  rw [MvPolynomial.eval₂_sum]
  unfold rothHasseEval
  apply Finset.sum_congr rfl
  intro j _hj
  rw [rothMvHasse_monomial, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype]
  · change
      (algebraMap ℤ R) ((∏ h, (Nat.choose (j h) (i h) : ℤ)) * c j) *
          ∏ h, x h ^ ((j h : ℕ) - i h) = _
    rw [map_mul, map_prod]
    rw [algebraMap_int_eq, Int.coe_castRingHom]
    dsimp only
    simp only [Int.cast_natCast]
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · intro h
    simp

private theorem rothVanishesBelow_to_mv {m : ℕ} {r : Fin m → ℕ}
    {c : RothCoeff r} {x : Fin m → ℝ} {T : ℝ}
    (hvan : rothVanishesBelow c x T) :
    rothMvVanishesBelow
      (MvPolynomial.map (algebraMap ℤ ℝ) (rothMvOfCoeff c)) x r T := by
  intro i hi
  rw [rothTranslate_coeff_eq_eval_hasse, ← rothMvHasse_map,
    ← MvPolynomial.eval₂_eq_eval_map, rothMvHasse_eval_ofCoeff_index]
  exact hvan (fun h ↦ i h) (by simpa [rothWeight, rothMvWeight] using hi)

private theorem rothDegreeBoundOver_translate {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ} (hP : rothDegreeBoundOver P r)
    (x : Fin m → R) :
    rothDegreeBoundOver (rothTranslate m x P) r := by
  intro i hi h
  by_contra hri
  have hgt : r h < i h := Nat.lt_of_not_ge hri
  have hzero : rothMvHasse i P = 0 :=
    rothMvHasse_eq_zero_of_exponent_gt hP hgt
  have hcoeff := MvPolynomial.mem_support_iff.mp hi
  rw [rothTranslate_coeff_eq_eval_hasse, hzero, map_zero] at hcoeff
  exact hcoeff rfl

private theorem roth_support_card_le_box {m : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
    (hP : rothDegreeBoundOver P r) :
    P.support.card ≤ Fintype.card (RothBox r) := by
  classical
  let f : RothMvIndex m → RothBox r := fun i h ↦
    ⟨min (i h) (r h), Nat.lt_succ_iff.mpr (min_le_right _ _)⟩
  have hinj : Set.InjOn f (P.support : Set (RothMvIndex m)) := by
    intro i hi j hj hij
    ext h
    have hihr : i h ≤ r h := hP i hi h
    have hjhr : j h ≤ r h := hP j hj h
    have heq := congrArg (fun z : RothBox r ↦ (z h : ℕ)) hij
    simpa [f, min_eq_left hihr, min_eq_left hjhr] using heq
  calc
    P.support.card = (P.support.image f).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ Fintype.card (RothBox r) := by
      simpa using Finset.card_le_univ (P.support.image f)

private theorem roth_abs_eval₂_le_l1 {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (x : Fin m → ℝ) (r : Fin m → ℕ) (hP : rothDegreeBound P r) :
    |MvPolynomial.eval₂ (algebraMap ℤ ℝ) x P| ≤
      (rothMvL1 P : ℝ) * ∏ h, max 1 |x h| ^ r h := by
  classical
  rw [MvPolynomial.eval₂_eq']
  calc
    |∑ d ∈ P.support,
        (algebraMap ℤ ℝ) (P.coeff d) * ∏ h, x h ^ d h| ≤
        ∑ d ∈ P.support,
          |(algebraMap ℤ ℝ) (P.coeff d) * ∏ h, x h ^ d h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ P.support,
          ((P.coeff d).natAbs : ℝ) * ∏ h, max 1 |x h| ^ r h := by
      gcongr with d hd
      rw [abs_mul, Finset.abs_prod]
      have hcoeff : |(algebraMap ℤ ℝ) (P.coeff d)| = ((P.coeff d).natAbs : ℝ) := by
        rw [algebraMap_int_eq, Int.coe_castRingHom]
        norm_num
      rw [hcoeff]
      gcongr with h
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |x h|) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hP d hd h))
    _ = (rothMvL1 P : ℝ) * ∏ h, max 1 |x h| ^ r h := by
      rw [← Finset.sum_mul]
      unfold rothMvL1 rothFinsuppL1
      rw [← MvPolynomial.finsupp_support_eq_support]
      norm_cast

private theorem roth_abs_translate_hasse_coeff_le {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r) (i l : RothMvIndex m) :
    |(rothTranslate m x
        (rothMvHasse i (MvPolynomial.map (algebraMap ℤ ℝ) P))).coeff l| ≤
      ((4 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        ∏ h, max 1 |x h| ^ r h := by
  let Pi := rothMvHasse i P
  let Pil := rothMvHasse l Pi
  have hPiDeg : rothDegreeBound Pi r :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver P r from hP) i
  have hPilDeg : rothDegreeBound Pil r :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver Pi r from hPiDeg) l
  have hPiL1 : rothMvL1 Pi ≤ 2 ^ (∑ h, r h) * rothMvL1 P :=
    rothMvL1_hasse_le P i r hP
  have hPilL1 : rothMvL1 Pil ≤ 4 ^ (∑ h, r h) * rothMvL1 P := by
    calc
      rothMvL1 Pil ≤ 2 ^ (∑ h, r h) * rothMvL1 Pi :=
        rothMvL1_hasse_le Pi l r hPiDeg
      _ ≤ 2 ^ (∑ h, r h) * (2 ^ (∑ h, r h) * rothMvL1 P) := by
        gcongr
      _ = 4 ^ (∑ h, r h) * rothMvL1 P := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
  rw [rothTranslate_coeff_eq_eval_hasse]
  have hmap :
      rothMvHasse l
          (rothMvHasse i (MvPolynomial.map (algebraMap ℤ ℝ) P)) =
        MvPolynomial.map (algebraMap ℤ ℝ) Pil := by
    dsimp [Pil, Pi]
    rw [← rothMvHasse_map, ← rothMvHasse_map]
  rw [hmap, ← MvPolynomial.eval₂_eq_eval_map]
  calc
    |MvPolynomial.eval₂ (algebraMap ℤ ℝ) x Pil| ≤
        (rothMvL1 Pil : ℝ) * ∏ h, max 1 |x h| ^ r h :=
      roth_abs_eval₂_le_l1 Pil x r hPilDeg
    _ ≤ ((4 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        ∏ h, max 1 |x h| ^ r h := by
      gcongr

private theorem roth_taylor_hasse_upper_bound {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (x y : Fin m → ℝ) (r : Fin m → ℕ)
    (hr : ∀ h, 0 < r h) (hP : rothDegreeBound P r) (i : RothMvIndex m)
    (T a Q : ℝ)
    (hvan : rothMvVanishesBelow
      (MvPolynomial.map (algebraMap ℤ ℝ) P) x r T)
    (ha : 0 ≤ a) (hQ : 1 ≤ Q)
    (herr : ∀ l : RothMvIndex m,
      ∏ h, |y h - x h| ^ l h ≤
        Real.rpow Q (-a * rothMvWeight r l)) :
    |MvPolynomial.eval₂ (algebraMap ℤ ℝ) y (rothMvHasse i P)| ≤
      ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        (∏ h, max 1 |x h| ^ r h) *
          Real.rpow Q (-a * (T - rothMvWeight r i)) := by
  classical
  let PR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (algebraMap ℤ ℝ) P
  let Pi : MvPolynomial (Fin m) ℝ := rothMvHasse i PR
  let z : Fin m → ℝ := fun h ↦ y h - x h
  let R := rothTranslate m x Pi
  have hPiDeg : rothDegreeBoundOver Pi r := by
    dsimp [Pi, PR]
    apply rothDegreeBoundOver_hasse
    exact rothDegreeBoundOver_map _ (show rothDegreeBoundOver P r from hP)
  have hRDeg : rothDegreeBoundOver R r := rothDegreeBoundOver_translate hPiDeg x
  have hsucc : ∀ n : ℕ, 0 < n → n + 1 ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        by_cases hn0 : n = 0
        · subst n
          norm_num
        · calc
            n + 1 + 1 ≤ 2 * (n + 1) := by omega
            _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih (Nat.pos_of_ne_zero hn0))
            _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hbox : Fintype.card (RothBox r) ≤ 2 ^ (∑ h, r h) := by
    rw [roth_box_card]
    calc
      (∏ h, (r h + 1)) ≤ ∏ h, 2 ^ r h := by
        gcongr with h
        exact hsucc (r h) (hr h)
      _ = 2 ^ (∑ h, r h) := Finset.prod_pow_eq_pow_sum Finset.univ r 2
  have hcard : R.support.card ≤ 2 ^ (∑ h, r h) :=
    (roth_support_card_le_box hRDeg).trans hbox
  have hshift : MvPolynomial.eval z R = MvPolynomial.eval y Pi := by
    have ht := rothTranslate_eval x z Pi
    rw [show (fun h ↦ z h + x h) = y by funext h; simp [z]] at ht
    exact ht
  rw [MvPolynomial.eval₂_eq_eval_map, rothMvHasse_map]
  change |MvPolynomial.eval y Pi| ≤ _
  rw [← hshift, MvPolynomial.eval_eq']
  let C : ℝ := ((4 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
    ∏ h, max 1 |x h| ^ r h
  let E : ℝ := Real.rpow Q (-a * (T - rothMvWeight r i))
  have hterm : ∀ l ∈ R.support,
      |R.coeff l * ∏ h, z h ^ l h| ≤ C * E := by
    intro l hl
    have hcoeff : |R.coeff l| ≤ C := by
      dsimp [R, Pi, PR, C]
      exact roth_abs_translate_hasse_coeff_le P x r hP i l
    have hweight : T - rothMvWeight r i ≤ rothMvWeight r l := by
      have hv := rothMvVanishesBelow_hasse hvan i
      by_contra hn
      have hz := hv l (lt_of_not_ge hn)
      exact (MvPolynomial.mem_support_iff.mp hl) hz
    have hexp : -a * rothMvWeight r l ≤ -a * (T - rothMvWeight r i) := by
      nlinarith
    have hmonomial : |∏ h, z h ^ l h| ≤ E := by
      rw [Finset.abs_prod]
      simp only [abs_pow]
      exact (herr l).trans
        (Real.rpow_le_rpow_of_exponent_le hQ hexp)
    rw [abs_mul]
    exact mul_le_mul hcoeff hmonomial (abs_nonneg _) (by
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  calc
    |∑ l ∈ R.support, R.coeff l * ∏ h, z h ^ l h| ≤
        ∑ l ∈ R.support, |R.coeff l * ∏ h, z h ^ l h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ R.support, C * E := by
      gcongr with l hl
      exact hterm l hl
    _ = (R.support.card : ℝ) * (C * E) := by simp
    _ ≤ ((2 ^ (∑ h, r h) : ℕ) : ℝ) * (C * E) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard
      · dsimp [C, E]
        positivity
    _ = ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        (∏ h, max 1 |x h| ^ r h) *
          Real.rpow Q (-a * (T - rothMvWeight r i)) := by
      dsimp [C, E]
      push_cast
      have hpow : (2 : ℝ) ^ (∑ h, r h) * 4 ^ (∑ h, r h) =
          8 ^ (∑ h, r h) := by
        rw [← mul_pow]
        norm_num
      rw [← hpow]
      ring

private noncomputable def rothDenProduct {m : ℕ} (q : Fin m → ℚ)
    (r : Fin m → ℕ) : ℕ :=
  ∏ h, (q h).den ^ r h

private noncomputable def rothClearEval {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (q : Fin m → ℚ) (r : Fin m → ℕ) : ℤ :=
  ∑ d ∈ P.support, P.coeff d *
    ∏ h, (q h).num ^ d h * ((q h).den : ℤ) ^ (r h - d h)

private def rothRidoutExponent {m : ℕ} {ι : Type*} (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (k : RothMvIndex m) (l : ι) : ℕ :=
  ∑ h, (a h l * k h + b h l * (r h - k h))

private theorem roth_ridout_prime_product_eq {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (k : RothMvIndex m) :
    (∏ l ∈ S, p l ^ rothRidoutExponent r a b k l) =
      ∏ h, (∏ l ∈ S, p l ^ a h l) ^ k h *
        (∏ l ∈ S, p l ^ b h l) ^ (r h - k h) := by
  classical
  unfold rothRidoutExponent
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [pow_add, pow_mul]
  simp only [Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm]
  congr 1
  rw [Finset.prod_comm]

private theorem roth_ridout_pow_exponent_eq {m : ℕ} {ι : Type*}
    (p : ι → ℕ) (r : Fin m → ℕ) (a b : Fin m → ι → ℕ)
    (k : RothMvIndex m) (l : ι) :
    (p l : ℝ) ^ rothRidoutExponent r a b k l =
      ∏ h, ((p l : ℝ) ^ a h l) ^ k h *
        ((p l : ℝ) ^ b h l) ^ (r h - k h) := by
  unfold rothRidoutExponent
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro h _hh
  rw [pow_add, pow_mul, pow_mul]

private theorem roth_ridout_den_rpow_prod_le_pow {m : ℕ} {ι : Type*}
    (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (k : RothMvIndex m) (l : ι)
    (ha : ∀ h, Real.rpow ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h, Real.rpow ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l) :
    (∏ h, (Real.rpow ((q h).den : ℝ) (μ l)) ^ k h *
      (Real.rpow ((q h).den : ℝ) (ν l)) ^ (r h - k h)) ≤
        (p l : ℝ) ^ rothRidoutExponent r a b k l := by
  rw [roth_ridout_pow_exponent_eq]
  apply Finset.prod_le_prod
  · intro h _hh
    exact mul_nonneg
      (pow_nonneg (Real.rpow_nonneg (by positivity) _) _)
      (pow_nonneg (Real.rpow_nonneg (by positivity) _) _)
  · intro h _hh
    apply mul_le_mul
    · exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (ha h) _
    · exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (hb h) _
    · exact pow_nonneg (Real.rpow_nonneg (by positivity) _) _
    · exact pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _

private theorem roth_ridout_rpow_fraction_le_pow
    (Q x μ : ℝ) (r n : ℕ) (hQ : 0 < Q) (hx : 0 < x)
    (hr : 0 < r) (hμ : 0 ≤ μ) (hbase : Q ≤ x ^ r) :
    Real.rpow Q (μ * (n : ℝ) / r) ≤ (Real.rpow x μ) ^ n := by
  have hexp : 0 ≤ μ * (n : ℝ) / r := by positivity
  calc
    Real.rpow Q (μ * (n : ℝ) / r) ≤
        Real.rpow (x ^ r) (μ * (n : ℝ) / r) :=
      Real.rpow_le_rpow hQ.le hbase hexp
    _ = Real.rpow (Real.rpow x (r : ℝ)) (μ * (n : ℝ) / r) := by
      congr 1
      exact (Real.rpow_natCast x r).symm
    _ = Real.rpow x ((r : ℝ) * (μ * (n : ℝ) / r)) :=
      (Real.rpow_mul hx.le _ _).symm
    _ = Real.rpow x (μ * n) := by
      congr 1
      field_simp
    _ = Real.rpow (Real.rpow x μ) (n : ℝ) := Real.rpow_mul hx.le _ _
    _ = (Real.rpow x μ) ^ n := Real.rpow_natCast _ _

private theorem roth_ridout_weighted_sum_eq {m : ℕ} (r : Fin m → ℕ)
    (k : RothMvIndex m) (μ ν : ℝ) (hk : ∀ h, k h ≤ r h) :
    μ * rothMvWeight r k + ν * rothMvWeight r (rothRidoutComplement r k) =
      ∑ h, (μ * (k h : ℝ) / r h + ν * ((r h - k h : ℕ) : ℝ) / r h) := by
  unfold rothMvWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _hh
  rw [rothRidoutComplement_apply, Nat.cast_sub (hk h)]
  ring

private theorem roth_ridout_rpow_weight_le_den_prod {m : ℕ}
    (Q μ ν : ℝ) (q : Fin m → ℚ) (r : Fin m → ℕ) (k : RothMvIndex m)
    (hQ : 0 < Q) (hr : ∀ h, 0 < r h) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (hk : ∀ h, k h ≤ r h) :
    Real.rpow Q (μ * rothMvWeight r k +
      ν * rothMvWeight r (rothRidoutComplement r k)) ≤
        ∏ h, (Real.rpow ((q h).den : ℝ) μ) ^ k h *
          (Real.rpow ((q h).den : ℝ) ν) ^ (r h - k h) := by
  rw [roth_ridout_weighted_sum_eq r k μ ν hk]
  have hsum :
      Real.rpow Q (∑ h, (μ * (k h : ℝ) / r h +
        ν * ((r h - k h : ℕ) : ℝ) / r h)) =
        ∏ h, Real.rpow Q (μ * (k h : ℝ) / r h +
          ν * ((r h - k h : ℕ) : ℝ) / r h) := by
    simpa using Real.rpow_sum_of_pos hQ
      (fun h : Fin m ↦ μ * (k h : ℝ) / r h +
        ν * ((r h - k h : ℕ) : ℝ) / r h) Finset.univ
  rw [hsum]
  apply Finset.prod_le_prod
  · intro h _hh
    exact Real.rpow_nonneg hQ.le _
  · intro h _hh
    have hleft := roth_ridout_rpow_fraction_le_pow
      Q (q h).den μ (r h) (k h) hQ (by positivity) (hr h) hμ (hpower h)
    have hright := roth_ridout_rpow_fraction_le_pow
      Q (q h).den ν (r h) (r h - k h) hQ (by positivity) (hr h) hν (hpower h)
    calc
      Real.rpow Q (μ * (k h : ℝ) / r h +
          ν * ((r h - k h : ℕ) : ℝ) / r h) =
          Real.rpow Q (μ * (k h : ℝ) / r h) *
            Real.rpow Q (ν * ((r h - k h : ℕ) : ℝ) / r h) :=
        Real.rpow_add hQ _ _
      _ ≤ (Real.rpow ((q h).den : ℝ) μ) ^ k h *
          (Real.rpow ((q h).den : ℝ) ν) ^ (r h - k h) :=
        mul_le_mul hleft hright (Real.rpow_nonneg hQ.le _)
          (pow_nonneg (Real.rpow_nonneg (by positivity) _) _)

private theorem roth_ridout_support_pow_lower {m : ℕ} {ι : Type*}
    (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (c : RothCoeff r)
    (Q T θ : ℝ) (l : ι) (i k : RothMvIndex m)
    (hr : ∀ h, 0 < r h) (hQ : 1 < Q) (hθ : 0 ≤ θ)
    (hμ : 0 ≤ μ l) (hν : 0 ≤ ν l)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (ha : ∀ h, Real.rpow ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h, Real.rpow ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (hi : rothMvWeight r i ≤ θ)
    (hk : k ∈ (rothMvHasse i (rothMvOfCoeff c)).support) :
    Real.rpow Q ((μ l + ν l) * (T - θ)) ≤
      (p l : ℝ) ^ rothRidoutExponent r a b k l := by
  have hweights := roth_ridout_hasse_support_weights hr c T θ hbalanced i k hi hk
  have hkbound : ∀ h, k h ≤ r h :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver (rothMvOfCoeff c) r from
      rothMvOfCoeff_degreeBound c) i k hk
  have hcomp : T - θ ≤ rothMvWeight r (rothRidoutComplement r k) := by
    linarith [hweights.2]
  have hexp : (μ l + ν l) * (T - θ) ≤
      μ l * rothMvWeight r k +
        ν l * rothMvWeight r (rothRidoutComplement r k) := by
    nlinarith [mul_le_mul_of_nonneg_left hweights.1 hμ,
      mul_le_mul_of_nonneg_left hcomp hν]
  calc
    Real.rpow Q ((μ l + ν l) * (T - θ)) ≤
        Real.rpow Q (μ l * rothMvWeight r k +
          ν l * rothMvWeight r (rothRidoutComplement r k)) :=
      Real.rpow_le_rpow_of_exponent_le hQ.le hexp
    _ ≤ ∏ h, (Real.rpow ((q h).den : ℝ) (μ l)) ^ k h *
        (Real.rpow ((q h).den : ℝ) (ν l)) ^ (r h - k h) :=
      roth_ridout_rpow_weight_le_den_prod Q (μ l) (ν l) q r k
        (by linarith) hr hμ hν hpower hkbound
    _ ≤ (p l : ℝ) ^ rothRidoutExponent r a b k l :=
      roth_ridout_den_rpow_prod_le_pow p q r a b μ ν k l ha hb

private theorem roth_ridout_common_divisor_lower {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (c : RothCoeff r)
    (Q T θ : ℝ) (i : RothMvIndex m) (e : ι → ℕ)
    (hr : ∀ h, 0 < r h) (hQ : 1 < Q) (hθ : 0 ≤ θ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (ha : ∀ h l, l ∈ S →
      Real.rpow ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h l, l ∈ S →
      Real.rpow ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (hi : rothMvWeight r i ≤ θ)
    (hmin : ∀ l ∈ S, ∃ k ∈ (rothMvHasse i (rothMvOfCoeff c)).support,
      e l = rothRidoutExponent r a b k l) :
    Real.rpow Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ)) ≤
      ((∏ l ∈ S, p l ^ e l : ℕ) : ℝ) := by
  calc
    Real.rpow Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ)) =
        ∏ l ∈ S, Real.rpow Q ((μ l + ν l) * (T - θ)) := by
      rw [Finset.sum_mul]
      exact Real.rpow_sum_of_pos (by linarith) _ S
    _ ≤ ∏ l ∈ S, (p l : ℝ) ^ e l := by
      apply Finset.prod_le_prod
      · intro l _hl
        exact Real.rpow_nonneg (by linarith) _
      · intro l hl
        obtain ⟨k, hk, hek⟩ := hmin l hl
        rw [hek]
        exact roth_ridout_support_pow_lower p q r a b μ ν c Q T θ l i k
          hr hQ hθ (hμ l hl) (hν l hl) hpower
          (fun h ↦ ha h l hl) (fun h ↦ hb h l hl) hbalanced hi hk
    _ = ((∏ l ∈ S, p l ^ e l : ℕ) : ℝ) := by
      push_cast
      rfl

private theorem roth_ridout_prime_product_dvd_monomial {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (q : Fin m → ℚ)
    (hnum : ∀ h, ((∏ l ∈ S, p l ^ a h l : ℕ) : ℤ) ∣ (q h).num)
    (hden : ∀ h, (∏ l ∈ S, p l ^ b h l) ∣ (q h).den)
    (k : RothMvIndex m) :
    ((∏ l ∈ S, p l ^ rothRidoutExponent r a b k l : ℕ) : ℤ) ∣
      ∏ h, (q h).num ^ k h * ((q h).den : ℤ) ^ (r h - k h) := by
  rw [roth_ridout_prime_product_eq]
  push_cast
  apply Finset.prod_dvd_prod_of_dvd
  intro h _hh
  apply mul_dvd_mul
  · have hnumh := hnum h
    push_cast at hnumh
    exact pow_dvd_pow_of_dvd hnumh _
  · apply pow_dvd_pow_of_dvd
    have hdenh := hden h
    exact_mod_cast hdenh

private theorem roth_ridout_exists_common_divisor {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (P : MvPolynomial (Fin m) ℤ)
    (q : Fin m → ℚ) (r : Fin m → ℕ) (a b : Fin m → ι → ℕ)
    (hsupp : P.support.Nonempty)
    (hnum : ∀ h, ((∏ l ∈ S, p l ^ a h l : ℕ) : ℤ) ∣ (q h).num)
    (hden : ∀ h, (∏ l ∈ S, p l ^ b h l) ∣ (q h).den) :
    ∃ e : ι → ℕ,
      (∀ l ∈ S, ∃ k ∈ P.support, e l = rothRidoutExponent r a b k l) ∧
      (∀ l ∈ S, ∀ k ∈ P.support, e l ≤ rothRidoutExponent r a b k l) ∧
      ((∏ l ∈ S, p l ^ e l : ℕ) : ℤ) ∣ rothClearEval P q r := by
  classical
  let e : ι → ℕ := fun l ↦
    P.support.inf' hsupp fun k ↦ rothRidoutExponent r a b k l
  have hmin : ∀ l ∈ S, ∃ k ∈ P.support,
      e l = rothRidoutExponent r a b k l := by
    intro l _hl
    obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image P.support
      (fun j ↦ rothRidoutExponent r a b j l) hsupp
    refine ⟨k, hk, le_antisymm ?_ ?_⟩
    · dsimp [e]
      exact Finset.inf'_le _ hk
    · dsimp [e]
      exact Finset.le_inf' hsupp _ fun j hj ↦ hkmin j hj
  have hle : ∀ l ∈ S, ∀ k ∈ P.support,
      e l ≤ rothRidoutExponent r a b k l := by
    intro l _hl k hk
    dsimp [e]
    exact Finset.inf'_le _ hk
  refine ⟨e, hmin, hle, ?_⟩
  unfold rothClearEval
  apply Finset.dvd_sum
  intro k hk
  have hsmallNat :
      (∏ l ∈ S, p l ^ e l) ∣
        ∏ l ∈ S, p l ^ rothRidoutExponent r a b k l := by
    apply Finset.prod_dvd_prod_of_dvd
    intro l hl
    exact pow_dvd_pow (p l) (hle l hl k hk)
  have hsmallInt :
      ((∏ l ∈ S, p l ^ e l : ℕ) : ℤ) ∣
        ((∏ l ∈ S, p l ^ rothRidoutExponent r a b k l : ℕ) : ℤ) := by
    exact_mod_cast hsmallNat
  exact (hsmallInt.trans
    (roth_ridout_prime_product_dvd_monomial S p r a b q hnum hden k)).mul_left _

private theorem roth_ridout_exists_hasse_clear_divisor {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (c : RothCoeff r)
    (Q T θ : ℝ) (i : RothMvIndex m)
    (hr : ∀ h, 0 < r h) (hQ : 1 < Q) (hθ : 0 ≤ θ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (hnum : ∀ h, ((∏ l ∈ S, p l ^ a h l : ℕ) : ℤ) ∣ (q h).num)
    (hden : ∀ h, (∏ l ∈ S, p l ^ b h l) ∣ (q h).den)
    (ha : ∀ h l, l ∈ S →
      Real.rpow ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h l, l ∈ S →
      Real.rpow ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (hi : rothMvWeight r i ≤ θ) :
    ∃ G : ℕ,
      Real.rpow Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ)) ≤ G ∧
      (G : ℤ) ∣ rothClearEval (rothMvHasse i (rothMvOfCoeff c)) q r := by
  let Pi := rothMvHasse i (rothMvOfCoeff c)
  by_cases hsupp : Pi.support.Nonempty
  · obtain ⟨e, hmin, _hle, hdvd⟩ :=
      roth_ridout_exists_common_divisor S p Pi q r a b hsupp hnum hden
    let G := ∏ l ∈ S, p l ^ e l
    refine ⟨G, ?_, ?_⟩
    · exact roth_ridout_common_divisor_lower S p q r a b μ ν c Q T θ i e
        hr hQ hθ hμ hν hpower ha hb hbalanced hi hmin
    · exact hdvd
  · let G := ⌈Real.rpow Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ))⌉₊
    refine ⟨G, Nat.le_ceil _, ?_⟩
    have hsupport : Pi.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsupp
    rw [show rothClearEval Pi q r = 0 by simp [rothClearEval, hsupport]]
    exact dvd_zero _

private theorem roth_denProduct_mul_eval₂ {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r) :
    (rothDenProduct q r : ℚ) *
        MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P =
      (rothClearEval P q r : ℚ) := by
  classical
  unfold rothDenProduct rothClearEval
  rw [MvPolynomial.eval₂_eq']
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hcoord : ∀ h,
      ((q h).den : ℚ) ^ r h * q h ^ d h =
        ((((q h).num ^ d h * ((q h).den : ℤ) ^ (r h - d h)) : ℤ) : ℚ) := by
    intro h
    rw [show ((((q h).num ^ d h * ((q h).den : ℤ) ^ (r h - d h)) : ℤ) : ℚ) =
      ((q h).num : ℚ) ^ d h * ((q h).den : ℚ) ^ (r h - d h) by
        push_cast
        rfl]
    calc
      ((q h).den : ℚ) ^ r h * q h ^ d h =
          ((q h).den : ℚ) ^ r h *
            (((q h).num : ℚ) / (q h).den) ^ d h := by
        rw [(q h).num_div_den]
      _ = ((q h).num : ℚ) ^ d h *
          ((q h).den : ℚ) ^ (r h - d h) := by
        rw [div_pow]
        have hden : ((q h).den : ℚ) ≠ 0 := by
          exact_mod_cast (q h).den_nz
        field_simp
        have hp : ((q h).den : ℚ) ^ r h =
            ((q h).den : ℚ) ^ d h *
              ((q h).den : ℚ) ^ (r h - d h) := by
          rw [← pow_add, Nat.add_sub_of_le (hP d hd h)]
        rw [hp]
        ring
  rw [show (∏ h, ((q h).den : ℚ) ^ r h) *
      ((algebraMap ℤ ℚ) (P.coeff d) * ∏ h, q h ^ d h) =
      ((P.coeff d : ℤ) : ℚ) *
        ((∏ h, ((q h).den : ℚ) ^ r h) * ∏ h, q h ^ d h) by
      rw [algebraMap_int_eq, Int.coe_castRingHom]
      dsimp only
      ring]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro h _hh
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hcoord h

private theorem roth_eval₂_rat_cast {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (q : Fin m → ℚ) :
    ((MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P : ℚ) : ℝ) =
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P := by
  change (algebraMap ℚ ℝ) (MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 2

private theorem roth_ridout_eval₂_rational_lower_bound {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r)
    (hne : MvPolynomial.eval₂ (algebraMap ℤ ℝ)
      (fun h ↦ (q h : ℝ)) P ≠ 0)
    (G : ℕ) (hG : (G : ℤ) ∣ rothClearEval P q r) :
    (G : ℝ) / (rothDenProduct q r : ℝ) ≤
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P| := by
  let v : ℚ := MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P
  let D := rothDenProduct q r
  let z := rothClearEval P q r
  have hDpos : 0 < D := by
    dsimp [D, rothDenProduct]
    exact Finset.prod_pos fun h _hh ↦ pow_pos (q h).pos _
  have hvCast : (v : ℝ) = MvPolynomial.eval₂ (algebraMap ℤ ℝ)
      (fun h ↦ (q h : ℝ)) P := roth_eval₂_rat_cast P q
  have hv : v ≠ 0 := by
    intro hz
    apply hne
    rw [← hvCast, hz]
    norm_num
  have heqQ : (D : ℚ) * v = (z : ℚ) := roth_denProduct_mul_eval₂ P q r hP
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at heqQ
    exact hv ((mul_eq_zero.mp heqQ).resolve_left (by
      exact_mod_cast (ne_of_gt hDpos)))
  have hGnat : G ≤ z.natAbs := by
    simpa [z] using Int.natAbs_le_of_dvd_ne_zero hG hz
  have hGabs : (G : ℝ) ≤ |(z : ℝ)| := by
    rw [show |(z : ℝ)| = (z.natAbs : ℝ) by
      rw [← Int.cast_abs]
      norm_num]
    exact_mod_cast hGnat
  have heqR : (D : ℝ) *
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P =
        (z : ℝ) := by
    rw [← hvCast]
    exact_mod_cast heqQ
  have hmul : (G : ℝ) ≤ (D : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P| := by
    calc
      (G : ℝ) ≤ |(z : ℝ)| := hGabs
      _ = |(D : ℝ) * MvPolynomial.eval₂ (algebraMap ℤ ℝ)
          (fun h ↦ (q h : ℝ)) P| := congrArg abs heqR.symm
      _ = (D : ℝ) * |MvPolynomial.eval₂ (algebraMap ℤ ℝ)
          (fun h ↦ (q h : ℝ)) P| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hDpos)]
  rw [div_le_iff₀ (by exact_mod_cast hDpos), mul_comm]
  exact hmul

private theorem roth_ridout_hasse_eq_zero_at_rational_of_taylor_bound {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) (q : Fin m → ℚ)
    (r : Fin m → ℕ) (hr : ∀ h, 0 < r h) (hP : rothDegreeBound P r)
    (T a Q θ s : ℝ)
    (hvan : rothMvVanishesBelow
      (MvPolynomial.map (algebraMap ℤ ℝ) P) x r T)
    (ha : 0 ≤ a) (hQ : 1 < Q)
    (herr : ∀ l : RothMvIndex m,
      ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        Real.rpow Q (-a * rothMvWeight r l))
    (hdiv : ∀ i : RothMvIndex m, rothMvWeight r i ≤ θ →
      ∃ G : ℕ, Real.rpow Q s ≤ G ∧
        (G : ℤ) ∣ rothClearEval (rothMvHasse i P) q r)
    (hmaster : (rothDenProduct q r : ℝ) *
        (((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
          ∏ h, max 1 |x h| ^ r h) <
      Real.rpow Q (s + a * (T - θ))) :
    ∀ i : RothMvIndex m, rothMvWeight r i ≤ θ →
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ))
        (rothMvHasse i P) = 0 := by
  intro i hi
  by_contra hne
  let Pi := rothMvHasse i P
  let K : ℝ := ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
    ∏ h, max 1 |x h| ^ r h
  let b := a * (T - rothMvWeight r i)
  have hPiDeg : rothDegreeBound Pi r :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver P r from hP) i
  obtain ⟨G, hGs, hGdvd⟩ := hdiv i hi
  have hlower := roth_ridout_eval₂_rational_lower_bound
    Pi q r hPiDeg hne G hGdvd
  have hupper := roth_taylor_hasse_upper_bound P x (fun h ↦ (q h : ℝ)) r hr hP i
    T a Q hvan ha hQ.le herr
  have hDpos : (0 : ℝ) < rothDenProduct q r := by
    exact_mod_cast (show 0 < rothDenProduct q r by
      unfold rothDenProduct
      exact Finset.prod_pos fun h _hh ↦ pow_pos (q h).pos _)
  have hGmul : (G : ℝ) ≤ (rothDenProduct q r : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| := by
    calc
      (G : ℝ) = (rothDenProduct q r : ℝ) *
          ((G : ℝ) / rothDenProduct q r) := by field_simp
      _ ≤ (rothDenProduct q r : ℝ) *
          |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| :=
        mul_le_mul_of_nonneg_left hlower hDpos.le
  have hbase : Real.rpow Q s ≤ (rothDenProduct q r : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| :=
    hGs.trans hGmul
  have hb : s + a * (T - θ) ≤ s + b := by
    dsimp [b]
    nlinarith
  have hQpos : 0 < Q := lt_trans (by norm_num) hQ
  have hKb : (rothDenProduct q r : ℝ) * K < Real.rpow Q (s + b) :=
    hmaster.trans_le (Real.rpow_le_rpow_of_exponent_le hQ.le hb)
  have hinv : Real.rpow Q (s + b) * Real.rpow Q (-b) = Real.rpow Q s := by
    calc
      Real.rpow Q (s + b) * Real.rpow Q (-b) =
          Real.rpow Q ((s + b) + -b) :=
        (Real.rpow_add hQpos (s + b) (-b)).symm
      _ = Real.rpow Q s := by ring_nf
  have hsmall : (rothDenProduct q r : ℝ) *
      (K * Real.rpow Q (-b)) < Real.rpow Q s := by
    calc
      (rothDenProduct q r : ℝ) * (K * Real.rpow Q (-b)) =
          ((rothDenProduct q r : ℝ) * K) * Real.rpow Q (-b) := by ring
      _ < Real.rpow Q (s + b) * Real.rpow Q (-b) := by
        gcongr
        exact Real.rpow_pos_of_pos hQpos _
      _ = Real.rpow Q s := hinv
  have hle : (rothDenProduct q r : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| ≤
        (rothDenProduct q r : ℝ) * (K * Real.rpow Q (-b)) := by
    gcongr
    simpa [Pi, K, b, mul_assoc] using hupper
  exact (not_lt_of_ge (hbase.trans hle)) hsmall

private theorem roth_scaled_approximation_bound {x : ℝ} (q : ℚ) (r : ℕ)
    (hr : 0 < r) (a Q : ℝ) (ha : 0 ≤ a) (hQ : 0 < Q)
    (hpower : Q ≤ ((q.den : ℝ) ^ r))
    (happrox : |x - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) a) :
    |(q : ℝ) - x| ≤ Real.rpow Q (-a / r) := by
  have hden : (0 : ℝ) ≤ q.den := by positivity
  have happ : |(q : ℝ) - x| ≤ Real.rpow (q.den : ℝ) (-a) := by
    rw [abs_sub_comm]
    refine happrox.le.trans_eq ?_
    calc
      1 / Real.rpow (q.den : ℝ) a = (Real.rpow (q.den : ℝ) a)⁻¹ := by
        rw [one_div]
      _ = Real.rpow (q.den : ℝ) (-a) := (Real.rpow_neg hden a).symm
  have hid : Real.rpow (q.den : ℝ) (-a) =
      Real.rpow ((q.den : ℝ) ^ r) (-a / (r : ℝ)) := by
    calc
      Real.rpow (q.den : ℝ) (-a) =
          Real.rpow (q.den : ℝ) ((r : ℝ) * (-a / r)) := by
        congr 1
        field_simp
      _ = Real.rpow (Real.rpow (q.den : ℝ) (r : ℝ)) (-a / r) :=
        Real.rpow_mul hden _ _
      _ = Real.rpow ((q.den : ℝ) ^ r) (-a / r) := by
        congr 1
        exact Real.rpow_natCast _ _
  rw [hid] at happ
  exact happ.trans (Real.rpow_le_rpow_of_nonpos hQ hpower
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _)))

private theorem roth_product_approximation_bound {m : ℕ}
    (x : Fin m → ℝ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (Q a : ℝ) (hQ : 0 < Q)
    (hcoord : ∀ h, |(q h : ℝ) - x h| ≤ Real.rpow Q (-a / r h)) :
    ∀ l : RothMvIndex m,
      ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        Real.rpow Q (-a * rothMvWeight r l) := by
  intro l
  calc
    ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        ∏ h, (Real.rpow Q (-a / r h)) ^ l h := by
      gcongr with h
      exact hcoord h
    _ = ∏ h, Real.rpow Q ((-a / r h) * (l h : ℝ)) := by
      apply Finset.prod_congr rfl
      intro h _hh
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hQ.le _ _).symm
    _ = Real.rpow Q (∑ h, (-a / r h) * (l h : ℝ)) :=
      (Real.rpow_sum_of_pos hQ _ _).symm
    _ = Real.rpow Q (-a * rothMvWeight r l) := by
      congr 1
      unfold rothMvWeight
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      ring

private theorem roth_product_approximation_bound_of_den_power {m : ℕ}
    (x : Fin m → ℝ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (hr : ∀ h, 0 < r h) (a Q : ℝ) (ha : 0 ≤ a) (hQ : 0 < Q)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (happrox : ∀ h,
      |x h - (q h : ℝ)| < 1 / Real.rpow ((q h).den : ℝ) a) :
    ∀ l : RothMvIndex m,
      ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        Real.rpow Q (-a * rothMvWeight r l) := by
  apply roth_product_approximation_bound x q r Q a hQ
  intro h
  exact roth_scaled_approximation_bound (q h) (r h) (hr h) a Q ha hQ
    (hpower h) (happrox h)

private theorem roth_finite_rat_of_abs_le_of_den_le (B : ℝ) (N : ℕ) :
    Set.Finite {q : ℚ | |(q : ℝ)| ≤ B ∧ q.den ≤ N} := by
  let K : ℤ := ⌈B * N⌉
  let f : ℚ → ℤ × ℕ := fun q ↦ (q.num, q.den)
  apply Set.Finite.of_finite_image (f := f)
  · refine ((Set.finite_Icc (-K) K).prod (Set.finite_Icc 0 N)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have hden0 : (0 : ℝ) ≤ q.den := by positivity
    have hB : 0 ≤ B := (abs_nonneg (q : ℝ)).trans hq.1
    have hnum : |(q.num : ℝ)| ≤ B * N := by
      calc
        |(q.num : ℝ)| = |(q : ℝ)| * q.den := by
          rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
          field_simp
        _ ≤ B * N := mul_le_mul hq.1 (by exact_mod_cast hq.2) hden0 hB
    have hnumKReal : |(q.num : ℝ)| ≤ (K : ℝ) :=
      hnum.trans (Int.le_ceil (B * N))
    have hnumK : |q.num| ≤ K := by exact_mod_cast hnumKReal
    change (-K ≤ q.num ∧ q.num ≤ K) ∧ 0 ≤ q.den ∧ q.den ≤ N
    exact ⟨abs_le.mp hnumK, Nat.zero_le _, hq.2⟩
  · intro a _ b _ hab
    change (a.num, a.den) = (b.num, b.den) at hab
    exact Rat.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)

private theorem roth_abs_rat_le_of_approx {α p : ℝ} (hp : 0 < p) (q : ℚ)
    (hq : |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p) :
    |(q : ℝ)| ≤ |α| + 1 := by
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hrpow : 1 ≤ Real.rpow (q.den : ℝ) p := Real.one_le_rpow hden hp.le
  have hrpow0 : 0 < Real.rpow (q.den : ℝ) p := Real.rpow_pos_of_pos (by positivity) _
  have hdist : |α - (q : ℝ)| < 1 := hq.trans_le ((div_le_one₀ hrpow0).2 hrpow)
  calc
    |(q : ℝ)| = |((q : ℝ) - α) + α| := by ring_nf
    _ ≤ |(q : ℝ) - α| + |α| := abs_add_le _ _
    _ ≤ 1 + |α| := by
      rw [abs_sub_comm]
      exact add_le_add hdist.le le_rfl
    _ = |α| + 1 := by ring

private theorem roth_finite_approximants_of_den_le (α p : ℝ) (hp : 0 < p) (N : ℕ) :
    Set.Finite {q : ℚ |
      |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p ∧ q.den ≤ N} := by
  refine (roth_finite_rat_of_abs_le_of_den_le (|α| + 1) N).subset ?_
  rintro q ⟨hq, hden⟩
  exact ⟨roth_abs_rat_le_of_approx hp q hq, hden⟩

private theorem roth_exists_approx_den_gt {α p : ℝ} (hp : 0 < p)
    (hinf : Set.Infinite {q : ℚ |
      |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p}) (N : ℕ) :
    ∃ q : ℚ, |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p ∧ N < q.den := by
  by_contra! hbounded
  apply hinf
  refine (roth_finite_approximants_of_den_le α p hp N).subset ?_
  intro q hq
  exact ⟨hq, hbounded q hq⟩

private theorem roth_ridout_exists_approx_den_gt {α p : ℝ} (hp : 0 < p)
    (A : Set ℚ)
    (hA : A ⊆ {q : ℚ | |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p})
    (hinf : A.Infinite) (N : ℕ) :
    ∃ q ∈ A, N < q.den := by
  by_contra! hbounded
  apply hinf
  refine (roth_finite_approximants_of_den_le α p hp N).subset ?_
  intro q hq
  exact ⟨hA hq, hbounded q hq⟩

private theorem roth_liouvilleWith_of_infinite {α p : ℝ} (hα : Irrational α) (hp : 0 < p)
    (hinf : Set.Infinite {q : ℚ |
      |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p}) :
    LiouvilleWith p α := by
  refine ⟨1, Filter.frequently_atTop.2 fun N ↦ ?_⟩
  obtain ⟨q, hq, hN⟩ := roth_exists_approx_den_gt hp hinf N
  refine ⟨q.den, hN.le, q.num, ?_, ?_⟩
  · simpa only [Rat.cast_def] using hα.ne_rat q
  · change |α - (q.num : ℝ) / q.den| < 1 / Real.rpow (q.den : ℝ) p
    simpa only [Rat.cast_def] using hq

private theorem roth_finite_of_not_liouvilleWith {α p : ℝ} (hα : Irrational α)
    (hp : 0 < p) (hnot : ¬LiouvilleWith p α) :
    Set.Finite {q : ℚ |
      |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p} := by
  by_contra hinf
  exact hnot (roth_liouvilleWith_of_infinite hα hp hinf)

private theorem roth_den_pow_le_natAbs_leadingCoeff_of_pow_dvd
    (P : ℤ[X]) (q : ℚ) (k : ℕ) (hP : P ≠ 0)
    (hdiv : (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num) ^ k ∣ P) :
    q.den ^ k ≤ P.leadingCoeff.natAbs := by
  let L : ℤ[X] := Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num
  have hL : L.leadingCoeff = (q.den : ℤ) := by
    dsimp [L]
    rw [Polynomial.leadingCoeff_sub_of_degree_lt]
    · exact Polynomial.leadingCoeff_C_mul_X _
    · rw [Polynomial.degree_C_mul_X (by exact_mod_cast q.pos.ne')]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have hdvdZ : ((q.den ^ k : ℕ) : ℤ) ∣ P.leadingCoeff := by
    obtain ⟨Q, hQ⟩ := hdiv
    rw [hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hL]
    norm_cast
    exact dvd_mul_right _ _
  refine Nat.le_of_dvd
    (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)) ?_
  simpa using (Int.natAbs_dvd_natAbs.mpr hdvdZ)

private theorem roth_rat_linear_isPrimitive (q : ℚ) :
    (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro a ha
  have hall := (Polynomial.C_dvd_iff_dvd_coeff a _).mp ha
  have hanum : a ∣ q.num := by
    have h := hall 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have haden : a ∣ (q.den : ℤ) := by
    have h := hall 1
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have hanum' : a.natAbs ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr hanum
  have haden' : a.natAbs ∣ q.den := by
    simpa using (Int.natAbs_dvd_natAbs.mpr haden)
  apply Int.isUnit_iff_natAbs_eq.mpr
  exact Nat.dvd_one.mp
    ((Nat.dvd_gcd hanum' haden').trans (by rw [q.reduced.gcd_eq_one]))

private theorem roth_isPrimitive_pow (P : ℤ[X]) (hP : P.IsPrimitive) (k : ℕ) :
    (P ^ k).IsPrimitive := by
  induction k with
  | zero =>
      rw [pow_zero]
      exact Polynomial.isPrimitive_one
  | succ k ih =>
      rw [pow_succ]
      exact ih.mul hP

private theorem roth_rat_linear_pow_dvd_of_map_dvd (P : ℤ[X]) (q : ℚ) (k : ℕ)
    (hdiv : (Polynomial.X - Polynomial.C q) ^ k ∣
      P.map (Int.castRingHom ℚ)) :
    (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num) ^ k ∣ P := by
  let L : ℤ[X] := Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num
  let A : ℚ[X] := Polynomial.X - Polynomial.C q
  have hmapL : L.map (Int.castRingHom ℚ) = Polynomial.C (q.den : ℚ) * A := by
    dsimp [L, A]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C, mul_sub, ← Polynomial.C_mul, Rat.den_mul_eq_num]
    rfl
  have hunit : IsUnit (Polynomial.C (q.den : ℚ)) :=
    Polynomial.isUnit_C.mpr
      (show IsUnit (q.den : ℚ) from (by exact_mod_cast q.pos.ne' : (q.den : ℚ) ≠ 0).isUnit)
  have hassoc : Associated ((L ^ k).map (Int.castRingHom ℚ)) (A ^ k) := by
    rw [Polynomial.map_pow, hmapL, mul_pow]
    exact associated_unit_mul_left _ _ (hunit.pow k)
  apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
    (L ^ k) P (roth_isPrimitive_pow L (roth_rat_linear_isPrimitive q) k)).mpr
  rwa [Associated.dvd_iff_dvd_left hassoc]

private theorem roth_X_sub_C_pow_dvd_of_hasse_eval_eq_zero (P : ℚ[X]) (q : ℚ) (k : ℕ)
    (hzero : ∀ n < k, (Polynomial.hasseDeriv n P).eval q = 0) :
    (Polynomial.X - Polynomial.C q) ^ k ∣ P := by
  rw [Polynomial.X_sub_C_pow_dvd_iff, ← Polynomial.taylor_apply,
    Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [Polynomial.taylor_coeff]
  exact hzero n hn

private theorem roth_univariate_index_le (P : ℤ[X]) (q : ℚ) (k r : ℕ) (δ : ℝ)
    (hP : P ≠ 0) (hq : 2 ≤ q.den) (hr : 0 < r)
    (hdiv : (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num) ^ k ∣ P)
    (hheight : (P.leadingCoeff.natAbs : ℝ) ≤
      Real.rpow (q.den : ℝ) (δ * r)) :
    (k : ℝ) / r ≤ δ := by
  have hpowNat := roth_den_pow_le_natAbs_leadingCoeff_of_pow_dvd P q k hP hdiv
  have hpow : Real.rpow (q.den : ℝ) k ≤ Real.rpow (q.den : ℝ) (δ * r) := by
    calc
      Real.rpow (q.den : ℝ) k = ((q.den ^ k : ℕ) : ℝ) := by
        rw [Real.rpow_eq_pow, Real.rpow_natCast]
        norm_cast
      _ ≤ (P.leadingCoeff.natAbs : ℝ) := by exact_mod_cast hpowNat
      _ ≤ Real.rpow (q.den : ℝ) (δ * r) := hheight
  have hk : (k : ℝ) ≤ δ * r :=
    (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast hq)).le_iff_le.mp hpow
  exact (div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2 (by simpa [mul_comm] using hk)

private theorem roth_triangular_sum_lower {θ δ : ℝ} {r k : ℕ}
    (hθ : 0 < θ) (hθone : θ ≤ 1) (hδ : δ ≤ θ / 4)
    (hr : 0 < r) (hrlarge : 16 ≤ θ * r)
    (hk : 0 < k) (hkr : k ≤ r + 1) :
    θ ^ 2 / 64 ≤
      (∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r)) / k := by
  let N : ℕ := ⌊θ * r / 8⌋₊
  have hxnonneg : 0 ≤ θ * (r : ℝ) / 8 := by positivity
  have hxlarge : 2 ≤ θ * (r : ℝ) / 8 := by linarith
  have hNle : (N : ℝ) ≤ θ * r / 8 := by
    exact Nat.floor_le hxnonneg
  have hxlt : θ * r / 8 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNlower : θ * (r : ℝ) / 16 ≤ N := by linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNlower
    exact_mod_cast this
  have hterm : ∀ t : Fin k, t.val < N →
      θ / 2 ≤ max 0 (θ - δ - (t : ℝ) / r) := by
    intro t ht
    have htN : (t.val : ℝ) < N := by exact_mod_cast ht
    have htx : (t.val : ℝ) < θ * r / 8 := htN.trans_le hNle
    have htdiv : (t.val : ℝ) / r < θ / 8 := by
      apply (div_lt_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2
      nlinarith
    exact (by linarith : θ / 2 ≤ θ - δ - (t : ℝ) / r).trans
      (le_max_right _ _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply (le_div_iff₀ hkR).2
  by_cases hkN : k ≤ N
  · have hsum : (k : ℝ) * (θ / 2) ≤
        ∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r) := by
      calc
        (k : ℝ) * (θ / 2) = ∑ _t : Fin k, θ / 2 := by simp
        _ ≤ ∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r) := by
          gcongr with t
          exact hterm t (lt_of_lt_of_le t.isLt hkN)
    calc
      θ ^ 2 / 64 * k ≤ (k : ℝ) * (θ / 2) := by
        have : θ ^ 2 / 64 ≤ θ / 2 := by nlinarith [sq_nonneg θ]
        nlinarith
      _ ≤ _ := hsum
  · have hNk : N ≤ k := (Nat.le_of_lt (lt_of_not_ge hkN))
    let S : Finset (Fin k) := Finset.univ.filter fun t ↦ t.val < N
    have hcardS : S.card = N := by
      rw [← Fintype.card_coe]
      let e : S ≃ Fin N :=
        { toFun := fun t ↦ ⟨t.val.val, by
              have := t.property
              change t.val ∈ Finset.univ.filter (fun u : Fin k ↦ u.val < N) at this
              exact (Finset.mem_filter.mp this).2⟩
          invFun := fun t ↦ ⟨⟨t.val, t.isLt.trans_le hNk⟩, by
              simp [S]⟩
          left_inv := by intro t; ext; rfl
          right_inv := by intro t; ext; rfl }
      exact (Fintype.card_congr e).trans (Fintype.card_fin N)
    have hsumS : (N : ℝ) * (θ / 2) ≤
        ∑ t ∈ S, max 0 (θ - δ - (t : ℝ) / r) := by
      calc
        (N : ℝ) * (θ / 2) = ∑ _t ∈ S, θ / 2 := by simp [hcardS]
        _ ≤ ∑ t ∈ S, max 0 (θ - δ - (t : ℝ) / r) := by
          gcongr with t ht
          exact hterm t (by simpa [S] using ht)
    have hsumAll : (N : ℝ) * (θ / 2) ≤
        ∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r) := by
      exact hsumS.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ ↦ le_max_left _ _))
    have hkrR : (k : ℝ) ≤ 2 * r := by
      exact_mod_cast (hkr.trans (by omega : r + 1 ≤ 2 * r))
    calc
      θ ^ 2 / 64 * k ≤ θ ^ 2 * r / 32 := by
        nlinarith [sq_nonneg θ]
      _ ≤ (N : ℝ) * (θ / 2) := by
        nlinarith
      _ ≤ _ := hsumAll

private noncomputable def rothIntPolynomial (α : ℝ) : ℤ[X] :=
  IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ α)

private theorem rothIntPolynomial_ne_zero {α : ℝ} (hα : IsAlgebraic ℚ α) :
    rothIntPolynomial α ≠ 0 := by
  obtain ⟨b, hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec ℤ⁰ (minpoly ℚ α)
  intro hf
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbQ : algebraMap ℤ ℚ b ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hsmul : b • minpoly ℚ α ≠ 0 := by
    rw [Algebra.smul_def]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hbQ) (minpoly.ne_zero hα.isIntegral)
  apply hsmul
  change IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ α) = 0 at hf
  rw [← hspec, hf, Polynomial.map_zero]

private theorem rothIntPolynomial_isRoot (α : ℝ) :
    Polynomial.eval α ((rothIntPolynomial α).map (algebraMap ℤ ℝ)) = 0 := by
  obtain ⟨b, _hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec ℤ⁰ (minpoly ℚ α)
  change Polynomial.eval α
    ((IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ α)).map
      (algebraMap ℤ ℝ)) = 0
  have hmap : algebraMap ℤ ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) := by
    ext
    simp
  have hmapsmul :
      Polynomial.map (algebraMap ℚ ℝ) (b • minpoly ℚ α) =
        b • Polynomial.map (algebraMap ℚ ℝ) (minpoly ℚ α) :=
    map_zsmul (Polynomial.mapRingHom (algebraMap ℚ ℝ)) b (minpoly ℚ α)
  have hroot : Polynomial.eval₂ (algebraMap ℚ ℝ) α (minpoly ℚ α) = 0 := by
    rw [← Polynomial.aeval_def]
    exact minpoly.aeval ℚ α
  rw [hmap, ← Polynomial.map_map, hspec, hmapsmul, Polynomial.eval_smul]
  simp [Polynomial.eval_map, hroot]

private theorem rothIntPolynomial_natDegree_pos {α : ℝ} (hα : IsAlgebraic ℚ α) :
    0 < (rothIntPolynomial α).natDegree := by
  let f := rothIntPolynomial α
  have hf : f ≠ 0 := rothIntPolynomial_ne_zero hα
  by_contra hnot
  have hd : f.natDegree = 0 := Nat.eq_zero_of_not_pos hnot
  have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hr := rothIntPolynomial_isRoot α
  change Polynomial.eval α (f.map (algebraMap ℤ ℝ)) = 0 at hr
  rw [hfC, Polynomial.map_C, Polynomial.eval_C] at hr
  have hc : f.coeff 0 = 0 := Int.cast_eq_zero.mp hr
  apply hf
  rw [hfC, hc, Polynomial.C_0]

private noncomputable def rothIntegralPolynomial (α : ℝ) : ℤ[X] :=
  (rothIntPolynomial α).integralNormalization

private theorem rothIntegralPolynomial_monic {α : ℝ} (hα : IsAlgebraic ℚ α) :
    (rothIntegralPolynomial α).Monic := by
  exact Polynomial.monic_integralNormalization (rothIntPolynomial_ne_zero hα)

private theorem rothIntegralPolynomial_natDegree_pos {α : ℝ} (hα : IsAlgebraic ℚ α) :
    0 < (rothIntegralPolynomial α).natDegree := by
  simpa [rothIntegralPolynomial] using rothIntPolynomial_natDegree_pos hα

private theorem rothIntegralPolynomial_isRoot (α : ℝ) (hα : IsAlgebraic ℚ α) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
      (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
      (rothIntegralPolynomial α) = 0 := by
  let f := rothIntPolynomial α
  have hd : 1 ≤ f.natDegree := rothIntPolynomial_natDegree_pos hα
  have hfroot : Polynomial.eval₂ (algebraMap ℤ ℝ) α f = 0 := by
    simpa [f, Polynomial.eval_map] using rothIntPolynomial_isRoot α
  change Polynomial.eval₂ (algebraMap ℤ ℝ) ((f.leadingCoeff : ℝ) * α)
    f.integralNormalization = 0
  calc
    _ = (algebraMap ℤ ℝ f.leadingCoeff) ^ (f.natDegree - 1) *
        Polynomial.eval₂ (algebraMap ℤ ℝ) α f := by
      simpa using
        Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd
          (algebraMap ℤ ℝ) α
    _ = 0 := by rw [hfroot, mul_zero]

private theorem rothPowerCoord_algebraic_eval (α : ℝ) (hα : IsAlgebraic ℚ α) (n : ℕ) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
      (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
      (rothPowerCoord (rothIntegralPolynomial α) n) =
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α) ^ n := by
  exact rothPowerCoord_eval₂ _ _ _ (rothIntegralPolynomial_isRoot α hα) n

private noncomputable def rothCoordinateBase (α : ℝ) : ℕ :=
  max (rothIntPolynomial α).leadingCoeff.natAbs
    (rothPolyL1 (rothIntegralPolynomial α) + 1)

private theorem rothCoordinateBase_pos (α : ℝ) : 0 < rothCoordinateBase α := by
  unfold rothCoordinateBase
  exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)

private noncomputable def rothScaledPowerCoord (α : ℝ) (S n : ℕ) : ℤ[X] :=
  Polynomial.C ((rothIntPolynomial α).leadingCoeff ^ (S - n)) *
    rothPowerCoord (rothIntegralPolynomial α) n

private theorem rothScaledPowerCoord_l1_le (α : ℝ) {S n : ℕ} (hn : n ≤ S) :
    rothPolyL1 (rothScaledPowerCoord α S n) ≤ rothCoordinateBase α ^ S := by
  let a := (rothIntPolynomial α).leadingCoeff
  let g := rothIntegralPolynomial α
  let B := rothCoordinateBase α
  have ha : a.natAbs ≤ B := le_max_left _ _
  have hg : rothPolyL1 g + 1 ≤ B := le_max_right _ _
  calc
    rothPolyL1 (rothScaledPowerCoord α S n) ≤
        rothPolyL1 (Polynomial.C (a ^ (S - n))) *
          rothPolyL1 (rothPowerCoord g n) := rothPolyL1_mul _ _
    _ = a.natAbs ^ (S - n) * rothPolyL1 (rothPowerCoord g n) := by
      rw [rothPolyL1_C, Int.natAbs_pow]
    _ ≤ a.natAbs ^ (S - n) * (rothPolyL1 g + 1) ^ n := by
      gcongr
      exact rothPolyL1_powerCoord_le g n
    _ ≤ B ^ (S - n) * B ^ n := by
      gcongr
    _ = B ^ S := by
      rw [← pow_add, Nat.sub_add_cancel hn]

private theorem rothScaledPowerCoord_eval (α : ℝ) (hα : IsAlgebraic ℚ α)
    {S n : ℕ} (hn : n ≤ S) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
        (rothScaledPowerCoord α S n) =
      ((rothIntPolynomial α).leadingCoeff : ℝ) ^ S * α ^ n := by
  let a := (rothIntPolynomial α).leadingCoeff
  rw [rothScaledPowerCoord, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    rothPowerCoord_algebraic_eval α hα]
  change ((a ^ (S - n) : ℤ) : ℝ) * (((a : ℝ) * α) ^ n) = _
  push_cast
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

private noncomputable def rothTermDegree {m : ℕ} {r : Fin m → ℕ}
    (i j : RothBox r) : ℕ :=
  ∑ h, ((j h : ℕ) - (i h : ℕ))

private theorem rothTermDegree_le {m : ℕ} {r : Fin m → ℕ} (i j : RothBox r) :
    rothTermDegree i j ≤ ∑ h, r h := by
  unfold rothTermDegree
  gcongr with h
  exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (j h).isLt)

private noncomputable def rothAuxTerm (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i j : RothBox r) : ℤ[X] :=
  Polynomial.C (∏ h, (Nat.choose (j h) (i h) : ℤ)) *
    rothScaledPowerCoord α (∑ h, r h) (rothTermDegree i j)

private theorem roth_degree_C_mul_lt {P : ℤ[X]} {d : ℕ}
    (hP : P.degree < d) (c : ℤ) :
    (Polynomial.C c * P).degree < d := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]
    exact hP

private theorem rothAuxTerm_degree_lt (α : ℝ) (hα : IsAlgebraic ℚ α)
    {m : ℕ} {r : Fin m → ℕ} (i j : RothBox r) :
    (rothAuxTerm α i j).degree < (rothIntegralPolynomial α).natDegree := by
  unfold rothAuxTerm rothScaledPowerCoord
  apply roth_degree_C_mul_lt
  apply roth_degree_C_mul_lt
  exact rothPowerCoord_degree_lt _ (rothIntegralPolynomial_monic hα)
    (rothIntegralPolynomial_natDegree_pos hα) _

private theorem rothAuxTerm_l1_le (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i j : RothBox r) :
    rothPolyL1 (rothAuxTerm α i j) ≤
      (2 * rothCoordinateBase α) ^ (∑ h, r h) := by
  let S := ∑ h, r h
  have hn : rothTermDegree i j ≤ S := rothTermDegree_le i j
  calc
    rothPolyL1 (rothAuxTerm α i j) ≤
        rothPolyL1 (Polynomial.C (∏ h, (Nat.choose (j h) (i h) : ℤ))) *
          rothPolyL1 (rothScaledPowerCoord α S (rothTermDegree i j)) :=
      rothPolyL1_mul _ _
    _ = (∏ h, Nat.choose (j h) (i h)) *
        rothPolyL1 (rothScaledPowerCoord α S (rothTermDegree i j)) := by
      rw [rothPolyL1_C]
      change Int.natAbsHom (∏ h, (Nat.choose (j h) (i h) : ℤ)) * _ = _
      rw [map_prod]
      simp only [Int.natAbsHom_apply, Int.natAbs_natCast]
    _ ≤ 2 ^ S * rothCoordinateBase α ^ S := by
      gcongr
      · calc
          ∏ h, Nat.choose (j h) (i h) ≤ ∏ h, 2 ^ (j h : ℕ) := by
            gcongr with h
            exact Nat.choose_le_two_pow (j h) (i h)
          _ ≤ ∏ h, 2 ^ r h := by
            gcongr with h
            all_goals first | decide | exact Nat.le_of_lt_succ (j h).isLt
          _ = 2 ^ S := Finset.prod_pow_eq_pow_sum Finset.univ r 2
      · exact rothScaledPowerCoord_l1_le α hn
    _ = (2 * rothCoordinateBase α) ^ S := by rw [mul_pow]

private theorem rothAuxTerm_eval (α : ℝ) (hα : IsAlgebraic ℚ α)
    {m : ℕ} {r : Fin m → ℕ} (i j : RothBox r) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
        (rothAuxTerm α i j) =
      (∏ h, (Nat.choose (j h) (i h) : ℝ)) *
        ((rothIntPolynomial α).leadingCoeff : ℝ) ^ (∑ h, r h) *
          α ^ rothTermDegree i j := by
  let S := ∑ h, r h
  have hn : rothTermDegree i j ≤ S := rothTermDegree_le i j
  rw [rothAuxTerm, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    rothScaledPowerCoord_eval α hα hn]
  rw [map_prod]
  rw [algebraMap_int_eq, Int.coe_castRingHom]
  dsimp only
  simp only [Int.cast_natCast]
  dsimp [S]
  ring

private noncomputable def rothAuxMatrix (α : ℝ) {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :
    Matrix (RothLowIndex r γ × Fin (rothIntegralPolynomial α).natDegree)
      (RothBox r) ℤ :=
  fun u j ↦ (rothAuxTerm α u.1.1 j).coeff u.2

private noncomputable def rothRidoutAuxMatrix (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) :
    Matrix (RothLowIndex r γ × Fin ((rothIntegralPolynomial α).natDegree + 2))
      (RothBox r) ℤ :=
  fun u j ↦
    Fin.lastCases
      (if j = rothRidoutBoxComplement r u.1.1 then 1 else 0)
      (fun v ↦ Fin.lastCases
        (if j = u.1.1 then 1 else 0)
        (fun k ↦ rothAuxMatrix α r γ (u.1, k) j) v) u.2

private theorem rothRidoutAuxMatrix_old_row (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) (i : RothLowIndex r γ)
    (k : Fin (rothIntegralPolynomial α).natDegree) (j : RothBox r) :
    rothRidoutAuxMatrix α r γ (i, k.castSucc.castSucc) j =
      rothAuxMatrix α r γ (i, k) j := by
  simp [rothRidoutAuxMatrix]

private theorem rothRidoutAuxMatrix_low_row (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) (i : RothLowIndex r γ) (j : RothBox r) :
    rothRidoutAuxMatrix α r γ
        (i, (Fin.last (rothIntegralPolynomial α).natDegree).castSucc) j =
      if j = i.1 then 1 else 0 := by
  simp [rothRidoutAuxMatrix]

private theorem rothRidoutAuxMatrix_complement_row (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) (i : RothLowIndex r γ) (j : RothBox r) :
    rothRidoutAuxMatrix α r γ
        (i, Fin.last ((rothIntegralPolynomial α).natDegree + 1)) j =
      if j = rothRidoutBoxComplement r i.1 then 1 else 0 := by
  simp [rothRidoutAuxMatrix]

private theorem rothAuxMatrix_entry_natAbs_le (α : ℝ) {m : ℕ} (r : Fin m → ℕ)
    (γ : ℝ) (u : RothLowIndex r γ × Fin (rothIntegralPolynomial α).natDegree)
    (j : RothBox r) :
    ((rothAuxMatrix α r γ u j).natAbs : ℝ) ≤
      ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
  exact_mod_cast (rothPolyL1_coeff_le (rothAuxTerm α u.1.1 j) u.2).trans
    (rothAuxTerm_l1_le α u.1.1 j)

private theorem rothRidoutAuxMatrix_entry_natAbs_le (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ)
    (u : RothLowIndex r γ × Fin ((rothIntegralPolynomial α).natDegree + 2))
    (j : RothBox r) :
    ((rothRidoutAuxMatrix α r γ u j).natAbs : ℝ) ≤
      ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
  let H := (2 * rothCoordinateBase α) ^ (∑ h, r h)
  have hHnat : 1 ≤ H := by
    apply one_le_pow₀
    have hB := rothCoordinateBase_pos α
    omega
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hHnat
  rcases u with ⟨i, u⟩
  refine Fin.lastCases ?_ (fun v ↦ ?_) u
  · rw [rothRidoutAuxMatrix_complement_row]
    split_ifs <;> simp_all [H]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) v
    · rw [rothRidoutAuxMatrix_low_row]
      split_ifs <;> simp_all [H]
    · rw [rothRidoutAuxMatrix_old_row]
      exact rothAuxMatrix_entry_natAbs_le α r γ (i, k) j

private theorem rothRidoutAuxMatrix_norm_le (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) :
    ‖rothRidoutAuxMatrix α r γ‖ ≤
      ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro u j
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  rw [← Int.natCast_natAbs]
  exact_mod_cast rothRidoutAuxMatrix_entry_natAbs_le α r γ u j

private theorem roth_ridout_old_mulVec_eq_zero
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hker : Matrix.mulVec (rothRidoutAuxMatrix α r γ) c = 0) :
    Matrix.mulVec (rothAuxMatrix α r γ) c = 0 := by
  funext u
  rcases u with ⟨i, k⟩
  have hrow := congrFun hker (i, k.castSucc.castSucc)
  change Matrix.mulVec (rothRidoutAuxMatrix α r γ) c
    (i, k.castSucc.castSucc) = 0 at hrow
  simpa [Matrix.mulVec, dotProduct, rothRidoutAuxMatrix_old_row] using hrow

private theorem roth_ridout_coeff_zero_of_low
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hker : Matrix.mulVec (rothRidoutAuxMatrix α r γ) c = 0)
    (i : RothLowIndex r γ) : c i.1 = 0 := by
  have hrow := congrFun hker
    (i, (Fin.last (rothIntegralPolynomial α).natDegree).castSucc)
  change Matrix.mulVec (rothRidoutAuxMatrix α r γ) c
    (i, (Fin.last (rothIntegralPolynomial α).natDegree).castSucc) = 0 at hrow
  simpa [Matrix.mulVec, dotProduct, rothRidoutAuxMatrix_low_row] using hrow

private theorem roth_ridout_coeff_zero_of_complement_low
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hker : Matrix.mulVec (rothRidoutAuxMatrix α r γ) c = 0)
    (i : RothLowIndex r γ) : c (rothRidoutBoxComplement r i.1) = 0 := by
  have hrow := congrFun hker
    (i, Fin.last ((rothIntegralPolynomial α).natDegree + 1))
  change Matrix.mulVec (rothRidoutAuxMatrix α r γ) c
    (i, Fin.last ((rothIntegralPolynomial α).natDegree + 1)) = 0 at hrow
  simpa [Matrix.mulVec, dotProduct, rothRidoutAuxMatrix_complement_row] using hrow

private theorem roth_ridout_coeff_weight_bounds
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hr : ∀ h, 0 < r h)
    (hker : Matrix.mulVec (rothRidoutAuxMatrix α r γ) c = 0)
    (j : RothBox r) (hc : c j ≠ 0) :
    (m : ℝ) * (1 / 2 - γ) ≤ rothWeight r (fun h ↦ j h) ∧
      rothWeight r (fun h ↦ j h) ≤
        (m : ℝ) - (m : ℝ) * (1 / 2 - γ) := by
  let T : ℝ := (m : ℝ) * (1 / 2 - γ)
  change T ≤ rothWeight r (fun h ↦ j h) ∧
    rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T
  constructor
  · apply le_of_not_gt
    intro hj
    have hjlow : j ∈ rothLowIndices r γ := by
      simp only [rothLowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [T] using hj
    exact hc (roth_ridout_coeff_zero_of_low α c hker ⟨j, hjlow⟩)
  · apply le_of_not_gt
    intro hj
    have hcomp : rothWeight r (fun h ↦ rothRidoutBoxComplement r j h) < T := by
      rw [roth_ridout_weight_box_complement r j hr]
      linarith
    have hcomplow : rothRidoutBoxComplement r j ∈ rothLowIndices r γ := by
      simp only [rothLowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [T] using hcomp
    have hz := roth_ridout_coeff_zero_of_complement_low α c hker
      ⟨rothRidoutBoxComplement r j, hcomplow⟩
    rw [rothRidoutBoxComplement_involutive r j] at hz
    exact hc hz

private noncomputable def rothAuxCombination (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i : RothBox r) (c : RothCoeff r) : ℤ[X] :=
  ∑ j, Polynomial.C (c j) * rothAuxTerm α i j

private theorem rothAuxCombination_coeff (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i : RothBox r) (c : RothCoeff r) (k : ℕ) :
    (rothAuxCombination α i c).coeff k =
      ∑ j, (rothAuxTerm α i j).coeff k * c j := by
  classical
  rw [rothAuxCombination, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Polynomial.coeff_C_mul]
  ring

private theorem rothAuxCombination_eq_zero_of_mulVec_eq_zero
    (α : ℝ) (hα : IsAlgebraic ℚ α) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ}
    (i : RothLowIndex r γ) (c : RothCoeff r)
    (hker : Matrix.mulVec (rothAuxMatrix α r γ) c = 0) :
    rothAuxCombination α i.1 c = 0 := by
  ext k
  change (rothAuxCombination α i.1 c).coeff k = 0
  rw [rothAuxCombination_coeff]
  by_cases hk : k < (rothIntegralPolynomial α).natDegree
  · let k' : Fin (rothIntegralPolynomial α).natDegree := ⟨k, hk⟩
    have hrow := congrFun hker (i, k')
    change Matrix.mulVec (rothAuxMatrix α r γ) c (i, k') = 0 at hrow
    simpa [Matrix.mulVec, dotProduct, rothAuxMatrix, k'] using hrow
  · apply Finset.sum_eq_zero
    intro j _hj
    have hdegree := rothAuxTerm_degree_lt α hα i.1 j
    have hcoeff : (rothAuxTerm α i.1 j).coeff k = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero _ _).mp hdegree k (Nat.le_of_not_gt hk)
    rw [hcoeff, zero_mul]

private theorem rothAuxCombination_eval (α : ℝ) (hα : IsAlgebraic ℚ α)
    {m : ℕ} {r : Fin m → ℕ} (i : RothBox r) (c : RothCoeff r) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
        (rothAuxCombination α i c) =
      ((rothIntPolynomial α).leadingCoeff : ℝ) ^ (∑ h, r h) *
        rothHasseEval c (fun h ↦ i h) (fun _h ↦ α) := by
  rw [rothAuxCombination, Polynomial.eval₂_finsetSum]
  unfold rothHasseEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, rothAuxTerm_eval α hα]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [algebraMap_int_eq, Int.coe_castRingHom]
  dsimp only
  simp only [rothTermDegree]
  ring

private theorem rothHasseEval_eq_zero_of_mulVec_eq_zero
    (α : ℝ) (hα : IsAlgebraic ℚ α) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ}
    (i : RothLowIndex r γ) (c : RothCoeff r)
    (hker : Matrix.mulVec (rothAuxMatrix α r γ) c = 0) :
    rothHasseEval c (fun h ↦ i.1 h) (fun _h ↦ α) = 0 := by
  have hcomb := rothAuxCombination_eq_zero_of_mulVec_eq_zero α hα i c hker
  have heval := rothAuxCombination_eval α hα i.1 c
  rw [hcomb, Polynomial.eval₂_zero] at heval
  have ha : (rothIntPolynomial α).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (rothIntPolynomial_ne_zero hα)
  have haR : ((rothIntPolynomial α).leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast ha
  exact (mul_eq_zero.mp heval.symm).resolve_left (pow_ne_zero _ haR)

private theorem roth_succ_le_two_pow {n : ℕ} (hn : 0 < n) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih (Nat.pos_of_ne_zero hn0))
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

private theorem roth_box_card_le_two_pow_sum {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) :
    Fintype.card (RothBox r) ≤ 2 ^ (∑ h, r h) := by
  rw [roth_box_card]
  calc
    (∏ h, (r h + 1)) ≤ ∏ h, 2 ^ r h := by
      gcongr with h
      exact roth_succ_le_two_pow (hr h)
    _ = 2 ^ (∑ h, r h) := Finset.prod_pow_eq_pow_sum Finset.univ r 2

private theorem roth_ridout_exists_auxiliary_coeff
    (α : ℝ) (hα : IsAlgebraic ℚ α) {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2)
    (hparamStrict : (((rothIntegralPolynomial α).natDegree + 2 : ℕ) : ℝ) <
      4 * m * γ ^ 2)
    (hparamHalf : (((rothIntegralPolynomial α).natDegree + 2 : ℕ) : ℝ) ≤
      2 * m * γ ^ 2) :
    ∃ c : RothCoeff r, c ≠ 0 ∧
      rothVanishesBelow c (fun _h ↦ α) ((m : ℝ) * (1 / 2 - γ)) ∧
      (∀ j, c j ≠ 0 →
        (m : ℝ) * (1 / 2 - γ) ≤ rothWeight r (fun h ↦ j h) ∧
          rothWeight r (fun h ↦ j h) ≤
            (m : ℝ) - (m : ℝ) * (1 / 2 - γ)) ∧
      rothMvL1 (rothMvOfCoeff c) ≤
        (8 * rothCoordinateBase α) ^ (∑ h, r h) := by
  let d := (rothIntegralPolynomial α).natDegree + 2
  let A := rothRidoutAuxMatrix α r γ
  let M := Fintype.card (RothLowIndex r γ × Fin d)
  let N := Fintype.card (RothBox r)
  let S := ∑ h, r h
  let H := (2 * rothCoordinateBase α) ^ S
  have hd : 0 < d := by dsimp [d]; omega
  have hcard : M < N := by
    exact roth_low_equation_card_lt hr hm hγ0 hparamStrict
  have hMpos : 0 < M := roth_low_equation_card_pos hm hd hγhalf
  have htwice : 2 * M ≤ N := by
    exact roth_low_equation_twice_card_le hr hm hγ0 hparamHalf
  obtain ⟨c, hc, hker, hcnorm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard hMpos
  have hcardR : (M : ℝ) < N := by exact_mod_cast hcard
  have htwiceR : (2 : ℝ) * M ≤ N := by exact_mod_cast htwice
  have hden : 0 < (N : ℝ) - M := sub_pos.mpr hcardR
  have hexp : (M : ℝ) / ((N : ℝ) - M) ≤ 1 := by
    apply (div_le_one hden).2
    linarith
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hcard
  have hbase : (1 : ℝ) ≤ (N : ℝ) * max 1 ‖A‖ := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNpos)
      (le_max_left _ _)
  have hrpow :
      ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) ≤
        (N : ℝ) * max 1 ‖A‖ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hHnat : 1 ≤ H := by
    apply one_le_pow₀
    have hB := rothCoordinateBase_pos α
    omega
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hHnat
  have hAnorm : ‖A‖ ≤ (H : ℝ) := by
    exact rothRidoutAuxMatrix_norm_le α r γ
  have hmax : max 1 ‖A‖ ≤ (H : ℝ) := max_le hH hAnorm
  have hcnormSimple : ‖c‖ ≤ (N : ℝ) * H := by
    calc
      ‖c‖ ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := hcnorm
      _ ≤ (N : ℝ) * max 1 ‖A‖ := hrpow
      _ ≤ (N : ℝ) * H := by gcongr
  have hsumNorm := Pi.sum_norm_apply_le_norm c
  have hsum : ((∑ j, (c j).natAbs : ℕ) : ℝ) ≤ (N : ℝ) * ‖c‖ := by
    calc
      ((∑ j, (c j).natAbs : ℕ) : ℝ) = ∑ j, ((c j).natAbs : ℝ) := by
        norm_cast
      _ = ∑ j, ‖c j‖ := by
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
        norm_num
      _ ≤ (N : ℝ) * ‖c‖ := by
        simpa [N, nsmul_eq_mul] using hsumNorm
  have hN : N ≤ 2 ^ S := roth_box_card_le_two_pow_sum hr
  have hl1Nat := rothMvL1_ofCoeff_le c
  have hl1 : (rothMvL1 (rothMvOfCoeff c) : ℝ) ≤
      (((8 * rothCoordinateBase α) ^ S : ℕ) : ℝ) := by
    calc
      (rothMvL1 (rothMvOfCoeff c) : ℝ) ≤ (∑ j, (c j).natAbs : ℕ) := by
        exact_mod_cast hl1Nat
      _ ≤ (N : ℝ) * ‖c‖ := hsum
      _ ≤ (N : ℝ) * ((N : ℝ) * H) := by gcongr
      _ ≤ ((2 ^ S : ℕ) : ℝ) * (((2 ^ S : ℕ) : ℝ) * H) := by gcongr
      _ = (((8 * rothCoordinateBase α) ^ S : ℕ) : ℝ) := by
        norm_cast
        dsimp [H]
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
  have hkerOld := roth_ridout_old_mulVec_eq_zero α c hker
  refine ⟨c, hc, ?_, ?_, by exact_mod_cast hl1⟩
  · intro i hi
    by_cases hir : ∀ h, i h ≤ r h
    · let ib : RothBox r := fun h ↦ ⟨i h, Nat.lt_succ_iff.mpr (hir h)⟩
      have hibLow : ib ∈ rothLowIndices r γ := by
        simp only [rothLowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [ib] using hi
      exact rothHasseEval_eq_zero_of_mulVec_eq_zero α hα ⟨ib, hibLow⟩ c hkerOld
    · push Not at hir
      obtain ⟨h, hh⟩ := hir
      unfold rothHasseEval
      apply Finset.sum_eq_zero
      intro j _hj
      have hjlt : (j h : ℕ) < i h :=
        lt_of_le_of_lt (Nat.le_of_lt_succ (j h).isLt) hh
      have hz : (Nat.choose (j h) (i h) : ℝ) = 0 := by
        simp [Nat.choose_eq_zero_of_lt hjlt]
      rw [Finset.prod_eq_zero (Finset.mem_univ h)]
      · ring
      · rw [hz]
        simp
  · intro j hj
    exact roth_ridout_coeff_weight_bounds α c hr hker j hj

private theorem roth_exists_rpow_threshold {lam : ℝ} (hlam : 0 < lam) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      (2 : ℝ) ≤ Real.rpow q lam := by
  have hevent : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ^ lam :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop hlam) 2
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 hevent
  obtain ⟨N, hN⟩ := exists_nat_ge A
  refine ⟨max 2 N, le_max_left _ _, fun q hq ↦ ?_⟩
  apply hA q
  exact hN.trans (by exact_mod_cast (le_trans (le_max_right 2 N) hq))

private theorem roth_exists_rpow_threshold_of (C : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → C ≤ Real.rpow q lam := by
  have hevent : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ lam :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop hlam) C
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 hevent
  obtain ⟨Q, hQ⟩ := exists_nat_ge A
  exact ⟨Q, fun q hq ↦ hA q (hQ.trans (by exact_mod_cast hq))⟩

private theorem roth_factorial_le_two_pow_sq {k : ℕ} (hk : 0 < k) :
    k.factorial ≤ 2 ^ (k * k) := by
  have hktwo : k ≤ 2 ^ k :=
    (Nat.le_add_right k 1).trans (roth_succ_le_two_pow hk)
  calc
    k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ (2 ^ k) ^ k := by gcongr
    _ = 2 ^ (k * k) := by rw [pow_mul]

private theorem roth_determinant_V_l1_coarse {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) :
    rothMvL1 d.V ≤
      2 ^ (d.k * d.k + d.k * (∑ h : Fin n, r h.castSucc)) *
        rothMvL1 P ^ d.k := by
  calc
    rothMvL1 d.V ≤
        d.k.factorial *
          (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ d.k := d.V_l1
    _ ≤ 2 ^ (d.k * d.k) *
          (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ d.k := by
      gcongr
      exact roth_factorial_le_two_pow_sq d.k_pos
    _ = 2 ^ (d.k * d.k + d.k * (∑ h : Fin n, r h.castSucc)) *
          rothMvL1 P ^ d.k := by
      rw [mul_pow, ← pow_mul]
      rw [show 2 ^ (d.k * d.k) *
          (2 ^ ((∑ h : Fin n, r h.castSucc) * d.k) * rothMvL1 P ^ d.k) =
          (2 ^ (d.k * d.k) *
            2 ^ ((∑ h : Fin n, r h.castSucc) * d.k)) * rothMvL1 P ^ d.k by ring,
        ← pow_add]
      congr 2
      ring

private theorem roth_determinant_W_l1_coarse {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) (e : RothIntegralFactorData d)
    (hrlast : 0 < r (Fin.last n)) :
    rothPolyL1 e.WZ ≤
      2 ^ (d.k * r (Fin.last n) + d.k * d.k + d.k * (∑ h, r h)) *
        rothMvL1 P ^ d.k := by
  have hkr : 0 < d.k * r (Fin.last n) := Nat.mul_pos d.k_pos hrlast
  calc
    rothPolyL1 e.WZ ≤
        (d.k * r (Fin.last n) + 1) *
          (d.k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k) := e.WZ_l1
    _ ≤ 2 ^ (d.k * r (Fin.last n)) *
          (2 ^ (d.k * d.k) *
            (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k) := by
      gcongr
      · exact roth_succ_le_two_pow hkr
      · exact roth_factorial_le_two_pow_sq d.k_pos
    _ = 2 ^ (d.k * r (Fin.last n) + d.k * d.k + d.k * (∑ h, r h)) *
          rothMvL1 P ^ d.k := by
      rw [mul_pow, ← pow_mul]
      rw [show 2 ^ (d.k * r (Fin.last n)) *
          (2 ^ (d.k * d.k) * (2 ^ ((∑ h, r h) * d.k) * rothMvL1 P ^ d.k)) =
          (2 ^ (d.k * r (Fin.last n)) * 2 ^ (d.k * d.k) *
            2 ^ ((∑ h, r h) * d.k)) * rothMvL1 P ^ d.k by ring,
        ← pow_add, ← pow_add]
      congr 2
      ring

private theorem roth_absorb_height (q H C k r A : ℕ) (δ lam : ℝ)
    (hq : 2 ≤ q) (hlam : 0 ≤ lam)
    (hbase : (2 : ℝ) ≤ Real.rpow q lam)
    (hH : (H : ℝ) ≤ Real.rpow q (δ * r))
    (hC : C ≤ A * k * r) :
    ((2 ^ C * H ^ k : ℕ) : ℝ) ≤
      Real.rpow q ((δ + lam * A) * k * r) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (le_trans (by norm_num) hq)
  have htwo : ((2 ^ C : ℕ) : ℝ) ≤ Real.rpow q (lam * C) := by
    calc
      ((2 ^ C : ℕ) : ℝ) = (2 : ℝ) ^ C := by norm_cast
      _ ≤ (Real.rpow q lam) ^ C := by gcongr
      _ = Real.rpow q (lam * C) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_mul hq0.le lam C).symm
  have hHpow : ((H ^ k : ℕ) : ℝ) ≤ Real.rpow q ((δ * r) * k) := by
    calc
      ((H ^ k : ℕ) : ℝ) = (H : ℝ) ^ k := by norm_cast
      _ ≤ (Real.rpow q (δ * r)) ^ k := by gcongr
      _ = Real.rpow q ((δ * r) * k) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_mul hq0.le (δ * r) k).symm
  have hmul : ((2 ^ C * H ^ k : ℕ) : ℝ) ≤
      Real.rpow q (lam * C + (δ * r) * k) := by
    rw [Nat.cast_mul]
    calc
      ((2 ^ C : ℕ) : ℝ) * ((H ^ k : ℕ) : ℝ) ≤
          Real.rpow q (lam * C) * Real.rpow q ((δ * r) * k) := by
        exact mul_le_mul htwo hHpow (by positivity)
          (Real.rpow_nonneg hq0.le _)
      _ = Real.rpow q (lam * C + (δ * r) * k) :=
        (Real.rpow_add hq0 _ _).symm
  have hCReal : (C : ℝ) ≤ A * k * r := by exact_mod_cast hC
  have hexp : lam * C + (δ * r) * k ≤ (δ + lam * A) * k * r := by
    calc
      lam * C + (δ * r) * k ≤ lam * (A * k * r) + (δ * r) * k := by
        gcongr
      _ = (δ + lam * A) * k * r := by ring
  exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hq1 hexp)

private theorem roth_univariate_small_hasse (θ : ℝ) (hθ : 0 < θ)
    (P : ℤ[X]) (q : ℚ) (r : ℕ) (hr : 0 < r) (hq : 2 ≤ q.den)
    (hPne : P ≠ 0) (hheight : (rothPolyL1 P : ℝ) ≤
      Real.rpow q.den ((θ / 4) * r)) :
    ∃ a : ℕ, (a : ℝ) / r < θ ∧
      (Polynomial.hasseDeriv a (Polynomial.map (algebraMap ℤ ℚ) P)).eval q ≠ 0 := by
  let k : ℕ := ⌈θ * r⌉₊
  by_contra hnot
  push Not at hnot
  have hzero : ∀ a < k,
      (Polynomial.hasseDeriv a (Polynomial.map (algebraMap ℤ ℚ) P)).eval q = 0 := by
    intro a ha
    apply hnot a
    have haθ : (a : ℝ) < θ * r := Nat.lt_ceil.mp ha
    exact (div_lt_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2 (by
      simpa [mul_comm] using haθ)
  have hdivQ := roth_X_sub_C_pow_dvd_of_hasse_eval_eq_zero
    (Polynomial.map (algebraMap ℤ ℚ) P) q k hzero
  have hdiv := roth_rat_linear_pow_dvd_of_map_dvd P q k hdivQ
  have hlead : (P.leadingCoeff.natAbs : ℝ) ≤
      Real.rpow q.den ((θ / 4) * r) := by
    have hnat : P.leadingCoeff.natAbs ≤ rothPolyL1 P := by
      simpa using rothPolyL1_coeff_le P P.natDegree
    have hreal : (P.leadingCoeff.natAbs : ℝ) ≤ rothPolyL1 P := by
      exact_mod_cast hnat
    exact hreal.trans hheight
  have hindex := roth_univariate_index_le P q k r (θ / 4)
    hPne hq hr hdiv hlead
  have hceil : θ ≤ (k : ℝ) / r := by
    apply (le_div_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2
    simpa [k, mul_comm] using (Nat.le_ceil (θ * (r : ℝ)))
  linarith

private structure RothLemmaInput (n : ℕ) (δ : ℝ) (Q R : ℕ) where
  P : MvPolynomial (Fin (n + 1)) ℤ
  r : Fin (n + 1) → ℕ
  q : Fin (n + 1) → ℚ
  P_ne : P ≠ 0
  P_degree : rothDegreeBound P r
  r_large : ∀ h, R ≤ r h
  den_large : Q ≤ (q 0).den
  den_monotone : Monotone fun h ↦ (q h).den
  r_antitone : Antitone r
  separated : ∀ i : Fin n, (r i.succ : ℝ) ≤ δ * r i.castSucc
  den_power : ∀ h, (q 0).den ^ r 0 ≤ (q h).den ^ r h
  height : (rothMvL1 P : ℝ) ≤ Real.rpow (q 0).den (δ * r 0)

private theorem rothMvWeight_le_order_div {m b : ℕ}
    (r : Fin m → ℕ) (i : RothMvIndex m) (hb : 0 < b)
    (hbr : ∀ h, b ≤ r h) :
    rothMvWeight r i ≤ (rothMvOrder i : ℝ) / b := by
  unfold rothMvWeight rothMvOrder
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _hh
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrR : (b : ℝ) ≤ r h := by exact_mod_cast hbr h
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbR hrR

private theorem rothLastSlice_zero_ne
    (P : MvPolynomial (Fin 1) ℤ) (hP : P ≠ 0) :
    rothLastSlice P (0 : RothMvIndex 0) ≠ 0 := by
  intro hzero
  apply hP
  ext d
  have htail : rothLastTail d = (0 : RothMvIndex 0) := Subsingleton.elim _ _
  rw [← rothLastIndex_eta d, htail, ← rothLastSlice_coeff, hzero]
  simp

private theorem roth_exists_nonzero_hasse_of_not_vanishesBelow
    {m : ℕ} {P : MvPolynomial (Fin m) ℚ} {x : Fin m → ℚ}
    {r : Fin m → ℕ} {T : ℝ}
    (h : ¬rothMvVanishesBelow P x r T) :
    ∃ i : RothMvIndex m, rothMvWeight r i < T ∧
      MvPolynomial.eval x (rothMvHasse i P) ≠ 0 := by
  rw [rothMvVanishesBelow] at h
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  refine ⟨i, hi, ?_⟩
  simpa [rothTranslate_coeff_eq_eval_hasse] using hne

private theorem roth_lemma_base (θ : ℝ) (hθ : 0 < θ) (hθone : θ ≤ 1) :
    ∃ (δ : ℝ) (Q R : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ Q ∧ 1 ≤ R ∧
      ∀ A : RothLemmaInput 0 δ Q R,
        ¬rothMvVanishesBelow
          (MvPolynomial.map (algebraMap ℤ ℚ) A.P) A.q A.r θ := by
  let δ := θ / 8
  obtain ⟨Q, hQtwo, hQ⟩ := roth_exists_rpow_threshold (by
    dsimp [δ]
    positivity : 0 < δ)
  refine ⟨δ, Q, 1, by dsimp [δ]; positivity, by dsimp [δ]; linarith,
    hQtwo, le_rfl, fun A hvan ↦ ?_⟩
  have hr : 0 < A.r 0 := lt_of_lt_of_le Nat.zero_lt_one (A.r_large 0)
  have hq : 2 ≤ (A.q 0).den := hQtwo.trans A.den_large
  let Pu := rothLastSlice A.P (0 : RothMvIndex 0)
  have hPu : Pu ≠ 0 := rothLastSlice_zero_ne A.P A.P_ne
  have hPul1Nat : rothPolyL1 Pu ≤ 2 ^ A.r 0 * rothMvL1 A.P := by
    calc
      rothPolyL1 Pu ≤ (A.r (Fin.last 0) + 1) * rothMvL1 A.P :=
        rothPolyL1_lastSlice_le A.P_degree 0
      _ ≤ 2 ^ A.r 0 * rothMvL1 A.P := by
        gcongr
        simpa using roth_succ_le_two_pow hr
  have hPul1 : (rothPolyL1 Pu : ℝ) ≤
      Real.rpow (A.q 0).den ((θ / 4) * A.r 0) := by
    have habsorb := roth_absorb_height (A.q 0).den (rothMvL1 A.P)
      (A.r 0) 1 (A.r 0) 1 δ δ hq (by positivity) (hQ _ A.den_large)
      A.height (by simp)
    have hnat : (rothPolyL1 Pu : ℝ) ≤
        ((2 ^ A.r 0 * rothMvL1 A.P ^ 1 : ℕ) : ℝ) := by
      exact_mod_cast (hPul1Nat.trans_eq (by simp))
    refine hnat.trans ?_
    have hexp : (δ + δ * (1 : ℕ)) * (1 : ℕ) * A.r 0 =
        (θ / 4) * A.r 0 := by
      dsimp [δ]
      push_cast
      ring
    rwa [hexp] at habsorb
  obtain ⟨a, haweight, hane⟩ :=
    roth_univariate_small_hasse θ hθ Pu (A.q 0) (A.r 0) hr hq hPu hPul1
  let i := rothLastIndex (0 : RothMvIndex 0) a
  have hiweight : rothMvWeight A.r i < θ := by
    rw [rothMvWeight_lastIndex]
    simpa [i, rothMvWeight] using haweight
  have hz := hvan i hiweight
  rw [rothTranslate_coeff_eq_eval_hasse] at hz
  have hqfun : A.q = Fin.lastCases (A.q (Fin.last 0)) (fun _ ↦ 0) := by
    funext h
    have hh : h = Fin.last 0 := Fin.ext (by simp)
    subst h
    exact (Fin.lastCases_last (motive := fun _ : Fin 1 ↦ ℚ)
      (last := A.q (Fin.last 0))
      (cast := fun _ : Fin 0 ↦ (0 : ℚ))).symm
  apply hane
  dsimp [Pu]
  have hqzero : A.q 0 = A.q (Fin.last 0) := by
    exact congrArg A.q (Fin.ext (by simp))
  rw [hqzero]
  calc
    ((Polynomial.hasseDeriv a
        (Polynomial.map (algebraMap ℤ ℚ)
          (rothLastSlice A.P (0 : RothMvIndex 0)))).eval (A.q (Fin.last 0))) =
        MvPolynomial.eval (Fin.lastCases (A.q (Fin.last 0)) (fun _ ↦ 0))
          (rothMvHasse (rothLastIndex (0 : RothMvIndex 0) a)
            (MvPolynomial.map (algebraMap ℤ ℚ) A.P)) :=
      (rothLastSlice_hasse_eval A.P (0 : RothMvIndex 0) a
        (A.q (Fin.last 0))).symm
    _ = 0 := by
      rw [← hqfun]
      simpa [i] using hz

private theorem roth_rpow_of_nat_pow_le (a b ra rb : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hab : a ^ ra ≤ b ^ rb) :
    Real.rpow a (c * ra) ≤ Real.rpow b (c * rb) := by
  have habR : ((a ^ ra : ℕ) : ℝ) ≤ (b ^ rb : ℕ) := by exact_mod_cast hab
  calc
    Real.rpow a (c * ra) = Real.rpow a ((ra : ℝ) * c) := by ring_nf
    _ = Real.rpow (Real.rpow a (ra : ℝ)) c :=
      Real.rpow_mul (Nat.cast_nonneg _) _ _
    _ = Real.rpow (a ^ ra : ℕ) c := by
      congr 1
      exact (Real.rpow_natCast (a : ℝ) ra).trans (by norm_cast)
    _ ≤ Real.rpow (b ^ rb : ℕ) c :=
      Real.rpow_le_rpow (by positivity) habR hc
    _ = Real.rpow (Real.rpow b (rb : ℝ)) c := by
      congr 1
      exact ((Real.rpow_natCast (b : ℝ) rb).trans (by norm_cast)).symm
    _ = Real.rpow b ((rb : ℝ) * c) :=
      (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm
    _ = Real.rpow b (c * rb) := by ring_nf

private theorem roth_lemma :
    ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∃ (δ : ℝ) (Q R : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ Q ∧ 1 ≤ R ∧
        ∀ A : RothLemmaInput n δ Q R,
          ¬rothMvVanishesBelow
            (MvPolynomial.map (algebraMap ℤ ℚ) A.P) A.q A.r θ := by
  intro n
  induction n with
  | zero =>
      intro θ hθ hθone
      exact roth_lemma_base θ hθ hθone
  | succ n ih =>
      intro θ hθ hθone
      let τ := θ ^ 2 / 256
      have hτ : 0 < τ := by dsimp [τ]; positivity
      have hτone : τ ≤ 1 := by
        dsimp [τ]
        nlinarith [sq_nonneg (θ - 1), sq_nonneg θ]
      obtain ⟨δI, QI, RI, hδI, hδIone, hQItwo, hRIone, hIH⟩ :=
        ih τ hτ hτone
      let δu := τ / 4
      let δc := min δI δu
      let A0 : ℕ := n + 6
      let lam := δc / (4 * (A0 : ℝ))
      have hδu : 0 < δu := by dsimp [δu]; positivity
      have hδc : 0 < δc := lt_min hδI hδu
      have hA0 : 0 < A0 := by dsimp [A0]; omega
      have hlam : 0 < lam := by dsimp [lam]; positivity
      obtain ⟨QA, hQAtwo, hQA⟩ := roth_exists_rpow_threshold hlam
      let δ := min (θ / 4) (δc / 4)
      let Q := max QI QA
      let R := max RI (max 1 ⌈16 / θ⌉₊)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      have hδtheta : δ ≤ θ / 4 := min_le_left _ _
      have hδc_le : δ ≤ δc / 4 := min_le_right _ _
      have hδI_le : δ ≤ δI :=
        hδc_le.trans (by
          have := min_le_left δI δu
          linarith)
      have hδu_le : δ ≤ δu :=
        hδc_le.trans (by
          have := min_le_right δI δu
          linarith)
      have hmargin : δ + lam * A0 ≤ δc / 2 := by
        have hA0R : (0 : ℝ) < A0 := by exact_mod_cast hA0
        have hlamA : lam * A0 = δc / 4 := by
          dsimp [lam]
          field_simp
        rw [hlamA]
        linarith
      have hmarginI : δ + lam * A0 ≤ δI :=
        hmargin.trans (by
          have := min_le_left δI δu
          linarith)
      have hmarginU : δ + lam * A0 ≤ δu :=
        hmargin.trans (by
          have := min_le_right δI δu
          linarith)
      refine ⟨δ, Q, R, hδ, hδtheta.trans (by linarith),
        hQItwo.trans (le_max_left _ _), le_max_of_le_right (le_max_left _ _),
        fun X hvan ↦ ?_⟩
      have hQXI : QI ≤ (X.q 0).den :=
        (le_max_left QI QA).trans X.den_large
      have hQXA : QA ≤ (X.q 0).den :=
        (le_max_right QI QA).trans X.den_large
      have hq0 : 2 ≤ (X.q 0).den := hQItwo.trans hQXI
      have hrpos : ∀ h, 0 < X.r h := fun h ↦
        lt_of_lt_of_le Nat.zero_lt_one ((le_max_of_le_right (le_max_left _ _)).trans
          (X.r_large h))
      obtain ⟨d⟩ := roth_exists_determinant_data X.P X.r X.P_ne X.P_degree
      obtain ⟨e⟩ := roth_exists_integral_factor_data d
      let r0 := X.r 0
      let rlast := X.r (Fin.last (n + 1))
      have hrlast : 0 < rlast := hrpos _
      have hrlast0 : rlast ≤ r0 := X.r_antitone (Fin.zero_le _)
      have hk0 : d.k ≤ 2 * r0 := by
        calc
          d.k ≤ rlast + 1 := d.k_le
          _ ≤ r0 + 1 := Nat.add_le_add_right hrlast0 1
          _ ≤ 2 * r0 := by omega
      have hsumFirst : (∑ h : Fin (n + 1), X.r h.castSucc) ≤ (n + 1) * r0 := by
        calc
          (∑ h : Fin (n + 1), X.r h.castSucc) ≤ ∑ _h : Fin (n + 1), r0 := by
            gcongr with h
            exact X.r_antitone (Fin.zero_le _)
          _ = (n + 1) * r0 := by simp
      have hsumAll : (∑ h, X.r h) ≤ (n + 2) * r0 := by
        calc
          (∑ h, X.r h) ≤ ∑ _h : Fin (n + 2), r0 := by
            gcongr with h
            exact X.r_antitone (Fin.zero_le _)
          _ = (n + 2) * r0 := by simp
      let CV := d.k * d.k + d.k * (∑ h : Fin (n + 1), X.r h.castSucc)
      let CW := d.k * rlast + d.k * d.k + d.k * (∑ h, X.r h)
      have hCV : CV ≤ A0 * d.k * r0 := by
        calc
          CV ≤ d.k * (2 * r0) + d.k * ((n + 1) * r0) := by
            dsimp [CV]
            exact Nat.add_le_add (Nat.mul_le_mul_left d.k hk0)
              (Nat.mul_le_mul_left d.k hsumFirst)
          _ = (n + 3) * d.k * r0 := by ring
          _ ≤ A0 * d.k * r0 := by
            gcongr
            dsimp [A0]
            omega
      have hCW : CW ≤ A0 * d.k * r0 := by
        calc
          CW ≤ d.k * r0 + d.k * (2 * r0) + d.k * ((n + 2) * r0) := by
            dsimp [CW]
            exact Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_left d.k hrlast0)
                (Nat.mul_le_mul_left d.k hk0))
              (Nat.mul_le_mul_left d.k hsumAll)
          _ = (n + 5) * d.k * r0 := by ring
          _ ≤ A0 * d.k * r0 := by
            gcongr
            dsimp [A0]
            omega
      have hVheight : (rothMvL1 d.V : ℝ) ≤
          Real.rpow (X.q 0).den (δI * (d.k * r0)) := by
        have hcoarseNat := roth_determinant_V_l1_coarse d
        have hcoarse : (rothMvL1 d.V : ℝ) ≤
            ((2 ^ CV * rothMvL1 X.P ^ d.k : ℕ) : ℝ) := by
          exact_mod_cast hcoarseNat
        have habsorb := roth_absorb_height (X.q 0).den (rothMvL1 X.P)
          CV d.k r0 A0 δ lam hq0 hlam.le (hQA _ hQXA) X.height hCV
        refine hcoarse.trans (habsorb.trans ?_)
        apply Real.rpow_le_rpow_of_exponent_le (by
          exact_mod_cast (show 1 ≤ (X.q 0).den by omega) : (1 : ℝ) ≤ (X.q 0).den)
        have hk0R : (0 : ℝ) ≤ d.k * r0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmarginI hk0R]
      let rV : Fin (n + 1) → ℕ := fun h ↦ d.k * X.r h.castSucc
      let qV : Fin (n + 1) → ℚ := fun h ↦ X.q h.castSucc
      let B : RothLemmaInput n δI QI RI := {
        P := d.V
        r := rV
        q := qV
        P_ne := d.V_ne
        P_degree := d.V_degree
        r_large := fun h ↦ by
          have hrh : RI ≤ X.r h.castSucc :=
            (le_max_left RI (max 1 ⌈16 / θ⌉₊)).trans (X.r_large h.castSucc)
          dsimp [rV]
          nlinarith [d.k_pos]
        den_large := by simpa [qV] using hQXI
        den_monotone := fun i j hij ↦
          X.den_monotone (Fin.castSucc_le_castSucc_iff.mpr hij)
        r_antitone := fun i j hij ↦ by
          dsimp [rV]
          exact Nat.mul_le_mul_left d.k
            (X.r_antitone (Fin.castSucc_le_castSucc_iff.mpr hij))
        separated := fun i ↦ by
          have hp := X.separated i.castSucc
          dsimp [rV]
          push_cast
          have hkR : (0 : ℝ) ≤ d.k := by positivity
          have hki : (0 : ℝ) ≤ d.k * X.r i.castSucc.castSucc := by positivity
          calc
            (d.k : ℝ) * X.r i.succ.castSucc =
                (d.k : ℝ) * X.r i.castSucc.succ := by rw [Fin.succ_castSucc]
            _ ≤ (d.k : ℝ) * (δ * X.r i.castSucc.castSucc) :=
              mul_le_mul_of_nonneg_left hp hkR
            _ = δ * ((d.k : ℝ) * X.r i.castSucc.castSucc) := by ring
            _ ≤ δI * ((d.k : ℝ) * X.r i.castSucc.castSucc) :=
              mul_le_mul_of_nonneg_right hδI_le hki
        den_power := fun h ↦ by
          have hp := X.den_power h.castSucc
          dsimp [qV, rV]
          calc
            (X.q 0).den ^ (d.k * X.r 0) =
                ((X.q 0).den ^ X.r 0) ^ d.k := by rw [mul_comm, pow_mul]
            _ ≤ ((X.q h.castSucc).den ^ X.r h.castSucc) ^ d.k := by gcongr
            _ = (X.q h.castSucc).den ^ (d.k * X.r h.castSucc) := by
              rw [mul_comm, pow_mul]
        height := by simpa [rV, qV, r0, mul_assoc] using hVheight
      }
      have hVnot := hIH B
      obtain ⟨iV, hiVweight, hiVne⟩ :=
        roth_exists_nonzero_hasse_of_not_vanishesBelow hVnot
      have hWheight0 : (rothPolyL1 e.WZ : ℝ) ≤
          Real.rpow (X.q 0).den (δu * (d.k * r0)) := by
        have hcoarseNat := roth_determinant_W_l1_coarse d e hrlast
        have hcoarse : (rothPolyL1 e.WZ : ℝ) ≤
            ((2 ^ CW * rothMvL1 X.P ^ d.k : ℕ) : ℝ) := by
          exact_mod_cast hcoarseNat
        have habsorb := roth_absorb_height (X.q 0).den (rothMvL1 X.P)
          CW d.k r0 A0 δ lam hq0 hlam.le (hQA _ hQXA) X.height hCW
        refine hcoarse.trans (habsorb.trans ?_)
        apply Real.rpow_le_rpow_of_exponent_le (by
          exact_mod_cast (show 1 ≤ (X.q 0).den by omega) : (1 : ℝ) ≤ (X.q 0).den)
        have hk0R : (0 : ℝ) ≤ d.k * r0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmarginU hk0R]
      have hWheight : (rothPolyL1 e.WZ : ℝ) ≤
          Real.rpow (X.q (Fin.last (n + 1))).den
            ((τ / 4) * (d.k * rlast)) := by
        refine hWheight0.trans ?_
        have hp := X.den_power (Fin.last (n + 1))
        have ht := roth_rpow_of_nat_pow_le (X.q 0).den
          (X.q (Fin.last (n + 1))).den r0 rlast (δu * d.k)
          (by positivity) hp
        simpa [δu, Nat.cast_mul, mul_assoc] using ht
      have hqlast : 2 ≤ (X.q (Fin.last (n + 1))).den :=
        hq0.trans (X.den_monotone (Fin.zero_le _))
      obtain ⟨aW, haWweight, haWne⟩ := roth_univariate_small_hasse τ hτ e.WZ
        (X.q (Fin.last (n + 1))) (d.k * rlast) (Nat.mul_pos d.k_pos hrlast)
        hqlast e.WZ_ne (by simpa [Nat.cast_mul] using hWheight)
      let rprev := X.r (Fin.last n).castSucc
      have hrprev : 0 < rprev := hrpos _
      have hprefixMin : ∀ h : Fin (n + 1), rprev ≤ X.r h.castSucc := by
        intro h
        exact X.r_antitone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last h))
      have hrowWeight : ∀ s, rothMvWeight (fun h ↦ X.r h.castSucc) (d.row s) ≤ δ := by
        intro s
        calc
          rothMvWeight (fun h ↦ X.r h.castSucc) (d.row s) ≤
              (rothMvOrder (d.row s) : ℝ) / rprev :=
            rothMvWeight_le_order_div _ _ hrprev hprefixMin
          _ ≤ (s : ℝ) / rprev := by
            gcongr
            exact_mod_cast d.row_order s
          _ ≤ (rlast : ℝ) / rprev := by
            gcongr
            have hkLast : d.k ≤ rlast + 1 := by simpa [rlast] using d.k_le
            have hsNat : s.val ≤ rlast := by omega
            exact_mod_cast hsNat
          _ ≤ δ := by
            apply (div_le_iff₀ (by exact_mod_cast hrprev : (0 : ℝ) < rprev)).2
            simpa [rprev, rlast] using
              X.separated (Fin.last n)
      let u : Fin d.k → RothMvIndex (n + 2) :=
        fun s ↦ rothLastIndex (d.row s) 0
      let v : Fin d.k → RothMvIndex (n + 2) :=
        fun t ↦ rothLastIndex 0 t.val
      let L : ℝ := ∑ t : Fin d.k, max 0 (θ - δ - (t : ℝ) / rlast)
      have hrowWeightFull : ∀ s, rothMvWeight X.r (u s) ≤ δ := by
        intro s
        rw [rothMvWeight_lastIndex]
        simpa [u, rothMvWeight] using hrowWeight s
      have hdetVan := rothHasseDet_vanishesBelow_of_rowWeight_le
        hvan u v hrowWeightFull
      have hvweight : ∀ t : Fin d.k,
          rothMvWeight X.r (v t) = (t : ℝ) / rlast := by
        intro t
        rw [rothMvWeight_lastIndex]
        simp [rlast, rothMvWeight]
      simp_rw [hvweight] at hdetVan
      have hmapU : MvPolynomial.map (algebraMap ℤ ℚ) d.U =
          rothHasseDet (MvPolynomial.map (algebraMap ℤ ℚ) X.P) u v := by
        rw [d.U_def, rothHasseDet_map]
      rw [← hmapU] at hdetVan
      change rothMvVanishesBelow
        (MvPolynomial.map (algebraMap ℤ ℚ) d.U) X.q X.r L at hdetVan
      have hscaledVan0 := rothMvVanishesBelow_smul hdetVan
        ((d.V.coeff e.coeffIndex : ℤ) : ℚ)
      have hscaledVan := rothMvVanishesBelow_mul_weights hscaledVan0 d.k_pos hrpos
      have hrlarge : 16 ≤ θ * rlast := by
        have hceil : 16 / θ ≤ (⌈16 / θ⌉₊ : ℝ) := Nat.le_ceil _
        have hRlast : ⌈16 / θ⌉₊ ≤ rlast :=
          (le_max_of_le_right (le_max_right 1 ⌈16 / θ⌉₊)).trans
            (X.r_large (Fin.last (n + 1)))
        have hcast : (⌈16 / θ⌉₊ : ℝ) ≤ rlast := by exact_mod_cast hRlast
        have := hceil.trans hcast
        calc
          (16 : ℝ) = θ * (16 / θ) := by field_simp
          _ ≤ θ * rlast := mul_le_mul_of_nonneg_left this hθ.le
      have htri : θ ^ 2 / 64 ≤ L / d.k := by
        exact roth_triangular_sum_lower hθ hθone hδtheta hrlast hrlarge
          d.k_pos d.k_le
      have hsmall : 2 * τ < L / d.k := by
        have : 2 * τ < θ ^ 2 / 64 := by
          dsimp [τ]
          nlinarith [sq_pos_of_pos hθ]
        exact this.trans_le htri
      let qV' : Fin (n + 1) → ℚ := fun h ↦ X.q h.castSucc
      have hqeta : X.q = Fin.lastCases (X.q (Fin.last (n + 1))) qV' := by
        funext h
        refine Fin.lastCases ?_ (fun j ↦ ?_) h
        · exact (Fin.lastCases_last (motive := fun _ : Fin (n + 2) ↦ ℚ)
            (last := X.q (Fin.last (n + 1))) (cast := qV')).symm
        · exact (Fin.lastCases_castSucc (motive := fun _ : Fin (n + 2) ↦ ℚ)
            (last := X.q (Fin.last (n + 1))) (cast := qV') j).symm
      have hfullne :
          MvPolynomial.eval X.q
            (rothMvHasse (rothLastIndex iV aW)
              (((d.V.coeff e.coeffIndex : ℤ) : ℚ) •
                MvPolynomial.map (algebraMap ℤ ℚ) d.U)) ≠ 0 := by
        rw [hqeta]
        rw [rothMvHasse_eval_last_of_factorization _ _ _ e.scaled_factorization]
        exact mul_ne_zero hiVne haWne
      have hiweight : rothMvWeight (fun h ↦ d.k * X.r h)
          (rothLastIndex iV aW) < L / d.k := by
        rw [rothMvWeight_lastIndex]
        change rothMvWeight rV iV < τ at hiVweight
        have haWweight' : (aW : ℝ) / ((d.k : ℝ) * rlast) < τ := by
          simpa [Nat.cast_mul] using haWweight
        have hadd : rothMvWeight rV iV +
            (aW : ℝ) / (d.k * rlast) < 2 * τ := by
          nlinarith
        simpa [rV, rlast, Nat.cast_mul] using hadd.trans hsmall
      have hz := hscaledVan (rothLastIndex iV aW) hiweight
      rw [rothTranslate_coeff_eq_eval_hasse] at hz
      exact hfullne hz

private theorem roth_exists_balanced_degrees {m : ℕ}
    (d : Fin (m + 1) → ℕ) (K R : ℕ) (δ β η : ℝ)
    (hd : ∀ h, 2 ≤ d h) (hdmono : Monotone d)
    (hchain : ∀ i : Fin m, d i.castSucc ^ K < d i.succ)
    (hβ : 0 < β) (hβδ : β ≤ δ) (hη : 0 < η)
    (hβm : (m : ℝ) * β ≤ 1) (hK : 2 ≤ β * K) :
    ∃ r : Fin (m + 1) → ℕ,
      (∀ h, R ≤ r h) ∧ Antitone r ∧
      (∀ i : Fin m, (r i.succ : ℝ) ≤ δ * r i.castSucc) ∧
      (∀ h, d 0 ^ r 0 ≤ d h ^ r h) ∧
      (∑ h, r h) ≤ 2 * r 0 ∧
      (∀ h, ((d h : ℝ) ^ r h) ≤
        Real.rpow ((d 0 : ℝ) ^ r 0) (1 + η)) := by
  classical
  have hdone : ∀ h, 1 ≤ d h := fun h ↦ (by norm_num : (1 : ℕ) ≤ 2).trans (hd h)
  have hd0 : 1 < d 0 := lt_of_lt_of_le Nat.one_lt_two (hd 0)
  choose e he using fun h : Fin (m + 1) ↦ pow_unbounded_of_one_lt (d h) hd0
  let E := ∑ h, e h
  let R' := max R ⌈2 / β⌉₊
  let B := ∑ h, d h ^ R'
  obtain ⟨s₀, hs₀⟩ := pow_unbounded_of_one_lt B hd0
  obtain ⟨s₁, hs₁⟩ := exists_nat_ge ((E : ℝ) / η)
  let s := max 1 (max s₀ s₁)
  have hspos : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs₀s : s₀ ≤ s := (le_max_left s₀ s₁).trans
    (le_max_right 1 (max s₀ s₁))
  have hs₁s : s₁ ≤ s := (le_max_right s₀ s₁).trans
    (le_max_right 1 (max s₀ s₁))
  have hBpow : B < d 0 ^ s := hs₀.trans_le
    (pow_le_pow_right₀ (by omega : 1 ≤ d 0) hs₀s)
  have hEη : (E : ℝ) ≤ η * s := by
    have hs₁R : (s₁ : ℝ) ≤ s := by exact_mod_cast hs₁s
    have hηne : η ≠ 0 := hη.ne'
    calc
      (E : ℝ) = η * ((E : ℝ) / η) := by field_simp
      _ ≤ η * s₁ := mul_le_mul_of_nonneg_left hs₁ hη.le
      _ ≤ η * s := mul_le_mul_of_nonneg_left hs₁R hη.le
  have hceil : 2 / β ≤ (⌈2 / β⌉₊ : ℝ) := Nat.le_ceil _
  have hR'β : 2 ≤ β * R' := by
    have hcR : (⌈2 / β⌉₊ : ℝ) ≤ R' := by
      exact_mod_cast (le_max_right R ⌈2 / β⌉₊)
    calc
      (2 : ℝ) = β * (2 / β) := by field_simp
      _ ≤ β * (⌈2 / β⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hβ.le
      _ ≤ β * R' := mul_le_mul_of_nonneg_left hcR hβ.le
  have hR'pos : 0 < R' := by
    by_contra hnot
    have hz : R' = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hz, Nat.cast_zero, mul_zero] at hR'β
    norm_num at hR'β
  have hexists : ∀ h : Fin (m + 1), ∃ n, d 0 ^ s ≤ d h ^ n := by
    intro h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d 0 ^ s)
      (lt_of_lt_of_le Nat.one_lt_two (hd h))
    exact ⟨n, hn.le⟩
  let r : Fin (m + 1) → ℕ := fun h ↦ Nat.find (hexists h)
  have hrpow : ∀ h, d 0 ^ s ≤ d h ^ r h := fun h ↦ Nat.find_spec (hexists h)
  have hrmin : ∀ h n, d 0 ^ s ≤ d h ^ n → r h ≤ n :=
    fun h n hn ↦ Nat.find_min' (hexists h) hn
  have hrzero : r 0 = s := by
    apply le_antisymm (hrmin 0 s le_rfl)
    exact (Nat.pow_le_pow_iff_right hd0).mp (hrpow 0)
  have hR'large : ∀ h, R' ≤ r h := by
    intro h
    by_contra hnot
    have hrR : r h ≤ R' := Nat.le_of_lt (lt_of_not_ge hnot)
    have hterm : d h ^ R' ≤ B := by
      have ht := Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin (m + 1) ↦ d j ^ R')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
      simpa [B] using ht
    have hp : d h ^ r h ≤ d h ^ R' :=
      pow_le_pow_right₀ (hdone h) hrR
    exact (not_lt_of_ge ((hrpow h).trans (hp.trans hterm))) hBpow
  have hrlarge : ∀ h, R ≤ r h := fun h ↦
    (le_max_left R ⌈2 / β⌉₊).trans (hR'large h)
  have hranti : Antitone r := by
    intro i j hij
    apply hrmin j (r i)
    exact (hrpow i).trans (by
      gcongr
      exact hdmono hij)
  have hβr : ∀ h, 2 ≤ β * r h := by
    intro h
    have hcast : (R' : ℝ) ≤ r h := by exact_mod_cast hR'large h
    exact hR'β.trans (mul_le_mul_of_nonneg_left hcast hβ.le)
  have hKpos : 0 < K := by
    by_contra hnot
    have hz : K = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hz, Nat.cast_zero, mul_zero] at hK
    norm_num at hK
  have hsepβ : ∀ i : Fin m, (r i.succ : ℝ) ≤ β * r i.castSucc := by
    intro i
    let t := r i.castSucc / K + 1
    have hrit : r i.castSucc ≤ K * t := by
      dsimp [t]
      exact (Nat.lt_mul_div_succ (r i.castSucc) hKpos).le
    have hcandidate : d 0 ^ s ≤ d i.succ ^ t := by
      calc
        d 0 ^ s ≤ d i.castSucc ^ r i.castSucc := hrpow i.castSucc
        _ ≤ d i.castSucc ^ (K * t) :=
          pow_le_pow_right₀ (hdone i.castSucc) hrit
        _ = (d i.castSucc ^ K) ^ t := by rw [pow_mul]
        _ ≤ d i.succ ^ t := by gcongr; exact (hchain i).le
    have hrnext : r i.succ ≤ t := hrmin i.succ t hcandidate
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hdiv : (1 : ℝ) / K ≤ β / 2 := by
      apply (div_le_iff₀ hKreal).2
      nlinarith
    have hfirst : (r i.castSucc : ℝ) / K ≤
        β * r i.castSucc / 2 := by
      calc
        (r i.castSucc : ℝ) / K = (r i.castSucc : ℝ) * (1 / K) := by ring
        _ ≤ (r i.castSucc : ℝ) * (β / 2) := by gcongr
        _ = β * r i.castSucc / 2 := by ring
    have hsecond : (1 : ℝ) ≤ β * r i.castSucc / 2 := by
      nlinarith [hβr i.castSucc]
    calc
      (r i.succ : ℝ) ≤ (t : ℕ) := by exact_mod_cast hrnext
      _ = ((r i.castSucc / K : ℕ) : ℝ) + 1 := by simp [t]
      _ ≤ (r i.castSucc : ℝ) / K + 1 := by
        gcongr
        exact Nat.cast_div_le
      _ ≤ β * r i.castSucc := by linarith
  have hsep : ∀ i : Fin m, (r i.succ : ℝ) ≤ δ * r i.castSucc := by
    intro i
    exact (hsepβ i).trans
      (mul_le_mul_of_nonneg_right hβδ (Nat.cast_nonneg _))
  have hsum : (∑ h, r h) ≤ 2 * r 0 := by
    have htail : ∀ i : Fin m, (r i.succ : ℝ) ≤ β * r 0 := by
      intro i
      exact (hsepβ i).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hranti (Fin.zero_le i.castSucc)) hβ.le)
    have hsumR : ((∑ h, r h : ℕ) : ℝ) ≤ 2 * (r 0 : ℝ) := by
      rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_sum]
      calc
        (r 0 : ℝ) + ∑ i : Fin m, (r i.succ : ℝ) ≤
            (r 0 : ℝ) + ∑ _i : Fin m, β * r 0 := by gcongr with i; exact htail i
        _ = (r 0 : ℝ) + (m : ℝ) * (β * r 0) := by simp
        _ ≤ 2 * (r 0 : ℝ) := by
          have hr0nonneg : (0 : ℝ) ≤ r 0 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hβm hr0nonneg]
    exact_mod_cast hsumR
  have hupper : ∀ h, ((d h : ℝ) ^ r h) ≤
      Real.rpow ((d 0 : ℝ) ^ r 0) (1 + η) := by
    intro h
    have hrpos : 0 < r h := hR'pos.trans_le (hR'large h)
    have hpred : d h ^ (r h - 1) < d 0 ^ s := by
      apply lt_of_not_ge
      exact Nat.find_min (hexists h) (Nat.sub_lt (Nat.zero_lt_of_lt hrpos) Nat.zero_lt_one)
    have hstep : d h ^ r h < d 0 ^ s * d h := by
      calc
        d h ^ r h = d h ^ (r h - 1) * d h := by
          conv_lhs => rw [show r h = (r h - 1) + 1 by omega, pow_succ]
        _ < d 0 ^ s * d h := Nat.mul_lt_mul_of_pos_right hpred
          (lt_of_lt_of_le Nat.zero_lt_two (hd h))
    have heE : e h ≤ E := by
      have ht := Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin (m + 1) ↦ e j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
      simpa [E] using ht
    have hdE : d h ≤ d 0 ^ E :=
      (he h).le.trans (pow_le_pow_right₀ hd0.le heE)
    have hnat : d h ^ r h ≤ d 0 ^ (s + E) := by
      calc
        d h ^ r h ≤ d 0 ^ s * d h := hstep.le
        _ ≤ d 0 ^ s * d 0 ^ E := Nat.mul_le_mul_left _ hdE
        _ = d 0 ^ (s + E) := (pow_add _ _ _).symm
    have hexp : ((s + E : ℕ) : ℝ) ≤ (s : ℝ) * (1 + η) := by
      push_cast
      nlinarith
    calc
      (d h : ℝ) ^ r h = ((d h ^ r h : ℕ) : ℝ) := by norm_num
      _ ≤ ((d 0 ^ (s + E) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (d 0 : ℝ) ^ (s + E) := by norm_cast
      _ = Real.rpow (d 0 : ℝ) (s + E : ℕ) :=
        (Real.rpow_natCast _ _).symm
      _ ≤ Real.rpow (d 0 : ℝ) ((s : ℝ) * (1 + η)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (hdone 0) : (1 : ℝ) ≤ d 0) hexp
      _ = Real.rpow (Real.rpow (d 0 : ℝ) (s : ℝ)) (1 + η) :=
        Real.rpow_mul (by positivity) _ _
      _ = Real.rpow ((d 0 : ℝ) ^ s) (1 + η) := by
        congr 1
        exact Real.rpow_natCast _ _
      _ = Real.rpow ((d 0 : ℝ) ^ r 0) (1 + η) := by rw [hrzero]
  exact ⟨r, hrlarge, hranti, hsep, fun h ↦ by simpa [hrzero] using hrpow h,
    hsum, hupper⟩

private theorem roth_ridout_exists_approximation_chain {α p : ℝ} (hp : 0 < p)
    (A : Set ℚ)
    (hA : A ⊆ {q : ℚ | |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) p})
    (hinf : A.Infinite) (m N K : ℕ) :
    ∃ q : Fin (m + 1) → ℚ,
      (∀ h, q h ∈ A) ∧
      N < (q 0).den ∧
      ∀ h : Fin m, (q h.castSucc).den ^ K < (q h.succ).den := by
  induction m with
  | zero =>
      obtain ⟨a, ha, hN⟩ := roth_ridout_exists_approx_den_gt hp A hA hinf N
      let q : Fin 1 → ℚ := fun _ ↦ a
      exact ⟨q, fun _ ↦ ha, by simpa [q] using hN, fun h ↦ Fin.elim0 h⟩
  | succ m ih =>
      obtain ⟨q, hq, hqN, hchain⟩ := ih
      obtain ⟨a, ha, hlast⟩ := roth_ridout_exists_approx_den_gt hp A hA hinf
        ((q (Fin.last m)).den ^ K)
      let q' : Fin (m + 2) → ℚ := Fin.lastCases a q
      refine ⟨q', ?_, ?_, ?_⟩
      · intro h
        refine Fin.lastCases ?_ (fun j ↦ ?_) h
        · simpa [q'] using ha
        · simpa [q'] using hq j
      · change N < (q' (0 : Fin (m + 2))).den
        simpa only [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc by rfl,
          q', Fin.lastCases_castSucc] using hqN
      · intro h
        refine Fin.lastCases ?_ (fun j ↦ ?_) h
        · simpa [q'] using hlast
        · simpa only [q', Fin.lastCases_castSucc, Fin.succ_castSucc] using hchain j

private theorem roth_rational_vanishing_of_real_hasse_zero {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (q : Fin m → ℚ) (r : Fin m → ℕ) (θ : ℝ)
    (hzero : ∀ i : RothMvIndex m, rothMvWeight r i ≤ θ →
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ))
        (rothMvHasse i P) = 0) :
    rothMvVanishesBelow (MvPolynomial.map (algebraMap ℤ ℚ) P) q r θ := by
  intro i hi
  rw [rothTranslate_coeff_eq_eval_hasse, ← rothMvHasse_map,
    ← MvPolynomial.eval₂_eq_eval_map]
  have hcast := roth_eval₂_rat_cast (rothMvHasse i P) q
  rw [hzero i hi.le] at hcast
  norm_num at hcast
  exact_mod_cast hcast

private theorem roth_denProduct_le_rpow {m : ℕ} (q : Fin m → ℚ)
    (r : Fin m → ℕ) (Q η : ℝ) (hQ : 0 ≤ Q)
    (hupper : ∀ h, ((q h).den : ℝ) ^ r h ≤ Real.rpow Q (1 + η)) :
    (rothDenProduct q r : ℝ) ≤ Real.rpow Q ((m : ℝ) * (1 + η)) := by
  unfold rothDenProduct
  push_cast
  calc
    ∏ h, ((q h).den : ℝ) ^ r h ≤
        ∏ _h : Fin m, Real.rpow Q (1 + η) := by
      gcongr with h
      exact hupper h
    _ = (Real.rpow Q (1 + η)) ^ m := by simp
    _ = Real.rpow (Real.rpow Q (1 + η)) (m : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = Real.rpow Q ((1 + η) * (m : ℝ)) :=
      (Real.rpow_mul hQ _ _).symm
    _ = Real.rpow Q ((m : ℝ) * (1 + η)) := by ring_nf

private theorem roth_pow_le_rpow_of_le_twice (B q δ : ℝ) (S r : ℕ)
    (hB : 1 ≤ B) (hq : 0 ≤ q) (hS : S ≤ 2 * r)
    (hbase : B ^ 2 ≤ Real.rpow q δ) :
    B ^ S ≤ Real.rpow q (δ * r) := by
  calc
    B ^ S ≤ B ^ (2 * r) := pow_le_pow_right₀ hB hS
    _ = (B ^ 2) ^ r := by rw [pow_mul]
    _ ≤ (Real.rpow q δ) ^ r := by gcongr
    _ = Real.rpow (Real.rpow q δ) (r : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = Real.rpow q (δ * (r : ℝ)) := (Real.rpow_mul hq _ _).symm

private theorem roth_mul_lt_rpow (Q A B u v w : ℝ) (hQ : 1 < Q)
    (hB0 : 0 ≤ B)
    (hA : A ≤ Real.rpow Q u) (hB : B ≤ Real.rpow Q v) (huv : u + v < w) :
    A * B < Real.rpow Q w := by
  calc
    A * B ≤ Real.rpow Q u * Real.rpow Q v :=
      mul_le_mul hA hB hB0 (Real.rpow_nonneg (zero_le_one.trans hQ.le) _)
    _ = Real.rpow Q (u + v) := (Real.rpow_add (lt_trans (by norm_num) hQ) _ _).symm
    _ < Real.rpow Q w := Real.rpow_lt_rpow_of_exponent_lt hQ huv

private theorem roth_ridout_finite_approximations_small_exponent
    (α : ℝ) (hα : IsAlgebraic ℚ α) (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    {ι : Type*} (S : Finset ι) (p : ι → ℕ) (μ ν : ι → ℝ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hσ : ∑ l ∈ S, (μ l + ν l) < 2 + ε) :
    Set.Finite {q : ℚ |
      |α - (q : ℝ)| <
          1 / Real.rpow (q.den : ℝ) (2 + ε - ∑ l ∈ S, (μ l + ν l)) ∧
        ∃ a b : ι → ℕ,
          ((∏ l ∈ S, p l ^ a l : ℕ) : ℤ) ∣ q.num ∧
          (∏ l ∈ S, p l ^ b l) ∣ q.den ∧
          ∀ l ∈ S,
            Real.rpow (q.den : ℝ) (μ l) ≤ (p l : ℝ) ^ a l ∧
            Real.rpow (q.den : ℝ) (ν l) ≤ (p l : ℝ) ^ b l} := by
  classical
  let σ := ∑ l ∈ S, (μ l + ν l)
  let A : Set ℚ := {q : ℚ |
    |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) (2 + ε - σ) ∧
      ∃ a b : ι → ℕ,
        ((∏ l ∈ S, p l ^ a l : ℕ) : ℤ) ∣ q.num ∧
        (∏ l ∈ S, p l ^ b l) ∣ q.den ∧
        ∀ l ∈ S,
          Real.rpow (q.den : ℝ) (μ l) ≤ (p l : ℝ) ^ a l ∧
          Real.rpow (q.den : ℝ) (ν l) ≤ (p l : ℝ) ^ b l}
  change A.Finite
  by_contra hinf
  let γ := ε / 16
  let θ := ε / 16
  let η := ε / 16
  let aR := 2 + ε
  let a := aR - σ
  let D := (rothIntegralPolynomial α).natDegree
  let n := ⌈(((D + 2 : ℕ) : ℝ) / (2 * γ ^ 2))⌉₊
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγhalf : γ < 1 / 2 := by dsimp [γ]; linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθone : θ ≤ 1 := by dsimp [θ]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 < D := rothIntegralPolynomial_natDegree_pos hα
  have hdenom : 0 < 2 * γ ^ 2 := by positivity
  have hnceil : (((D + 2 : ℕ) : ℝ) / (2 * γ ^ 2)) ≤ n := Nat.le_ceil _
  have hnR : 0 < (n : ℝ) :=
    (div_pos (by positivity) hdenom).trans_le hnceil
  have hn : 0 < n := by exact_mod_cast hnR
  have hparamHalf : (((D + 2 : ℕ) : ℝ)) ≤ 2 * (n + 1 : ℕ) * γ ^ 2 := by
    have hbase : (((D + 2 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) * γ ^ 2 := by
      calc
        (((D + 2 : ℕ) : ℝ)) =
            (2 * γ ^ 2) * (((D + 2 : ℕ) : ℝ) / (2 * γ ^ 2)) := by
              field_simp
        _ ≤ (2 * γ ^ 2) * n := mul_le_mul_of_nonneg_left hnceil hdenom.le
        _ = 2 * (n : ℝ) * γ ^ 2 := by ring
    calc
      (((D + 2 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) * γ ^ 2 := hbase
      _ ≤ 2 * (n + 1 : ℕ) * γ ^ 2 := by
        push_cast
        nlinarith [sq_nonneg γ]
  have hparamStrict : (((D + 2 : ℕ) : ℝ)) < 4 * (n + 1 : ℕ) * γ ^ 2 := by
    have hpos : 0 < 2 * (n + 1 : ℕ) * γ ^ 2 := by positivity
    nlinarith
  obtain ⟨δ, Q, R, hδ, hδone, hQtwo, hRone, hRoth⟩ :=
    roth_lemma n θ hθ hθone
  let β := min δ (1 / (2 * (n + 1 : ℕ)))
  have hβ : 0 < β := lt_min hδ (by positivity)
  have hβδ : β ≤ δ := min_le_left _ _
  have hβn : (n : ℝ) * β ≤ 1 := by
    have hβfrac : β ≤ 1 / (2 * (n + 1 : ℕ)) := min_le_right _ _
    calc
      (n : ℝ) * β ≤ (n : ℝ) * (1 / (2 * (n + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hβfrac (Nat.cast_nonneg _)
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        push_cast
        nlinarith
  let K := ⌈2 / β⌉₊
  have hK : 2 ≤ β * K := by
    have hc : 2 / β ≤ (K : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = β * (2 / β) := by field_simp
      _ ≤ β * K := mul_le_mul_of_nonneg_left hc hβ.le
  have hKpos : 0 < K := by
    by_contra hnot
    have hz : K = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hz, Nat.cast_zero, mul_zero] at hK
    norm_num at hK
  let T := (n + 1 : ℕ) * (1 / 2 - γ)
  let g := aR * (T - θ) - (n + 1 : ℕ) * (1 + η)
  have hgform : g = ε / 16 * ((5 - ε) * (n + 1 : ℕ) - (2 + ε)) := by
    dsimp [g, aR, T, θ, η, γ]
    push_cast
    ring
  have hg : 0 < g := by
    rw [hgform]
    have hfive : 0 ≤ 5 - ε := by linarith
    have hmul : 5 - ε ≤ (5 - ε) * (n + 1 : ℕ) := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.le_add_left 1 n)
      nlinarith
    have hbracket : 0 < (5 - ε) * (n + 1 : ℕ) - (2 + ε) := by
      nlinarith
    positivity
  let H : ℕ := 8 * rothCoordinateBase α
  let C : ℝ := 8 * H * max 1 |α|
  have hH : 1 ≤ H := by
    dsimp [H]
    have := rothCoordinateBase_pos α
    omega
  have hC : 1 ≤ C := by
    dsimp [C]
    have hmax : (1 : ℝ) ≤ max 1 |α| := le_max_left _ _
    have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
    nlinarith
  obtain ⟨QH, hQH⟩ := roth_exists_rpow_threshold_of ((H : ℝ) ^ 2) hδ
  obtain ⟨QC, hQC⟩ := roth_exists_rpow_threshold_of (C ^ 2) (by positivity : 0 < g / 2)
  let N := max Q (max 2 (max QH QC))
  have hQN : Q ≤ N := le_max_left _ _
  have htwoN : 2 ≤ N :=
    (le_max_left 2 (max QH QC)).trans (le_max_right Q (max 2 (max QH QC)))
  have hQHN : QH ≤ N :=
    (le_max_left QH QC).trans (le_max_right 2 (max QH QC)) |>.trans
      (le_max_right Q (max 2 (max QH QC)))
  have hQCN : QC ≤ N :=
    (le_max_right QH QC).trans (le_max_right 2 (max QH QC)) |>.trans
      (le_max_right Q (max 2 (max QH QC)))
  have ha : 0 < a := by
    dsimp [a, aR, σ]
    linarith
  have hAsub : A ⊆ {q : ℚ |
      |α - (q : ℝ)| < 1 / Real.rpow (q.den : ℝ) a} := by
    intro q hq
    simpa [A, a] using hq.1
  obtain ⟨q, hqA, hq0N, hchain⟩ :=
    roth_ridout_exists_approximation_chain (α := α) (p := a) ha A hAsub hinf
      n N K
  have happrox : ∀ h,
      |α - (q h : ℝ)| < 1 / Real.rpow ((q h).den : ℝ) a :=
    fun h ↦ hAsub (hqA h)
  have hwit : ∀ h, ∃ av bv : ι → ℕ,
      ((∏ l ∈ S, p l ^ av l : ℕ) : ℤ) ∣ (q h).num ∧
      (∏ l ∈ S, p l ^ bv l) ∣ (q h).den ∧
      ∀ l ∈ S,
        Real.rpow ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ av l ∧
        Real.rpow ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ bv l := by
    intro h
    exact (hqA h).2
  choose av bv hav using hwit
  let d : Fin (n + 1) → ℕ := fun h ↦ (q h).den
  have hKone : 1 ≤ K := hKpos
  have hdstep : ∀ i : Fin n, d i.castSucc ≤ d i.succ := by
    intro i
    calc
      d i.castSucc = d i.castSucc ^ 1 := (pow_one _).symm
      _ ≤ d i.castSucc ^ K :=
        pow_le_pow_right₀ (q i.castSucc).pos hKone
      _ ≤ d i.succ := (hchain i).le
  have hdmono : Monotone d := Fin.monotone_iff_le_succ.mpr hdstep
  have hd0two : 2 ≤ d 0 := htwoN.trans hq0N.le
  have hd : ∀ h, 2 ≤ d h := fun h ↦ hd0two.trans (hdmono (Fin.zero_le h))
  obtain ⟨r, hrlarge, hranti, hsep, hpower, hsum, hupper⟩ :=
    roth_exists_balanced_degrees d K R δ β η hd hdmono hchain
      hβ hβδ hη hβn hK
  have hrpos : ∀ h, 0 < r h := fun h ↦
    lt_of_lt_of_le Nat.zero_lt_one (hRone.trans (hrlarge h))
  obtain ⟨c, hc, hcvan, hcbalanced, hcl1⟩ :=
    roth_ridout_exists_auxiliary_coeff α hα hrpos
      (by omega : 0 < n + 1) hγ hγhalf
      (by simpa [D] using hparamStrict) (by simpa [D] using hparamHalf)
  let P := rothMvOfCoeff c
  have hPne : P ≠ 0 := rothMvOfCoeff_ne_zero hc
  have hPdegree : rothDegreeBound P r := rothMvOfCoeff_degreeBound c
  have hPvan : rothMvVanishesBelow
      (MvPolynomial.map (algebraMap ℤ ℝ) P) (fun _h ↦ α) r T := by
    exact rothVanishesBelow_to_mv hcvan
  have hheight : (rothMvL1 P : ℝ) ≤
      Real.rpow (q 0).den (δ * r 0) := by
    have hbase : (H : ℝ) ^ 2 ≤ Real.rpow (q 0).den δ :=
      hQH _ (hQHN.trans hq0N.le)
    calc
      (rothMvL1 P : ℝ) ≤ ((H ^ (∑ h, r h) : ℕ) : ℝ) := by
        exact_mod_cast hcl1
      _ = (H : ℝ) ^ (∑ h, r h) := by norm_cast
      _ ≤ Real.rpow (q 0).den (δ * r 0) :=
        roth_pow_le_rpow_of_le_twice H (q 0).den δ (∑ h, r h) (r 0)
          (by exact_mod_cast hH) (by positivity) hsum hbase
  let Q₀ : ℝ := ((q 0).den : ℝ) ^ r 0
  have hQ₀ : 1 < Q₀ := by
    dsimp [Q₀]
    apply one_lt_pow₀
    · exact_mod_cast hd0two
    · exact (hrpos 0).ne'
  have hpowerR : ∀ h, Q₀ ≤ ((q h).den : ℝ) ^ r h := by
    intro h
    dsimp [Q₀]
    exact_mod_cast hpower h
  have herr : ∀ l : RothMvIndex (n + 1),
      ∏ h, |(q h : ℝ) - α| ^ l h ≤
        Real.rpow Q₀ (-a * rothMvWeight r l) := by
    exact roth_product_approximation_bound_of_den_power (fun _h ↦ α) q r hrpos
      a Q₀ ha.le (zero_lt_one.trans hQ₀) hpowerR happrox
  have hdenUpper : (rothDenProduct q r : ℝ) ≤
      Real.rpow Q₀ ((n + 1 : ℕ) * (1 + η)) := by
    apply roth_denProduct_le_rpow q r Q₀ η (zero_le_one.trans hQ₀.le)
    intro h
    simpa [Q₀, d] using hupper h
  let F : ℝ :=
    (((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
      ∏ _h : Fin (n + 1), max 1 |α| ^ r _h)
  have hFnonneg : 0 ≤ F := by dsimp [F]; positivity
  have hF : F ≤ Real.rpow Q₀ (g / 2) := by
    have hCbase : C ^ 2 ≤ Real.rpow (q 0).den (g / 2) :=
      hQC _ (hQCN.trans hq0N.le)
    have hCpow : C ^ (∑ h, r h) ≤
        Real.rpow (q 0).den ((g / 2) * r 0) :=
      roth_pow_le_rpow_of_le_twice C (q 0).den (g / 2) (∑ h, r h) (r 0)
        hC (by positivity) hsum hCbase
    have hraw : F ≤ C ^ (∑ h, r h) := by
      dsimp [F, C]
      rw [Finset.prod_pow_eq_pow_sum]
      have hcl1R : (rothMvL1 P : ℝ) ≤ (H : ℝ) ^ (∑ h, r h) := by
        exact_mod_cast hcl1
      calc
        ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
              max 1 |α| ^ (∑ h, r h) ≤
            ((8 : ℝ) ^ (∑ h, r h) * (H : ℝ) ^ (∑ h, r h)) *
              max 1 |α| ^ (∑ h, r h) := by
                push_cast
                gcongr
        _ = (8 * (H : ℝ) * max 1 |α|) ^ (∑ h, r h) := by
          rw [mul_pow, mul_pow]
    refine hraw.trans (hCpow.trans_eq ?_)
    dsimp [Q₀]
    calc
      Real.rpow (q 0).den ((g / 2) * r 0) =
          Real.rpow (q 0).den ((r 0 : ℝ) * (g / 2)) := by congr 1; ring
      _ = Real.rpow (Real.rpow (q 0).den (r 0 : ℝ)) (g / 2) :=
        Real.rpow_mul (by positivity) _ _
      _ = Real.rpow (((q 0).den : ℝ) ^ r 0) (g / 2) := by
        congr 1
        exact Real.rpow_natCast _ _
  have hmaster : (rothDenProduct q r : ℝ) * F <
      Real.rpow Q₀ (aR * (T - θ)) := by
    apply roth_mul_lt_rpow Q₀ (rothDenProduct q r) F
      ((n + 1 : ℕ) * (1 + η)) (g / 2) (aR * (T - θ)) hQ₀
      hFnonneg hdenUpper hF
    dsimp [g]
    nlinarith
  let s := σ * (T - θ)
  have hdiv : ∀ i : RothMvIndex (n + 1), rothMvWeight r i ≤ θ →
      ∃ G : ℕ, Real.rpow Q₀ s ≤ G ∧
        (G : ℤ) ∣ rothClearEval (rothMvHasse i P) q r := by
    intro i hi
    simpa [P, s, σ] using
      roth_ridout_exists_hasse_clear_divisor S p q r av bv μ ν c Q₀ T θ i
        hrpos hQ₀ hθ.le hμ hν hpowerR
        (fun h ↦ (hav h).1) (fun h ↦ (hav h).2.1)
        (fun h l hl ↦ (hav h).2.2 l hl |>.1)
        (fun h l hl ↦ (hav h).2.2 l hl |>.2)
        hcbalanced hi
  have hmaster' : (rothDenProduct q r : ℝ) *
        (((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
          ∏ h, max 1 |(fun _h : Fin (n + 1) ↦ α) h| ^ r h) <
      Real.rpow Q₀ (s + a * (T - θ)) := by
    rw [show s + a * (T - θ) = aR * (T - θ) by
      dsimp [s, a]
      ring]
    simpa [F] using hmaster
  have hzero := roth_ridout_hasse_eq_zero_at_rational_of_taylor_bound P
    (fun _h ↦ α) q r hrpos hPdegree T a Q₀ θ s hPvan
    ha.le hQ₀ herr hdiv hmaster'
  have hratvan := roth_rational_vanishing_of_real_hasse_zero P q r θ hzero
  let X : RothLemmaInput n δ Q R := {
    P := P
    r := r
    q := q
    P_ne := hPne
    P_degree := hPdegree
    r_large := hrlarge
    den_large := hQN.trans hq0N.le
    den_monotone := by simpa [d] using hdmono
    r_antitone := hranti
    separated := hsep
    den_power := by simpa [d] using hpower
    height := hheight
  }
  exact hRoth X hratvan

/-- **Roth's theorem with divisibility conditions.** Let $\alpha$ be a real algebraic number, let
$0 < \varepsilon \le 1$, and let $S$ be a finite index set carrying, for each $l \in S$, a natural
number $p_l$ and reals $\mu_l, \nu_l \ge 0$ with $\sigma = \sum_{l \in S} (\mu_l + \nu_l)$ less
than $2 + \varepsilon$. Then there are only finitely many rationals $q$, written in lowest terms
with numerator $n$ and denominator $d \ge 1$, such that
$|\alpha - q| < 1/d^{2 + \varepsilon - \sigma}$ and there are exponents $a_l, b_l \in \mathbb{N}$
for $l \in S$ with $\prod_{l \in S} p_l^{a_l}$ dividing $n$, $\prod_{l \in S} p_l^{b_l}$ dividing
$d$, and $d^{\mu_l} \le p_l^{a_l}$ and $d^{\nu_l} \le p_l^{b_l}$ for every $l \in S$.

Taking $S$ empty gives the usual archimedean approximation statement. -/
theorem finite_of_divisible_approximations
    (α : ℝ) (hα : IsAlgebraic ℚ α)
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    {ι : Type*} (S : Finset ι) (p : ι → ℕ) (μ ν : ι → ℝ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hσ : ∑ l ∈ S, (μ l + ν l) < 2 + ε) :
    Set.Finite {q : ℚ |
      |α - (q : ℝ)| <
          1 / Real.rpow (q.den : ℝ) (2 + ε - ∑ l ∈ S, (μ l + ν l)) ∧
        ∃ a b : ι → ℕ,
          ((∏ l ∈ S, p l ^ a l : ℕ) : ℤ) ∣ q.num ∧
          (∏ l ∈ S, p l ^ b l) ∣ q.den ∧
          ∀ l ∈ S,
            Real.rpow (q.den : ℝ) (μ l) ≤ (p l : ℝ) ^ a l ∧
            Real.rpow (q.den : ℝ) (ν l) ≤ (p l : ℝ) ^ b l} :=
  roth_ridout_finite_approximations_small_exponent α hα ε hε hεone
    S p μ ν hμ hν hσ
end MathlibExt.NumberTheory.RothAuxiliary

end

namespace ArchimedeanEDS

open Filter Real Polynomial
open scoped Topology Polynomial

private lemma rat_algebraMap (q : ℚ) : (algebraMap ℚ ℝ) q = (q : ℝ) := by simp

private lemma finite_positive_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i ∈ s, c ≤ f i := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, h⟩ := s.exists_min_image f hs
    exact ⟨min 1 (f j), lt_min zero_lt_one (hf j hj), min_le_left _ _,
      fun i hi => (min_le_right _ _).trans (h i hi)⟩
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.notMem_empty, false_implies,
      implies_true, and_true]
    exact ⟨1, zero_lt_one, le_rfl⟩

private lemma rat_den_one_le (q : ℚ) : (1 : ℝ) ≤ q.den := by
  exact_mod_cast q.den_pos

private lemma roth_lower (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, (q : ℝ) ≠ x → c ≤ |(q : ℝ) - x| * (q.den : ℝ)^3 := by
  classical
  let s : Set ℚ := {q | |x - (q : ℝ)| < 1 / (q.den : ℝ)^3}
  have h := MathlibExt.NumberTheory.RothAuxiliary.finite_of_divisible_approximations
    x hx 1 zero_lt_one le_rfl (∅ : Finset Unit) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (by simp) (by simp) (by norm_num)
  have hs : s.Finite := by
    convert h using 1
    ext q
    simp [s, show (2:ℝ)+1=↑(3:ℕ) by norm_num]
  let f (q : ℚ) : ℝ := if (q : ℝ) = x then 1 else |(q : ℝ) - x| * (q.den : ℝ)^3
  obtain ⟨c, hc, hc1, hcf⟩ := finite_positive_lower hs.toFinset f fun q _ => by
    by_cases hq : (q : ℝ) = x
    · simp [f, hq]
    · simp only [f, if_neg hq]
      exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hq)) (by positivity)
  refine ⟨c, hc, fun q hq => ?_⟩
  by_cases hmem : q ∈ s
  · simpa [f, hq] using hcf q (hs.mem_toFinset.mpr hmem)
  · have hq' : 1 / (q.den : ℝ)^3 ≤ |x - (q : ℝ)| := not_lt.mp hmem
    rw [abs_sub_comm] at hq'
    exact hc1.trans ((div_le_iff₀ (by positivity)).mp hq')

private lemma polynomial_lower (p : ℚ[X])
    (hsimple : ∀ z : ℝ, (p.map (algebraMap ℚ ℝ)).eval z = 0 →
      (p.map (algebraMap ℚ ℝ)).derivative.eval z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, |(q : ℝ)| ≤ 1 → p.eval q ≠ 0 →
      c ≤ |((p.eval q : ℚ) : ℝ)| * (q.den : ℝ)^3 := by
  classical
  let pr := p.map (algebraMap ℚ ℝ)
  let localBound (c z : ℝ) : Prop := ∀ q : ℚ, (q : ℝ) = z → pr.eval z ≠ 0 →
    c ≤ |pr.eval z| * (q.den : ℝ)^3
  have near (x : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 x, localBound c z := by
    by_cases hx : pr.eval x = 0
    · have hs := hsimple x hx
      have hp : p ≠ 0 := by
        intro h0
        apply hs
        simp [h0]
      have hxa : IsAlgebraic ℚ x := ⟨p, hp, by simpa [pr, aeval_def, eval_map] using hx⟩
      obtain ⟨d, hd, hroth⟩ := roth_lower x hxa
      obtain ⟨g, hg⟩ := (dvd_iff_isRoot.mpr hx : X - C x ∣ pr)
      have hgx : g.eval x ≠ 0 := by
        change pr.derivative.eval x ≠ 0 at hs
        rw [hg, derivative_mul] at hs
        simpa using hs
      have hgcont : Continuous fun z : ℝ => |g.eval z| := g.continuous.abs
      have hgp : 0 < |g.eval x| / 2 := by positivity
      refine ⟨(|g.eval x| / 2) * d, mul_pos hgp hd, ?_⟩
      have hnear : ∀ᶠ z in 𝓝 x, |g.eval x| / 2 < |g.eval z| :=
        hgcont.continuousAt (Ioi_mem_nhds (by linarith [abs_pos.mpr hgx]))
      filter_upwards [hnear] with z hz q hq heval
      have hqx : (q : ℝ) ≠ x := by
        intro h
        exact heval (hq ▸ h ▸ hx)
      have hlo := hroth q hqx
      rw [hq] at hlo
      rw [hg, eval_mul, eval_sub, eval_X, eval_C, abs_mul]
      calc
        _ ≤ |g.eval z| * (|z - x| * (q.den : ℝ)^3) :=
          mul_le_mul hz.le hlo hd.le (abs_nonneg _)
        _ = _ := by ring
    · let c := |pr.eval x| / 2
      have hc : 0 < c := by dsimp [c]; positivity
      have hcont : Continuous fun z : ℝ => |pr.eval z| := pr.continuous.abs
      have hnear : ∀ᶠ z in 𝓝 x, c < |pr.eval z| :=
        hcont.continuousAt (Ioi_mem_nhds (by dsimp [c]; linarith [abs_pos.mpr hx]))
      refine ⟨c, hc, ?_⟩
      filter_upwards [hnear] with z hz q _ _
      exact hz.le.trans (le_mul_of_one_le_right (abs_nonneg _)
        (one_le_pow₀ (rat_den_one_le q)))
  choose c hc hn using near
  obtain ⟨s, -, hcover⟩ := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).elim_nhds_subcover
    (fun x => {z | localBound (c x) z}) (fun x _ => hn x)
  obtain ⟨d, hd, -, hmin⟩ := finite_positive_lower s c fun x _ => hc x
  refine ⟨d, hd, fun q hq hqne => ?_⟩
  obtain ⟨x, hx, hloc⟩ := Set.mem_iUnion₂.mp (hcover (abs_le.mp hq))
  have heval : pr.eval (q : ℝ) = ((p.eval q : ℚ) : ℝ) := by
    simpa only [pr, rat_algebraMap] using eval_map_apply (algebraMap ℚ ℝ) q
  rw [← heval]
  exact (hmin x hx).trans (hloc q rfl (heval ▸ by exact_mod_cast hqne))

end ArchimedeanEDS
namespace ArchimedeanEDS

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial

private def chordSum {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b t : R) : R :=
  2*(a+t*b)*(a*t) + E.b₂*(a*t)*b + E.b₄*(a+t*b)*b + E.b₆*b^2

private def chordProd {R : Type*} [CommRing R] (E : WeierstrassCurve R) (a b t : R) : R :=
  (a*t)^2 - E.b₄*(a*t)*b - E.b₆*(a+t*b)*b - E.b₈*b^2

private lemma chord_identity {E : WeierstrassCurve ℚ} {u v t w a b c d : ℚ}
    (hu : E.toAffine.Nonsingular u v) (ht : E.toAffine.Nonsingular t w)
    (ha : E.toAffine.Nonsingular a b) (hc : E.toAffine.Nonsingular c d)
    (hp : Point.some u v hu + Point.some t w ht = Point.some a b ha)
    (hm : Point.some u v hu - Point.some t w ht = Point.some c d hc) :
    u ≠ t ∧ (u-t)^2*a^2 = chordSum E u 1 t * a - chordProd E u 1 t := by
  obtain ⟨s, hsn, hs⟩ := (Point.some u v hu).sym2x_add_sub_eq_addSubMap_sym2x (Point.some t w ht)
  rw [hp, hm, Point.sym2x_some_some, Point.addSubMap_sym2x_some_some] at hs
  have h0 := congrFun hs (0 : Fin 3)
  have h1 := congrFun hs (1 : Fin 3)
  have h2 := congrFun hs (2 : Fin 3)
  simp [chordSum, chordProd] at h0 h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · intro h
    apply hsn
    simpa [h] using h2
  · linear_combination a*h1 - h0 - a^2*h2

private lemma chord_identity_real {E : WeierstrassCurve ℚ} {u t a : ℚ}
    (h : (u-t)^2*a^2 = chordSum E u 1 t * a - chordProd E u 1 t) :
    ((u:ℝ)-(t:ℝ))^2*(a:ℝ)^2 =
      chordSum (E.map (algebraMap ℚ ℝ)) (u:ℝ) 1 (t:ℝ) * (a:ℝ) -
        chordProd (E.map (algebraMap ℚ ℝ)) (u:ℝ) 1 (t:ℝ) := by
  have hc := congrArg (algebraMap ℚ ℝ) h
  simpa [chordSum, chordProd, map_ofNat, rat_algebraMap] using hc

private lemma chart_bound (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) (rev : Bool) (k : ℕ)
    (t : ℚ) (ht : branch E t 1 ≠ 0) :
    let F := E.map (algebraMap ℚ ℝ)
    let p := dupChart F rev k
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q : ℚ) (u a : ℝ), |(q : ℝ)| ≤ 1 →
      p.2.eval (q:ℝ) ≠ 0 → p.1.eval (q:ℝ) = u * p.2.eval (q:ℝ) → u ≠ (t:ℝ) →
      (u-(t:ℝ))^2*a^2 = chordSum F u 1 t * a - chordProd F u 1 t →
      max 1 |a| ≤ K * (q.den : ℝ)^6 := by
  intro F p
  let pp := dupChart E rev k
  let f := pp.1 - C t * pp.2
  have hmap := map_dupChart (algebraMap ℚ ℝ) E rev k
  have hf : f.map (algebraMap ℚ ℝ) = p.1 - C (t:ℝ) * p.2 := by
    have h1 := congrArg Prod.fst hmap
    have h2 := congrArg Prod.snd hmap
    change pp.1.map (algebraMap ℚ ℝ) = p.1 at h1
    change pp.2.map (algebraMap ℚ ℝ) = p.2 at h2
    simp [f, h1, h2]
  have hfΔ : F.Δ ≠ 0 := by
    simp [F, map_Δ, hΔ]
  have hfbr : branch F (t:ℝ) 1 ≠ 0 := by
    have hnt : (algebraMap ℚ ℝ) (branch E t 1) ≠ 0 :=
      by
        simpa only [map_zero] using (FaithfulSMul.algebraMap_injective ℚ ℝ).ne ht
    simpa [F, branch, rat_algebraMap, map_ofNat] using hnt
  obtain ⟨c, hc, hlow⟩ := polynomial_lower f (by
    rw [hf]
    exact chart_simple F hfΔ rev k t hfbr)
  let S (z : ℝ) := chordSum F (p.1.eval z) (p.2.eval z) t
  let N (z : ℝ) := chordProd F (p.1.eval z) (p.2.eval z) t
  have hcont : Continuous (fun z => |S z| + |N z|) := by
    unfold S N chordSum chordProd
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).bddAbove_image hcont.continuousOn
  let K := max 1 (M/c^2)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, fun q u a hq hb hu hut hh => ?_⟩
  let z : ℝ := q
  let D := p.1.eval z - (t:ℝ)*p.2.eval z
  have hD : D = (u-(t:ℝ))*p.2.eval z := by
    dsimp [D, z]
    rw [hu]
    ring
  have hDn : D ≠ 0 := hD ▸ mul_ne_zero (sub_ne_zero.mpr hut) hb
  have heval : ((f.eval q : ℚ) : ℝ) = D := by
    have h := eval_map_apply (algebraMap ℚ ℝ) (p := f) q
    rw [hf, rat_algebraMap, eval_sub, eval_mul, eval_C] at h
    exact h.symm
  have hlowq := hlow q hq (by
    intro h
    apply hDn
    rw [← heval, h, Rat.cast_zero])
  rw [heval] at hlowq
  have hd : 1 ≤ (q.den : ℝ)^6 := one_le_pow₀ (rat_den_one_le q)
  have hmax : 1 ≤ K * (q.den : ℝ)^6 :=
    hK.trans (le_mul_of_one_le_right (by linarith) hd)
  refine max_le hmax ?_
  by_cases ha : |a| ≤ 1
  · exact ha.trans hmax
  have ha1 : 1 ≤ |a| := (lt_of_not_ge ha).le
  have hap : 0 < |a| := by linarith
  have hsum : S z = p.2.eval z ^ 2 * chordSum F u 1 t := by
    unfold S chordSum
    rw [show p.1.eval z = u * p.2.eval z from hu]
    ring
  have hprod : N z = p.2.eval z ^ 2 * chordProd F u 1 t := by
    unfold N chordProd
    rw [show p.1.eval z = u * p.2.eval z from hu]
    ring
  have heq : D^2*a^2 = S z * a - N z := by
    rw [hD, hsum, hprod]
    linear_combination p.2.eval z ^ 2 * hh
  have hab : D^2 * |a|^2 ≤ (|S z|+|N z|)*|a| := by
    calc
      _ = |D^2*a^2| := by
        rw [sq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg a))]
      _ = |S z * a - N z| := by rw [heq]
      _ ≤ |S z * a| + |N z| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, add_mul]
        exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) ha1) _
  have hab' : D^2 * |a| ≤ |S z|+|N z| := by
    apply le_of_mul_le_mul_right _ hap
    nlinarith only [hab]
  have hsz : |S z| + |N z| ≤ M := hM ⟨z, abs_le.mp hq, rfl⟩
  have hd2 : c^2 ≤ D^2 * (q.den : ℝ)^6 := by
    calc
      _ ≤ (|D| * (q.den : ℝ)^3)^2 := pow_le_pow_left₀ hc.le hlowq 2
      _ = _ := by rw [mul_pow, sq_abs]; ring
  have htotal : c^2 * |a| ≤ M * (q.den : ℝ)^6 := by
    calc
      _ ≤ (D^2 * (q.den : ℝ)^6) * |a| := mul_le_mul_of_nonneg_right hd2 hap.le
      _ = (D^2 * |a|) * (q.den : ℝ)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hab'.trans hsz) (by positivity)
  calc
    |a| ≤ (M/c^2) * (q.den : ℝ)^6 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
      simpa [mul_comm] using htotal
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ArchimedeanEDS
namespace ArchimedeanEDS

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Height Real
open scoped Polynomial

private lemma log_den_le_height (q : ℚ) : Real.log (q.den : ℝ) ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (by positivity) (by exact_mod_cast (le_max_right q.num.natAbs q.den))

private lemma eval_real_chart (E : WeierstrassCurve ℚ) (rev : Bool) (k : ℕ) (q : ℚ) :
    let pp := dupChart E rev k
    let p := dupChart (E.map (algebraMap ℚ ℝ)) rev k
    p.1.eval (q : ℝ) = ((pp.1.eval q : ℚ) : ℝ) ∧
      p.2.eval (q : ℝ) = ((pp.2.eval q : ℚ) : ℝ) := by
  intro pp p
  have hh := map_dupChart (algebraMap ℚ ℝ) E rev k
  have h1 : pp.1.map (algebraMap ℚ ℝ) = p.1 := congrArg Prod.fst hh
  have h2 : pp.2.map (algebraMap ℚ ℝ) = p.2 := congrArg Prod.snd hh
  constructor
  · simpa only [h1, rat_algebraMap] using eval_map_apply (algebraMap ℚ ℝ) (p := pp.1) q
  · simpa only [h2, rat_algebraMap] using eval_map_apply (algebraMap ℚ ℝ) (p := pp.2) q

private lemma orbit_bound (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) (P : E.toAffine.Point)
    (X : ℕ → ℚ)
    (hX : ∀ n : ℕ, 0 < n → ∃ (v : ℚ) (hv : E.toAffine.Nonsingular (X n) v),
      n • P = Point.some (X n) v hv)
    (k r : ℕ) (hr : 0 < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, 0 < m → r < 2^k*m →
      Real.log (max 1 |(X (2^k*m+r) : ℝ)|) ≤ D + 6 * logHeight₁ (X m) := by
  let M : ℕ := 2^k
  have hM : 0 < M := by positivity
  let t := X r
  obtain ⟨w, hw, hR⟩ := hX r hr
  have hbr : branch E t 1 ≠ 0 := by
    intro hzero
    have hy : w = E.toAffine.negY t w := (Affine.den_duplication_eq_zero_iff hw.1).mp
      (by simpa [branch] using hzero)
    obtain ⟨v, hv, hR2⟩ := hX (r+r) (by omega)
    rw [add_nsmul, hR, Point.add_self_of_Y_eq hy] at hR2
    exact (Point.some_ne_zero hv) hR2.symm
  obtain ⟨K0, hK0, hb0⟩ := chart_bound E hΔ false k t hbr
  obtain ⟨K1, hK1, hb1⟩ := chart_bound E hΔ true k t hbr
  let K := max K0 K1
  have hK : 1 ≤ K := hK0.trans (le_max_left _ _)
  refine ⟨Real.log K, Real.log_nonneg hK, ?_⟩
  intro m hm hmr
  change r < M*m at hmr
  let j := M*m
  let u := X j
  let a := X (j+r)
  obtain ⟨v, hv, hT⟩ := hX j (Nat.mul_pos hM hm)
  obtain ⟨b, hab, hplus⟩ := hX (j+r) (by dsimp [j]; omega)
  obtain ⟨d, hd, hminus⟩ := hX (j-r) (by dsimp [j]; omega)
  have hplus' : Point.some u v hv + Point.some t w hw = Point.some a b hab := by
    rw [← hT, ← hR, ← add_nsmul]
    exact hplus
  have hminus' : Point.some u v hv - Point.some t w hw = Point.some (X (j-r)) d hd := by
    rw [← hT, ← hR, ← hminus]
    simpa only [sub_eq_add_neg] using (sub_nsmul P (show r ≤ j from hmr.le)).symm
  obtain ⟨hut, hch⟩ := chord_identity hv hw hab hd hplus' hminus'
  have hchR := chord_identity_real hch
  have hutR : (u:ℝ) ≠ (t:ℝ) := by exact_mod_cast hut
  obtain ⟨y, hy, hQ⟩ := hX m hm
  have hbase : ∃ (rev : Bool) (q s : ℚ), s ≠ 0 ∧ |(q:ℝ)| ≤ 1 ∧
      logHeight₁ q = logHeight₁ (X m) ∧ (if rev then (1,q) else (q,1)) =
        (s*(m • P).xRep 0,s*(m • P).xRep 1) := by
    by_cases hh : |(X m : ℝ)| ≤ 1
    · exact ⟨false, X m, 1, one_ne_zero, hh, rfl, by simp [hQ]⟩
    · have hmne : X m ≠ 0 := by
        intro e
        simp [e] at hh
      refine ⟨true, (X m)⁻¹, (X m)⁻¹, inv_ne_zero hmne, ?_, logHeight₁_inv _, ?_⟩
      · rw [Rat.cast_inv, abs_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge hh)
      · simp [hQ, hmne]
  obtain ⟨rev, q, s, hs, hq, hqHeight, hbase⟩ := hbase
  obtain ⟨z, hz, hzEq⟩ := dupIter_xRep (m • P) s hs k
  have he := eval_dupChart E rev k q
  rw [hbase, hzEq, ← mul_smul] at he
  change _ = (z * (j • P).xRep 0,z * (j • P).xRep 1) at he
  rw [hT] at he
  simp only [Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := eval_real_chart E rev k q
  have hr1 : (dupChart (E.map (algebraMap ℚ ℝ)) rev k).1.eval (q:ℝ) = (z:ℝ)*(u:ℝ) := by
    rw [he1, he.1, Rat.cast_mul]
  have hr2 : (dupChart (E.map (algebraMap ℚ ℝ)) rev k).2.eval (q:ℝ) = (z:ℝ) := by
    rw [he2, he.2]
  have hpne : (dupChart (E.map (algebraMap ℚ ℝ)) rev k).2.eval (q:ℝ) ≠ 0 := by
    rw [hr2]
    exact_mod_cast hz
  have hr1' : (dupChart (E.map (algebraMap ℚ ℝ)) rev k).1.eval (q:ℝ) =
      (u:ℝ)*(dupChart (E.map (algebraMap ℚ ℝ)) rev k).2.eval (q:ℝ) := by
    rw [hr1, hr2, mul_comm]
  have hsize : max 1 |(a:ℝ)| ≤ K * (q.den : ℝ)^6 := by
    cases rev
    · exact (hb0 q u a hq hpne hr1' hutR hchR).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hb1 q u a hq hpne hr1' hutR hchR).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  calc
    Real.log (max 1 |(a:ℝ)|) ≤ Real.log (K * (q.den : ℝ)^6) :=
      Real.log_le_log (by positivity) hsize
    _ = Real.log K + 6 * Real.log (q.den : ℝ) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      norm_num
    _ ≤ Real.log K + 6 * logHeight₁ (X m) := by
      rw [← hqHeight]
      linarith [log_den_le_height q]

end ArchimedeanEDS
namespace ArchimedeanEDS

open Filter Real WeierstrassCurve WeierstrassCurve.Affine Height
open scoped Topology BigOperators

private lemma orbit_limit (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) (P : E.toAffine.Point)
    (X : ℕ → ℚ)
    (hX : ∀ n : ℕ, 0 < n → ∃ (v : ℚ) (hv : E.toAffine.Nonsingular (X n) v),
      n • P = Point.some (X n) v hv) :
    Tendsto (fun n : ℕ => Real.log (max 1 |(X n : ℝ)|) / (n:ℝ)^2) atTop (𝓝 0) := by
  classical
  let : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨C, hC, hHeight⟩ := height_bound P
  have height (n : ℕ) (hn : 0 < n) : logHeight₁ (X n) ≤ C * (n:ℝ)^2 := by
    obtain ⟨v, hv, he⟩ := hX n hn
    have h := hHeight n
    rw [he, Point.mwHeight_eq_logHeight₁] at h
    exact h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (12 * C / ε)
  let M : ℕ := 2^k
  have hM : 0 < M := by positivity
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hkM : (k:ℝ) < M := by exact_mod_cast k.lt_two_pow_self
  have hεM : 6*C < (ε/2) * (M:ℝ)^2 := by
    have h := (div_lt_iff₀ hε).mp (hk.trans hkM)
    have hh : (M:ℝ) ≤ (M:ℝ)^2 := by nlinarith
    have h' := mul_le_mul_of_nonneg_left hh hε.le
    linarith
  have obs (r : ℕ) (hr : 0 < r) := orbit_bound E hΔ P X hX k r hr
  let D (r : ℕ) := if hr : 0 < r then (obs r hr).choose else 0
  have hD (r : ℕ) : 0 ≤ D r := by
    by_cases hr : 0 < r
    · simpa only [D, dif_pos hr] using (obs r hr).choose_spec.1
    · simp [D, hr]
  have hbound (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (hj : r < M*m) :
      Real.log (max 1 |(X (M*m+r) : ℝ)|) ≤ D r + 6 * logHeight₁ (X m) := by
    simpa only [D, dif_pos hr] using (obs r hr).choose_spec.2 m hm hj
  let S := Finset.Icc 1 M
  let B := ∑ r ∈ S, D r
  obtain ⟨N, hN⟩ := exists_nat_gt (2*B/ε)
  refine ⟨max N (2*M+1), fun n hn => ?_⟩
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hMn : 2*M+1 ≤ n := (le_max_right _ _).trans hn
  let m := (n-1)/M
  let r := (n-1)%M+1
  have hn0 : 0 < n := by omega
  have hr : 0 < r := by dsimp [r]; omega
  have hrM : r ≤ M := Nat.succ_le_of_lt (Nat.mod_lt _ hM)
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hm : 0 < m := by omega
  have hj : r < M*m := by
    have hh := Nat.mul_le_mul_left M hm2
    omega
  have hnEq : M*m+r = n := by
    have hh := Nat.mod_add_div (n-1) M
    dsimp only [m, r]
    omega
  have hlog := hbound r m hr hm hj
  rw [hnEq] at hlog
  have hDsmall : D r ≤ B :=
    Finset.single_le_sum (f := D) (fun i _ => hD i) (Finset.mem_Icc.mpr ⟨hr, hrM⟩)
  have hlogn : 0 ≤ Real.log (max 1 |(X n : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hnReal : 0 < (n:ℝ) := by exact_mod_cast hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlogn (by positivity))]
  apply (div_lt_iff₀ (sq_pos_of_pos hnReal)).mpr
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hN' := (div_lt_iff₀ hε).mp (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hNn))
  have hB : B < ε/2 * (n:ℝ)^2 := by
    have hn2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hn2 hε.le]
  have hmn : (M:ℝ)*(m:ℝ) ≤ n := by
    exact_mod_cast (show M*m ≤ n by omega)
  have hmn2 : (M:ℝ)^2*(m:ℝ)^2 ≤ (n:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hmn 2
  have hmul := mul_le_mul_of_nonneg_right hεM.le (sq_nonneg (m:ℝ))
  have hmul' := mul_le_mul_of_nonneg_left hmn2 (by positivity : 0 ≤ ε/2)
  nlinarith only [hlog, hDsmall, hB, hmul, hmul', height m hm]

end ArchimedeanEDS

theorem OMA.solution : OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro E x y hΔ hE hnz
  dsimp only
  let X (n : ℕ) := (E.φ (n : ℤ)).evalEval x y / ((E.ψ (n : ℤ)).evalEval x y)^2
  let h := (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hE
  let P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y h
  have hcoords (n : ℕ) (hn : 0 < n) : ∃ (v : ℚ) (hv : E.toAffine.Nonsingular (X n) v),
      n • P = WeierstrassCurve.Affine.Point.some (X n) v hv :=
    ArchimedeanEDS.polynomial_coordinates E x y hΔ hE hnz n hn
  change Filter.Tendsto (fun n : ℕ => Real.log (max 1 |(X n : ℝ)|) / (n : ℝ)^2)
    Filter.atTop (nhds 0)
  exact ArchimedeanEDS.orbit_limit E hΔ P X hcoords
