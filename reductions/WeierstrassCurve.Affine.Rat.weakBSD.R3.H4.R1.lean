import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

/-!
# Detecting rational rank by finite characters and small height boxes

The logarithmic x-height formulas through the approximate parallelogram law are
adapted from the merged rational Mordell–Weil proof by @nijv (Michael Stoll and
Mathlib contributors, Apache-2.0). The lower certificate generalizes the
finite-character idea in board notes 514082 and 516438. The height-box
estimate below uses only the upper parallelogram inequality.
-/

namespace WeierstrassCurve.Affine

section MLFormula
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

end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]

lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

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

end MLPoint
end Point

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

variable (W)
lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (logHeight P.xRep + logHeight Q.xRep)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]

theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |logHeight (P + Q).xRep + logHeight (P - Q).xRep - 2 * (logHeight P.xRep + logHeight Q.xRep)| ≤ C := by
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

end WeierstrassCurve.Affine

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1

/-- A single binary character table, trivial on torsion, certifies integral independence.
Dividing an integral relation by two may leave a torsion sum; this is why the
characters must annihilate torsion at every stage of the descent. -/
theorem independent_of_characters {A : Type*} [AddCommGroup A] {r : ℕ} (v : Fin r → A)
    (h : ∀ i : Fin r, ∃ χ : A →+ ZMod 2,
      (∀ (x : A) (k : ℤ), k ≠ 0 → k • x = 0 → χ x = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0) : LinearIndependent ℤ v := by
  have descent (N : ℕ) : ∀ (a : Fin r → ℤ) (k : ℤ), k ≠ 0 →
      k • (∑ j, a j • v j) = 0 → ∀ i : Fin r, (a i).natAbs = N → a i = 0 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a k hk ha i hN
      by_contra ne
      have even (j : Fin r) : (2 : ℤ) ∣ a j := by
        obtain ⟨χ, tor, table⟩ := h j
        have eq := tor _ k hk ha
        simp only [map_sum, map_zsmul, table, smul_ite, smul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, zsmul_eq_mul, mul_one] at eq
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a j) 2).mp eq
      choose b hb using even
      have scaled : (k * 2) • (∑ j, b j • v j) = 0 := by
        rw [mul_smul, Finset.smul_sum]
        simpa only [hb, mul_smul] using ha
      have hpos : 0 < (b i).natAbs := Int.natAbs_pos.mpr (fun z => ne (by rw [hb i,z,mul_zero]))
      have he := congrArg Int.natAbs (hb i)
      rw [Int.natAbs_mul] at he
      change (a i).natAbs = 2 * (b i).natAbs at he
      have z := ih (b i).natAbs (by omega) b (k*2) (mul_ne_zero hk (by decide)) scaled i rfl
      exact ne (by rw [hb i, z, mul_zero])
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  exact descent _ a 1 one_ne_zero (by simp [ha]) i rfl

section Height
variable {A : Type*} [AddCommGroup A] (h : A → ℝ) {c : ℝ}
  (hp : ∀ x y, h (x + y) + h (x - y) ≤ 2 * (h x + h y) + c)
include hp

/-- A bound for the discrete second difference gives quadratic growth on each ray. -/
theorem height_multiples (x : A) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ k : ℕ, h (k • x) ≤ D * (k + 1 : ℝ)^2 := by
  let D := |h 0| + |h x| + |c| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h0 : h 0 ≤ D := by dsimp [D]; linarith [le_abs_self (h (0:A)), abs_nonneg (h x), abs_nonneg c]
  have hx : h x - h 0 ≤ 2 * D := by
    dsimp [D]; linarith [le_abs_self (h x), neg_abs_le (h (0:A)), abs_nonneg (h (0:A)), abs_nonneg (h x), abs_nonneg c]
  have hstep : 2 * h x + c ≤ 2 * D := by
    dsimp [D]; linarith [le_abs_self (h x), le_abs_self c, abs_nonneg c, abs_nonneg (h (0:A))]
  have diff (k : ℕ) : h ((k+1) • x) - h (k • x) ≤ 2 * D * (k+1 : ℝ) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have step := hp ((k+1) • x) x
      have sub : (k+1) • x - x = k • x := by rw [succ_nsmul, add_sub_cancel_right]
      rw [← succ_nsmul, sub] at step
      push_cast
      linarith
  refine ⟨D,hD,fun k => ?_⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have step := diff k
    push_cast
    nlinarith

/-- A single quadratic height scale works over a whole box of coefficients. -/
theorem height_box {r : ℕ} (v : Fin r → A) (hn : ∀ x, 0 ≤ h x) (s : Finset (Fin r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 0 < B → ∀ t : Fin r → Fin B,
      h (∑ i ∈ s, (t i).val • v i) ≤ C * (B : ℝ)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨h 0 + 1, by linarith [hn 0], ?_⟩
    intro B hB t
    simp only [Finset.sum_empty]
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (B:ℝ)^2 by nlinarith) (hn 0)]
  | @insert i s hi ih =>
    obtain ⟨C,hC,hs⟩ := ih
    obtain ⟨D,hD,hd⟩ := height_multiples h hp (v i)
    refine ⟨2 * (D+C) + |c|, by linarith [abs_nonneg c], ?_⟩
    intro B hB t
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
    have ht : ((t i).val : ℝ) + 1 ≤ B := by exact_mod_cast (t i).isLt
    have hpow : (((t i).val:ℝ)+1)^2 ≤ (B:ℝ)^2 := by gcongr
    have hbnd := (hd (t i).val).trans (mul_le_mul_of_nonneg_left hpow hD)
    rw [Finset.sum_insert hi]
    have add := hp ((t i).val • v i) (∑ j ∈ s, (t j).val • v j)
    have off := hn ((t i).val • v i - ∑ j ∈ s, (t j).val • v j)
    have e := hs B hB t
    have hc := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (B:ℝ)^2 by nlinarith) (abs_nonneg c)
    linarith [le_abs_self c]

/-- An independent d-tuple supplies B^d distinct rational points in a height box. -/
theorem independent_boxes {d : ℕ} (v : Fin d → A) (hv : LinearIndependent ℤ v)
    (hn : ∀ x, 0 ≤ h x) : ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B →
      ∃ S : Finset A, S.card = B^d ∧ ∀ x ∈ S, h x ≤ C * (B:ℝ)^2 := by
  classical
  obtain ⟨C,hC,hb⟩ := height_box h hp v hn Finset.univ
  refine ⟨C,hC,fun B hB => ?_⟩
  let f (t : Fin d → Fin B) := ∑ i, (t i).val • v i
  have inj : Function.Injective f := by
    intro t u eq
    have hz : ∑ i, ((t i).val : ℤ) • v i = ∑ i, ((u i).val : ℤ) • v i := by simpa [f] using eq
    have same := Fintype.linearIndependent_iffₛ.mp hv _ _ hz
    exact funext fun i => Fin.ext (by exact_mod_cast same i)
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ inj], ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
  rintro _ t rfl
  exact hb B hB t
end Height

/-- At analytic order r, a binary character table of size r can be realized on
rational points. The characters vanish on torsion, so finite-order points
cannot account for any of the detected directions. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    ∃ v : Fin r → E.Point, ∀ i : Fin r, ∃ χ : E.Point →+ ZMod 2,
      (∀ (P : E.Point) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0

/-- On every quadratic height scale there is a radius at which fewer than
B^(r+1) rational points fit. The height is the naive projective logarithmic
height of the x-coordinate, including the point at infinity. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    ∀ C : ℝ, 0 < C → ∃ B : ℕ, 0 < B ∧ ∀ S : Finset E.Point,
      (∀ P ∈ S, Height.logHeight P.xRep ≤ C * (B : ℝ)^2) → S.card < B^(r+1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H4 := by
  intro characters counts E _ L r hL hr order
  obtain ⟨v,hv⟩ := characters E L r hL hr order
  have lower : (r : Cardinal) ≤ Module.rank ℤ E.Point :=
    natCast_le_rank_iff.mpr ⟨v, independent_of_characters v hv⟩
  have upper : Module.rank ℤ E.Point ≤ (r : Cardinal) := by
    by_contra! large
    have next : ((r+1 : ℕ) : Cardinal) ≤ Module.rank ℤ E.Point := by simpa using large
    obtain ⟨w,hw⟩ := exists_linearIndependent_of_le_rank next
    obtain ⟨c,hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
    let h (P : E.Point) := Height.logHeight P.xRep
    have par (P Q : E.Point) : h (P+Q) + h (P-Q) ≤ 2 * (h P + h Q) + c := by
      have e := (abs_le.mp (hc P Q)).2
      dsimp [h]
      linarith
    obtain ⟨C,hC,box⟩ := independent_boxes h par w hw (fun P => Height.logHeight_nonneg P.xRep)
    obtain ⟨B,hB,bound⟩ := counts E L r hL hr order C hC
    obtain ⟨S,size,hS⟩ := box B hB
    exact (bound S hS).ne size
  simp [Module.finrank, le_antisymm upper lower]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
