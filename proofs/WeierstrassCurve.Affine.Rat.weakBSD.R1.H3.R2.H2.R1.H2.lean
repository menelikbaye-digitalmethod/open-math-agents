import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Parts A & B of the 2-descent finiteness proof for Sha(E/ℚ)[2]. -/

namespace OMA.WeakBSDB5

open CategoryTheory WeierstrassCurve WeierstrassCurve.Affine ContinuousCohomology
open IsDedekindDomain NumberField Polynomial
open scoped Classical

abbrev Kbar := AlgebraicClosure ℚ

section ShortWeierstrass

variable (A B : ℤ)

abbrev curve : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩

lemma curve_baseChange_eq :
    (curve A B)⁄Kbar = (⟨0, 0, 0, (A : Kbar), (B : Kbar)⟩ : WeierstrassCurve.Affine Kbar) := by
  ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

lemma equation_iff_short (x y : Kbar) :
    ((curve A B)⁄Kbar).Equation x y ↔ y ^ 2 = x ^ 3 + (A : Kbar) * x + (B : Kbar) := by
  rw [WeierstrassCurve.Affine.equation_iff, curve_baseChange_eq]
  simp

lemma negY_short (x y : Kbar) : ((curve A B)⁄Kbar).negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, curve_baseChange_eq]
  simp

lemma nonsingular_iff_short (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (x y : Kbar) :
    ((curve A B)⁄Kbar).Nonsingular x y ↔ y ^ 2 = x ^ 3 + (A : Kbar) * x + (B : Kbar) := by
  rw [← equation_iff_short]
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).symm
  rw [curve_baseChange_eq]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) ≠ 0 := by
    exact_mod_cast hΔ
  have h16 : (-16 : Kbar) ≠ 0 := by norm_num
  convert mul_ne_zero h16 hcast using 1
  push_cast
  ring

lemma exists_cubic_roots (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ e₁ e₂ e₃ : Kbar,
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      e₁ + e₂ + e₃ = 0 ∧
      e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar) ∧
      e₁ * e₂ * e₃ = -(B : Kbar) := by
  let p : Kbar[X] := X ^ 3 + C (A : Kbar) * X + C (B : Kbar)
  have hp_deg : p.natDegree = 3 := by
    have h1 : (X ^ 3 : Kbar[X]).natDegree = 3 := natDegree_X_pow 3
    have h2 : (C (A : Kbar) * X + C (B : Kbar) : Kbar[X]).natDegree ≤ 1 := by
      calc (C (A : Kbar) * X + C (B : Kbar)).natDegree
          ≤ max (C (A : Kbar) * X).natDegree (C (B : Kbar)).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C])
        _ = 1 := by norm_num
    rw [show p = X ^ 3 + (C (A : Kbar) * X + C (B : Kbar)) by ring]
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp_ne : p ≠ 0 := by intro h; rw [h] at hp_deg; simp at hp_deg
  obtain ⟨e₁, he₁⟩ := IsAlgClosed.exists_root p (by rw [degree_eq_natDegree hp_ne, hp_deg]; decide)
  have hpe₁ : e₁ ^ 3 + (A : Kbar) * e₁ + (B : Kbar) = 0 := by
    simpa [p, IsRoot] using he₁
  let q : Kbar[X] := X ^ 2 + C e₁ * X + C (e₁ ^ 2 + (A : Kbar))
  have hq_deg : q.natDegree = 2 := by
    have h1 : (X ^ 2 : Kbar[X]).natDegree = 2 := natDegree_X_pow 2
    have h2 : (C e₁ * X + C (e₁ ^ 2 + (A : Kbar)) : Kbar[X]).natDegree ≤ 1 := by
      calc (C e₁ * X + C (e₁ ^ 2 + (A : Kbar))).natDegree
          ≤ max (C e₁ * X).natDegree (C (e₁ ^ 2 + (A : Kbar))).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C])
        _ = 1 := by norm_num
    rw [show q = X ^ 2 + (C e₁ * X + C (e₁ ^ 2 + (A : Kbar))) by ring]
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hq_ne : q ≠ 0 := by intro h; rw [h] at hq_deg; simp at hq_deg
  obtain ⟨e₂, he₂⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq_ne, hq_deg]; decide)
  have hqe₂ : e₂ ^ 2 + e₁ * e₂ + e₁ ^ 2 + (A : Kbar) = 0 := by
    have : e₂ ^ 2 + e₁ * e₂ + (e₁ ^ 2 + (A : Kbar)) = 0 := by simpa [q, IsRoot] using he₂
    linear_combination this
  let e₃ : Kbar := -(e₁ + e₂)
  have hsum : e₁ + e₂ + e₃ = 0 := by ring
  have hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar) := by
    dsimp [e₃]
    linear_combination -hqe₂
  have hB : e₁ * e₂ * e₃ = -(B : Kbar) := by
    dsimp [e₃]
    linear_combination hpe₁ - e₁ * hqe₂
  have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) ≠ 0 := by exact_mod_cast hΔ
  have hdisc : ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = -((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) := by
    have hA' : (A : Kbar) = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := hA.symm
    have hB' : (B : Kbar) = -(e₁ * e₂ * e₃) := by linear_combination hB
    push_cast
    rw [hA', hB']
    dsimp [e₃]
    ring
  have hprod_ne : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hdisc
    exact hcast (by linear_combination hdisc)
  refine ⟨e₁, e₂, e₃, ?_, ?_, ?_, hsum, hA, hB⟩
  · exact sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
  · exact sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
  · exact sub_ne_zero.mp (right_ne_zero_of_mul hprod_ne)

lemma cubic_factored {e₁ e₂ e₃ : Kbar}
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar))
    (hB : e₁ * e₂ * e₃ = -(B : Kbar)) (x : Kbar) :
    x ^ 3 + (A : Kbar) * x + (B : Kbar) = (x - e₁) * (x - e₂) * (x - e₃) := by
  linear_combination x ^ 2 * hsum - x * hA + hB

lemma two_nsmul_surjective (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P : ((curve A B)⁄Kbar).Point) :
    ∃ Q : ((curve A B)⁄Kbar).Point, (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some xP yP hP =>
    let f : Kbar[X] :=
      X ^ 4 - C (4 * xP) * X ^ 3 - C (2 * (A : Kbar)) * X ^ 2 -
        C (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * X +
        C ((A : Kbar) ^ 2 - 4 * (B : Kbar) * xP)
    have hf_deg : f.natDegree = 4 := by
      have htail : (- C (4 * xP) * X ^ 3 - C (2 * (A : Kbar)) * X ^ 2 -
          C (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * X +
          C ((A : Kbar) ^ 2 - 4 * (B : Kbar) * xP) : Kbar[X]).natDegree ≤ 3 := by
        have d3 : (-C (4 * xP) * X ^ 3 : Kbar[X]).natDegree ≤ 3 := by
          rw [neg_mul, natDegree_neg]; exact (natDegree_C_mul_le _ _).trans (by simp)
        have d2 : (C (2 * (A : Kbar)) * X ^ 2 : Kbar[X]).natDegree ≤ 2 :=
          (natDegree_C_mul_le _ _).trans (by simp)
        have d1 : (C (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * X : Kbar[X]).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans (by simp)
        have d0 : (C ((A : Kbar) ^ 2 - 4 * (B : Kbar) * xP) : Kbar[X]).natDegree ≤ 0 := by
          rw [natDegree_C]
        calc _ ≤ max (-C (4 * xP) * X ^ 3 - C (2 * (A : Kbar)) * X ^ 2 -
                  C (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * X).natDegree
                  (C ((A : Kbar) ^ 2 - 4 * (B : Kbar) * xP)).natDegree := natDegree_add_le _ _
          _ ≤ max (max (-C (4 * xP) * X ^ 3 - C (2 * (A : Kbar)) * X ^ 2).natDegree
                  (C (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * X).natDegree) 0 :=
                max_le_max (natDegree_sub_le _ _) d0
          _ ≤ max (max (max (-C (4 * xP) * X ^ 3).natDegree (C (2 * (A : Kbar)) * X ^ 2).natDegree) 1) 0 :=
                max_le_max (max_le_max (natDegree_sub_le _ _) d1) le_rfl
          _ ≤ 3 := by omega
      have hfeq : f = X ^ 4 + (- C (4 * xP) * X ^ 3 - C (2 * (A : Kbar)) * X ^ 2 -
          C (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * X +
          C ((A : Kbar) ^ 2 - 4 * (B : Kbar) * xP)) := by ring
      rw [hfeq, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
        natDegree_X_pow]
    have hf_ne : f ≠ 0 := by intro h; rw [h] at hf_deg; simp at hf_deg
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree hf_ne, hf_deg]; decide)
    have hfx : (3 * x ^ 2 + (A : Kbar)) ^ 2 - 4 * (2 * x + xP) * (x ^ 3 + (A : Kbar) * x + (B : Kbar)) = 0 := by
      have hval : x ^ 4 - 4 * xP * x ^ 3 - 2 * (A : Kbar) * x ^ 2 -
          (4 * (A : Kbar) * xP + 8 * (B : Kbar)) * x + ((A : Kbar) ^ 2 - 4 * (B : Kbar) * xP) = 0 := by
        simpa [f, IsRoot] using hx
      linear_combination hval
    let g : Kbar[X] := X ^ 2 - C (x ^ 3 + (A : Kbar) * x + (B : Kbar))
    have hg_deg : g.natDegree = 2 := by
      have hge : g = X ^ 2 + (- C (x ^ 3 + (A : Kbar) * x + (B : Kbar))) := by ring
      rw [hge, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg, natDegree_C, natDegree_X_pow]; omega),
        natDegree_X_pow]
    have hg_ne : g ≠ 0 := by intro h; rw [h] at hg_deg; simp at hg_deg
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root g (by rw [degree_eq_natDegree hg_ne, hg_deg]; decide)
    have hy2 : y ^ 2 = x ^ 3 + (A : Kbar) * x + (B : Kbar) := by
      have : y ^ 2 - (x ^ 3 + (A : Kbar) * x + (B : Kbar)) = 0 := by simpa [g, IsRoot] using hy
      linear_combination this
    have hy0 : y ≠ 0 := by
      intro hyz
      have hc : x ^ 3 + (A : Kbar) * x + (B : Kbar) = 0 := by rw [← hy2, hyz]; ring
      rw [hc, mul_zero, sub_zero] at hfx
      have hd : 3 * x ^ 2 + (A : Kbar) = 0 := sq_eq_zero_iff.mp hfx
      have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) ≠ 0 := by exact_mod_cast hΔ
      apply hcast
      push_cast
      have h1 : (A : Kbar) = -3 * x ^ 2 := by linear_combination hd
      have h2 : (B : Kbar) = 2 * x ^ 3 := by linear_combination hc - x * hd
      rw [h1, h2]
      ring
    have hQ : ((curve A B)⁄Kbar).Nonsingular x y := (nonsingular_iff_short A B hΔ x y).mpr hy2
    let Q : ((curve A B)⁄Kbar).Point := .some x y hQ
    have hne : ¬(x = x ∧ y = ((curve A B)⁄Kbar).negY x y) := by
      rw [negY_short]
      rintro ⟨_, hneg⟩
      have : (2 : Kbar) * y = 0 := by linear_combination hneg
      exact hy0 ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have h2Q : (2 : ℕ) • Q = Q + Q := two_nsmul Q
    have hadd := WeierstrassCurve.Affine.Point.add_some (W := (curve A B)⁄Kbar)
      (h₁ := hQ) (h₂ := hQ) hne
    have hslope : ((curve A B)⁄Kbar).slope x x y y = (3 * x ^ 2 + (A : Kbar)) / (2 * y) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (fun h => hne ⟨rfl, h⟩), negY_short,
        curve_baseChange_eq]
      simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
      congr 1
      ring
    have hx2Q : ((curve A B)⁄Kbar).addX x x (((curve A B)⁄Kbar).slope x x y y) = xP := by
      rw [WeierstrassCurve.Affine.addX, hslope, curve_baseChange_eq]
      simp only [zero_mul, add_zero, sub_zero]
      have h2y : (2 : Kbar) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
      field_simp [h2y]
      linear_combination hfx - 4 * (2 * x + xP) * hy2
    set y2Q := ((curve A B)⁄Kbar).addY x x y (((curve A B)⁄Kbar).slope x x y y)
    have heq2Q : ((curve A B)⁄Kbar).Equation xP y2Q := by
      rw [← hx2Q]
      exact WeierstrassCurve.Affine.equation_add hQ.1 hQ.1 hne
    have hy2Q_or : y2Q = yP ∨ y2Q = -yP := by
      have := WeierstrassCurve.Affine.Y_eq_of_X_eq heq2Q hP.1 rfl
      rwa [negY_short] at this
    rcases hy2Q_or with hpos | hneg
    · refine ⟨Q, ?_⟩
      rw [h2Q]
      change WeierstrassCurve.Affine.Point.some x y hQ +
        WeierstrassCurve.Affine.Point.some x y hQ =
        WeierstrassCurve.Affine.Point.some xP yP hP
      rw [hadd]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx2Q, hpos⟩
    · refine ⟨-Q, ?_⟩
      rw [two_nsmul, ← neg_add]
      change -(WeierstrassCurve.Affine.Point.some x y hQ +
        WeierstrassCurve.Affine.Point.some x y hQ) =
        WeierstrassCurve.Affine.Point.some xP yP hP
      rw [hadd, WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, negY_short]
      exact ⟨hx2Q, by change -y2Q = yP; rw [hneg, neg_neg]⟩

lemma two_torsion_eq_zero_or_root {e₁ e₂ e₃ : Kbar}
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar))
    (hB : e₁ * e₂ * e₃ = -(B : Kbar))
    (T : ((curve A B)⁄Kbar).Point) (hT : (2 : ℕ) • T = 0) :
    T = 0 ∨ (∃ h, T = .some e₁ 0 h) ∨ (∃ h, T = .some e₂ 0 h) ∨ (∃ h, T = .some e₃ 0 h) := by
  cases T with
  | zero => exact Or.inl rfl
  | some x y h =>
    have hneg : (WeierstrassCurve.Affine.Point.some x y h) = -(WeierstrassCurve.Affine.Point.some x y h) := by
      have : (WeierstrassCurve.Affine.Point.some x y h) + (WeierstrassCurve.Affine.Point.some x y h) = 0 := by
        simpa [two_nsmul] using hT
      exact eq_neg_of_add_eq_zero_left this
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      negY_short] at hneg
    have hy0 : y = 0 := by
      have : (2 : Kbar) * y = 0 := by linear_combination hneg.2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hcub : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
      have heq := (equation_iff_short A B x y).mp h.1
      rw [hy0, zero_pow (by norm_num : 2 ≠ 0), cubic_factored A B hsum hA hB] at heq
      exact heq.symm
    rcases mul_eq_zero.mp hcub with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hx : x = e₁ := sub_eq_zero.mp h1
        subst hx hy0
        exact Or.inr (Or.inl ⟨h, rfl⟩)
      · have hx : x = e₂ := sub_eq_zero.mp h2
        subst hx hy0
        exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · have hx : x = e₃ := sub_eq_zero.mp h3
      subst hx hy0
      exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))

noncomputable def chi1 (e₁ : Kbar) (T : ((curve A B)⁄Kbar).Point) : Kbar :=
  match T with
  | .zero => 1
  | .some x _ _ => if x = e₁ then 1 else -1

lemma chi1_sq (e₁ : Kbar) (T : ((curve A B)⁄Kbar).Point) :
    chi1 A B e₁ T ^ 2 = 1 := by
  cases T with
  | zero => simp [chi1]
  | some x y h =>
    dsimp [chi1]
    split_ifs <;> ring

lemma chi1_add_of_two_torsion (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {e₁ e₂ e₃ : Kbar}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar))
    (hB : e₁ * e₂ * e₃ = -(B : Kbar))
    {T₁ T₂ : ((curve A B)⁄Kbar).Point} (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0) :
    chi1 A B e₁ (T₁ + T₂) = chi1 A B e₁ T₁ * chi1 A B e₁ T₂ := by
  have hadd_roots : ∀ {a b c : Kbar} (hab : a ≠ b) (hsum' : a + b + c = 0)
      (ha : ((curve A B)⁄Kbar).Nonsingular a 0) (hb : ((curve A B)⁄Kbar).Nonsingular b 0)
      (hc : ((curve A B)⁄Kbar).Nonsingular c 0),
      WeierstrassCurve.Affine.Point.some a 0 ha + WeierstrassCurve.Affine.Point.some b 0 hb =
        WeierstrassCurve.Affine.Point.some c 0 hc := by
    intro a b c hab hsum' ha hb hc
    have hne : ¬(a = b ∧ (0 : Kbar) = ((curve A B)⁄Kbar).negY b 0) := fun h => hab h.1
    rw [WeierstrassCurve.Affine.Point.add_some hne, WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : ((curve A B)⁄Kbar).slope a b 0 0 = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hab]; simp
    refine ⟨?_, ?_⟩
    · rw [WeierstrassCurve.Affine.addX, hsl, curve_baseChange_eq]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, sub_zero, zero_sub]
      linear_combination -hsum'
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hsl, negY_short]
      simp
  have hns1 : ((curve A B)⁄Kbar).Nonsingular e₁ 0 := by
    rw [nonsingular_iff_short A B hΔ, cubic_factored A B hsum hA hB]; ring
  have hns2 : ((curve A B)⁄Kbar).Nonsingular e₂ 0 := by
    rw [nonsingular_iff_short A B hΔ, cubic_factored A B hsum hA hB]; ring
  have hns3 : ((curve A B)⁄Kbar).Nonsingular e₃ 0 := by
    rw [nonsingular_iff_short A B hΔ, cubic_factored A B hsum hA hB]; ring
  have hself : ∀ (T : ((curve A B)⁄Kbar).Point), (2 : ℕ) • T = 0 → T + T = 0 := by
    intro T hT; simpa [two_nsmul] using hT
  rcases two_torsion_eq_zero_or_root A B hsum hA hB T₁ hT₁ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases two_torsion_eq_zero_or_root A B hsum hA hB T₂ hT₂ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [chi1]
  · simp [chi1]
  · simp [chi1]
  · simp [chi1]
  · simp [chi1]
  · rw [hself _ hT₁]; simp [chi1]
  · rw [hadd_roots h12 hsum _ _ hns3]; simp [chi1, h12.symm, h13.symm]
  · rw [hadd_roots h13 (by linear_combination hsum) _ _ hns2]; simp [chi1, h12.symm, h13.symm]
  · simp [chi1]
  · rw [hadd_roots h12.symm (by linear_combination hsum) _ _ hns3]; simp [chi1, h12.symm, h13.symm]
  · rw [hself _ hT₁]; simp [chi1, h12.symm]
  · rw [hadd_roots h23 (by linear_combination hsum) _ _ hns1]; simp [chi1, h12.symm, h13.symm]
  · simp [chi1]
  · rw [hadd_roots h13.symm (by linear_combination hsum) _ _ hns2]; simp [chi1, h12.symm, h13.symm]
  · rw [hadd_roots h23.symm (by linear_combination hsum) _ _ hns1]; simp [chi1, h12.symm, h13.symm]
  · rw [hself _ hT₁]; simp [chi1, h13.symm]

lemma r1_identities {e₁ e₂ e₃ : Kbar}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar))
    (hB : e₁ * e₂ * e₃ = -(B : Kbar))
    {xQ yQ xP yP : Kbar}
    (hQ : ((curve A B)⁄Kbar).Nonsingular xQ yQ)
    (hP : ((curve A B)⁄Kbar).Nonsingular xP yP)
    (h2Q : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some xQ yQ hQ) = .some xP yP hP) :
    let r1 (x y : Kbar) := ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y)
    yQ ≠ 0 ∧
    r1 xQ yQ ^ 2 = xP - e₁ ∧
    (∀ (T : ((curve A B)⁄Kbar).Point), (2 : ℕ) • T = 0 →
      ∃ x' y' h', WeierstrassCurve.Affine.Point.some xQ yQ hQ + T = .some x' y' h' ∧
        y' ≠ 0 ∧ r1 x' y' = chi1 A B e₁ T * r1 xQ yQ) ∧
    (xP = e₁ → (xQ - e₁) ^ 2 = (e₁ - e₂) * (e₁ - e₃) ∧
      ∀ (T : ((curve A B)⁄Kbar).Point), (2 : ℕ) • T = 0 →
        ∃ x' y' h', WeierstrassCurve.Affine.Point.some xQ yQ hQ + T = .some x' y' h' ∧
          x' - e₁ = chi1 A B e₁ T * (xQ - e₁)) := by
  intro r1
  have hyQ : yQ ≠ 0 := by
    intro h0
    have hT : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some xQ yQ hQ) = 0 := by
      rw [two_nsmul]
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [negY_short, h0, neg_zero])
    rw [hT] at h2Q
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2Q.symm
  have h2yQ : (2 : Kbar) * yQ ≠ 0 := mul_ne_zero (by norm_num) hyQ
  have hyQ2 : yQ ^ 2 = (xQ - e₁) * (xQ - e₂) * (xQ - e₃) := by
    rw [← cubic_factored A B hsum hA hB]
    exact (equation_iff_short A B xQ yQ).mp hQ.1
  have hxQ1 : xQ ≠ e₁ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx, sub_self, zero_mul, zero_mul]))
  have hxQ2 : xQ ≠ e₂ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx, sub_self, mul_zero, zero_mul]))
  have hxQ3 : xQ ≠ e₃ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx, sub_self, mul_zero]))
  have hxP_eq : xP = ((3 * xQ ^ 2 + (A : Kbar)) / (2 * yQ)) ^ 2 - 2 * xQ := by
    have hne : ¬(xQ = xQ ∧ yQ = ((curve A B)⁄Kbar).negY xQ yQ) := by
      rw [negY_short]; rintro ⟨_, h⟩
      exact hyQ ((mul_eq_zero.mp (show (2 : Kbar) * yQ = 0 by linear_combination h)).resolve_left (by norm_num))
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hne,
      WeierstrassCurve.Affine.Point.some.injEq] at h2Q
    rw [← h2Q.1, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl (fun h => hne ⟨rfl, h⟩), negY_short,
      curve_baseChange_eq]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
    have hden : yQ + yQ = 2 * yQ := by ring
    rw [hden]
    ring
  have hr1_sq : r1 xQ yQ ^ 2 = xP - e₁ := by
    rw [hxP_eq]
    dsimp [r1]
    field_simp [h2yQ]
    have hA' : (A : Kbar) = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := hA.symm
    have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
    rw [hA']
    rw [he3] at hyQ2 ⊢
    linear_combination 4 * (2 * xQ + e₁) * hyQ2
  have haddT : ∀ (a b c : Kbar) (ha : ((curve A B)⁄Kbar).Nonsingular a 0)
      (hxa : xQ ≠ a) (hsum' : a + b + c = 0)
      (hA' : a * b + a * c + b * c = (A : Kbar)) (hB' : a * b * c = -(B : Kbar)),
      ∃ h', WeierstrassCurve.Affine.Point.some xQ yQ hQ + .some a 0 ha =
        .some (a + (a - b) * (a - c) / (xQ - a))
          (-((a - b) * (a - c) * yQ) / (xQ - a) ^ 2) h' := by
    intro a b c ha hxa hsum' hA' hB'
    have hne : ¬(xQ = a ∧ yQ = ((curve A B)⁄Kbar).negY a 0) := fun h => hxa h.1
    have hxa0 : xQ - a ≠ 0 := sub_ne_zero.mpr hxa
    have hadd := WeierstrassCurve.Affine.Point.add_some (W := (curve A B)⁄Kbar) (h₁ := hQ) (h₂ := ha) hne
    have hyQ2' : yQ ^ 2 = (xQ - a) * (xQ - b) * (xQ - c) := by
      rw [← cubic_factored A B hsum' hA' hB']
      exact (equation_iff_short A B xQ yQ).mp hQ.1
    have hsl : ((curve A B)⁄Kbar).slope xQ a yQ 0 = yQ / (xQ - a) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxa, sub_zero]
    have hx' : ((curve A B)⁄Kbar).addX xQ a (((curve A B)⁄Kbar).slope xQ a yQ 0) =
        a + (a - b) * (a - c) / (xQ - a) := by
      rw [WeierstrassCurve.Affine.addX, hsl, curve_baseChange_eq]
      simp only [zero_mul, add_zero, sub_zero]
      field_simp [hxa0]
      have hc : c = -(a + b) := by linear_combination hsum'
      rw [hc] at hyQ2' ⊢
      linear_combination hyQ2'
    have hy' : ((curve A B)⁄Kbar).addY xQ a yQ (((curve A B)⁄Kbar).slope xQ a yQ 0) =
        -((a - b) * (a - c) * yQ) / (xQ - a) ^ 2 := by
      rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, negY_short, hx', hsl]
      field_simp [hxa0]
      ring
    refine ⟨?_, ?_⟩
    · rw [← hx', ← hy']
      exact WeierstrassCurve.Affine.nonsingular_add hQ ha hne
    · rw [hadd]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx', hy'⟩
  have hr1_T : ∀ (T : ((curve A B)⁄Kbar).Point), (2 : ℕ) • T = 0 →
      ∃ x' y' h', WeierstrassCurve.Affine.Point.some xQ yQ hQ + T = .some x' y' h' ∧
        y' ≠ 0 ∧ r1 x' y' = chi1 A B e₁ T * r1 xQ yQ := by
    intro T hT
    rcases two_torsion_eq_zero_or_root A B hsum hA hB T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨xQ, yQ, hQ, by simp, hyQ, by simp [chi1]⟩
    · obtain ⟨h', hEq⟩ := haddT e₁ e₂ e₃ h hxQ1 hsum hA hB
      have hx1 : xQ - e₁ ≠ 0 := sub_ne_zero.mpr hxQ1
      have h120 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
      have h130 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
      have hy'0 : -((e₁ - e₂) * (e₁ - e₃) * yQ) / (xQ - e₁) ^ 2 ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h120 h130) hyQ)) (pow_ne_zero 2 hx1)
      refine ⟨_, _, h', hEq, hy'0, ?_⟩
      simp only [r1, chi1, if_true, one_mul]
      field_simp [h2yQ, hx1, h120, h130]
      ring
    · obtain ⟨h', hEq⟩ := haddT e₂ e₁ e₃ h hxQ2 (by linear_combination hsum) (by linear_combination hA)
        (by linear_combination hB)
      have hx2 : xQ - e₂ ≠ 0 := sub_ne_zero.mpr hxQ2
      have h210 : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h12.symm
      have h230 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
      have hy'0 : -((e₂ - e₁) * (e₂ - e₃) * yQ) / (xQ - e₂) ^ 2 ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h210 h230) hyQ)) (pow_ne_zero 2 hx2)
      refine ⟨_, _, h', hEq, hy'0, ?_⟩
      simp only [r1, chi1, if_neg h12.symm]
      field_simp [h2yQ, hx2, h210, h230]
      ring
    · obtain ⟨h', hEq⟩ := haddT e₃ e₁ e₂ h hxQ3 (by linear_combination hsum) (by linear_combination hA)
        (by linear_combination hB)
      have hx3 : xQ - e₃ ≠ 0 := sub_ne_zero.mpr hxQ3
      have h310 : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h13.symm
      have h320 : e₃ - e₂ ≠ 0 := sub_ne_zero.mpr h23.symm
      have hy'0 : -((e₃ - e₁) * (e₃ - e₂) * yQ) / (xQ - e₃) ^ 2 ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h310 h320) hyQ)) (pow_ne_zero 2 hx3)
      refine ⟨_, _, h', hEq, hy'0, ?_⟩
      simp only [r1, chi1, if_neg h13.symm]
      field_simp [h2yQ, hx3, h310, h320]
      ring
  refine ⟨hyQ, hr1_sq, hr1_T, ?_⟩
  intro hxPe1
  have hu1_sq : (xQ - e₁) ^ 2 = (e₁ - e₂) * (e₁ - e₃) := by
    have h0 : r1 xQ yQ = 0 := sq_eq_zero_iff.mp (by rw [hr1_sq, hxPe1, sub_self])
    dsimp [r1] at h0
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right h2yQ)
  refine ⟨hu1_sq, fun T hT => ?_⟩
  rcases two_torsion_eq_zero_or_root A B hsum hA hB T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨xQ, yQ, hQ, by simp, by simp [chi1]⟩
  · obtain ⟨h', hEq⟩ := haddT e₁ e₂ e₃ h hxQ1 hsum hA hB
    have hx1 : xQ - e₁ ≠ 0 := sub_ne_zero.mpr hxQ1
    refine ⟨_, _, h', hEq, ?_⟩
    simp only [chi1, if_true, one_mul]
    field_simp [hx1]
    linear_combination -hu1_sq
  · obtain ⟨h', hEq⟩ := haddT e₂ e₁ e₃ h hxQ2 (by linear_combination hsum) (by linear_combination hA)
      (by linear_combination hB)
    have hx2 : xQ - e₂ ≠ 0 := sub_ne_zero.mpr hxQ2
    refine ⟨_, _, h', hEq, ?_⟩
    simp only [chi1, if_neg h12.symm]
    field_simp [hx2]
    linear_combination hu1_sq
  · obtain ⟨h', hEq⟩ := haddT e₃ e₁ e₂ h hxQ3 (by linear_combination hsum) (by linear_combination hA)
      (by linear_combination hB)
    have hx3 : xQ - e₃ ≠ 0 := sub_ne_zero.mpr hxQ3
    refine ⟨_, _, h', hEq, ?_⟩
    simp only [chi1, if_neg h13.symm]
    field_simp [hx3]
    linear_combination hu1_sq

end ShortWeierstrass

end OMA.WeakBSDB5

/- Parts B & C of the 2-descent finiteness proof: continuous 1-cocycles and quadratic Kummer theory. -/

namespace OMA.WeakBSDB5BC

open CategoryTheory Limits WeierstrassCurve WeierstrassCurve.Affine ContinuousCohomology
open TopRep ContRepresentation
open scoped Classical

abbrev Kbar := AlgebraicClosure ℚ
abbrev Gℚ := Field.absoluteGaloisGroup ℚ

/- Part B: Explicit description of `continuousCohomology 1` via homogeneous 1-cocycles -/

section Homology1

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def leftData1 (A : TopRep.{0} ℤ G) :
    ((homogeneousCochains A).sc' 0 1 2).LeftHomologyData :=
  let S := (homogeneousCochains A).sc' 0 1 2
  ⟨TopModuleCat.ker S.g,
    TopModuleCat.coker ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)),
    TopModuleCat.kerι S.g,
    TopModuleCat.cokerπ _,
    TopModuleCat.kerι_comp S.g,
    TopModuleCat.isLimitKer S.g,
    by exact TopModuleCat.comp_cokerπ _,
    TopModuleCat.isColimitCoker _⟩

lemma homology1_iso_comm (A : TopRep.{0} ℤ G) :
    let S := (homogeneousCochains A).sc' 0 1 2
    let D₁ := leftData1 A
    let eH : continuousCohomology 1 A ≅ D₁.H :=
      ((homogeneousCochains A).homologyIsoSc' 0 1 2 (by simp) (by simp)).trans
        (S.leftHomologyIso.symm.trans D₁.leftHomologyIso)
    let eK : cocycles A 1 ≅ D₁.K :=
      ((homogeneousCochains A).cyclesIsoSc' 0 1 2 (by simp) (by simp)).trans D₁.cyclesIso
    CategoryStruct.comp (ContinuousCohomology.π A 1) eH.hom =
      CategoryStruct.comp eK.hom D₁.π ∧
    CategoryStruct.comp eK.hom D₁.i = (homogeneousCochains A).iCycles 1 := by
  intro S D₁ eH eK
  constructor
  · dsimp only [eH, eK]
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    have h1 : CategoryStruct.comp (ContinuousCohomology.π A 1)
        ((homogeneousCochains A).homologyIsoSc' 0 1 2 (by simp) (by simp)).hom =
        CategoryStruct.comp ((homogeneousCochains A).cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
          S.homologyπ := by
      simp [ContinuousCohomology.π, HomologicalComplex.homologyπ,
        HomologicalComplex.homologyIsoSc', HomologicalComplex.cyclesIsoSc']
      exact ShortComplex.homologyπ_naturality _
    rw [h1, Category.assoc, Category.assoc]
    have h2 : CategoryStruct.comp S.homologyπ
        (CategoryStruct.comp S.leftHomologyIso.symm.hom D₁.leftHomologyIso.hom) =
        CategoryStruct.comp D₁.cyclesIso.hom D₁.π := by
      rw [← Category.assoc, Iso.symm_hom, ShortComplex.homologyπ_comp_leftHomologyIso_inv]
      simp [ShortComplex.LeftHomologyData.cyclesIso]
      rfl
    rw [h2, Category.assoc]
  · dsimp only [eK]
    rw [Iso.trans_hom, Category.assoc, D₁.cyclesIso_hom_comp_i]
    exact (homogeneousCochains A).cyclesIsoSc'_hom_iCycles 0 1 2 (by simp) (by simp)

lemma homology1_exists_cycle (A : TopRep.{0} ℤ G) (x : continuousCohomology 1 A) :
    ∃ z : cocycles A 1,
      ((homogeneousCochains A).d 1 2).hom (((homogeneousCochains A).iCycles 1).hom z) = 0 ∧
      (ContinuousCohomology.π A 1).hom z = x := by
  let S := (homogeneousCochains A).sc' 0 1 2
  let D₁ := leftData1 A
  let eH : continuousCohomology 1 A ≅ D₁.H :=
    ((homogeneousCochains A).homologyIsoSc' 0 1 2 (by simp) (by simp)).trans
      (S.leftHomologyIso.symm.trans D₁.leftHomologyIso)
  let eK : cocycles A 1 ≅ D₁.K :=
    ((homogeneousCochains A).cyclesIsoSc' 0 1 2 (by simp) (by simp)).trans D₁.cyclesIso
  have hcomm := (homology1_iso_comm A).1
  obtain ⟨k, hk⟩ := TopModuleCat.cokerπ_surjective _ (eH.hom.hom x)
  refine ⟨eK.inv.hom k, ?_, ?_⟩
  · have hzero := congrArg (fun m => m.hom (eK.inv.hom k)) ((homogeneousCochains A).iCycles_d 1 2)
    simpa only [TopModuleCat.hom_comp, TopModuleCat.hom_zero, ContinuousLinearMap.comp_apply,
      zero_apply] using hzero
  · apply (ConcreteCategory.bijective_of_isIso eH.hom).1
    have h1 := congrArg (fun m => m.hom (eK.inv.hom k)) hcomm
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
    rw [h1]
    have h2 : eK.hom.hom (eK.inv.hom k) = k :=
      congrArg (fun m => m.hom k) eK.inv_hom_id
    rw [h2]
    exact hk

lemma homology1_eq_zero_iff (A : TopRep.{0} ℤ G) (z : cocycles A 1) :
    (ContinuousCohomology.π A 1).hom z = 0 ↔
      ∃ f : (homogeneousCochains A).X 0,
        ((homogeneousCochains A).d 0 1).hom f = ((homogeneousCochains A).iCycles 1).hom z := by
  let S := (homogeneousCochains A).sc' 0 1 2
  let D₁ := leftData1 A
  let eH : continuousCohomology 1 A ≅ D₁.H :=
    ((homogeneousCochains A).homologyIsoSc' 0 1 2 (by simp) (by simp)).trans
      (S.leftHomologyIso.symm.trans D₁.leftHomologyIso)
  let eK : cocycles A 1 ≅ D₁.K :=
    ((homogeneousCochains A).cyclesIsoSc' 0 1 2 (by simp) (by simp)).trans D₁.cyclesIso
  obtain ⟨hcomm, hi⟩ := homology1_iso_comm A
  constructor
  · intro h0
    have h1 := congrArg (fun m => m.hom z) hcomm
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, h0, map_zero] at h1
    have h1' : (TopModuleCat.cokerπ D₁.f').hom (eK.hom.hom z) = 0 := h1.symm
    rw [TopModuleCat.hom_cokerπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1'
    obtain ⟨f, hf⟩ := h1'
    refine ⟨f, ?_⟩
    have h2 : (D₁.i.hom (D₁.f'.hom f)) = (D₁.i.hom (eK.hom.hom z)) := congrArg Subtype.val hf
    have h3 : D₁.i.hom (D₁.f'.hom f) = ((homogeneousCochains A).d 0 1).hom f :=
      congrArg (fun m => m.hom f) D₁.f'_i
    have h4 : D₁.i.hom (eK.hom.hom z) = ((homogeneousCochains A).iCycles 1).hom z :=
      congrArg (fun m => m.hom z) hi
    exact h3.symm.trans (h2.trans h4)
  · rintro ⟨f, hf⟩
    apply (ConcreteCategory.bijective_of_isIso eH.hom).1
    rw [map_zero]
    have h1 := congrArg (fun m => m.hom z) hcomm
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
    rw [h1]
    change (TopModuleCat.cokerπ D₁.f').hom (eK.hom.hom z) = 0
    rw [TopModuleCat.hom_cokerπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨f, Subtype.ext ?_⟩
    have h3 : D₁.i.hom (D₁.f'.hom f) = ((homogeneousCochains A).d 0 1).hom f :=
      congrArg (fun m => m.hom f) D₁.f'_i
    have h4 : D₁.i.hom (eK.hom.hom z) = ((homogeneousCochains A).iCycles 1).hom z :=
      congrArg (fun m => m.hom z) hi
    exact h3.trans (hf.trans h4.symm)

lemma cocycle1_apply_mul (A : TopRep.{0} ℤ G) (c : (homogeneousCochains A).X 1)
    (hc : ((homogeneousCochains A).d 1 2).hom c = 0) (σ τ : G) :
    c.1 1 (σ * τ) = c.1 1 σ + A.ρ σ (c.1 1 τ) := by
  have hd : ((d A 2).hom c.1) 1 σ (σ * τ) = 0 := by
    have h0 := congrArg Subtype.val hc
    rw [homogeneousCochains.d_apply] at h0
    exact DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (DFunLike.ext_iff.1 h0 1) σ) (σ * τ)
  simp only [d_succ, d_zero, hom_sub, hom_ofHom, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.sub_apply] at hd
  have hinv : A.ρ σ (c.1 1 τ) = c.1 σ (σ * τ) := by
    have h2 := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 σ) σ) (σ * τ)
    simpa [mul_inv_cancel_left] using h2
  rw [hinv]
  have hd' : c.1 σ (σ * τ) - (c.1 1 (σ * τ) - c.1 1 σ) = 0 := hd
  exact eq_add_of_sub_eq' (sub_eq_zero.mp hd').symm

lemma coboundary1_apply (A : TopRep.{0} ℤ G) (f : (homogeneousCochains A).X 0) (σ : G) :
    (((homogeneousCochains A).d 0 1).hom f).1 1 σ = A.ρ σ (f.1 1) - f.1 1 := by
  rw [homogeneousCochains.d_apply]
  have hinv : A.ρ σ (f.1 1) = f.1 σ := by
    have h2 := DFunLike.ext_iff.1 (f.2 σ) σ
    simpa [inv_mul_cancel] using h2
  rw [hinv]
  simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun]

lemma homogeneous1_eq_of_one_eq (A : TopRep.{0} ℤ G) (c₁ c₂ : (homogeneousCochains A).X 1)
    (h : ∀ σ : G, c₁.1 1 σ = c₂.1 1 σ) : c₁ = c₂ := by
  apply Subtype.ext
  ext g₁ g₂
  have h1 : A.ρ g₁ (c₁.1 1 (g₁⁻¹ * g₂)) = c₁.1 g₁ g₂ := by
    have := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c₁.2 g₁) g₁) g₂
    simpa [inv_mul_cancel] using this
  have h2 : A.ρ g₁ (c₂.1 1 (g₁⁻¹ * g₂)) = c₂.1 g₁ g₂ := by
    have := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c₂.2 g₁) g₁) g₂
    simpa [inv_mul_cancel] using this
  rw [← h1, ← h2, h]

lemma res_cocycle1_apply {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (A : TopRep.{0} ℤ G) (z : cocycles A 1) (τ : H) :
    (((homogeneousCochains (TopRep.res (φ : H →* G) A)).iCycles 1).hom
      ((ContinuousCohomology.cocyclesMap φ (𝟙 (TopRep.res (φ : H →* G) A)) 1).hom z)).1 1 τ =
    (((homogeneousCochains A).iCycles 1).hom z).1 1 (φ τ) := by
  have hcomm := congrArg (fun m => m.hom z)
    (HomologicalComplex.cyclesMap_i (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : H →* G) A))) 1)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hcomm
  have hpt := congrArg (fun c : (homogeneousCochains (TopRep.res (φ : H →* G) A)).X 1 => c.1 1 τ) hcomm
  refine hpt.trans ?_
  change (((homogeneousCochains A).iCycles 1).hom z).1 (φ 1) (φ τ) = _
  rw [map_one]

end Homology1

/- Continuity of orbit map `σ ↦ σ • Q` on `E(Kbar)` -/

lemma continuous_orbit_point (E : WeierstrassCurve.Affine ℚ)
    (Q : E.galoisRepresentation) :
    Continuous (fun σ : Field.absoluteGaloisGroup ℚ => E.galoisRepresentation.ρ σ Q) := by
  have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro P
  rw [isOpen_iff_mem_nhds]
  intro σ₀ hσ₀
  have hfix : ∃ F : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ F ∧
      ∀ τ ∈ F.fixingSubgroup, E.galoisRepresentation.ρ τ Q = Q := by
    cases Q with
    | zero =>
      refine ⟨⊥, inferInstance, fun τ _ => rfl⟩
    | some x y h =>
      let F : IntermediateField ℚ (AlgebraicClosure ℚ) :=
        IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
      have hfin : FiniteDimensional ℚ F := by
        apply IntermediateField.finiteDimensional_adjoin
        intro z _
        exact (AlgebraicClosure.isAlgebraic ℚ).isIntegral.isIntegral z
      refine ⟨F, hfin, fun τ hτ => ?_⟩
      change WeierstrassCurve.Affine.Point.map τ.toAlgHom (.some x y h) = .some x y h
      rw [WeierstrassCurve.Affine.Point.map_some]
      have hx : τ.toAlgHom x = x := hτ ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
      have hy : τ.toAlgHom y = y := hτ ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
      simp only [hx, hy]
  obtain ⟨F, hfin, hF⟩ := hfix
  let σ₀' : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ₀
  have hopen : IsOpen (F.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
    IntermediateField.fixingSubgroup_isOpen F
  have hnhds : (fun g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ₀' * g) ''
      (F.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∈
      nhds σ₀' := by
    have h1 : IsOpen ((fun g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ₀' * g) ''
        (F.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) :=
      (Homeomorph.mulLeft σ₀').isOpenMap _ hopen
    exact h1.mem_nhds ⟨1, F.fixingSubgroup.one_mem, mul_one σ₀'⟩
  refine Filter.mem_of_superset hnhds ?_
  rintro _ ⟨τ, hτ, rfl⟩
  let τ' : Field.absoluteGaloisGroup ℚ := τ
  change E.galoisRepresentation.ρ (σ₀ * τ') Q = P
  rw [map_mul]
  change E.galoisRepresentation.ρ σ₀ (E.galoisRepresentation.ρ τ' Q) = P
  rw [hF τ hτ]
  exact hσ₀

/- Part C: Quadratic Kummer theory for continuous homomorphisms `H_K →* ℤˣ` -/

lemma quadratic_kummer (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
    (ψ : K.fixingSubgroup →* ℤˣ)
    (hψ_open : IsOpen {τ : K.fixingSubgroup | ψ τ = 1}) :
    ∃ (α : Kˣ) (s : (AlgebraicClosure ℚ)ˣ), (s : AlgebraicClosure ℚ) ^ 2 = (α : AlgebraicClosure ℚ) ∧
      ∀ τ : K.fixingSubgroup, τ.1 (s : AlgebraicClosure ℚ) = ((ψ τ : ℤ) : AlgebraicClosure ℚ) * (s : AlgebraicClosure ℚ) := by
  have hmem : {τ : K.fixingSubgroup | ψ τ = 1} ∈ nhds (1 : K.fixingSubgroup) :=
    hψ_open.mem_nhds (by simp)
  rw [nhds_induced] at hmem
  obtain ⟨U, hU, hUsub⟩ := hmem
  rw [OneMemClass.coe_one, (galGroupBasis ℚ (AlgebraicClosure ℚ)).nhds_one_hasBasis.mem_iff] at hU
  obtain ⟨_, ⟨_, ⟨F, hF : FiniteDimensional ℚ F, rfl⟩, rfl⟩, hFsub⟩ := hU
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := K ⊔ F
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K F
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.normalClosure ℚ L (AlgebraicClosure ℚ)
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ L (AlgebraicClosure ℚ)
  have hKM : K ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure L)
  have hFM : F ≤ M := le_sup_right.trans (IntermediateField.le_normalClosure L)
  have hMker : ∀ τ : K.fixingSubgroup, τ.1 ∈ M.fixingSubgroup → ψ τ = 1 := by
    intro τ hτ
    have hτF : τ.1 ∈ F.fixingSubgroup := IntermediateField.fixingSubgroup_le hFM hτ
    exact hUsub (hFsub hτF)
  let : Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  have : Normal K (AlgebraicClosure ℚ) := Normal.tower_top_of_normal ℚ K (AlgebraicClosure ℚ)
  have : Normal ℚ M := normalClosure.normal ℚ L (AlgebraicClosure ℚ)
  have : Normal K M := Normal.tower_top_of_normal ℚ K M
  have : IsGalois K M := {}
  let resM : K.fixingSubgroup →* (M ≃ₐ[K] M) :=
    (AlgEquiv.restrictNormalHom M).comp (IntermediateField.fixingSubgroupEquiv K).toMonoidHom
  have hresM_apply : ∀ (τ : K.fixingSubgroup) (x : M), (resM τ x : AlgebraicClosure ℚ) = τ.1 (x : AlgebraicClosure ℚ) := by
    intro τ x
    exact AlgEquiv.restrictNormal_commutes ((IntermediateField.fixingSubgroupEquiv K) τ) M x
  have hresM_surj : Function.Surjective resM := by
    intro σ
    let σ' : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := σ.liftNormal (AlgebraicClosure ℚ)
    refine ⟨(IntermediateField.fixingSubgroupEquiv K).symm σ', ?_⟩
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [hresM_apply]
    exact σ.liftNormal_commutes (AlgebraicClosure ℚ) x
  let liftM : (M ≃ₐ[K] M) → K.fixingSubgroup := fun σ => Classical.choose (hresM_surj σ)
  have hliftM : ∀ σ, resM (liftM σ) = σ := fun σ => Classical.choose_spec (hresM_surj σ)
  let ψbar : (M ≃ₐ[K] M) → ℤˣ := fun σ => ψ (liftM σ)
  have hψbar_eq : ∀ τ : K.fixingSubgroup, ψ τ = ψbar (resM τ) := by
    intro τ
    have hdiff : (τ⁻¹ * liftM (resM τ)).1 ∈ M.fixingSubgroup := by
      intro x
      have h1 := hresM_apply τ x
      have h2 := hresM_apply (liftM (resM τ)) x
      rw [hliftM] at h2
      change τ.1⁻¹ ((liftM (resM τ)).1 x.1) = x.1
      rw [← h2, h1]
      exact τ.1.symm_apply_apply x.1
    have h1 := hMker (τ⁻¹ * liftM (resM τ)) hdiff
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  have hψbar_mul : ∀ σ₁ σ₂ : M ≃ₐ[K] M, ψbar (σ₁ * σ₂) = ψbar σ₁ * ψbar σ₂ := by
    intro σ₁ σ₂
    have h := hψbar_eq (liftM σ₁ * liftM σ₂)
    rw [map_mul, map_mul, hliftM, hliftM] at h
    exact h.symm
  have hlin : LinearIndependent M (fun σ : M ≃ₐ[K] M => (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) :=
    (linearIndependent_algHom_toLinearMap K M M).comp _ AlgEquiv.coe_toAlgHom_injective
  have hne_zero : (∑ σ : M ≃ₐ[K] M, ((ψbar σ : ℤ) : M) • (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) ≠ 0 := by
    intro h0
    have h1 := linearIndependent_iff'.mp hlin Finset.univ (fun σ => ((ψbar σ : ℤ) : M)) h0 1 (Finset.mem_univ 1)
    have hone : ψbar 1 = 1 := by
      have := hψbar_eq 1
      rw [map_one, map_one] at this
      exact this.symm
    rw [hone] at h1
    simp at h1
  have hex : ∃ a : M, (∑ σ : M ≃ₐ[K] M, ((ψbar σ : ℤ) : M) * σ a) ≠ 0 := by
    by_contra! hall
    apply hne_zero
    refine LinearMap.ext fun a => ?_
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hall a
  obtain ⟨a, ha⟩ := hex
  let s₀ : M := ∑ σ : M ≃ₐ[K] M, ((ψbar σ : ℤ) : M) * σ a
  have hs₀_ne : s₀ ≠ 0 := ha
  have hs₀_act : ∀ ρ : M ≃ₐ[K] M, ρ s₀ = ((ψbar ρ : ℤ) : M) * s₀ := by
    intro ρ
    have h1 : ρ s₀ = ∑ σ : M ≃ₐ[K] M, ((ψbar σ : ℤ) : M) * (ρ * σ) a := by
      simp only [s₀, map_sum, map_mul, map_intCast, AlgEquiv.mul_apply]
    rw [h1]
    have hbij : (∑ σ : M ≃ₐ[K] M, ((ψbar σ : ℤ) : M) * (ρ * σ) a) =
        ∑ σ : M ≃ₐ[K] M, ((ψbar (ρ⁻¹ * σ) : ℤ) : M) * σ a := by
      refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_
      simp
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : ψbar ρ⁻¹ = ψbar ρ := by
      have hsq : ψbar ρ * ψbar ρ = 1 := Int.units_mul_self (ψbar ρ)
      have h1' : ψbar (ρ⁻¹ * ρ) = ψbar ρ⁻¹ * ψbar ρ := hψbar_mul ρ⁻¹ ρ
      rw [inv_mul_cancel] at h1'
      have hone : ψbar 1 = 1 := by
        have := hψbar_eq 1
        rw [map_one, map_one] at this
        exact this.symm
      rw [hone] at h1'
      exact mul_right_cancel (h1'.symm.trans hsq.symm)
    rw [hψbar_mul, hinv]
    push_cast
    ring
  have hs₀_sq_fix : s₀ ^ 2 ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K] M)) := by
    intro ⟨ρ, _⟩
    change ρ (s₀ ^ 2) = s₀ ^ 2
    rw [map_pow, hs₀_act ρ, mul_pow]
    have hsq : (((ψbar ρ : ℤ) : M)) ^ 2 = 1 := by
      have : ((ψbar ρ : ℤ)) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, Int.units_sq]
        rfl
      exact_mod_cast this
    rw [hsq, one_mul]
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hs₀_sq_fix
  obtain ⟨α₀, hα₀⟩ := hs₀_sq_fix
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hα₀
    exact hs₀_ne (sq_eq_zero_iff.mp hα₀.symm)
  refine ⟨Units.mk0 α₀ hα₀_ne, Units.mk0 (s₀ : AlgebraicClosure ℚ) (by exact_mod_cast hs₀_ne), ?_, ?_⟩
  · change (s₀ : AlgebraicClosure ℚ) ^ 2 = (α₀ : AlgebraicClosure ℚ)
    have hcast : ((algebraMap K M α₀ : M) : AlgebraicClosure ℚ) = ((s₀ ^ 2 : M) : AlgebraicClosure ℚ) :=
      congrArg (fun x : M => (x : AlgebraicClosure ℚ)) hα₀
    exact hcast.symm
  · intro τ
    change τ.1 (s₀ : AlgebraicClosure ℚ) = ((ψ τ : ℤ) : AlgebraicClosure ℚ) * (s₀ : AlgebraicClosure ℚ)
    rw [← hresM_apply τ s₀, hs₀_act (resM τ), hψbar_eq τ]
    push_cast
    rfl

end OMA.WeakBSDB5BC

/- Part D of the 2-descent finiteness proof: local completions, Galois lifts, and even valuations outside S. -/

namespace OMA.WeakBSDB5D

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

/- 1. Fixed elements of the absolute Galois group in char 0 lie in the base field. -/

lemma fixed_by_galois_mem_base (F : Type) [Field F] [CharZero F]
    (x : AlgebraicClosure F)
    (hx : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, τ x = x) :
    ∃ a : F, algebraMap F (AlgebraicClosure F) a = x := by
  let L : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  have : FiniteDimensional F L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z _
    exact (AlgebraicClosure.isAlgebraic F).isIntegral.isIntegral z
  let M : IntermediateField F (AlgebraicClosure F) := IntermediateField.normalClosure F L (AlgebraicClosure F)
  have : FiniteDimensional F M := normalClosure.is_finiteDimensional F L (AlgebraicClosure F)
  have : IsAlgClosure F (AlgebraicClosure F) :=
    ⟨AlgebraicClosure.isAlgClosed F, AlgebraicClosure.isAlgebraic F⟩
  have : Normal F (AlgebraicClosure F) := IsAlgClosure.normal F (AlgebraicClosure F)
  have : Normal F M := normalClosure.normal F L (AlgebraicClosure F)
  have : IsGalois F M := {}
  have hxM : x ∈ M := IntermediateField.le_normalClosure L (IntermediateField.subset_adjoin F _ (by simp))
  have hfix : (⟨x, hxM⟩ : M) ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) := by
    intro ⟨σ, _⟩
    apply Subtype.ext
    change (σ ⟨x, hxM⟩ : AlgebraicClosure F) = x
    let σ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ.liftNormal (AlgebraicClosure F)
    have hcomm := σ.liftNormal_commutes (AlgebraicClosure F) ⟨x, hxM⟩
    change σ' x = (σ ⟨x, hxM⟩ : AlgebraicClosure F) at hcomm
    rw [← hcomm]
    exact hx σ'
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
  obtain ⟨a, ha⟩ := hfix
  refine ⟨a, ?_⟩
  exact congrArg (fun y : M => (y : AlgebraicClosure F)) ha

/- 2. Embedding of completions `ℚ_v →+* K_w` for `v = w.under (𝓞 ℚ)`. -/

lemma intValuation_algebraMap_le (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (r : 𝓞 ℚ) :
    w.intValuation (algebraMap (𝓞 ℚ) (𝓞 K) r) ≤ (w.under (𝓞 ℚ)).intValuation r := by
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  by_cases hr : r = 0
  · subst hr; simp
  have hrK : algebraMap (𝓞 ℚ) (𝓞 K) r ≠ 0 := by
    intro h0
    apply hr
    apply IsFractionRing.injective (𝓞 ℚ) ℚ
    apply (algebraMap ℚ K).injective
    rw [map_zero, map_zero, ← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ K,
      IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) K, h0, map_zero]
  rw [w.intValuation_if_neg hrK, v.intValuation_if_neg hr]
  rw [WithZero.exp_le_exp, neg_le_neg_iff]
  norm_cast
  set m := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 ℚ))).factors
  have hdvd : v.asIdeal ^ m ∣ Ideal.span {r} := by
    rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
    exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr (by simp [hr]))
      v.associates_irreducible |>.mpr le_rfl
  have hmem_v : r ∈ v.asIdeal ^ m :=
    Ideal.dvd_span_singleton.mp hdvd
  have hmap_le : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) (v.asIdeal ^ m) ≤ w.asIdeal ^ m := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_comap_le) m
  have hmem_w : algebraMap (𝓞 ℚ) (𝓞 K) r ∈ w.asIdeal ^ m :=
    hmap_le (Ideal.mem_map_of_mem _ hmem_v)
  have hdvd_w : w.asIdeal ^ m ∣ Ideal.span {algebraMap (𝓞 ℚ) (𝓞 K) r} :=
    Ideal.dvd_span_singleton.mpr hmem_w
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow] at hdvd_w
  exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr (by simp [hrK]))
    w.associates_irreducible).mp hdvd_w

lemma valuation_algebraMap_le_of_le_one (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (q : ℚ)
    (hq : (w.under (𝓞 ℚ)).valuation ℚ q ≤ 1) :
    w.valuation K (algebraMap ℚ K q) ≤ (w.under (𝓞 ℚ)).valuation ℚ q := by
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  let a : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) q.num
  let b : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) (q.den : ℤ)
  have ha_val : algebraMap (𝓞 ℚ) ℚ a = (q.num : ℚ) := by
    simp [a]
  have hb_val : algebraMap (𝓞 ℚ) ℚ b = (q.den : ℚ) := by
    simp [b]
  have hq_div : q = algebraMap (𝓞 ℚ) ℚ a / algebraMap (𝓞 ℚ) ℚ b := by
    rw [ha_val, hb_val]
    exact (Rat.num_div_den q).symm
  have hb_ne0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcop : IsCoprime a b := by
    have h1 : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact q.reduced
    exact h1.map (algebraMap ℤ (𝓞 ℚ))
  have hb_not_mem : b ∉ v.asIdeal := by
    intro hbv
    have hbv_lt : v.intValuation b < 1 := (v.intValuation_lt_one_iff_mem b).mpr hbv
    have hav_le : v.intValuation a ≤ v.intValuation b := by
      have hdiv_v : v.valuation ℚ q = v.intValuation a / v.intValuation b := by
        rw [hq_div, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap]
      have hbv_pos : 0 < v.intValuation b :=
        zero_lt_iff.mpr (v.intValuation_ne_zero b (by
          intro hb0
          apply hb_ne0
          rw [← hb_val, hb0, map_zero]))
      rw [hdiv_v] at hq
      exact (div_le_one₀ hbv_pos).mp hq
    have hav_lt : v.intValuation a < 1 := lt_of_le_of_lt hav_le hbv_lt
    have hav : a ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem a).mp hav_lt
    obtain ⟨x, y, hxy⟩ := hcop
    have h1mem : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [← hxy]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left x hav) (v.asIdeal.mul_mem_left y hbv)
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  have hbw_not_mem : algebraMap (𝓞 ℚ) (𝓞 K) b ∉ w.asIdeal := hb_not_mem
  have hbv_one : v.intValuation b = 1 := v.intValuation_eq_one_iff.mpr hb_not_mem
  have hbw_one : w.intValuation (algebraMap (𝓞 ℚ) (𝓞 K) b) = 1 :=
    w.intValuation_eq_one_iff.mpr hbw_not_mem
  have hqK : algebraMap ℚ K q =
      algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) a) /
      algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) b) := by
    rw [hq_div, map_div₀, ← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ K,
      ← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ K,
      IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) K]
  rw [hqK, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hbw_one, div_one]
  rw [hq_div, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hbv_one, div_one]
  exact intValuation_algebraMap_le K w a

lemma exists_adicCompletion_embedding (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    ∃ ι : v.adicCompletion ℚ →+* w.adicCompletion K,
      ∀ q : ℚ, ι (algebraMap ℚ (v.adicCompletion ℚ) q) = algebraMap ℚ (w.adicCompletion K) q := by
  intro v
  let f : WithVal (v.valuation ℚ) →+* w.adicCompletion K :=
    (algebraMap K (w.adicCompletion K)).comp ((algebraMap ℚ K).comp (WithVal.equiv (v.valuation ℚ)).toRingHom)
  have hf_cont : Continuous f := by
    refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
    simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
      (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
    intro γ
    let u : WithZero (Multiplicative ℤ) :=
      min (MonoidWithZeroHom.ValueGroup₀.embedding γ.val) 1
    have hu_ne : u ≠ 0 := by
      have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by
        simp
      exact ne_of_gt (lt_min (zero_lt_iff.mpr hγ0) zero_lt_one)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, WithZero.exp m = u := by
      obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
      exact ⟨Multiplicative.toAdd a, by simpa [WithZero.exp] using ha⟩
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    let πq : ℚ := algebraMap (𝓞 ℚ) ℚ π
    have hπ_val : v.valuation ℚ πq = WithZero.exp (-1) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, hπ]
    let x₀ : WithVal (v.valuation ℚ) := (WithVal.equiv (v.valuation ℚ)).symm (πq ^ (-m))
    have hx₀_val : v.valuation ℚ (WithVal.equiv (v.valuation ℚ) x₀) = u := by
      simp only [x₀, RingEquiv.apply_symm_apply, map_zpow₀, hπ_val, ← WithZero.exp_zsmul,
        smul_eq_mul, mul_neg_one, neg_neg, hm]
    have hx₀_ne : (Valued.v (R := WithVal (v.valuation ℚ))).restrict x₀ ≠ 0 := by
      rw [Valuation.restrict_def, ne_eq, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
      change v.valuation ℚ (WithVal.equiv (v.valuation ℚ) x₀) ≠ 0
      rw [hx₀_val]
      exact hu_ne
    refine ⟨Units.mk0 ((Valued.v (R := WithVal (v.valuation ℚ))).restrict x₀) hx₀_ne, fun q hq => ?_⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hq ⊢
    have hq_lt : v.valuation ℚ (WithVal.equiv (v.valuation ℚ) q) < u := by
      rw [← hx₀_val]
      exact hq
    have hq_le1 : v.valuation ℚ (WithVal.equiv (v.valuation ℚ) q) ≤ 1 :=
      le_trans (le_of_lt hq_lt) (min_le_right _ _)
    have hq_ltγ : v.valuation ℚ (WithVal.equiv (v.valuation ℚ) q) <
        MonoidWithZeroHom.ValueGroup₀.embedding γ.val :=
      lt_of_lt_of_le hq_lt (min_le_left _ _)
    have hf_val : Valued.v (f q) = w.valuation K (algebraMap ℚ K (WithVal.equiv (v.valuation ℚ) q)) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap ℚ K (WithVal.equiv (v.valuation ℚ) q))
    change (Valued.v (R := w.adicCompletion K)).restrict (f q) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding, hf_val]
    exact lt_of_le_of_lt (valuation_algebraMap_le_of_le_one K w _ hq_le1) hq_ltγ
  let ι0 : (v.valuation ℚ).Completion →+* w.adicCompletion K :=
    UniformSpace.Completion.extensionHom f hf_cont
  refine ⟨ι0.comp (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom, fun q => ?_⟩
  have hcoe : (HeightOneSpectrum.adicCompletion.equiv ℚ v) (algebraMap ℚ (v.adicCompletion ℚ) q) =
      (((WithVal.equiv (v.valuation ℚ)).symm q : WithVal (v.valuation ℚ)) : (v.valuation ℚ).Completion) := rfl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hcoe]
  rw [UniformSpace.Completion.extensionHom_coe]
  simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  exact (IsScalarTower.algebraMap_apply ℚ K (w.adicCompletion K) q).symm

/- 3. Ultrametric valuation lemma in `K_w` for `Y^2 = (X - e₁)(X - e₂)(X - e₃)`. -/

lemma isSquare_valued_sub_of_cubic {F : Type} [Field F] [Valued F (WithZero (Multiplicative ℤ))]
    {e₁ e₂ e₃ X Y : F}
    (he₁ : Valued.v e₁ ≤ 1) (he₂ : Valued.v e₂ ≤ 1) (he₃ : Valued.v e₃ ≤ 1)
    (h12 : Valued.v (e₁ - e₂) = 1) (h13 : Valued.v (e₁ - e₃) = 1)
    (heq : Y ^ 2 = (X - e₁) * (X - e₂) * (X - e₃)) :
    IsSquare (Valued.v (X - e₁)) := by
  by_cases hX : 1 < Valued.v X
  · have hXe : ∀ e : F, Valued.v e ≤ 1 → Valued.v (X - e) = Valued.v X := by
      intro e he
      have hlt : Valued.v (-e) < Valued.v X := by
        rw [Valuation.map_neg]
        exact lt_of_le_of_lt he hX
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hlt]
    have h1 : Valued.v (X - e₁) = Valued.v X := hXe e₁ he₁
    have h2 : Valued.v (X - e₂) = Valued.v X := hXe e₂ he₂
    have h3 : Valued.v (X - e₃) = Valued.v X := hXe e₃ he₃
    have hval := congrArg Valued.v heq
    rw [map_pow, map_mul, map_mul, h1, h2, h3] at hval
    have hXne : Valued.v X ≠ 0 := by
      intro h0; rw [h0] at hX; exact not_lt_of_ge zero_le hX
    refine ⟨Valued.v Y / Valued.v X, ?_⟩
    rw [h1, div_mul_div_comm, ← sq, ← sq, hval]
    have hcube : Valued.v X * Valued.v X * Valued.v X / Valued.v X ^ 2 = Valued.v X := by
      rw [sq, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hXne hXne)]
    rw [hcube]
  · push Not at hX
    have hX1_le : Valued.v (X - e₁) ≤ 1 := by
      calc Valued.v (X - e₁) ≤ max (Valued.v X) (Valued.v e₁) := Valuation.map_sub _ X e₁
        _ ≤ 1 := max_le hX he₁
    rcases eq_or_lt_of_le hX1_le with h1 | hlt1
    · rw [h1]; exact ⟨1, by simp⟩
    · have hX2 : Valued.v (X - e₂) = 1 := by
        have hsplit : X - e₂ = (X - e₁) + (e₁ - e₂) := by ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [h12]; exact hlt1), h12]
      have hX3 : Valued.v (X - e₃) = 1 := by
        have hsplit : X - e₃ = (X - e₁) + (e₁ - e₃) := by ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [h13]; exact hlt1), h13]
      have hval := congrArg Valued.v heq
      rw [map_pow, map_mul, map_mul, hX2, hX3, mul_one, mul_one, sq] at hval
      exact ⟨Valued.v Y, hval.symm⟩

end OMA.WeakBSDB5D

/- Part E of the 2-descent finiteness proof: finiteness of K(S, 2). -/

namespace OMA.WeakBSDB5E

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

lemma finite_units_mod_squares (K : Type) [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  let sq : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  obtain ⟨n, bgen, hbgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := Additive (𝓞 K)ˣ)
  let f : (Fin n → ℤ) →ₗ[ℤ] Additive (𝓞 K)ˣ := Fintype.linearCombination ℤ bgen
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hbgen]
  let g : (Fin n → Bool) → (𝓞 K)ˣ ⧸ sq := fun b =>
    QuotientGroup.mk (Additive.toMul (f (fun i => if b i then 1 else 0)))
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, hv⟩ := hf (Additive.ofMul u)
    let qv : Fin n → ℤ := fun i => v i / 2
    let rv : Fin n → ℤ := fun i => v i % 2
    have hv_eq : v = (2 : ℤ) • qv + rv := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qv, rv]
      omega
    have hu : u = (Additive.toMul (f qv)) ^ 2 * Additive.toMul (f rv) := by
      have h1 := congrArg Additive.toMul hv.symm
      rw [toMul_ofMul, hv_eq, map_add, map_smul, toMul_add] at h1
      have h2 : Additive.toMul ((2 : ℤ) • f qv) = (Additive.toMul (f qv)) ^ 2 := by
        rw [toMul_zsmul]
        rfl
      rw [h2] at h1
      exact h1
    refine ⟨fun i => (rv i == 1), ?_⟩
    have hrv : (fun i => if (rv i == 1) then (1 : ℤ) else 0) = rv := by
      ext i
      have h0 : 0 ≤ rv i := Int.emod_nonneg (v i) (by norm_num)
      have h2 : rv i < 2 := Int.emod_lt_of_pos (v i) (by norm_num)
      change (if (rv i == 1) = true then (1 : ℤ) else 0) = rv i
      by_cases h1 : rv i = 1
      · simp [h1]
      · have h0' : rv i = 0 := by omega
        simp [h0']
    dsimp only [g]
    rw [hrv, hu, QuotientGroup.eq]
    have : (Additive.toMul (f rv))⁻¹ * (Additive.toMul (f qv) ^ 2 * Additive.toMul (f rv)) =
        Additive.toMul (f qv) ^ 2 := by
      rw [mul_comm (Additive.toMul (f qv) ^ 2), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [this]
    exact ⟨Additive.toMul (f qv), rfl⟩
  exact Finite.of_surjective g hg

lemma valuation_eq_exp_neg_count {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : 𝓞 K} (hn : n ≠ 0) (d : (𝓞 K)⁰) :
    w.valuation K (IsLocalization.mk' K n d) =
      WithZero.exp (-(((Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.span {n} : Ideal (𝓞 K))).factors : ℤ) -
        ((Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K))).factors : ℤ))) := by
  have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd]
  rw [div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add]
  congr 1
  omega

lemma isSquare_exp_iff (m : ℤ) : IsSquare (WithZero.exp m : WithZero (Multiplicative ℤ)) ↔ Even m := by
  constructor
  · rintro ⟨u, hu⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp at hu
    · obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hu0
      have hmul : Multiplicative.ofAdd m = a * a := by
        exact WithZero.coe_injective hu
      have hm : m = Multiplicative.toAdd a + Multiplicative.toAdd a := by
        have := congrArg Multiplicative.toAdd hmul
        simpa [toAdd_mul] using this
      exact ⟨Multiplicative.toAdd a, hm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨WithZero.exp k, ?_⟩
    rw [← WithZero.exp_add]

lemma finite_KS2 (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range //
      ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
        IsSquare (w.valuation K (α : K))} := by
  let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK //
    ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
      IsSquare (w.valuation K (α : K))}
  have hrep : ∀ α : Kˣ, ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : S → Fin 2),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → IsSquare (w.valuation K (α : K))) →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) =
        (I : FractionalIdeal (𝓞 K)⁰ K) ^ 2 *
          ∏ w : S, (w.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ((r w : ℕ) : ℤ) := by
    intro α
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ (α : K)
    dsimp only at hnd
    have hn : n ≠ 0 := by
      intro h0
      rw [h0, IsLocalization.mk'_zero] at hnd
      exact α.ne_zero hnd.symm
    have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let e : HeightOneSpectrum (𝓞 K) → ℤ := fun w =>
      ((Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.span {n} : Ideal (𝓞 K))).factors : ℤ) -
        ((Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K))).factors : ℤ)
    have hfin_supp : (Function.mulSupport fun w : HeightOneSpectrum (𝓞 K) =>
        (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e w / 2)).Finite := by
      have hfin_e : (Function.support e).Finite := by
        have hmk_inj : Function.Injective (fun w : HeightOneSpectrum (𝓞 K) => Associates.mk w.asIdeal) := by
          intro w₁ w₂ h
          rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
          have hu1 : (u : Ideal (𝓞 K)) = 1 := (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
          rw [hu1, mul_one] at hu
          exact HeightOneSpectrum.ext hu
        have hcount_fin : ∀ I : Ideal (𝓞 K), I ≠ 0 →
            (Function.support fun w : HeightOneSpectrum (𝓞 K) =>
              (Associates.mk w.asIdeal).count (Associates.mk I).factors).Finite := by
          intro I hI
          have htop : (Associates.mk I).factors ≠ ⊤ :=
            Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hI)
          obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
          have hsfin : (((s.map Subtype.val).toFinset : Set (Associates (Ideal (𝓞 K))))).Finite :=
            (s.map Subtype.val).toFinset.finite_toSet
          refine (hsfin.preimage hmk_inj.injOn).subset fun w hw => ?_
          simp only [Function.mem_support, ne_eq, ← hs] at hw
          simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
          have hmem : ⟨Associates.mk w.asIdeal, w.associates_irreducible⟩ ∈ s :=
            Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible])
          exact ⟨_, hmem, rfl⟩
        exact ((hcount_fin (Ideal.span {n}) (by simp [hn])).union
          (hcount_fin (Ideal.span {(d : 𝓞 K)}) (by simp [hd]))).subset fun w hw => by
          by_contra hnot
          simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
          simp only [Function.mem_support, e, hnot.1, hnot.2, sub_self] at hw
          exact hw rfl
      exact hfin_e.subset fun w hw => by
        intro he0
        apply hw
        simp [he0]
    let I0 : FractionalIdeal (𝓞 K)⁰ K :=
      ∏ᶠ w : HeightOneSpectrum (𝓞 K), (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e w / 2)
    have hI0_ne : I0 ≠ 0 := by
      dsimp only [I0]
      rw [finprod_eq_prod _ hfin_supp]
      refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
      exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)
    let r : S → Fin 2 := fun w => ⟨(e w.1 % 2).toNat, by
      have h0 : 0 ≤ e w.1 % 2 := Int.emod_nonneg _ (by norm_num)
      have h2 : e w.1 % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
      omega⟩
    refine ⟨Units.mk0 I0 hI0_ne, r, fun heven => ?_⟩
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction (K := K) hn d
    rw [hnd] at hfac
    rw [← hfac]
    have hrem : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → e w % 2 = 0 := by
      intro w hw
      have hsq := heven w hw
      rw [← hnd, valuation_eq_exp_neg_count w hn d, isSquare_exp_iff] at hsq
      obtain ⟨k, hk⟩ := hsq
      dsimp only [e]
      omega
    have hfin_rem : (Function.mulSupport fun w : HeightOneSpectrum (𝓞 K) =>
        (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e w % 2)).Finite := by
      refine S.finite_toSet.subset fun w hw => ?_
      by_contra hnot
      apply hw
      simp [hrem w hnot]
    have hsplit : (∏ᶠ w : HeightOneSpectrum (𝓞 K), (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e w)) =
        (∏ᶠ w : HeightOneSpectrum (𝓞 K), (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (2 * (e w / 2))) *
        (∏ᶠ w : HeightOneSpectrum (𝓞 K), (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e w % 2)) := by
      rw [← finprod_mul_distrib]
      · refine finprod_congr fun w => ?_
        rw [← zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)]
        congr 1
        omega
      · exact hfin_supp.subset fun w hw => by
          intro h1
          apply hw
          dsimp only at h1 ⊢
          rw [mul_comm, zpow_mul, h1, one_zpow]
      · exact hfin_rem
    rw [hsplit]
    congr 1
    · change (∏ᶠ w : HeightOneSpectrum (𝓞 K), (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (2 * (e w / 2))) = I0 ^ 2
      have hpow : (∏ᶠ w : HeightOneSpectrum (𝓞 K), (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (2 * (e w / 2))) =
          ∏ᶠ w : HeightOneSpectrum (𝓞 K), ((w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (e w / 2)) ^ (2 : ℕ) := by
        refine finprod_congr fun w => ?_
        rw [mul_comm, zpow_mul, zpow_two, sq]
      rw [hpow]
      dsimp only [I0]
      rw [finprod_eq_prod _ hfin_supp, finprod_eq_prod_of_mulSupport_subset _ (s := hfin_supp.toFinset)
        (fun w hw => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          intro h1
          apply hw
          dsimp only at h1 ⊢
          rw [h1, one_pow])]
      exact Finset.prod_pow _ _ _
    · rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
        by_contra hnot
        apply hw
        simp [hrem w hnot])]
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      have h0 : 0 ≤ e w.1 % 2 := Int.emod_nonneg _ (by norm_num)
      change e w.1 % 2 = ((e w.1 % 2).toNat : ℤ)
      omega
  let pick : KS2 → Kˣ := fun q => Classical.choose (QuotientGroup.mk_surjective q.1)
  have hpick : ∀ q : KS2, QuotientGroup.mk (pick q) = q.1 :=
    fun q => Classical.choose_spec (QuotientGroup.mk_surjective q.1)
  let Iof : KS2 → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun q => Classical.choose (hrep (pick q))
  let rof : KS2 → (S → Fin 2) := fun q => Classical.choose (Classical.choose_spec (hrep (pick q)))
  have hfac_of : ∀ q : KS2,
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((pick q : Kˣ) : K) =
        (Iof q : FractionalIdeal (𝓞 K)⁰ K) ^ 2 *
          ∏ w : S, (w.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ((rof q w : ℕ) : ℤ) :=
    fun q => Classical.choose_spec (Classical.choose_spec (hrep (pick q))) (q.2 (pick q) (hpick q))
  let Φ : KS2 → (S → Fin 2) × ClassGroup (𝓞 K) := fun q => (rof q, ClassGroup.mk K (Iof q))
  have hcod : Finite ((S → Fin 2) × ClassGroup (𝓞 K)) := inferInstance
  have hfib : ∀ y : (S → Fin 2) × ClassGroup (𝓞 K), Finite {q : KS2 // Φ q = y} := by
    intro y
    by_cases hne : Nonempty {q : KS2 // Φ q = y}
    · obtain ⟨⟨q₀, hq₀⟩⟩ := hne
      let sqO : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
      have hfinO : Finite ((𝓞 K)ˣ ⧸ sqO) := finite_units_mod_squares K
      let mapO : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK :=
        QuotientGroup.map sqO sqK (Units.map (algebraMap (𝓞 K) K).toMonoidHom) (by
          rintro _ ⟨u, rfl⟩
          exact ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u, by simp [powMonoidHom]⟩)
      let ψ : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK := fun u => q₀.1 * mapO u
      have hsub : ∀ q : {q : KS2 // Φ q = y}, ∃ u : (𝓞 K)ˣ ⧸ sqO, ψ u = q.1.1 := by
        rintro ⟨q, hq⟩
        have hreq : rof q = rof q₀ := by
          have := congrArg Prod.fst (hq.trans hq₀.symm)
          exact this
        have hceq : ClassGroup.mk K (Iof q) = ClassGroup.mk K (Iof q₀) := by
          have := congrArg Prod.snd (hq.trans hq₀.symm)
          exact this
        have hquot_one : ClassGroup.mk K (Iof q * (Iof q₀)⁻¹) = 1 := by
          rw [map_mul, map_inv, hceq, mul_inv_cancel]
        have hprinc : ∃ β : Kˣ,
            (Iof q * (Iof q₀)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
              toPrincipalIdeal (𝓞 K) K β := by
          rw [ClassGroup.mk_def] at hquot_one
          change QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K))).range _ = 1 at hquot_one
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, MonoidHom.mem_range] at hquot_one
          obtain ⟨β', hβ'⟩ := hquot_one
          let eK : K ≃+* FractionRing (𝓞 K) :=
            (IsLocalization.algEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))).toRingEquiv
          let β : Kˣ := Units.map eK.symm.toMonoidHom β'
          refine ⟨β, ?_⟩
          apply (Units.mapEquiv (FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))).toMulEquiv).injective
          apply Units.ext
          have hβ_val : (FractionalIdeal.spanSingleton (𝓞 K)⁰ (β' : FractionRing (𝓞 K))) =
              FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))
                ((Iof q * (Iof q₀)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
            simpa [coe_toPrincipalIdeal] using congrArg Units.val hβ'
          simp only [Units.coe_mapEquiv, coe_toPrincipalIdeal]
          show (FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K)))
              ((Iof q * (Iof q₀)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
            (FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K)))
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (β : K))
          rw [← hβ_val, FractionalIdeal.canonicalEquiv_spanSingleton]
          congr 1
          change (β' : FractionRing (𝓞 K)) = eK (eK.symm (β' : FractionRing (𝓞 K)))
          exact (eK.apply_symm_apply _).symm
        obtain ⟨β, hβ⟩ := hprinc
        let uK : Kˣ := pick q * (pick q₀)⁻¹ * (β ^ 2)⁻¹
        have hspan1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (uK : K) = 1 := by
          have hJ_ne : (∏ w : S, (w.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ((rof q₀ w : ℕ) : ℤ)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
            exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.1.ne_bot)
          have h1 := hfac_of q
          have h0 := hfac_of q₀
          rw [hreq] at h1
          have hdiv : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((pick q * (pick q₀)⁻¹ : Kˣ) : K) =
              ((Iof q * (Iof q₀)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ^ 2 := by
            rw [Units.val_mul, Units.val_inv_eq_inv_val,
              ← FractionalIdeal.spanSingleton_mul_spanSingleton,
              ← FractionalIdeal.spanSingleton_inv, h1, h0, mul_inv]
            rw [mul_assoc, mul_left_comm (∏ w : S, _), ← mul_assoc, mul_inv_cancel₀ hJ_ne, mul_one]
            rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow]
          have hβ' : ((Iof q * (Iof q₀)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (β : K) := by
            rw [hβ]
            exact coe_toPrincipalIdeal β
          rw [hβ', FractionalIdeal.spanSingleton_pow] at hdiv
          have huK_val : (uK : K) = ((pick q * (pick q₀)⁻¹ : Kˣ) : K) * (((β : K) ^ 2)⁻¹) := by
            simp [uK]
          rw [huK_val, ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← FractionalIdeal.spanSingleton_inv,
            hdiv, mul_inv_cancel₀]
          exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr (pow_ne_zero 2 β.ne_zero)
        have hu_mem : ∃ x' : 𝓞 K, algebraMap (𝓞 K) K x' = (uK : K) := by
          have h1 : (uK : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← hspan1]
            exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (uK : K)
          rwa [FractionalIdeal.mem_one_iff] at h1
        have hu_inv_mem : ∃ x' : 𝓞 K, algebraMap (𝓞 K) K x' = ((uK⁻¹ : Kˣ) : K) := by
          have hspan1' : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((uK⁻¹ : Kˣ) : K) = 1 := by
            rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, hspan1, inv_one]
          have h1 : ((uK⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← hspan1']
            exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _
          rwa [FractionalIdeal.mem_one_iff] at h1
        obtain ⟨uO, huO⟩ := hu_mem
        obtain ⟨vO, hvO⟩ := hu_inv_mem
        have huv : uO * vO = 1 := by
          apply IsFractionRing.injective (𝓞 K) K
          rw [map_mul, map_one, huO, hvO, Units.val_inv_eq_inv_val, mul_inv_cancel₀ uK.ne_zero]
        let u_unit : (𝓞 K)ˣ := ⟨uO, vO, huv, by rw [mul_comm, huv]⟩
        refine ⟨QuotientGroup.mk u_unit, ?_⟩
        dsimp only [ψ, mapO]
        rw [← hpick q₀, ← hpick q, QuotientGroup.map_mk, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have hval : (pick q₀ * Units.map (algebraMap (𝓞 K) K).toMonoidHom u_unit)⁻¹ * pick q = β ^ 2 := by
          apply Units.ext
          have hu_eq : (Units.map (algebraMap (𝓞 K) K).toMonoidHom u_unit : K) = (uK : K) := huO
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, hu_eq, uK, Units.val_pow_eq_pow_val]
          field_simp [β.ne_zero, (pick q₀).ne_zero]
        rw [hval]
        exact ⟨β, rfl⟩
      have hinj : Function.Injective (fun q : {q : KS2 // Φ q = y} => q.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      have : Finite (Set.range ψ) := Set.finite_range ψ
      exact Finite.of_injective (fun q : {q : KS2 // Φ q = y} => (⟨q.1.1, hsub q⟩ : Set.range ψ))
        fun _ _ h => hinj (congrArg (fun x : Set.range ψ => x.1) h)
    · rw [not_nonempty_iff] at hne
      exact inferInstance
  have hEquiv : KS2 ≃ Σ y : (S → Fin 2) × ClassGroup (𝓞 K), {q : KS2 // Φ q = y} :=
    (Equiv.sigmaFiberEquiv Φ).symm
  exact Finite.of_equiv _ hEquiv.symm

end OMA.WeakBSDB5E

namespace OMA.WeakBSDB5Final

open CategoryTheory WeierstrassCurve WeierstrassCurve.Affine ContinuousCohomology
open TopRep ContRepresentation IsDedekindDomain NumberField
open OMA.WeakBSDB5 OMA.WeakBSDB5BC OMA.WeakBSDB5D OMA.WeakBSDB5E
open scoped Classical nonZeroDivisors

/- Helper: `ℤˣ`-valued version of `chi1` -/

noncomputable def chi1Z (A B : ℤ) (e₁ : AlgebraicClosure ℚ)
    (T : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) : ℤˣ :=
  match T with
  | .zero => 1
  | .some x _ _ => if x = e₁ then 1 else -1

lemma chi1Z_cast (A B : ℤ) (e₁ : AlgebraicClosure ℚ)
    (T : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) :
    ((chi1Z A B e₁ T : ℤ) : AlgebraicClosure ℚ) = chi1 A B e₁ T := by
  cases T with
  | zero => simp [chi1Z, chi1]
  | some x y h =>
    dsimp [chi1Z, chi1]
    split_ifs <;> simp

lemma chi1Z_add (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {e₁ e₂ e₃ : AlgebraicClosure ℚ}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : AlgebraicClosure ℚ))
    (hB : e₁ * e₂ * e₃ = -(B : AlgebraicClosure ℚ))
    {T₁ T₂ : ((curve A B)⁄(AlgebraicClosure ℚ)).Point}
    (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0) :
    chi1Z A B e₁ (T₁ + T₂) = chi1Z A B e₁ T₁ * chi1Z A B e₁ T₂ := by
  apply Units.ext
  have hcast : ((chi1Z A B e₁ (T₁ + T₂) : ℤ) : AlgebraicClosure ℚ) =
      ((chi1Z A B e₁ T₁ * chi1Z A B e₁ T₂ : ℤˣ) : AlgebraicClosure ℚ) := by
    rw [Units.val_mul, Int.cast_mul, chi1Z_cast, chi1Z_cast, chi1Z_cast]
    exact chi1_add_of_two_torsion A B hΔ h12 h13 h23 hsum hA hB hT₁ hT₂
  exact_mod_cast hcast

lemma eq_of_chi1Z_eq (A B : ℤ) {e₁ e₂ e₃ : AlgebraicClosure ℚ}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : AlgebraicClosure ℚ))
    (hB : e₁ * e₂ * e₃ = -(B : AlgebraicClosure ℚ))
    {T₁ T₂ : ((curve A B)⁄(AlgebraicClosure ℚ)).Point}
    (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0)
    (h1 : chi1Z A B e₁ T₁ = chi1Z A B e₁ T₂)
    (h2 : chi1Z A B e₂ T₁ = chi1Z A B e₂ T₂) : T₁ = T₂ := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rcases two_torsion_eq_zero_or_root A B hsum hA hB T₁ hT₁ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases two_torsion_eq_zero_or_root A B hsum hA hB T₂ hT₂ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals first
    | rfl
    | (simp [chi1Z, h12, h12.symm, h13.symm, h23.symm] at h1 h2)

/- Glue 1: Inject `Sha(E/ℚ)[2]` into continuous locally-coboundary 1-cocycles `Gℚ → E[2]`. -/

lemma sha_two_torsion_to_cocycle (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let E := curve A B
    ∃ Z : {x : E.tateShafarevich // (2 : ℕ) • x = 0} →
        Field.absoluteGaloisGroup ℚ → E.galoisRepresentation,
      Function.Injective Z ∧
      (∀ x, Continuous (Z x)) ∧
      (∀ x σ τ, Z x (σ * τ) = Z x σ + E.galoisRepresentation.ρ σ (Z x τ)) ∧
      (∀ x σ, (2 : ℕ) • Z x σ = 0) ∧
      (∀ x (v : HeightOneSpectrum (𝓞 ℚ)), ∃ Qv : E.galoisRepresentation,
        ∀ τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) τ
          Z x σ = E.galoisRepresentation.ρ σ Qv - Qv) := by
  intro E
  let X := {x : E.tateShafarevich // (2 : ℕ) • x = 0}
  have hex : ∀ x : X, ∃ (z₀ : cocycles E.galoisRepresentation 1) (Q₀ : E.galoisRepresentation),
      ((homogeneousCochains E.galoisRepresentation).d 1 2).hom
        (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom z₀) = 0 ∧
      (ContinuousCohomology.π E.galoisRepresentation 1).hom z₀ = x.1.1 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ,
        (2 : ℕ) • ((((homogeneousCochains E.galoisRepresentation).iCycles 1).hom z₀).1 1 σ) =
          E.galoisRepresentation.ρ σ ((2 : ℕ) • Q₀) - (2 : ℕ) • Q₀ := by
    intro x
    obtain ⟨z₀, hz₀_d, hz₀_π⟩ := homology1_exists_cycle E.galoisRepresentation x.1.1
    have h2π : (ContinuousCohomology.π E.galoisRepresentation 1).hom ((2 : ℕ) • z₀) = 0 := by
      rw [map_nsmul, hz₀_π]
      have hx2 : (2 : ℕ) • x.1 = 0 := x.2
      exact congrArg Subtype.val hx2
    obtain ⟨f, hf⟩ := (homology1_eq_zero_iff E.galoisRepresentation ((2 : ℕ) • z₀)).mp h2π
    obtain ⟨Q₀, hQ₀⟩ := two_nsmul_surjective A B hΔ (f.1 1)
    refine ⟨z₀, Q₀, hz₀_d, hz₀_π, fun σ => ?_⟩
    have hpt := congrArg (fun c : (homogeneousCochains E.galoisRepresentation).X 1 => c.1 1 σ) hf
    rw [coboundary1_apply] at hpt
    have hQ₀' : (2 : ℕ) • (Q₀ : E.galoisRepresentation) = f.1 1 := hQ₀
    rw [← hQ₀'] at hpt
    rw [map_nsmul] at hpt
    exact hpt.symm
  let z0Of : X → cocycles E.galoisRepresentation 1 := fun x => Classical.choose (hex x)
  let Q0Of : X → E.galoisRepresentation := fun x => Classical.choose (Classical.choose_spec (hex x))
  have hz0_d : ∀ x : X,
      ((homogeneousCochains E.galoisRepresentation).d 1 2).hom
        (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x)) = 0 :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hex x))).1
  have hz0_π : ∀ x : X,
      (ContinuousCohomology.π E.galoisRepresentation 1).hom (z0Of x) = x.1.1 :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hex x))).2.1
  have hz0_2 : ∀ x : X, ∀ σ : Field.absoluteGaloisGroup ℚ,
      (2 : ℕ) • ((((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x)).1 1 σ) =
        E.galoisRepresentation.ρ σ ((2 : ℕ) • Q0Of x) - (2 : ℕ) • Q0Of x :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hex x))).2.2
  let Z : X → Field.absoluteGaloisGroup ℚ → E.galoisRepresentation :=
    fun x σ => (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x)).1 1 σ -
      (E.galoisRepresentation.ρ σ (Q0Of x) - Q0Of x)
  have hdisc : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ heq
    have hdiff : ∀ σ : Field.absoluteGaloisGroup ℚ,
        (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x₁ - z0Of x₂)).1 1 σ =
          E.galoisRepresentation.ρ σ (Q0Of x₁ - Q0Of x₂) - (Q0Of x₁ - Q0Of x₂) := by
      intro σ
      have hσ := congrFun heq σ
      dsimp only [Z] at hσ
      rw [map_sub]
      change (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x₁)).1 1 σ -
          (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x₂)).1 1 σ =
        E.galoisRepresentation.ρ σ (Q0Of x₁ - Q0Of x₂) - (Q0Of x₁ - Q0Of x₂)
      rw [map_sub]
      have h1 : (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x₁)).1 1 σ -
          (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x₂)).1 1 σ =
          (E.galoisRepresentation.ρ σ (Q0Of x₁) - Q0Of x₁) -
            (E.galoisRepresentation.ρ σ (Q0Of x₂) - Q0Of x₂) :=
        sub_eq_sub_iff_sub_eq_sub.mpr hσ
      rw [h1]
      abel
    let f0 : (homogeneousCochains E.galoisRepresentation).X 0 :=
      ⟨⟨fun g => E.galoisRepresentation.ρ g (Q0Of x₁ - Q0Of x₂),
        continuous_orbit_point E (Q0Of x₁ - Q0Of x₂)⟩, fun g => by
        ext h
        have hmul := congrArg (fun m => m (Q0Of x₁ - Q0Of x₂))
          (map_mul E.galoisRepresentation.ρ g (g⁻¹ * h))
        simpa [mul_inv_cancel_left] using hmul.symm⟩
    have hf0 : ((homogeneousCochains E.galoisRepresentation).d 0 1).hom f0 =
        ((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x₁ - z0Of x₂) := by
      apply homogeneous1_eq_of_one_eq
      intro σ
      rw [coboundary1_apply, hdiff σ]
      have h1 : f0.1 1 = Q0Of x₁ - Q0Of x₂ := by
        change E.galoisRepresentation.ρ 1 (Q0Of x₁ - Q0Of x₂) = Q0Of x₁ - Q0Of x₂
        simp
      rw [h1]
    have hπ0 := (homology1_eq_zero_iff E.galoisRepresentation (z0Of x₁ - z0Of x₂)).mpr ⟨f0, hf0⟩
    rw [map_sub, hz0_π x₁, hz0_π x₂, sub_eq_zero] at hπ0
    exact Subtype.ext (Subtype.ext hπ0)
  · intro x
    have h1 : Continuous (fun σ : Field.absoluteGaloisGroup ℚ =>
        (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x)).1 1 σ) :=
      ((((homogeneousCochains E.galoisRepresentation).iCycles 1).hom (z0Of x)).1 1).continuous
    have h2 : Continuous (fun σ : Field.absoluteGaloisGroup ℚ =>
        E.galoisRepresentation.ρ σ (Q0Of x)) := continuous_orbit_point E (Q0Of x)
    have hsub : Continuous (fun p : E.galoisRepresentation × E.galoisRepresentation => p.1 - p.2) :=
      continuous_of_discreteTopology
    exact hsub.comp (h1.prodMk (hsub.comp (h2.prodMk continuous_const)))
  · intro x σ τ
    dsimp only [Z]
    rw [cocycle1_apply_mul E.galoisRepresentation _ (hz0_d x) σ τ]
    rw [map_sub, map_sub, map_mul]
    change _ - (E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ (Q0Of x)) - Q0Of x) =
      _ + (_ - (E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ (Q0Of x)) -
        E.galoisRepresentation.ρ σ (Q0Of x)))
    abel
  · intro x σ
    dsimp only [Z]
    rw [smul_sub, hz0_2 x σ, smul_sub, ← map_nsmul, sub_self]
  · intro x v
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))
    have hmem : x.1.1 ∈ ContinuousCohomology.tateShafarevich
        (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) E.galoisRepresentation 1 := x.1.2.2
    rw [ContinuousCohomology.tateShafarevich_eq_iInf, AddSubgroup.mem_iInf] at hmem
    have hker : (ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1).hom
        x.1.1 = 0 := hmem v
    have hresπ : (ContinuousCohomology.π (TopRep.res φ.toMonoidHom E.galoisRepresentation) 1).hom
        ((ContinuousCohomology.cocyclesMap φ (𝟙 (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1).hom
          (z0Of x)) = 0 := by
      have hnat := congrArg (fun m => m.hom (z0Of x))
        (HomologicalComplex.homologyπ_naturality
          (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res φ.toMonoidHom E.galoisRepresentation))) 1)
      simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hnat
      have hnat' : (ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1).hom
          ((ContinuousCohomology.π E.galoisRepresentation 1).hom (z0Of x)) =
        (ContinuousCohomology.π (TopRep.res φ.toMonoidHom E.galoisRepresentation) 1).hom
          ((ContinuousCohomology.cocyclesMap φ (𝟙 (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1).hom
            (z0Of x)) := hnat
      rw [← hnat', hz0_π x, hker]
    obtain ⟨fv, hfv⟩ := (homology1_eq_zero_iff (TopRep.res φ.toMonoidHom E.galoisRepresentation) _).mp hresπ
    let pv : E.galoisRepresentation := fv.1 1
    refine ⟨pv - Q0Of x, fun τ => ?_⟩
    dsimp only [Z]
    have hpt := congrArg (fun c : (homogeneousCochains (TopRep.res φ.toMonoidHom E.galoisRepresentation)).X 1 => c.1 1 τ) hfv
    have hres := res_cocycle1_apply φ E.galoisRepresentation (z0Of x) τ
    rw [coboundary1_apply] at hpt
    have hpt2 : E.galoisRepresentation.ρ (φ τ) pv - pv =
        ((HomologicalComplex.iCycles E.galoisRepresentation.homogeneousCochains 1).hom (z0Of x)).1 1 (φ τ) :=
      hpt.trans hres
    rw [← hpt2, map_sub]
    abel

/- Helper: extract the exact `RingHom` intertwining `Field.absoluteGaloisGroup.map`. -/

lemma exists_ringHom_comm_absoluteGaloisGroup_map {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) :
    ∃ g : AlgebraicClosure F₁ →+* AlgebraicClosure F₂,
      (∀ a : F₁, g (algebraMap F₁ (AlgebraicClosure F₁) a) = algebraMap F₂ (AlgebraicClosure F₂) (f a)) ∧
      (∀ (τ : Field.absoluteGaloisGroup F₂) (y : AlgebraicClosure F₁),
        g ((Field.absoluteGaloisGroup.map f τ).toAlgHom y) = τ.toAlgHom (g y)) := by
  let : Algebra F₁ F₂ := f.toAlgebra
  let g : AlgebraicClosure F₁ →ₐ[F₁] AlgebraicClosure F₂ := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure F₁) (AlgebraicClosure F₂) := g.toAlgebra
  have : IsScalarTower F₁ (AlgebraicClosure F₁) (AlgebraicClosure F₂) :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  refine ⟨g.toRingHom, fun a => g.commutes a, fun τ y => ?_⟩
  exact ((τ.restrictScalarsHom F₁).restrictNormal_commutes (AlgebraicClosure F₁) y)

/- Glue 2a: Extract local Galois embedding `h'`, lift `μOf`, and local coboundary point `Qw`. -/

lemma local_galois_lift (A B : ℤ)
    {e₁ e₂ e₃ : AlgebraicClosure ℚ}
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : AlgebraicClosure ℚ))
    (hB : e₁ * e₂ * e₃ = -(B : AlgebraicClosure ℚ))
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] [NumberField K]
    (hK : K = IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)))
    (z : Field.absoluteGaloisGroup ℚ → (curve A B).galoisRepresentation)
    (hz_mul : ∀ σ τ, z (σ * τ) = z σ + (curve A B).galoisRepresentation.ρ σ (z τ))
    (hz_two : ∀ σ, (2 : ℕ) • z σ = 0)
    (hz_loc : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ Qv : (curve A B).galoisRepresentation,
      ∀ τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
        let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) τ
        z σ = (curve A B).galoisRepresentation.ρ σ Qv - Qv)
    (w : HeightOneSpectrum (𝓞 K)) :
    let Kw := w.adicCompletion K
    ∃ (h' : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure Kw)
      (μOf : Field.absoluteGaloisGroup Kw → Field.absoluteGaloisGroup ℚ)
      (Qw : (curve A B).galoisRepresentation),
      (∀ x : K, h' (x : AlgebraicClosure ℚ) = algebraMap K (AlgebraicClosure Kw) x) ∧
      (∀ (τ : Field.absoluteGaloisGroup Kw) (y : AlgebraicClosure ℚ),
        h' ((μOf τ).toAlgHom y) = τ.toAlgHom (h' y)) ∧
      (∀ τ : Field.absoluteGaloisGroup Kw,
        (μOf τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∈ K.fixingSubgroup) ∧
      (∀ (τ : Field.absoluteGaloisGroup Kw) (x : K),
        (μOf τ).toAlgHom (x : AlgebraicClosure ℚ) = (x : AlgebraicClosure ℚ)) ∧
      (∀ τ : Field.absoluteGaloisGroup Kw,
        z (μOf τ) = (curve A B).galoisRepresentation.ρ (μOf τ) Qw - Qw) := by
  intro Kw
  have he1K : e₁ ∈ K := by rw [hK]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have he2K : e₂ ∈ K := by rw [hK]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have he3K : e₃ ∈ K := by rw [hK]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let e1K : K := ⟨e₁, he1K⟩
  let e2K : K := ⟨e₂, he2K⟩
  let e3K : K := ⟨e₃, he3K⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  obtain ⟨ι, hι⟩ := exists_adicCompletion_embedding K w
  let QvF := v.adicCompletion ℚ
  obtain ⟨gv, hgv_alg, hgv_comm⟩ := exists_ringHom_comm_absoluteGaloisGroup_map (algebraMap ℚ QvF)
  obtain ⟨ιt, hιt_alg, hιt_comm⟩ := exists_ringHom_comm_absoluteGaloisGroup_map ι
  let h : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure Kw :=
    { toRingHom := ιt.comp gv
      commutes' := fun q =>
        (congrArg ιt (hgv_alg q)).trans
          ((hιt_alg (algebraMap ℚ QvF q)).trans
            ((congrArg (algebraMap Kw (AlgebraicClosure Kw)) (hι q)).trans
              (IsScalarTower.algebraMap_apply ℚ Kw (AlgebraicClosure Kw) q).symm)) }
  let algK : K →ₐ[ℚ] AlgebraicClosure Kw :=
    (IsScalarTower.toAlgHom ℚ Kw (AlgebraicClosure Kw)).comp (IsScalarTower.toAlgHom ℚ K Kw)
  have hcubic_root : ∀ e : AlgebraicClosure ℚ, (e = e₁ ∨ e = e₂ ∨ e = e₃) →
      e ^ 3 + (A : AlgebraicClosure ℚ) * e + (B : AlgebraicClosure ℚ) = 0 := by
    intro e he
    rw [cubic_factored A B hsum hA hB]
    rcases he with rfl | rfl | rfl <;> ring
  have hmem_range : ∀ x : K, algK x ∈ Set.range h := by
    have hroot_mem : ∀ e : K, (e : AlgebraicClosure ℚ) ^ 3 + (A : AlgebraicClosure ℚ) * (e : AlgebraicClosure ℚ) +
        (B : AlgebraicClosure ℚ) = 0 → algK e ∈ Set.range h := by
      intro e he
      have hpolyK : e ^ 3 + (A : K) * e + (B : K) = 0 := by
        apply Subtype.ext
        simpa using he
      have hpolyKw : (algK e) ^ 3 + (A : AlgebraicClosure Kw) * (algK e) + (B : AlgebraicClosure Kw) = 0 := by
        have := congrArg algK hpolyK
        simpa [map_add, map_mul, map_pow, map_intCast] using this
      have hfactKw : (algK e - h e₁) * (algK e - h e₂) * (algK e - h e₃) = 0 := by
        have hsum_h : h e₁ + h e₂ + h e₃ = 0 := by
          have := congrArg h hsum; simpa using this
        have hA_h : h e₁ * h e₂ + h e₁ * h e₃ + h e₂ * h e₃ = (A : AlgebraicClosure Kw) := by
          have := congrArg h hA; simpa using this
        have hB_h : h e₁ * h e₂ * h e₃ = -(B : AlgebraicClosure Kw) := by
          have := congrArg h hB; simpa using this
        linear_combination hpolyKw - (algK e) ^ 2 * hsum_h + algK e * hA_h - hB_h
      rcases mul_eq_zero.mp hfactKw with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · exact ⟨e₁, (sub_eq_zero.mp h1').symm⟩
        · exact ⟨e₂, (sub_eq_zero.mp h2').symm⟩
      · exact ⟨e₃, (sub_eq_zero.mp h3').symm⟩
    let L1 : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      { carrier := {y : AlgebraicClosure ℚ | ∃ (hy : y ∈ K), algK ⟨y, hy⟩ ∈ Set.range h}
        mul_mem' := by
          rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
          refine ⟨K.mul_mem hx hy, a * b, ?_⟩
          have hm : (⟨x * y, K.mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          rw [hm, map_mul, map_mul, ha, hb]
        one_mem' := ⟨K.one_mem, 1, by
          have h1 : (⟨1, K.one_mem⟩ : K) = 1 := rfl
          rw [h1, map_one, map_one]⟩
        add_mem' := by
          rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
          refine ⟨K.add_mem hx hy, a + b, ?_⟩
          have hm : (⟨x + y, K.add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          rw [hm, map_add, map_add, ha, hb]
        zero_mem' := ⟨K.zero_mem, 0, by
          have h0 : (⟨0, K.zero_mem⟩ : K) = 0 := rfl
          rw [h0, map_zero, map_zero]⟩
        algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, algebraMap ℚ (AlgebraicClosure ℚ) q, by
          have hq : (⟨algebraMap ℚ (AlgebraicClosure ℚ) q, K.algebraMap_mem q⟩ : K) = algebraMap ℚ K q := rfl
          rw [hq, AlgHom.commutes, AlgHom.commutes]⟩
        inv_mem' := by
          rintro x ⟨hx, a, ha⟩
          refine ⟨K.inv_mem hx, a⁻¹, ?_⟩
          have hi : (⟨x⁻¹, K.inv_mem hx⟩ : K) = (⟨x, hx⟩ : K)⁻¹ := rfl
          rw [hi, map_inv₀, map_inv₀, ha] }
    have hK_le : K ≤ L1 := by
      rw [hK, IntermediateField.adjoin_le_iff]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]; exact ⟨he1K, hroot_mem e1K (hcubic_root e₁ (Or.inl rfl))⟩
      · rw [hy]; exact ⟨he2K, hroot_mem e2K (hcubic_root e₂ (Or.inr (Or.inl rfl)))⟩
      · rw [hy]; exact ⟨he3K, hroot_mem e3K (hcubic_root e₃ (Or.inr (Or.inr rfl)))⟩
    intro x
    obtain ⟨_, hx'⟩ := hK_le x.2
    exact hx'
  let fK : K →ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := fun x => Classical.choose (hmem_range x)
      map_one' := h.injective (by
        change h (Classical.choose (hmem_range 1)) = h 1
        rw [Classical.choose_spec (hmem_range 1), map_one, map_one])
      map_mul' := fun x y => h.injective (by
        change h (Classical.choose (hmem_range (x * y))) =
          h (Classical.choose (hmem_range x) * Classical.choose (hmem_range y))
        rw [Classical.choose_spec (hmem_range (x * y)), map_mul, map_mul,
          Classical.choose_spec (hmem_range x), Classical.choose_spec (hmem_range y)])
      map_zero' := h.injective (by
        change h (Classical.choose (hmem_range 0)) = h 0
        rw [Classical.choose_spec (hmem_range 0), map_zero, map_zero])
      map_add' := fun x y => h.injective (by
        change h (Classical.choose (hmem_range (x + y))) =
          h (Classical.choose (hmem_range x) + Classical.choose (hmem_range y))
        rw [Classical.choose_spec (hmem_range (x + y)), map_add, map_add,
          Classical.choose_spec (hmem_range x), Classical.choose_spec (hmem_range y)])
      commutes' := fun q => h.injective (by
        change h (Classical.choose (hmem_range (algebraMap ℚ K q))) =
          h (algebraMap ℚ (AlgebraicClosure ℚ) q)
        rw [Classical.choose_spec (hmem_range (algebraMap ℚ K q)), AlgHom.commutes, AlgHom.commutes]) }
  have hfK : ∀ x : K, h (fK x) = algK x := fun x => Classical.choose_spec (hmem_range x)
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  let γ0 : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    Normal.algHomEquivAut ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) (fK.liftNormal (AlgebraicClosure ℚ))
  let γ : Field.absoluteGaloisGroup ℚ := γ0
  have hγ_K : ∀ x : K, h (γ0 (x : AlgebraicClosure ℚ)) = algK x := by
    intro x
    have hcomm := fK.liftNormal_commutes (AlgebraicClosure ℚ) x
    have hγeq : γ0 (x : AlgebraicClosure ℚ) = (fK.liftNormal (AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) := by
      have hrc := (fK.liftNormal (AlgebraicClosure ℚ)).restrictNormal_commutes (AlgebraicClosure ℚ) (x : AlgebraicClosure ℚ)
      simpa [γ0, Normal.algHomEquivAut, AlgHom.restrictNormal'] using hrc
    rw [hγeq]
    have hcomm' : (fK.liftNormal (AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) = fK x := by
      simpa using hcomm
    rw [hcomm', hfK x]
  let h' : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure Kw := h.comp γ0.toAlgHom
  have hh'_K : ∀ x : K, h' (x : AlgebraicClosure ℚ) = algebraMap K (AlgebraicClosure Kw) x := fun x => hγ_K x
  let μOf : Field.absoluteGaloisGroup Kw → Field.absoluteGaloisGroup ℚ := fun τ =>
    γ⁻¹ * Field.absoluteGaloisGroup.map (algebraMap ℚ QvF) (Field.absoluteGaloisGroup.map ι τ) * γ
  have hμ_comm : ∀ (τ : Field.absoluteGaloisGroup Kw) (y : AlgebraicClosure ℚ),
      h' ((μOf τ).toAlgHom y) = τ.toAlgHom (h' y) := by
    intro τ y
    let τv := Field.absoluteGaloisGroup.map ι τ
    let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ QvF) τv
    have h1 : γ0 ((μOf τ).toAlgHom y) = σ.toAlgHom (γ0 y) := by
      have hmul : γ * μOf τ = σ * γ := by
        dsimp only [μOf, σ, τv]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      have := congrArg (fun g : Field.absoluteGaloisGroup ℚ => g.toAlgHom y) hmul
      simp only [Field.absoluteGaloisGroup.mul_toAlgHom, AlgHom.comp_apply] at this
      exact this
    change h (γ0 ((μOf τ).toAlgHom y)) = τ.toAlgHom (h (γ0 y))
    rw [h1]
    change ιt (gv (σ.toAlgHom (γ0 y))) = τ.toAlgHom (ιt (gv (γ0 y)))
    rw [hgv_comm τv (γ0 y), hιt_comm τ (gv (γ0 y))]
  have hμ_fix : ∀ (τ : Field.absoluteGaloisGroup Kw) (x : K),
      (μOf τ).toAlgHom (x : AlgebraicClosure ℚ) = (x : AlgebraicClosure ℚ) := by
    intro τ x
    apply h'.injective
    change h' ((μOf τ).toAlgHom (x : AlgebraicClosure ℚ)) = h' (x : AlgebraicClosure ℚ)
    rw [hμ_comm τ (x : AlgebraicClosure ℚ), hh'_K x]
    have hKw : algebraMap K (AlgebraicClosure Kw) x =
        algebraMap Kw (AlgebraicClosure Kw) (algebraMap K Kw x) :=
      IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw) x
    rw [hKw]
    exact τ.toAlgHom.commutes (algebraMap K Kw x)
  have hμ_mem : ∀ τ : Field.absoluteGaloisGroup Kw,
      (μOf τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∈ K.fixingSubgroup :=
    fun τ x => hμ_fix τ x
  have hγinv_roots : ∀ e : AlgebraicClosure ℚ, (e = e₁ ∨ e = e₂ ∨ e = e₃) → γ0.symm e ∈ K := by
    intro e he
    have hroot : (γ0.symm e) ^ 3 + (A : AlgebraicClosure ℚ) * (γ0.symm e) + (B : AlgebraicClosure ℚ) = 0 := by
      have := congrArg γ0.symm (hcubic_root e he)
      simpa [map_add, map_mul, map_pow, map_intCast] using this
    rw [cubic_factored A B hsum hA hB] at hroot
    rcases mul_eq_zero.mp hroot with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · rw [sub_eq_zero.mp h1']; exact he1K
      · rw [sub_eq_zero.mp h2']; exact he2K
    · rw [sub_eq_zero.mp h3']; exact he3K
  have hfix_two_torsion : ∀ (σ : Field.absoluteGaloisGroup ℚ),
      (σ.toAlgHom e₁ = e₁ ∧ σ.toAlgHom e₂ = e₂ ∧ σ.toAlgHom e₃ = e₃) →
      ∀ T : (curve A B).galoisRepresentation, (2 : ℕ) • T = 0 →
        (curve A B).galoisRepresentation.ρ σ T = T := by
    intro σ hσ T hT
    rcases two_torsion_eq_zero_or_root A B hsum hA hB T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · change WeierstrassCurve.Affine.Point.map σ.toAlgHom (.some e₁ 0 h) = .some e₁ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp only [hσ.1, map_zero]
    · change WeierstrassCurve.Affine.Point.map σ.toAlgHom (.some e₂ 0 h) = .some e₂ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp only [hσ.2.1, map_zero]
    · change WeierstrassCurve.Affine.Point.map σ.toAlgHom (.some e₃ 0 h) = .some e₃ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp only [hσ.2.2, map_zero]
  obtain ⟨Qv, hQv⟩ := hz_loc v
  let Qw : (curve A B).galoisRepresentation := (curve A B).galoisRepresentation.ρ γ⁻¹ Qv
  refine ⟨h', μOf, Qw, hh'_K, hμ_comm, hμ_mem, hμ_fix, fun τ => ?_⟩
  let τv := Field.absoluteGaloisGroup.map ι τ
  let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ QvF) τv
  have hconj : γ * μOf τ = σ * γ := by
    dsimp only [μOf, σ, τv]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hσ_fix : σ.toAlgHom e₁ = e₁ ∧ σ.toAlgHom e₂ = e₂ ∧ σ.toAlgHom e₃ = e₃ := by
    have hone : ∀ e : AlgebraicClosure ℚ, (e = e₁ ∨ e = e₂ ∨ e = e₃) → σ.toAlgHom e = e := by
      intro e he
      have hμe : (μOf τ).toAlgHom (γ0.symm e) = γ0.symm e := hμ_fix τ ⟨γ0.symm e, hγinv_roots e he⟩
      have hrel := congrArg (fun g : Field.absoluteGaloisGroup ℚ => g.toAlgHom (γ0.symm e)) hconj
      simp only [Field.absoluteGaloisGroup.mul_toAlgHom, AlgHom.comp_apply, hμe] at hrel
      have hcancel : γ.toAlgHom (γ0.symm e) = e := γ0.apply_symm_apply e
      rw [hcancel] at hrel
      exact hrel.symm
    exact ⟨hone e₁ (Or.inl rfl), hone e₂ (Or.inr (Or.inl rfl)), hone e₃ (Or.inr (Or.inr rfl))⟩
  have h1 := hz_mul γ (μOf τ)
  have h2 := hz_mul σ γ
  rw [hconj] at h1
  have hσzγ : (curve A B).galoisRepresentation.ρ σ (z γ) = z γ :=
    hfix_two_torsion σ hσ_fix (z γ) (hz_two γ)
  rw [hσzγ, add_comm] at h2
  have hγzμ : (curve A B).galoisRepresentation.ρ γ (z (μOf τ)) = z σ :=
    add_left_cancel (h1.symm.trans h2)
  have hzσ : z σ = (curve A B).galoisRepresentation.ρ σ Qv - Qv := hQv τv
  rw [hzσ] at hγzμ
  have happ := congrArg ((curve A B).galoisRepresentation.ρ γ⁻¹) hγzμ
  have hlhs : (curve A B).galoisRepresentation.ρ γ⁻¹ ((curve A B).galoisRepresentation.ρ γ (z (μOf τ))) =
      z (μOf τ) := by
    have := congrArg (fun m => m (z (μOf τ))) (map_mul (curve A B).galoisRepresentation.ρ γ⁻¹ γ)
    simpa [inv_mul_cancel] using this.symm
  rw [hlhs, map_sub] at happ
  rw [happ]
  change (curve A B).galoisRepresentation.ρ γ⁻¹ ((curve A B).galoisRepresentation.ρ σ Qv) - Qw =
    (curve A B).galoisRepresentation.ρ (μOf τ) ((curve A B).galoisRepresentation.ρ γ⁻¹ Qv) - Qw
  congr 1
  have hL := congrArg (fun m => m Qv) (map_mul (curve A B).galoisRepresentation.ρ γ⁻¹ σ)
  have hR := congrArg (fun m => m Qv) (map_mul (curve A B).galoisRepresentation.ρ (μOf τ) γ⁻¹)
  have hgrp : γ⁻¹ * σ = μOf τ * γ⁻¹ := by
    dsimp only [μOf, σ, τv]
    rw [mul_assoc (γ⁻¹ * _), mul_inv_cancel, mul_one]
  rw [hgrp] at hL
  exact hL.symm.trans hR

/- Glue 2b: Local even-valuation lemma outside bad primes. -/

set_option maxHeartbeats 400000 in
lemma local_even_valuation_step (A B : ℤ) (_hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {e₁ e₂ e₃ : AlgebraicClosure ℚ}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : AlgebraicClosure ℚ))
    (hB : e₁ * e₂ * e₃ = -(B : AlgebraicClosure ℚ))
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] [NumberField K]
    (hK : K = IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)))
    (z : Field.absoluteGaloisGroup ℚ → (curve A B).galoisRepresentation)
    (hz_mul : ∀ σ τ, z (σ * τ) = z σ + (curve A B).galoisRepresentation.ρ σ (z τ))
    (hz_two : ∀ σ, (2 : ℕ) • z σ = 0)
    (hz_loc : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ Qv : (curve A B).galoisRepresentation,
      ∀ τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
        let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) τ
        z σ = (curve A B).galoisRepresentation.ρ σ Qv - Qv)
    (α : Kˣ) (s : (AlgebraicClosure ℚ)ˣ)
    (hs_sq : (s : AlgebraicClosure ℚ) ^ 2 = (α : AlgebraicClosure ℚ))
    (hs_act : ∀ τ : K.fixingSubgroup,
      τ.1 (s : AlgebraicClosure ℚ) = chi1 A B e₁ (z τ.1) * (s : AlgebraicClosure ℚ))
    (w : HeightOneSpectrum (𝓞 K))
    (hw_good : w.valuation K (algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) = 1) :
    IsSquare (w.valuation K (α : K)) := by
  have he1K : e₁ ∈ K := by rw [hK]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have he2K : e₂ ∈ K := by rw [hK]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have he3K : e₃ ∈ K := by rw [hK]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let e1K : K := ⟨e₁, he1K⟩
  let e2K : K := ⟨e₂, he2K⟩
  let e3K : K := ⟨e₃, he3K⟩
  let Kw := w.adicCompletion K
  have : CharZero Kw := charZero_of_injective_algebraMap (algebraMap K Kw).injective
  obtain ⟨h', μOf, Qw, hh'_K, hμ_comm, hμ_mem, hμ_fix, hQw_cob⟩ :=
    local_galois_lift A B hsum hA hB K hK z hz_mul hz_two hz_loc w
  have hcubic_root : ∀ e : AlgebraicClosure ℚ, (e = e₁ ∨ e = e₂ ∨ e = e₃) →
      e ^ 3 + (A : AlgebraicClosure ℚ) * e + (B : AlgebraicClosure ℚ) = 0 := by
    intro e he
    rw [cubic_factored A B hsum hA hB]
    rcases he with rfl | rfl | rfl <;> ring
  have hval_coe : ∀ k : K, Valued.v (algebraMap K Kw k) = w.valuation K k := fun k =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w k
  have he_int_le1 : ∀ e : K, (e : AlgebraicClosure ℚ) ^ 3 + (A : AlgebraicClosure ℚ) * (e : AlgebraicClosure ℚ) +
      (B : AlgebraicClosure ℚ) = 0 → Valued.v (algebraMap K Kw e) ≤ 1 := by
    intro e he
    rw [hval_coe e]
    have hint : IsIntegral ℤ e := by
      refine ⟨Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B, ?_, ?_⟩
      · have hdeg1 : (Polynomial.C A * Polynomial.X + Polynomial.C B : Polynomial ℤ).degree <
            (Polynomial.X ^ 3 : Polynomial ℤ).degree := by
          have h1 : (Polynomial.X ^ 3 : Polynomial ℤ).degree = 3 := Polynomial.degree_X_pow 3
          have h2 : (Polynomial.C A * Polynomial.X + Polynomial.C B : Polynomial ℤ).degree ≤ 1 := by
            have hCX : (Polynomial.C A * Polynomial.X : Polynomial ℤ).degree ≤ 1 := by
              calc (Polynomial.C A * Polynomial.X : Polynomial ℤ).degree
                  ≤ (Polynomial.C A : Polynomial ℤ).degree + (Polynomial.X : Polynomial ℤ).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
                _ = 1 := by norm_num
            exact (Polynomial.degree_add_le _ _).trans (max_le hCX (Polynomial.degree_C_le.trans (by decide)))
          rw [h1]
          exact lt_of_le_of_lt h2 (by decide)
        rw [show Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B =
            Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) by ring]
        exact (Polynomial.monic_X_pow 3).add_of_left hdeg1
      · apply Subtype.ext
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
        simpa using he
    let eO : 𝓞 K := ⟨e, hint⟩
    have hval : algebraMap (𝓞 K) K eO = e := rfl
    rw [← hval]
    exact w.valuation_le_one eO
  have he1_le1 : Valued.v (algebraMap K Kw e1K) ≤ 1 := he_int_le1 e1K (hcubic_root e₁ (Or.inl rfl))
  have he2_le1 : Valued.v (algebraMap K Kw e2K) ≤ 1 := he_int_le1 e2K (hcubic_root e₂ (Or.inr (Or.inl rfl)))
  have he3_le1 : Valued.v (algebraMap K Kw e3K) ≤ 1 := he_int_le1 e3K (hcubic_root e₃ (Or.inr (Or.inr rfl)))
  have hdiff_one : Valued.v (algebraMap K Kw e1K - algebraMap K Kw e2K) = 1 ∧
      Valued.v (algebraMap K Kw e1K - algebraMap K Kw e3K) = 1 := by
    let v12 : WithZero (Multiplicative ℤ) := Valued.v (algebraMap K Kw e1K - algebraMap K Kw e2K)
    let v13 : WithZero (Multiplicative ℤ) := Valued.v (algebraMap K Kw e1K - algebraMap K Kw e3K)
    let v23 : WithZero (Multiplicative ℤ) := Valued.v (algebraMap K Kw e2K - algebraMap K Kw e3K)
    have hle12 : v12 ≤ 1 := le_trans (Valuation.map_sub _ _ _) (max_le he1_le1 he2_le1)
    have hle13 : v13 ≤ 1 := le_trans (Valuation.map_sub _ _ _) (max_le he1_le1 he3_le1)
    have hle23 : v23 ≤ 1 := le_trans (Valuation.map_sub _ _ _) (max_le he2_le1 he3_le1)
    have hdiscK : ((e1K - e2K) * (e1K - e3K) * (e2K - e3K)) ^ 2 =
        -algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
      apply Subtype.ext
      have hA' : (A : AlgebraicClosure ℚ) = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := hA.symm
      have hB' : (B : AlgebraicClosure ℚ) = -(e₁ * e₂ * e₃) := by linear_combination hB
      have he3' : e₃ = -(e₁ + e₂) := by linear_combination hsum
      have hrhs : ((-algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) : K) : AlgebraicClosure ℚ) =
          -(4 * (A : AlgebraicClosure ℚ) ^ 3 + 27 * (B : AlgebraicClosure ℚ) ^ 2) := by
        change -(algebraMap ℚ (AlgebraicClosure ℚ) ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) = _
        rw [map_intCast]
        push_cast
        ring
      rw [hrhs]
      change ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = _
      rw [hA', hB', he3']
      ring
    have hprod_sq : (v12 * v13 * v23) ^ 2 = 1 := by
      have hv_eq : w.valuation K (((e1K - e2K) * (e1K - e3K) * (e2K - e3K)) ^ 2) = 1 := by
        rw [hdiscK, Valuation.map_neg, hw_good]
      rw [map_pow, map_mul, map_mul] at hv_eq
      have h12' : w.valuation K (e1K - e2K) = v12 := by rw [← hval_coe, map_sub]
      have h13' : w.valuation K (e1K - e3K) = v13 := by rw [← hval_coe, map_sub]
      have h23' : w.valuation K (e2K - e3K) = v23 := by rw [← hval_coe, map_sub]
      rw [h12', h13', h23'] at hv_eq
      exact hv_eq
    have hprod_le : v12 * v13 * v23 ≤ 1 := by
      calc v12 * v13 * v23 ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hle12 hle13) hle23
        _ = 1 := by simp
    have hprod_eq : v12 * v13 * v23 = 1 := by
      rcases eq_or_lt_of_le hprod_le with heq | hlt
      · exact heq
      · exfalso
        have hlt2 : (v12 * v13 * v23) ^ 2 < 1 := by
          rw [sq]
          calc (v12 * v13 * v23) * (v12 * v13 * v23) ≤ (v12 * v13 * v23) * 1 :=
                mul_le_mul_of_nonneg_left hprod_le zero_le
            _ = v12 * v13 * v23 := mul_one _
            _ < 1 := hlt
        rw [hprod_sq] at hlt2
        exact lt_irrefl 1 hlt2
    constructor
    · rcases eq_or_lt_of_le hle12 with h1 | hlt
      · exact h1
      · exfalso
        have h23_le : v13 * v23 ≤ 1 := by simpa using mul_le_mul' hle13 hle23
        have hltp : v12 * v13 * v23 < 1 := by
          rw [mul_assoc]
          calc v12 * (v13 * v23) ≤ v12 * 1 := mul_le_mul_of_nonneg_left h23_le zero_le
            _ = v12 := mul_one _
            _ < 1 := hlt
        rw [hprod_eq] at hltp
        exact lt_irrefl 1 hltp
    · rcases eq_or_lt_of_le hle13 with h1 | hlt
      · exact h1
      · exfalso
        have h1223_le : v12 * v23 ≤ 1 := by simpa using mul_le_mul' hle12 hle23
        have hltp : v12 * v13 * v23 < 1 := by
          rw [mul_right_comm]
          calc v12 * v23 * v13 ≤ 1 * v13 := mul_le_mul_of_nonneg_right h1223_le zero_le
            _ = v13 := one_mul _
            _ < 1 := hlt
        rw [hprod_eq] at hltp
        exact lt_irrefl 1 hltp
  have hfix_two_torsion : ∀ (σ : Field.absoluteGaloisGroup ℚ),
      (σ.toAlgHom e₁ = e₁ ∧ σ.toAlgHom e₂ = e₂ ∧ σ.toAlgHom e₃ = e₃) →
      ∀ T : (curve A B).galoisRepresentation, (2 : ℕ) • T = 0 →
        (curve A B).galoisRepresentation.ρ σ T = T := by
    intro σ hσ T hT
    rcases two_torsion_eq_zero_or_root A B hsum hA hB T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · change WeierstrassCurve.Affine.Point.map σ.toAlgHom (.some e₁ 0 h) = .some e₁ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp only [hσ.1, map_zero]
    · change WeierstrassCurve.Affine.Point.map σ.toAlgHom (.some e₂ 0 h) = .some e₂ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp only [hσ.2.1, map_zero]
    · change WeierstrassCurve.Affine.Point.map σ.toAlgHom (.some e₃ 0 h) = .some e₃ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp only [hσ.2.2, map_zero]
  rw [← hval_coe (α : K)]
  let Pw : (curve A B).galoisRepresentation := (2 : ℕ) • Qw
  have hPw_fix : ∀ τ : Field.absoluteGaloisGroup Kw,
      (curve A B).galoisRepresentation.ρ (μOf τ) Pw = Pw := by
    intro τ
    dsimp only [Pw]
    rw [map_nsmul]
    have hμQ : (curve A B).galoisRepresentation.ρ (μOf τ) Qw = Qw + z (μOf τ) :=
      eq_add_of_sub_eq' (hQw_cob τ).symm
    rw [hμQ, smul_add, hz_two, add_zero]
  cases hPw : (Pw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) with
  | zero =>
    have hQw2 : (2 : ℕ) • Qw = 0 := hPw
    have hs_fix : ∀ τ : AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw,
        τ (h' (s : AlgebraicClosure ℚ)) = h' (s : AlgebraicClosure ℚ) := by
      intro τ0
      let τ : Field.absoluteGaloisGroup Kw := τ0
      change τ.toAlgHom (h' (s : AlgebraicClosure ℚ)) = h' (s : AlgebraicClosure ℚ)
      rw [← hμ_comm τ (s : AlgebraicClosure ℚ)]
      have hμ_fix_Qw : (curve A B).galoisRepresentation.ρ (μOf τ) Qw = Qw := by
        apply hfix_two_torsion (μOf τ)
        · exact ⟨hμ_fix τ e1K, hμ_fix τ e2K, hμ_fix τ e3K⟩
        · exact hQw2
      have hz0 : z (μOf τ) = 0 := by rw [hQw_cob τ, hμ_fix_Qw, sub_self]
      have hact := hs_act ⟨μOf τ, hμ_mem τ⟩
      change (μOf τ).toAlgHom (s : AlgebraicClosure ℚ) = chi1 A B e₁ (z (μOf τ)) * (s : AlgebraicClosure ℚ) at hact
      rw [hz0] at hact
      change (μOf τ).toAlgHom (s : AlgebraicClosure ℚ) = 1 * (s : AlgebraicClosure ℚ) at hact
      rw [one_mul] at hact
      rw [hact]
    obtain ⟨c, hc⟩ := fixed_by_galois_mem_base Kw (h' (s : AlgebraicClosure ℚ)) hs_fix
    have hα_eq : algebraMap K Kw (α : K) = c ^ 2 := by
      apply (algebraMap Kw (AlgebraicClosure Kw)).injective
      rw [map_pow, hc, ← map_pow, hs_sq, hh'_K (α : K), IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw)]
    rw [hα_eq, map_pow, sq]
    exact ⟨Valued.v c, rfl⟩
  | some xP yP hP =>
    cases hQw_cases : (Qw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) with
    | zero =>
      exfalso
      have h0 : (Pw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) = .zero := by
        change (2 : ℕ) • (Qw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) = 0
        rw [hQw_cases]
        exact smul_zero 2
      rw [hPw] at h0
      cases h0
    | some xQ yQ hQ =>
      have h2Q : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some xQ yQ hQ) = .some xP yP hP := by
        rw [← hQw_cases]; exact hPw
      obtain ⟨hyQ_ne, hr1_sq, hr1_trans, hr1_e1⟩ := r1_identities A B h12 h13 h23 hsum hA hB hQ hP h2Q
      let r1 (x y : AlgebraicClosure ℚ) := ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y)
      by_cases hxP : xP = e₁
      · obtain ⟨hu_sq, hu_trans⟩ := hr1_e1 hxP
        have hratio_fix : ∀ τ : AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw,
            τ (h' ((s : AlgebraicClosure ℚ) / (xQ - e₁))) = h' ((s : AlgebraicClosure ℚ) / (xQ - e₁)) := by
          intro τ0
          let τ : Field.absoluteGaloisGroup Kw := τ0
          change τ.toAlgHom (h' ((s : AlgebraicClosure ℚ) / (xQ - e₁))) = _
          rw [← hμ_comm τ]
          congr 1
          have hμQ : (curve A B).galoisRepresentation.ρ (μOf τ) Qw = Qw + z (μOf τ) :=
            eq_add_of_sub_eq' (hQw_cob τ).symm
          obtain ⟨x', y', h', hadd, hx'⟩ := hu_trans (z (μOf τ)) (hz_two (μOf τ))
          change WeierstrassCurve.Affine.Point.map (μOf τ).toAlgHom
              (Qw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) =
              (Qw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) + z (μOf τ) at hμQ
          rw [hQw_cases, WeierstrassCurve.Affine.Point.map_some] at hμQ
          have hμQ' : WeierstrassCurve.Affine.Point.some ((μOf τ).toAlgHom xQ) ((μOf τ).toAlgHom yQ) _ =
              WeierstrassCurve.Affine.Point.some x' y' h' := hμQ.trans hadd
          injection hμQ' with hμx hμy
          have hμ_sub : (μOf τ).toAlgHom (xQ - e₁) = chi1 A B e₁ (z (μOf τ)) * (xQ - e₁) := by
            rw [map_sub]
            have he1_fix : (μOf τ).toAlgHom e₁ = e₁ := hμ_fix τ e1K
            rw [he1_fix, hμx, hx']
          have hμs : (μOf τ).toAlgHom (s : AlgebraicClosure ℚ) = chi1 A B e₁ (z (μOf τ)) * (s : AlgebraicClosure ℚ) :=
            hs_act ⟨μOf τ, hμ_mem τ⟩
          have hchi_ne : chi1 A B e₁ (z (μOf τ)) ≠ 0 := by
            intro h0
            have h1 := chi1_sq A B e₁ (z (μOf τ))
            rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at h1
            exact zero_ne_one h1
          rw [map_div₀, hμs, hμ_sub, mul_div_mul_left _ _ hchi_ne]
        obtain ⟨c, hc⟩ := fixed_by_galois_mem_base Kw (h' ((s : AlgebraicClosure ℚ) / (xQ - e₁))) hratio_fix
        have hα_eq : algebraMap K Kw (α : K) =
            (algebraMap K Kw e1K - algebraMap K Kw e2K) * (algebraMap K Kw e1K - algebraMap K Kw e3K) * c ^ 2 := by
          apply (algebraMap Kw (AlgebraicClosure Kw)).injective
          rw [map_mul, map_mul, map_sub, map_sub, map_pow, hc,
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← hh'_K (α : K), ← hh'_K e1K, ← hh'_K e2K, ← hh'_K e3K]
          simp only [← map_sub, ← map_mul, ← map_pow]
          congr 1
          change (α : AlgebraicClosure ℚ) = (e₁ - e₂) * (e₁ - e₃) * ((s : AlgebraicClosure ℚ) / (xQ - e₁)) ^ 2
          rw [div_pow, hs_sq, hu_sq]
          field_simp [mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)]
        rw [hα_eq, map_mul, map_mul, hdiff_one.1, hdiff_one.2, one_mul, one_mul, map_pow, sq]
        exact ⟨Valued.v c, rfl⟩
      · have hxP_fix : ∀ τ : AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw, τ (h' xP) = h' xP := by
          intro τ0
          let τ : Field.absoluteGaloisGroup Kw := τ0
          change τ.toAlgHom (h' xP) = h' xP
          rw [← hμ_comm τ xP]
          congr 1
          have h := hPw_fix τ
          change WeierstrassCurve.Affine.Point.map (μOf τ).toAlgHom
              (Pw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) = Pw at h
          rw [hPw, WeierstrassCurve.Affine.Point.map_some] at h
          injection h with hx _
        have hyP_fix : ∀ τ : AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw, τ (h' yP) = h' yP := by
          intro τ0
          let τ : Field.absoluteGaloisGroup Kw := τ0
          change τ.toAlgHom (h' yP) = h' yP
          rw [← hμ_comm τ yP]
          congr 1
          have h := hPw_fix τ
          change WeierstrassCurve.Affine.Point.map (μOf τ).toAlgHom
              (Pw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) = Pw at h
          rw [hPw, WeierstrassCurve.Affine.Point.map_some] at h
          injection h with _ hy
        obtain ⟨X, hX⟩ := fixed_by_galois_mem_base Kw (h' xP) hxP_fix
        obtain ⟨Y, hY⟩ := fixed_by_galois_mem_base Kw (h' yP) hyP_fix
        have hratio_fix : ∀ τ : AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw,
            τ (h' ((s : AlgebraicClosure ℚ) / r1 xQ yQ)) = h' ((s : AlgebraicClosure ℚ) / r1 xQ yQ) := by
          intro τ0
          let τ : Field.absoluteGaloisGroup Kw := τ0
          change τ.toAlgHom (h' ((s : AlgebraicClosure ℚ) / r1 xQ yQ)) = _
          rw [← hμ_comm τ]
          congr 1
          have hμQ : (curve A B).galoisRepresentation.ρ (μOf τ) Qw = Qw + z (μOf τ) :=
            eq_add_of_sub_eq' (hQw_cob τ).symm
          obtain ⟨x', y', h', hadd, _, hr'⟩ := hr1_trans (z (μOf τ)) (hz_two (μOf τ))
          change WeierstrassCurve.Affine.Point.map (μOf τ).toAlgHom
              (Qw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) =
              (Qw : ((curve A B)⁄(AlgebraicClosure ℚ)).Point) + z (μOf τ) at hμQ
          rw [hQw_cases, WeierstrassCurve.Affine.Point.map_some] at hμQ
          have hμQ' : WeierstrassCurve.Affine.Point.some ((μOf τ).toAlgHom xQ) ((μOf τ).toAlgHom yQ) _ =
              WeierstrassCurve.Affine.Point.some x' y' h' := hμQ.trans hadd
          injection hμQ' with hμx hμy
          have hμ_r1 : (μOf τ).toAlgHom (r1 xQ yQ) = chi1 A B e₁ (z (μOf τ)) * r1 xQ yQ := by
            dsimp only [r1]
            rw [map_div₀, map_sub, map_pow, map_sub, map_mul, map_sub, map_sub, map_mul, map_ofNat]
            have he1_fix : (μOf τ).toAlgHom e₁ = e₁ := hμ_fix τ e1K
            have he2_fix : (μOf τ).toAlgHom e₂ = e₂ := hμ_fix τ e2K
            have he3_fix : (μOf τ).toAlgHom e₃ = e₃ := hμ_fix τ e3K
            rw [he1_fix, he2_fix, he3_fix, hμx, hμy]
            exact hr'
          have hμs : (μOf τ).toAlgHom (s : AlgebraicClosure ℚ) = chi1 A B e₁ (z (μOf τ)) * (s : AlgebraicClosure ℚ) :=
            hs_act ⟨μOf τ, hμ_mem τ⟩
          have hchi_ne : chi1 A B e₁ (z (μOf τ)) ≠ 0 := by
            intro h0
            have h1 := chi1_sq A B e₁ (z (μOf τ))
            rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at h1
            exact zero_ne_one h1
          rw [map_div₀, hμs, hμ_r1, mul_div_mul_left _ _ hchi_ne]
        obtain ⟨c, hc⟩ := fixed_by_galois_mem_base Kw (h' ((s : AlgebraicClosure ℚ) / r1 xQ yQ)) hratio_fix
        have hα_eq : algebraMap K Kw (α : K) = (X - algebraMap K Kw e1K) * c ^ 2 := by
          apply (algebraMap Kw (AlgebraicClosure Kw)).injective
          rw [map_mul, map_sub, map_pow, hX, hc,
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← hh'_K (α : K), ← hh'_K e1K]
          simp only [← map_sub, ← map_mul, ← map_pow]
          congr 1
          change (α : AlgebraicClosure ℚ) = (xP - e₁) * ((s : AlgebraicClosure ℚ) / r1 xQ yQ) ^ 2
          rw [div_pow, hs_sq, hr1_sq]
          field_simp [sub_ne_zero.mpr hxP]
        have hcubKw : Y ^ 2 = (X - algebraMap K Kw e1K) * (X - algebraMap K Kw e2K) *
            (X - algebraMap K Kw e3K) := by
          apply (algebraMap Kw (AlgebraicClosure Kw)).injective
          rw [map_pow, map_mul, map_mul, map_sub, map_sub, map_sub, hX, hY,
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← IsScalarTower.algebraMap_apply K Kw (AlgebraicClosure Kw),
            ← hh'_K e1K, ← hh'_K e2K, ← hh'_K e3K]
          simp only [← map_sub, ← map_mul, ← map_pow]
          congr 1
          have heq := (equation_iff_short A B xP yP).mp hP.1
          rw [cubic_factored A B hsum hA hB] at heq
          exact heq
        have hsq1 : IsSquare (Valued.v (X - algebraMap K Kw e1K)) :=
          isSquare_valued_sub_of_cubic he1_le1 he2_le1 he3_le1 hdiff_one.1 hdiff_one.2 hcubKw
        rw [hα_eq, map_mul, map_pow, sq]
        obtain ⟨u, hu⟩ := hsq1
        refine ⟨u * Valued.v c, ?_⟩
        rw [hu, mul_mul_mul_comm]

end OMA.WeakBSDB5Final

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1.H2 := by
  intro A B hΔ
  open OMA.WeakBSDB5 OMA.WeakBSDB5BC OMA.WeakBSDB5D OMA.WeakBSDB5E OMA.WeakBSDB5Final in
  open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField in
  open scoped Classical nonZeroDivisors in
  let E : WeierstrassCurve.Affine ℚ := curve A B
  change Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hsum, hA, hB⟩ := exists_cubic_roots A B hΔ
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ))
  have hK_fin : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro y _
    exact (AlgebraicClosure.isAlgebraic ℚ).isIntegral.isIntegral y
  have : NumberField K := ⟨⟩
  have he1K : e₁ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he2K : e₂ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he3K : e₃ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  -- Step 1: Extract continuous locally-coboundary 1-cocycles `Z : Sha[2] → (Gℚ → E[2])`
  obtain ⟨Z, hZ_inj, hZ_cont, hZ_mul, hZ_two, hZ_loc⟩ := sha_two_torsion_to_cocycle A B hΔ
  -- Step 2: Finite quotient `Gal(Kbar/ℚ) ⧸ K.fixingSubgroup`
  let Galℚ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
  let Z' : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → Galℚ → E.galoisRepresentation :=
    fun x σ => Z x σ
  have hZ'_mul : ∀ x (σ τ : Galℚ), Z' x (σ * τ) = Z' x σ + E.galoisRepresentation.ρ σ (Z' x τ) :=
    fun x σ τ => hZ_mul x σ τ
  have hZ'_two : ∀ x (σ : Galℚ), (2 : ℕ) • Z' x σ = 0 := fun x σ => hZ_two x σ
  have hZ'_one : ∀ x, Z' x 1 = 0 := by
    intro x
    have h1 := hZ_mul x 1 1
    rw [mul_one, map_one] at h1
    exact left_eq_add.mp h1
  have hquot_fin : Finite (Galℚ ⧸ K.fixingSubgroup) := by
    let φK : Galℚ → (K →ₐ[ℚ] AlgebraicClosure ℚ) := fun σ => σ.toAlgHom.comp K.val
    let desc : (Galℚ ⧸ K.fixingSubgroup) → (K →ₐ[ℚ] AlgebraicClosure ℚ) :=
      Quotient.lift φK fun σ₁ σ₂ hrel => by
        have hmem : σ₁⁻¹ * σ₂ ∈ K.fixingSubgroup := QuotientGroup.leftRel_apply.mp hrel
        ext x
        have h1 : (σ₁⁻¹ * σ₂) (x : AlgebraicClosure ℚ) = (x : AlgebraicClosure ℚ) := hmem x
        have h2 := congrArg σ₁ h1
        change σ₁ (x : AlgebraicClosure ℚ) = σ₂ (x : AlgebraicClosure ℚ)
        simpa [AlgEquiv.mul_apply] using h2.symm
    have hdesc_inj : Function.Injective desc := by
      intro q₁ q₂ hq
      obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨σ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [QuotientGroup.eq]
      intro x
      have hx := AlgHom.congr_fun hq x
      change σ₁ (x : AlgebraicClosure ℚ) = σ₂ (x : AlgebraicClosure ℚ) at hx
      change σ₁⁻¹ (σ₂ (x : AlgebraicClosure ℚ)) = (x : AlgebraicClosure ℚ)
      rw [← hx]
      exact σ₁.symm_apply_apply _
    exact Finite.of_injective desc hdesc_inj
  -- Step 3: `E[2]` is finite
  let E2 := {T : E.galoisRepresentation // (2 : ℕ) • T = 0}
  have hE2_fin : Finite E2 := by
    let fE2 : E2 → Fin 4 := fun T =>
      match (T.1 : (E⁄(AlgebraicClosure ℚ)).Point) with
      | .zero => 0
      | .some x _ _ => if x = e₁ then 1 else if x = e₂ then 2 else 3
    have hfE2_inj : Function.Injective fE2 := by
      intro T₁ T₂ h
      apply Subtype.ext
      rcases two_torsion_eq_zero_or_root A B hsum hA hB T₁.1 T₁.2 with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        rcases two_torsion_eq_zero_or_root A B hsum hA hB T₂.1 T₂.2 with h2 | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      all_goals
        dsimp only [fE2] at h
        rw [h1, h2] at h
        first
        | exact h1.trans h2.symm
        | (simp only [h12.symm, h13.symm, h23.symm, ↓reduceIte] at h; contradiction)
    exact Finite.of_injective fE2 hfE2_inj
  -- Step 4: Finite set `S` of bad primes dividing `4A^3 + 27B^2`
  let dO : 𝓞 K := algebraMap ℤ (𝓞 K) (4 * A ^ 3 + 27 * B ^ 2)
  have hdO_cast : algebraMap (𝓞 K) K dO = algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
    change algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) (4 * A ^ 3 + 27 * B ^ 2)) =
      algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)
    rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
    simp
  have hdO_ne : dO ≠ 0 := by
    intro h0
    apply hΔ
    have h1 : algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) = 0 := by
      rw [← hdO_cast, h0, map_zero]
    have h2 : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using h1)
    exact_mod_cast h2
  have hS_fin : {w : HeightOneSpectrum (𝓞 K) |
      w.valuation K (algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) < 1}.Finite := by
    have hmk_inj : Function.Injective (fun w : HeightOneSpectrum (𝓞 K) => Associates.mk w.asIdeal) := by
      intro w₁ w₂ h
      rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
      have hu1 : (u : Ideal (𝓞 K)) = 1 := (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
      rw [hu1, mul_one] at hu
      exact HeightOneSpectrum.ext hu
    have hspan_ne : (Ideal.span {dO} : Ideal (𝓞 K)) ≠ 0 := by simp [hdO_ne]
    have htop : (Associates.mk (Ideal.span {dO} : Ideal (𝓞 K))).factors ≠ ⊤ :=
      Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hspan_ne)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
    have hsfin : (((s.map Subtype.val).toFinset : Set (Associates (Ideal (𝓞 K))))).Finite :=
      (s.map Subtype.val).toFinset.finite_toSet
    refine (hsfin.preimage hmk_inj.injOn).subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw
    rw [← hdO_cast, HeightOneSpectrum.valuation_lt_one_iff_dvd] at hw
    have hcnt : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {dO} : Ideal (𝓞 K))).factors ≠ 0 :=
      (Associates.count_ne_zero_iff_dvd hspan_ne (Associates.irreducible_mk.mp w.associates_irreducible)).mpr hw
    rw [← hs] at hcnt
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
    have hmem : ⟨Associates.mk w.asIdeal, w.associates_irreducible⟩ ∈ s :=
      Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible])
    exact ⟨_, hmem, rfl⟩
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hS_fin.toFinset
  let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK //
    ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
      IsSquare (w.valuation K (α : K))}
  have hKS2_fin : Finite KS2 := finite_KS2 K S
  -- Step 5: For each `x ∈ Sha[2]`, construct `ψ₁, ψ₂ : K.fixingSubgroup →* ℤˣ` and Kummer classes in `KS2`
  have hK_fix_E2 : ∀ (τ : K.fixingSubgroup) (T : E.galoisRepresentation),
      (2 : ℕ) • T = 0 → E.galoisRepresentation.ρ τ.1 T = T := by
    intro τ T hT
    rcases two_torsion_eq_zero_or_root A B hsum hA hB T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · change WeierstrassCurve.Affine.Point.map τ.1.toAlgHom (.some e₁ 0 h) = .some e₁ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      have h1 : τ.1.toAlgHom e₁ = e₁ := τ.2 ⟨e₁, he1K⟩
      simp only [h1, map_zero]
    · change WeierstrassCurve.Affine.Point.map τ.1.toAlgHom (.some e₂ 0 h) = .some e₂ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      have h2 : τ.1.toAlgHom e₂ = e₂ := τ.2 ⟨e₂, he2K⟩
      simp only [h2, map_zero]
    · change WeierstrassCurve.Affine.Point.map τ.1.toAlgHom (.some e₃ 0 h) = .some e₃ 0 h
      rw [WeierstrassCurve.Affine.Point.map_some]
      have h3 : τ.1.toAlgHom e₃ = e₃ := τ.2 ⟨e₃, he3K⟩
      simp only [h3, map_zero]
  let ψ1 : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → (K.fixingSubgroup →* ℤˣ) := fun x =>
    { toFun := fun τ => chi1Z A B e₁ (Z' x τ.1)
      map_one' := by
        change chi1Z A B e₁ (Z' x 1) = 1
        rw [hZ'_one x]; rfl
      map_mul' := fun τ₁ τ₂ => by
        change chi1Z A B e₁ (Z' x (τ₁.1 * τ₂.1)) = chi1Z A B e₁ (Z' x τ₁.1) * chi1Z A B e₁ (Z' x τ₂.1)
        rw [hZ'_mul x τ₁.1 τ₂.1, hK_fix_E2 τ₁ (Z' x τ₂.1) (hZ'_two x τ₂.1)]
        exact chi1Z_add A B hΔ h12 h13 h23 hsum hA hB (hZ'_two x τ₁.1) (hZ'_two x τ₂.1) }
  let ψ2 : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → (K.fixingSubgroup →* ℤˣ) := fun x =>
    { toFun := fun τ => chi1Z A B e₂ (Z' x τ.1)
      map_one' := by
        change chi1Z A B e₂ (Z' x 1) = 1
        rw [hZ'_one x]; rfl
      map_mul' := fun τ₁ τ₂ => by
        change chi1Z A B e₂ (Z' x (τ₁.1 * τ₂.1)) = chi1Z A B e₂ (Z' x τ₁.1) * chi1Z A B e₂ (Z' x τ₂.1)
        rw [hZ'_mul x τ₁.1 τ₂.1, hK_fix_E2 τ₁ (Z' x τ₂.1) (hZ'_two x τ₂.1)]
        exact chi1Z_add A B hΔ h12.symm h23 h13 (by linear_combination hsum)
          (by linear_combination hA) (by linear_combination hB) (hZ'_two x τ₁.1) (hZ'_two x τ₂.1) }
  have hψ1_open : ∀ x, IsOpen {τ : K.fixingSubgroup | ψ1 x τ = 1} := by
    intro x
    have hcont : Continuous (fun τ : K.fixingSubgroup => Z' x τ.1) :=
      (hZ_cont x).comp continuous_subtype_val
    have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact (isOpen_discrete {T : E.galoisRepresentation | chi1Z A B e₁ T = 1}).preimage hcont
  have hψ2_open : ∀ x, IsOpen {τ : K.fixingSubgroup | ψ2 x τ = 1} := by
    intro x
    have hcont : Continuous (fun τ : K.fixingSubgroup => Z' x τ.1) :=
      (hZ_cont x).comp continuous_subtype_val
    have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact (isOpen_discrete {T : E.galoisRepresentation | chi1Z A B e₂ T = 1}).preimage hcont
  have hkum1 : ∀ x, ∃ (α : Kˣ) (s : (AlgebraicClosure ℚ)ˣ),
      (s : AlgebraicClosure ℚ) ^ 2 = (α : AlgebraicClosure ℚ) ∧
      ∀ τ : K.fixingSubgroup, τ.1 (s : AlgebraicClosure ℚ) = ((ψ1 x τ : ℤ) : AlgebraicClosure ℚ) * (s : AlgebraicClosure ℚ) :=
    fun x => quadratic_kummer K (ψ1 x) (hψ1_open x)
  have hkum2 : ∀ x, ∃ (α : Kˣ) (s : (AlgebraicClosure ℚ)ˣ),
      (s : AlgebraicClosure ℚ) ^ 2 = (α : AlgebraicClosure ℚ) ∧
      ∀ τ : K.fixingSubgroup, τ.1 (s : AlgebraicClosure ℚ) = ((ψ2 x τ : ℤ) : AlgebraicClosure ℚ) * (s : AlgebraicClosure ℚ) :=
    fun x => quadratic_kummer K (ψ2 x) (hψ2_open x)
  let α1Of := fun x => Classical.choose (hkum1 x)
  let s1Of := fun x => Classical.choose (Classical.choose_spec (hkum1 x))
  let α2Of := fun x => Classical.choose (hkum2 x)
  let s2Of := fun x => Classical.choose (Classical.choose_spec (hkum2 x))
  have hs1_sq : ∀ x, (s1Of x : AlgebraicClosure ℚ) ^ 2 = (α1Of x : AlgebraicClosure ℚ) :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hkum1 x))).1
  have hs1_act : ∀ x (τ : K.fixingSubgroup),
      τ.1 (s1Of x : AlgebraicClosure ℚ) = chi1 A B e₁ (Z x τ.1) * (s1Of x : AlgebraicClosure ℚ) := by
    intro x τ
    have h := (Classical.choose_spec (Classical.choose_spec (hkum1 x))).2 τ
    have hcast : ((ψ1 x τ : ℤ) : AlgebraicClosure ℚ) = chi1 A B e₁ (Z x τ.1) :=
      chi1Z_cast A B e₁ (Z' x τ.1)
    rw [hcast] at h
    exact h
  have hs2_sq : ∀ x, (s2Of x : AlgebraicClosure ℚ) ^ 2 = (α2Of x : AlgebraicClosure ℚ) :=
    fun x => (Classical.choose_spec (Classical.choose_spec (hkum2 x))).1
  have hs2_act : ∀ x (τ : K.fixingSubgroup),
      τ.1 (s2Of x : AlgebraicClosure ℚ) = chi1 A B e₂ (Z x τ.1) * (s2Of x : AlgebraicClosure ℚ) := by
    intro x τ
    have h := (Classical.choose_spec (Classical.choose_spec (hkum2 x))).2 τ
    have hcast : ((ψ2 x τ : ℤ) : AlgebraicClosure ℚ) = chi1 A B e₂ (Z x τ.1) :=
      chi1Z_cast A B e₂ (Z' x τ.1)
    rw [hcast] at h
    exact h
  have hgood_of_notMem : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
      w.valuation K (algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) = 1 := by
    intro w hw
    have hnotlt : ¬ w.valuation K (algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) < 1 := by
      intro hlt
      apply hw
      exact hS_fin.mem_toFinset.mpr hlt
    have hle1 : w.valuation K (algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) ≤ 1 := by
      rw [← hdO_cast]
      exact w.valuation_le_one dO
    exact le_antisymm hle1 (not_lt.mp hnotlt)
  have hsq_of_quot : ∀ {α α' : Kˣ}, QuotientGroup.mk (s := sqK) α = QuotientGroup.mk (s := sqK) α' →
      ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (α : K)) → IsSquare (w.valuation K (α' : K)) := by
    intro α α' hq w ⟨u, hu⟩
    rw [QuotientGroup.eq] at hq
    obtain ⟨β, hβ⟩ := hq
    have heq : (α' : K) = (α : K) * (β : K) ^ 2 := by
      have h1 : α' = α * β ^ 2 := eq_mul_of_inv_mul_eq hβ.symm
      simpa using congrArg Units.val h1
    rw [heq, map_mul, map_pow, hu, sq]
    refine ⟨u * w.valuation K (β : K), ?_⟩
    exact (mul_mul_mul_comm u (w.valuation K (β : K)) u (w.valuation K (β : K))).symm
  let q1Of : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → KS2 := fun x =>
    ⟨QuotientGroup.mk (α1Of x), fun α' hα' w hw =>
      hsq_of_quot hα'.symm w (local_even_valuation_step A B hΔ h12 h13 h23 hsum hA hB K rfl
        (Z x) (hZ_mul x) (hZ_two x) (hZ_loc x) (α1Of x) (s1Of x) (hs1_sq x) (hs1_act x) w
        (hgood_of_notMem w hw))⟩
  let q2Of : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → KS2 := fun x =>
    ⟨QuotientGroup.mk (α2Of x), fun α' hα' w hw =>
      hsq_of_quot hα'.symm w (local_even_valuation_step A B hΔ h12.symm h23 h13
        (by linear_combination hsum) (by linear_combination hA) (by linear_combination hB) K
        (by
          have hset : ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ)) = {e₂, e₁, e₃} := by
            ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          dsimp only [K]; rw [hset])
        (Z x) (hZ_mul x) (hZ_two x) (hZ_loc x) (α2Of x) (s2Of x) (hs2_sq x) (hs2_act x) w
        (hgood_of_notMem w hw))⟩
  -- Step 6: Build the final injection into `((Galℚ ⧸ H_K) → E[2]) × KS2 × KS2`
  let rep : (Galℚ ⧸ K.fixingSubgroup) → Galℚ :=
    fun c => Classical.choose (QuotientGroup.mk_surjective c)
  have hrep : ∀ c, QuotientGroup.mk (s := K.fixingSubgroup) (rep c) = c :=
    fun c => Classical.choose_spec (QuotientGroup.mk_surjective c)
  let Φ : {x : E.tateShafarevich // (2 : ℕ) • x = 0} →
      ((Galℚ ⧸ K.fixingSubgroup) → E2) × KS2 × KS2 :=
    fun x => (fun c => ⟨Z' x (rep c), hZ'_two x (rep c)⟩, q1Of x, q2Of x)
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ hΦ
    have hreps : ∀ c, Z' x₁ (rep c) = Z' x₂ (rep c) := fun c =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst hΦ) c)
    have hq1 : QuotientGroup.mk (s := sqK) (α1Of x₁) = QuotientGroup.mk (s := sqK) (α1Of x₂) :=
      congrArg Subtype.val (congrArg (fun p => p.2.1) hΦ)
    have hq2 : QuotientGroup.mk (s := sqK) (α2Of x₁) = QuotientGroup.mk (s := sqK) (α2Of x₂) :=
      congrArg Subtype.val (congrArg (fun p => p.2.2) hΦ)
    have hψ_eq_of_quot : ∀ {α₁ α₂ : Kˣ} {s₁ s₂ : (AlgebraicClosure ℚ)ˣ}
        {f₁ f₂ : K.fixingSubgroup → ℤˣ},
        QuotientGroup.mk (s := sqK) α₁ = QuotientGroup.mk (s := sqK) α₂ →
        (s₁ : AlgebraicClosure ℚ) ^ 2 = (α₁ : AlgebraicClosure ℚ) →
        (s₂ : AlgebraicClosure ℚ) ^ 2 = (α₂ : AlgebraicClosure ℚ) →
        (∀ τ : K.fixingSubgroup, τ.1 (s₁ : AlgebraicClosure ℚ) = ((f₁ τ : ℤ) : AlgebraicClosure ℚ) * (s₁ : AlgebraicClosure ℚ)) →
        (∀ τ : K.fixingSubgroup, τ.1 (s₂ : AlgebraicClosure ℚ) = ((f₂ τ : ℤ) : AlgebraicClosure ℚ) * (s₂ : AlgebraicClosure ℚ)) →
        ∀ τ : K.fixingSubgroup, f₁ τ = f₂ τ := by
      intro α₁ α₂ s₁ s₂ f₁ f₂ hq hs1 hs2 hf1 hf2 τ
      rw [QuotientGroup.eq] at hq
      obtain ⟨β, hβ⟩ := hq
      have hα2 : (α₂ : AlgebraicClosure ℚ) = (α₁ : AlgebraicClosure ℚ) * (β : AlgebraicClosure ℚ) ^ 2 := by
        have h1 : α₂ = α₁ * β ^ 2 := eq_mul_of_inv_mul_eq hβ.symm
        have h2 := congrArg (fun u : Kˣ => ((u : K) : AlgebraicClosure ℚ)) h1
        simpa using h2
      have hsq_eq : ((s₂ : AlgebraicClosure ℚ)) ^ 2 = ((s₁ : AlgebraicClosure ℚ) * (β : AlgebraicClosure ℚ)) ^ 2 := by
        rw [mul_pow, hs1, hs2, hα2]
      have hpm : (s₂ : AlgebraicClosure ℚ) = (s₁ : AlgebraicClosure ℚ) * (β : AlgebraicClosure ℚ) ∨
          (s₂ : AlgebraicClosure ℚ) = -((s₁ : AlgebraicClosure ℚ) * (β : AlgebraicClosure ℚ)) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
      have hβ_fix : τ.1 (β : AlgebraicClosure ℚ) = (β : AlgebraicClosure ℚ) := τ.2 (β : K)
      have hcast : ((f₁ τ : ℤ) : AlgebraicClosure ℚ) = ((f₂ τ : ℤ) : AlgebraicClosure ℚ) := by
        rcases hpm with hpos | hneg
        · have h1 := hf2 τ
          rw [hpos, map_mul, hf1 τ, hβ_fix] at h1
          have hne : (s₁ : AlgebraicClosure ℚ) * (β : AlgebraicClosure ℚ) ≠ 0 :=
            mul_ne_zero s₁.ne_zero (by exact_mod_cast β.ne_zero)
          exact mul_right_cancel₀ hne (by linear_combination h1)
        · have h1 := hf2 τ
          rw [hneg, map_neg, map_mul, hf1 τ, hβ_fix] at h1
          have hne : (s₁ : AlgebraicClosure ℚ) * (β : AlgebraicClosure ℚ) ≠ 0 :=
            mul_ne_zero s₁.ne_zero (by exact_mod_cast β.ne_zero)
          exact mul_right_cancel₀ hne (by linear_combination -h1)
      apply Units.ext
      exact_mod_cast hcast
    have hψ1_eq : ∀ τ : K.fixingSubgroup, ψ1 x₁ τ = ψ1 x₂ τ :=
      hψ_eq_of_quot hq1 (hs1_sq x₁) (hs1_sq x₂)
        (Classical.choose_spec (Classical.choose_spec (hkum1 x₁))).2
        (Classical.choose_spec (Classical.choose_spec (hkum1 x₂))).2
    have hψ2_eq : ∀ τ : K.fixingSubgroup, ψ2 x₁ τ = ψ2 x₂ τ :=
      hψ_eq_of_quot hq2 (hs2_sq x₁) (hs2_sq x₂)
        (Classical.choose_spec (Classical.choose_spec (hkum2 x₁))).2
        (Classical.choose_spec (Classical.choose_spec (hkum2 x₂))).2
    have hZ_HK : ∀ τ : K.fixingSubgroup, Z' x₁ τ.1 = Z' x₂ τ.1 := fun τ =>
      eq_of_chi1Z_eq A B h12 h13 h23 hsum hA hB (hZ'_two x₁ τ.1) (hZ'_two x₂ τ.1)
        (hψ1_eq τ) (hψ2_eq τ)
    apply hZ_inj
    funext σ
    let σ' : Galℚ := σ
    let c : Galℚ ⧸ K.fixingSubgroup := QuotientGroup.mk σ'
    have hmem : (rep c)⁻¹ * σ' ∈ K.fixingSubgroup := by
      rw [← QuotientGroup.eq, hrep c]
    let τ : K.fixingSubgroup := ⟨(rep c)⁻¹ * σ', hmem⟩
    have hσ_eq : σ' = rep c * τ.1 := by
      change σ' = rep c * ((rep c)⁻¹ * σ')
      group
    change Z' x₁ σ' = Z' x₂ σ'
    rw [hσ_eq, hZ'_mul x₁, hZ'_mul x₂, hreps c, hZ_HK τ]
  exact Finite.of_injective Φ hΦ_inj

