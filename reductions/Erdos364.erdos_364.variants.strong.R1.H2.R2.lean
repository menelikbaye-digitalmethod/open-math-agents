import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1
import Mathlib

/-!
A progression with at least two square terms already has span greater than
its first term's square root. The remaining arithmetic is split into the
exactly-one-square and no-square cases.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H2_R2

def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ, ∀ a b c : ℕ, N ≤ a → a < b → b < c →
    a.Powerful → b.Powerful → c.Powerful → a+c = 2*b →
    ((IsSquare a ∧ ¬ IsSquare b ∧ ¬ IsSquare c) ∨
     (¬ IsSquare a ∧ IsSquare b ∧ ¬ IsSquare c) ∨
     (¬ IsSquare a ∧ ¬ IsSquare b ∧ IsSquare c)) →
    (a : ℝ)^e < (c : ℝ)-(a : ℝ)

def H2 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ, ∀ a b c : ℕ, N ≤ a → a < b → b < c →
    a.Powerful → b.Powerful → c.Powerful → a+c = 2*b →
    ¬ IsSquare a → ¬ IsSquare b → ¬ IsSquare c →
    (a : ℝ)^e < (c : ℝ)-(a : ℝ)

lemma two_squares_span {a c x y : ℕ} (hax : a ≤ x^2) (hxy : x < y)
    (hyc : y^2 ≤ c) : Real.sqrt (a : ℝ) < (c : ℝ) - (a : ℝ) := by
  have hx : Real.sqrt (a : ℝ) ≤ (x : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (a : ℝ) ≤ (x : ℝ)^2 by exact_mod_cast hax)
    simpa using h
  have hxy' : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hxy
  have hax' : (a : ℝ) ≤ (x : ℝ)^2 := by exact_mod_cast hax
  have hyc' : (y : ℝ)^2 ≤ (c : ℝ) := by exact_mod_cast hyc
  have hx0 : (0 : ℝ) ≤ x := by positivity
  nlinarith [sq_nonneg ((y : ℝ) - x - 1)]

lemma two_square_values {a c u v : ℕ} (hau : a ≤ u) (huv : u < v)
    (hvc : v ≤ c) (hu : IsSquare u) (hv : IsSquare v) :
    Real.sqrt (a : ℝ) < (c : ℝ) - (a : ℝ) := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  have hax : a ≤ x^2 := by nlinarith [hx]
  have hyc : y^2 ≤ c := by nlinarith [hy]
  have hxy : x < y := by nlinarith [hx, hy]
  exact two_squares_span hax hxy hyc

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1.H2 := by
  intro hone hnone
  obtain ⟨e1, he1, N1, h1⟩ := hone
  obtain ⟨e2, he2, N2, h2⟩ := hnone
  let e := min (min e1 e2) (1/2 : ℝ)
  let N := max 1 (max N1 N2)
  have he : 0 < e := lt_min (lt_min he1 he2) (by norm_num)
  refine ⟨e, he, N, ?_⟩
  intro a b c ha hab hbc hpa hpb hpc hap
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from (le_max_left _ _).trans ha)
  have hN1 : N1 ≤ a := (le_max_left N1 N2).trans ((le_max_right 1 _).trans ha)
  have hN2 : N2 ≤ a := (le_max_right N1 N2).trans ((le_max_right 1 _).trans ha)
  have hpow1 : (a : ℝ)^e ≤ (a : ℝ)^e1 :=
    Real.rpow_le_rpow_of_exponent_le ha1 ((min_le_left _ _).trans (min_le_left _ _))
  have hpow2 : (a : ℝ)^e ≤ (a : ℝ)^e2 :=
    Real.rpow_le_rpow_of_exponent_le ha1 ((min_le_left _ _).trans (min_le_right _ _))
  have hpowsqrt : (a : ℝ)^e ≤ Real.sqrt a := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (min_le_right _ _)
  by_cases hsa : IsSquare a <;> by_cases hsb : IsSquare b <;> by_cases hsc : IsSquare c
  · exact hpowsqrt.trans_lt (two_square_values (le_refl a) hab (le_of_lt hbc) hsa hsb)
  · exact hpowsqrt.trans_lt (two_square_values (le_refl a) hab (le_of_lt hbc) hsa hsb)
  · exact hpowsqrt.trans_lt (two_square_values (le_refl a) (hab.trans hbc) (le_refl c) hsa hsc)
  · exact hpow1.trans_lt (h1 a b c hN1 hab hbc hpa hpb hpc hap (Or.inl ⟨hsa, hsb, hsc⟩))
  · exact hpowsqrt.trans_lt (two_square_values (le_of_lt hab) hbc (le_refl c) hsb hsc)
  · exact hpow1.trans_lt (h1 a b c hN1 hab hbc hpa hpb hpc hap (Or.inr (Or.inl ⟨hsa, hsb, hsc⟩)))
  · exact hpow1.trans_lt (h1 a b c hN1 hab hbc hpa hpb hpc hap (Or.inr (Or.inr ⟨hsa, hsb, hsc⟩)))
  · exact hpow2.trans_lt (h2 a b c hN2 hab hbc hpa hpb hpc hap hsa hsb hsc)

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H2_R2
