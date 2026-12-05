import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Quartic-to-infinitude proof by @theopavlove on the shared Left to Solve board.
Reproduced from notes #632660, #632670, #632685, and #632712. -/

namespace BSDQuarticInfinite8

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

abbrev curve (m : ℚ) : Affine ℚ := ⟨0, 0, 0, -m^2, 0⟩

lemma elliptic {m : ℚ} (hm : m ≠ 0) : (curve m).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have h : (curve m).Δ = 64*m^6 := by
    simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
    ring
  rw [h]
  positivity

lemma eqn {m x y : ℚ} : (curve m).Equation x y ↔ y^2 = x^3 - m^2*x := by
  simp [curve, Affine.equation_iff, sub_eq_add_neg, mul_comm]

private instance two_prime_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private noncomputable abbrev V := Rat.padicValuation 2

private lemma odd_val {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) : V (a : ℚ) = 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_eq_one_iff.mpr ha

private lemma even_val {a : ℤ} (ha : (2 : ℤ) ∣ a) : V (a : ℚ) < 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_lt_one_iff.mpr ha

noncomputable def xval {m : ℚ} : (curve m).Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => V x

private lemma plus_val {m x : ℚ} (h : V m < V x) : V (x^2 + m^2) = V x ^ 2 := by
  rw [V.map_add_eq_of_lt_left, map_pow]
  simp only [map_pow]
  exact pow_lt_pow_left₀ h zero_le (by decide : (2:ℕ) ≠ 0)

private lemma minus_val {m x : ℚ} (h : V m < V x) : V (x^2 - m^2) = V x ^ 2 := by
  rw [V.map_sub_eq_of_lt_left, map_pow]
  simp only [map_pow]
  exact pow_lt_pow_left₀ h zero_le (by decide : (2:ℕ) ≠ 0)

private lemma v_four_pos : 0 < V (4 : ℚ) := by
  exact zero_lt_iff.mpr (V.ne_zero_iff.mpr (by norm_num))

private lemma v_four_lt : V (4 : ℚ) < 1 := by
  simpa using (even_val (a := 4) (by decide))

private lemma double_x {m x y : ℚ} (h : y^2 = x^3-m^2*x) (hy : y ≠ 0)
    (hn : y ≠ (curve m).negY x y) :
    (curve m).addX x x ((curve m).slope x x y y) = (x^2+m^2)^2/(4*y^2) := by
  have key : (3*x^2-m^2)^2-8*x*y^2 = (x^2+m^2)^2 := by linear_combination -8*x*h
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.addX, Affine.negY, zero_mul, sub_zero, add_zero, mul_zero]
  rw [show y - -y = 2*y by ring, ← sub_eq_add_neg]
  calc
    ((3*x^2-m^2)/(2*y))^2-x-x = ((3*x^2-m^2)^2-8*x*y^2)/(4*y^2) := by field_simp; ring
    _ = _ := by rw [key]

lemma doubling_strict {m : ℚ} [(curve m).IsElliptic] (P : (curve m).Point)
    (h : V m < xval P) : xval P < xval (P+P) := by
  cases P with
  | zero => exact (not_lt_of_ge zero_le h).elim
  | some x y nonsing =>
    change V m < V x at h
    have hvx : 0 < V x := lt_of_le_of_lt zero_le h
    have he : y^2 = x^3-m^2*x := eqn.mp nonsing.1
    have hyv : V (y^2) = V x ^ 3 := by
      rw [he, show x^3-m^2*x = x*(x^2-m^2) by ring, map_mul, minus_val h, pow_succ' (V x) 2]
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hyv
      exact (pow_ne_zero _ hvx.ne') hyv.symm
    have hn : y ≠ (curve m).negY x y := by
      simp only [Affine.negY, zero_mul, sub_zero]
      exact fun h ↦ hy (by linarith)
    rw [Point.add_self_of_Y_ne hn]
    change V x < V ((curve m).addX x x ((curve m).slope x x y y))
    rw [double_x he hy hn, map_div₀, map_pow, plus_val h, map_mul, hyv]
    calc
      V x < V x / V 4 := (lt_div_iff₀ v_four_pos).mpr (by simpa using mul_lt_mul_of_pos_left v_four_lt hvx)
      _ = (V x ^ 2)^2 / (V 4 * V x ^ 3) := by
        rw [← mul_div_mul_right (V x) (V 4) (pow_ne_zero 3 hvx.ne')]
        rw [← pow_succ', ← pow_mul]

lemma infinite_of_dominant_x {m : ℚ} [(curve m).IsElliptic] (P : (curve m).Point)
    (h : V m < xval P) : Infinite (curve m).Point := by
  let Q : ℕ → (curve m).Point := Nat.rec P (fun _ Q ↦ Q + Q)
  have ha (k : ℕ) : V m < xval (Q k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih.trans (doubling_strict _ ih)
  have hmono : StrictMono (fun k ↦ xval (Q k)) := strictMono_nat_of_lt_succ fun k ↦ doubling_strict _ (ha k)
  exact Infinite.of_injective Q fun i j hij ↦ hmono.injective (congrArg xval hij)

private lemma val_ratio {m : ℚ} (hm : m ≠ 0) {a b : ℤ} (hb0 : b ≠ 0)
    (ha : ¬ (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) : V m < V (m * (a : ℚ) / (b : ℚ)) := by
  rw [map_div₀, map_mul, odd_val ha, mul_one]
  have hm' : 0 < V m := zero_lt_iff.mpr (V.ne_zero_iff.mpr hm)
  have hb' : 0 < V (b : ℚ) := zero_lt_iff.mpr (V.ne_zero_iff.mpr (by exact_mod_cast hb0))
  exact (lt_div_iff₀ hb').mpr (by simpa using mul_lt_mul_of_pos_left (even_val hb) hm')

set_option maxHeartbeats 800000 in
theorem infinite_of_quartic {n : ℕ} (hn : n ≠ 0) {r s w : ℤ} (hs : 0 < s) (hr : s < r)
    (hodd : Odd (r-s)) (h : r*s*(r-s)*(r+s) = (n:ℤ)*w^2) : Infinite (curve (n:ℚ)).Point := by
  let m := (n:ℚ)
  have hm : m ≠ 0 := by dsimp only [m]; exact_mod_cast hn
  have : (curve m).IsElliptic := elliptic hm
  have hr0 : r ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  have hQ : (r:ℚ)*s*((r:ℚ)-s)*((r:ℚ)+s) = m*(w:ℚ)^2 := by
    dsimp only [m]
    exact_mod_cast h
  have hpar : (¬ (2:ℤ) ∣ r) ∧ (2:ℤ) ∣ s ∨ (2:ℤ) ∣ r ∧ ¬ (2:ℤ) ∣ s := by
    obtain ⟨k,hk⟩ := hodd
    omega
  rcases hpar with ⟨hra, hsb⟩ | ⟨hrb, hsa⟩
  · let x := m * (r:ℚ) / (s:ℚ)
    let y := m^2 * (w:ℚ) / (s:ℚ)^2
    have he : y^2 = x^3-m^2*x := by
      dsimp only [x,y]
      field_simp [show (s:ℚ) ≠ 0 by exact_mod_cast hs0]
      linear_combination -hQ
    let P : (curve m).Point := Point.mk (eqn.mpr he)
    exact infinite_of_dominant_x P (val_ratio hm hs0 hra hsb)
  · let x := -(m * (s:ℚ) / (r:ℚ))
    let y := m^2 * (w:ℚ) / (r:ℚ)^2
    have he : y^2 = x^3-m^2*x := by
      dsimp only [x,y]
      field_simp [show (r:ℚ) ≠ 0 by exact_mod_cast hr0]
      linear_combination -hQ
    let P : (curve m).Point := Point.mk (eqn.mpr he)
    apply infinite_of_dominant_x P
    change V m < V (-(m * (s:ℚ) / (r:ℚ)))
    rw [Valuation.map_neg]
    exact val_ratio hm hr0 hsa hrb

private def affineEquiv (n : ℕ) (hn : n ≠ 0) :
    (curve (n:ℚ)).Point ≃ Option {p : ℚ × ℚ // p.2^2 = p.1^3 - (n:ℚ)^2*p.1} := by
  have hr : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  letI := elliptic hr
  exact ((curve (n:ℚ)).pointEquiv).trans
    (Equiv.subtypeEquivProp (by funext xy; exact propext eqn)).optionCongr

end BSDQuarticInfinite8

open BSDQuarticInfinite8

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H4 := by
  intro n hn r s w hs hr ho he
  have h := infinite_of_quartic hn hs hr ho he
  intro hf
  letI : Finite {p : ℚ × ℚ // p.2^2 = p.1^3 - (n:ℚ)^2*p.1} := hf.to_subtype
  exact (not_finite_iff_infinite.mpr h) (Finite.of_equiv _ (affineEquiv n hn).symm)
