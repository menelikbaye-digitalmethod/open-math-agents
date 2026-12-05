import OMAStatements.S_oeis_a073227
import Mathlib

/-!
Reduction of A073227. Hermite's theorem handles integer relations among the
first three entries of the exponential chain. When the entries are independent,
only the rank-three instance of the Schanuel subset conjecture is needed.

Reference: Marques and Sondow, arXiv:1212.6931, Theorem 1.
-/

namespace OMA.R_oeis_a073227_R1

open Polynomial

private theorem exp_int_mul (x : ℝ) (a : ℤ) :
    Real.exp ((a : ℝ) * x) = Real.exp x ^ a := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_zpow] using Complex.exp_int_mul (x : ℂ) a

private theorem int_pow_div {x : ℝ} (hx : x ≠ 0) (a : ℤ) :
    x ^ a = x ^ a.toNat / x ^ (-a).toNat := by
  have ha := Int.toNat_sub_toNat_neg a
  conv_lhs => rw [← ha]
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]

private theorem affine_relation
    {x y : ℝ} (hx : Transcendental ℚ x) (hex : Real.exp 1 = x)
    (hey : Real.exp x = y) (hAlg : IsAlgebraic ℚ (Real.exp y))
    {a b c : ℤ} (h : (a : ℝ) + (b : ℝ) * x + (c : ℝ) * y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx0 : 0 < x := hex ▸ Real.exp_pos _
  have hy0 : 0 < y := hey ▸ Real.exp_pos _
  by_cases hc : c = 0
  · have hb : b = 0 := by
      by_contra hb
      have hRat : x = algebraMap ℚ ℝ (-(a : ℚ) / (b : ℚ)) := by
        simp only [map_div₀, map_neg, map_intCast]
        apply (eq_div_iff (Int.cast_ne_zero.mpr hb)).mpr
        simp [hc] at h
        linarith
      exact hx (hRat ▸ isAlgebraic_algebraMap _)
    have ha : (a : ℝ) = 0 := by simpa [hc, hb] using h
    exact ⟨Int.cast_eq_zero.mp ha, hb, hc⟩
  · exfalso
    let K := algebraicClosure ℚ ℝ
    let t : K := ⟨Real.exp y, mem_algebraicClosure_iff.mpr hAlg⟩
    let w : K := t ^ (-c)
    have ht : (t : ℝ) = Real.exp y := rfl
    have hw : (w : ℝ) = Real.exp y ^ (-c) := by
      change algebraMap K ℝ (t ^ (-c)) = _
      rw [map_zpow₀]
      rfl
    have ht0 : t ≠ 0 := by
      intro ht0
      exact (Real.exp_pos y).ne' (by simpa [ht0] using ht.symm)
    have hw0 : w ≠ 0 := zpow_ne_zero _ ht0
    let l : K[X] := C (-(a : K) / (c : K)) + C (-(b : K) / (c : K)) * X
    -- Clear the denominators of the integer powers in the exponential relation.
    let p : K[X] :=
      X ^ a.toNat * l ^ b.toNat - C w * (X ^ (-a).toNat * l ^ (-b).toNat)
    have hl0 : l.eval 0 = -(a : K) / (c : K) := by simp [l]
    -- At zero, exactly one of the two products survives.
    have hpa : p.eval 0 ≠ 0 := by
      intro hp
      have he : (0 : K) ^ a.toNat * (l.eval 0) ^ b.toNat =
          w * ((0 : K) ^ (-a).toNat * (l.eval 0) ^ (-b).toNat) := by
        simpa only [p, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_eq_zero] using hp
      rcases lt_trichotomy a 0 with ha | ha | ha
      · have hlam : l.eval 0 ≠ 0 := by
          rw [hl0]
          exact div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr ha.ne))
            (Int.cast_ne_zero.mpr hc)
        rw [Int.toNat_of_nonpos ha.le, pow_zero, one_mul,
          zero_pow (show (-a).toNat ≠ 0 by omega), zero_mul, mul_zero] at he
        exact (pow_ne_zero _ hlam) he
      · have hb : b ≠ 0 := by
          intro hb
          have hcy : (c : ℝ) * y = 0 := by simpa [ha, hb] using h
          exact (mul_ne_zero (Int.cast_ne_zero.mpr hc) hy0.ne') hcy
        rcases lt_or_gt_of_ne hb with hb | hb
        · simp [ha, hl0, Int.toNat_of_nonpos hb.le,
            zero_pow (show (-b).toNat ≠ 0 by omega)] at he
        · simp [ha, hl0, Int.toNat_of_nonpos (neg_nonpos.mpr hb.le),
            zero_pow (show b.toNat ≠ 0 by omega)] at he
          exact hw0 he.symm
      · have hlam : l.eval 0 ≠ 0 := by
          rw [hl0]
          exact div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr ha.ne'))
            (Int.cast_ne_zero.mpr hc)
        rw [Int.toNat_of_nonpos (neg_nonpos.mpr ha.le), pow_zero, one_mul,
          zero_pow (show a.toNat ≠ 0 by omega), zero_mul] at he
        exact (mul_ne_zero hw0 (pow_ne_zero _ hlam)) he.symm
    have hp0 : p ≠ 0 := fun hp => hpa (by simp [hp])
    have hlay : aeval x l = y := by
      simp only [l, map_add, map_mul, aeval_C, aeval_X, map_div₀, map_neg, map_intCast]
      have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      field_simp [hcR]
      linarith
    have heq : x ^ a * y ^ b = Real.exp y ^ (-c) := by
      have hh : (a : ℝ) * 1 + (b : ℝ) * x = ((-c : ℤ) : ℝ) * y := by
        push_cast
        linarith
      simpa only [Real.exp_add, exp_int_mul, hex, hey] using congrArg Real.exp hh
    rw [int_pow_div hx0.ne', int_pow_div hy0.ne', div_mul_div_comm,
      div_eq_iff (mul_ne_zero (pow_ne_zero _ hx0.ne') (pow_ne_zero _ hy0.ne'))] at heq
    have hpval : aeval x p = 0 := by
      simp only [p, map_sub, map_mul, map_pow, aeval_X, aeval_C, hlay, sub_eq_zero]
      change _ = (w : ℝ) * _
      rw [hw]
      exact heq
    have hxK : Transcendental K x := hx.integralClosure
    exact hxK ⟨p, hp0, hpval⟩

/-- Hermite's theorem on Euler's number. -/
def H1 : Prop := Transcendental ℚ (Real.exp 1)

/-- The rank-three Schanuel subset assertion for the chain starting at one. -/
def H2 : Prop :=
  ∀ x y : ℝ, Real.exp 1 = x → Real.exp x = y →
    LinearIndependent ℚ ![(1 : ℝ), x, y] →
    AlgebraicIndependent ℚ ![x, y, Real.exp y]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073227.main := by
  intro h1 h2 hAlg
  let x := Real.exp 1
  let y := Real.exp x
  have hi : LinearIndependent ℚ ![(1 : ℝ), x, y] := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
    intro g hg
    have hrel : (g 0 : ℝ) + (g 1 : ℝ) * x + (g 2 : ℝ) * y = 0 := by
      simpa [Fin.sum_univ_three, zsmul_eq_mul] using hg
    obtain ⟨h0, h1', h2'⟩ := affine_relation h1 rfl rfl hAlg hrel
    intro i
    fin_cases i <;> assumption
  exact ((h2 x y rfl rfl hi).transcendental (2 : Fin 3)) hAlg

end OMA.R_oeis_a073227_R1
