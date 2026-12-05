import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1
import Mathlib.NumberTheory.LSeries.Convolution

/-! Separate the arithmetic identity of formal Dirichlet coefficients from
absolute convergence. An exceptional-prime denominator can be entered in
H1 as a finitely supported arithmetic function with rational value at 1. -/

open scoped WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1

/-- Quadratic factorization in the ring of formal Dirichlet series, allowing
finite corrections. The finsets index the nonzero coefficients at indices n+1. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
      ∃ (U V : ArithmeticFunction ℤ) (S T : Finset ℕ),
        (∀ n ∉ S, U (n+1) = 0) ∧ (∀ n ∉ T, V (n+1) = 0) ∧
        (∑ n ∈ S, (U (n+1) : ℚ) / (n+1)) ≠ 0 ∧
        (∑ n ∈ T, (V (n+1) : ℚ) / (n+1)) ≠ 0 ∧
        U * (A⁄F).LFunction = V * (A.LFunction * D.LFunction)

/-- Hasse-size coefficient growth up to a power loss of arbitrarily small exponent. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
    (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1/2 : ℝ) + ε)

lemma cast_mul_dirichlet (U V : ArithmeticFunction ℤ) :
    (fun n => ((U * V) n : ℂ)) =
      LSeries.convolution (fun n => (U n : ℂ)) (fun n => (V n : ℂ)) := by
  ext n
  simp [ArithmeticFunction.mul_apply, LSeries.convolution_def]

lemma term_succ (f : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    LSeries.term f z (n+1) = f (n+1) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ)) := by
  have hn : ((↑(n+1) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hn, ← Complex.natCast_log, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

lemma finite_hasSum (U : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hU : ∀ n ∉ S, U (n+1) = 0) (z : ℂ) :
    LSeriesHasSum (fun n => (U n : ℂ)) z
      (∑ n ∈ S, (U (n+1) : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))) := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have h : ∀ n ∉ S.map e, LSeries.term (fun k => (U k : ℂ)) z n = 0 := by
    intro n hn
    cases n with
    | zero => simp
    | succ m =>
      have hm : m ∉ S := fun hmem => hn (Finset.mem_map.mpr ⟨m, hmem, rfl⟩)
      rw [term_succ, hU m hm]
      simp
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h
  unfold LSeriesHasSum
  rwa [Finset.sum_map, show (fun i => LSeries.term (fun k => (U k : ℂ)) z (e i)) =
    (fun i => (U (i+1) : ℂ) * Complex.exp (-z * (Real.log ((i:ℝ)+1) : ℂ))) by
      funext i; exact term_succ _ _ _] at hs

lemma finite_at_one (U : ArithmeticFunction ℤ) (S : Finset ℕ) :
    (∑ n ∈ S, (U (n+1) : ℂ) * Complex.exp (-(1:ℂ) * (Real.log ((n:ℝ)+1) : ℂ))) =
      ((∑ n ∈ S, (U (n+1) : ℚ) / (n+1)) : ℚ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  rw [← term_succ (fun k => (U k : ℂ)) 1 n,
    LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_one]
  simp

lemma summable_of_coefficients (h : H2) {K : Type} [Field K]
    [NumberField K] (E : Affine K) [E.IsElliptic] (z : ℂ) (hz : 3/2 < z.re) :
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) z := by
  let ε : ℝ := (z.re - 3/2) / 2
  obtain ⟨C, hC⟩ := h K E ε (by dsimp [ε]; linarith)
  apply LSeriesSummable_of_le_const_mul_rpow (x := 3/2 + ε) (by dsimp [ε]; linarith)
  refine ⟨C, fun n hn => ?_⟩
  rw [show (3/2 : ℝ) + ε - 1 = 1/2 + ε by ring]
  exact hC n hn

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1.H1 := by
  intro hfac hsum K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  dsimp only
  intro hA hD
  let A : Affine K := ⟨0,0,0,a,b⟩
  let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
  have : A.IsElliptic := hA
  have : D.IsElliptic := hD
  have : (A⁄F).IsElliptic := by
    change (A.map (algebraMap K F)).IsElliptic
    infer_instance
  obtain ⟨U, V, S, T, hU, hV, hU1, hV1, hconv⟩ :=
    hfac K F a b d t hdeg hd ht ht2 hA hD
  refine ⟨S, T, fun n => U (n+1), fun n => V (n+1), ?_, ?_, ?_⟩
  · rw [finite_at_one]; exact_mod_cast hU1
  · rw [finite_at_one]; exact_mod_cast hV1
  · intro z hz
    change _ * (A⁄F).LSeries z = _ * (A.LSeries z * D.LSeries z)
    have ha := summable_of_coefficients hsum A z hz
    have hd' := summable_of_coefficients hsum D z hz
    have hb := summable_of_coefficients hsum (A⁄F) z hz
    have hu := finite_hasSum U S hU z
    have hv := finite_hasSum V T hV z
    change U * (A⁄F).LFunction = V * (A.LFunction * D.LFunction) at hconv
    have hleft := (hu.convolution hb.LSeriesHasSum).LSeries_eq
    have hright := (hv.convolution (ha.LSeriesHasSum.convolution hd'.LSeriesHasSum)).LSeries_eq
    rw [← cast_mul_dirichlet] at hleft
    rw [← cast_mul_dirichlet, ← cast_mul_dirichlet] at hright
    exact hleft.symm.trans ((congrArg (fun f : ArithmeticFunction ℤ =>
      LSeries (fun n => (f n : ℂ)) z) hconv).trans hright)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1
