import OMAStatements.S_mo_198610
import Mathlib

/-!
# Yuen's weighted Powers–Størmer inequality

We prove the sharp bound with constant one by placing the trace of the square of
`A * A - B * B` between the two sides. The support projection handles singular matrices.

Question: https://mathoverflow.net/questions/198610
Proof and Lean implementation: Koa Okano with Codex assistance.
Chris Ramsey gave the commuting case. @AkiRA-COM-FP formalized the statement.
-/

open Matrix Unitary
open scoped ComplexOrder MatrixOrder

namespace WeightedPowersStormer

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

/-- Real diagonal data in a fixed orthonormal eigenbasis. -/
private noncomputable def spectral (U : unitary (M n)) (v : Fin n → ℝ) : M n :=
  conjStarAlgAut ℂ _ U (diagonal (fun i => (v i : ℂ)))

private lemma spectral_mul (U : unitary (M n)) (v w : Fin n → ℝ) :
    spectral U v * spectral U w = spectral U (fun i => v i * w i) := by
  unfold spectral
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

private lemma spectral_sub (U : unitary (M n)) (v w : Fin n → ℝ) :
    spectral U v - spectral U w = spectral U (fun i => v i - w i) := by
  unfold spectral
  rw [← map_sub, diagonal_sub]
  simp only [Complex.ofReal_sub]

private lemma spectral_one (U : unitary (M n)) : spectral U (fun _ => 1) = 1 := by
  simp [spectral]

private lemma spectral_zero (U : unitary (M n)) : spectral U (fun _ => 0) = 0 := by
  simp [spectral]

private lemma spectral_psd (U : unitary (M n)) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (spectral U v).PosSemidef := by
  have hd : (diagonal (fun i => (v i : ℂ))).PosSemidef :=
    .diagonal fun i => by simpa only [Pi.zero_apply, Complex.zero_le_real] using hv i
  exact hd.mul_mul_conjTranspose_same (U : M n)

private lemma spectral_herm (U : unitary (M n)) (v : Fin n → ℝ) :
    (spectral U v).IsHermitian := by
  unfold spectral
  change star ((conjStarAlgAut ℂ _ U) _) = _
  rw [← map_star]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.star_apply, h, Ne.symm]

private lemma spectral_trace (U : unitary (M n)) (v : Fin n → ℝ) :
    (spectral U v).trace.re = ∑ i, v i := by
  simp [spectral, conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.trace_diagonal]

private lemma product_trace_nonneg {A B : M n} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let Y := CFC.sqrt A
  have hY : Yᴴ = Y := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have he : Y * Y = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [← he, Matrix.mul_assoc, Matrix.trace_mul_comm Y (Y * B)]
  have hp := (hB.mul_mul_conjTranspose_same Y).trace_nonneg
  rw [hY] at hp
  simpa only [Matrix.mul_assoc] using (Complex.nonneg_iff.mp hp).1

private lemma spectral_add (U : unitary (M n)) (v w : Fin n → ℝ) :
    spectral U v + spectral U w = spectral U (fun i => v i + w i) := by
  unfold spectral
  rw [← map_add, diagonal_add]
  simp only [Complex.ofReal_add]

/-- Compute the trace of the positive square root of the Gram matrix in its eigenbasis. -/
private lemma sqrt_trace (H : M n) :
    (CFC.sqrt (Hᴴ * H)).trace.re = OMA.S_mo_198610.traceNorm H := by
  let G := Hᴴ * H
  let hG := Matrix.isHermitian_conjTranspose_mul_self H
  let U := hG.eigenvectorUnitary
  let e := hG.eigenvalues
  let R := spectral U (fun i => Real.sqrt (e i))
  have hR : R.PosSemidef := spectral_psd U fun _ => Real.sqrt_nonneg _
  have hsq : R * R = G := by
    calc
      R * R = spectral U (fun i => Real.sqrt (e i) * Real.sqrt (e i)) := spectral_mul _ _ _
      _ = spectral U e := by
        congr 1
        funext i
        exact Real.mul_self_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H i)
      _ = G := hG.spectral_theorem.symm
  rw [show CFC.sqrt (Hᴴ * H) = R from CFC.sqrt_unique hsq hR.nonneg]
  exact spectral_trace _ _

/-- Trace duality against a Hermitian contraction in the specified trace norm. -/
private lemma trace_dual {K H : M n} (hH : H.IsHermitian)
    (hm : (1 - K).PosSemidef) (hp : (1 + K).PosSemidef) :
    (K * H).trace.re ≤ OMA.S_mo_198610.traceNorm H := by
  let U := hH.eigenvectorUnitary
  let e := hH.eigenvalues
  let Z := spectral U (fun i => |e i|)
  have he : H = spectral U e := hH.spectral_theorem
  have hz : Z.PosSemidef := spectral_psd U fun _ => abs_nonneg _
  have hzh : Z * Z = Hᴴ * H := by
    rw [hH.eq, he, spectral_mul, spectral_mul]
    congr 1
    funext i
    exact abs_mul_abs_self _
  have zm : (Z - H).PosSemidef := by
    change (spectral U (fun i => |e i|) - H).PosSemidef
    rw [he, spectral_sub]
    exact spectral_psd _ fun i => sub_nonneg.mpr (le_abs_self _)
  have zp : (Z + H).PosSemidef := by
    change (spectral U (fun i => |e i|) + H).PosSemidef
    rw [he, spectral_add]
    exact spectral_psd _ fun i => by linarith [neg_abs_le (e i)]
  have hb := product_trace_nonneg hp zm
  have hc := product_trace_nonneg hm zp
  have hn : Z.trace.re = OMA.S_mo_198610.traceNorm H := by
    rw [← sqrt_trace, CFC.sqrt_unique hzh hz.nonneg]
  rw [← hn]
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, Matrix.trace_add,
    Matrix.trace_sub, Complex.add_re, Complex.sub_re] at hb hc
  linarith

/-- The inverse on the range and the projection onto the range, also for singular matrices. -/
private lemma support_inverse {X : M n} (hX : X.IsHermitian) :
    ∃ Y P : M n, Y.IsHermitian ∧ (1 - P).PosSemidef ∧
      X * Y = P ∧ Y * X = P ∧ P * P = P ∧ X * (1 - P) = 0 := by
  let U := hX.eigenvectorUnitary
  let e := hX.eigenvalues
  let v : Fin n → ℝ := fun i => if e i = 0 then 0 else 1
  have he : X = spectral U e := hX.spectral_theorem
  refine ⟨spectral U (fun i => (e i)⁻¹), spectral U v, spectral_herm _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← spectral_one U, spectral_sub]
    exact spectral_psd _ fun i => by dsimp [v]; split <;> norm_num
  · rw [he, spectral_mul]
    congr 1
    funext i
    by_cases h : e i = 0 <;> simp [v, h]
  · rw [he, spectral_mul]
    congr 1
    funext i
    by_cases h : e i = 0 <;> simp [v, h]
  · rw [spectral_mul]
    congr 1
    funext i
    dsimp [v]
    split <;> norm_num
  · rw [he, ← spectral_one U, spectral_sub, spectral_mul, ← spectral_zero U]
    congr 1
    funext i
    by_cases h : e i = 0 <;> simp [v, h]

/-- The kernel of the weight lies in the kernels of both summands. -/
private lemma annihilator {A B X Q : M n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hs : X * X = A * A + B * B) (hq : X * Q = 0) : A * Q = 0 ∧ B * Q = 0 := by
  let V := A * Q
  let W := B * Q
  have hv : 0 ≤ Vᴴ * V := (Matrix.posSemidef_conjTranspose_mul_self V).nonneg
  have hw : 0 ≤ Wᴴ * W := (Matrix.posSemidef_conjTranspose_mul_self W).nonneg
  have he : Vᴴ * V + Wᴴ * W = 0 := by
    calc
      _ = Qᴴ * (A * A + B * B) * Q := by
        simp only [V, W, conjTranspose_mul, hA.eq, hB.eq, add_mul, mul_add, mul_assoc]
      _ = 0 := by rw [← hs]; simp only [mul_assoc, hq, mul_zero]
  have vzero : Vᴴ * V = 0 := le_antisymm (by simpa only [← he] using le_add_of_nonneg_right (a := Vᴴ * V) hw) hv
  have wzero : Wᴴ * W = 0 := by simpa only [vzero, zero_add] using he
  exact ⟨Matrix.conjTranspose_mul_self_eq_zero.mp vzero, Matrix.conjTranspose_mul_self_eq_zero.mp wzero⟩

/-- Pair the weighted difference with the contraction on the range. -/
private lemma sandwich_bound {A B X : M n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hX : X.IsHermitian) (hs : X * X = A * A + B * B) :
    ((A * A - B * B) * (A * A - B * B)).trace.re ≤ OMA.S_mo_198610.traceNorm (X * (A * A - B * B) * X) := by
  obtain ⟨Y, P, hy, hcomp, hxy, hyx, hpp, hq⟩ := support_inverse hX
  obtain ⟨ha, hb⟩ := annihilator hA hB hs hq
  let T := A * A - B * B
  have ht : T.IsHermitian := by
    change (A * A - B * B)ᴴ = _
    simp only [conjTranspose_sub, conjTranspose_mul, hA.eq, hB.eq]
    rfl
  have htp : T * P = T := by
    have atp : A * P = A := by simpa only [mul_sub, mul_one, sub_eq_zero, eq_comm] using ha
    have btp : B * P = B := by simpa only [mul_sub, mul_one, sub_eq_zero, eq_comm] using hb
    simp only [T, sub_mul, Matrix.mul_assoc, atp, btp]
  let K := Y * T * Y
  have normed : Y * (X * X) * Y = P := by
    calc
      Y * (X * X) * Y = (Y * X) * (X * Y) := by noncomm_ring
      _ = P := by rw [hyx, hxy, hpp]
  have hh (V : M n) (hv : V.PosSemidef) : (Y * V * Y).PosSemidef := by
    simpa only [hy.eq] using hv.conjTranspose_mul_mul_same Y
  have hAA : (A * A).PosSemidef := by simpa only [hA.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  have hBB : (B * B).PosSemidef := by simpa only [hB.eq] using Matrix.posSemidef_conjTranspose_mul_self B
  have hplus : (1 + K).PosSemidef := by
    have hi : (1 - P) + Y * (A * A + A * A) * Y = 1 + K := by
      rw [show A * A + A * A = X * X + T by rw [hs]; dsimp [T]; abel]
      simp only [mul_add, add_mul, normed, K]
      abel
    exact hi ▸ hcomp.add (hh _ (hAA.add hAA))
  have hminus : (1 - K).PosSemidef := by
    have hi : (1 - P) + Y * (B * B + B * B) * Y = 1 - K := by
      rw [show B * B + B * B = X * X - T by rw [hs]; dsimp [T]; abel]
      simp only [mul_sub, sub_mul, normed, K]
      abel
    exact hi ▸ hcomp.add (hh _ (hBB.add hBB))
  have hm : (X * T * X).IsHermitian := by
    change (X * T * X)ᴴ = _
    simp only [conjTranspose_mul, hX.eq, ht.eq, Matrix.mul_assoc]
  have dual := trace_dual hm hminus hplus
  have tr : (K * (X * T * X)).trace = (T * T).trace := by
    calc
      _ = (Y * (T * (Y * X) * T * X)).trace := by congr 1; dsimp [K]; noncomm_ring
      _ = ((T * P * T * X) * Y).trace := by rw [hyx, Matrix.trace_mul_comm Y]
      _ = ((T * T) * (X * Y)).trace := by rw [htp]; simp only [Matrix.mul_assoc]
      _ = (T * T).trace := by rw [hxy, Matrix.mul_assoc, htp]
  rwa [tr] at dual

/-- Expanding both sides leaves twice the trace of a product of positive semidefinite matrices. -/
private lemma quadratic_bound {A B : M n} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A - B) * (A * A + B * B) * (A - B)).trace.re ≤ ((A * A - B * B) * (A * A - B * B)).trace.re := by
  have hd := hA.isHermitian.sub hB.isHermitian
  have hpos := product_trace_nonneg hA (hB.conjTranspose_mul_mul_same (A - B))
  rw [hd.eq] at hpos
  have rot (W X Y Z : M n) :
      (W * (X * (Y * Z))).trace.re = (X * (Y * (Z * W))).trace.re := by
    rw [Matrix.trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Matrix.mul_assoc] at hpos ⊢
  linarith only [hpos, rot A A A B, rot A A B A, rot A B A A,
    rot A A B B, rot A B B A, rot B B A A,
    rot A B B B, rot B B B A, rot B B A B]

end WeightedPowersStormer

open WeightedPowersStormer

theorem OMA.solution : type_of% @OMA.S_mo_198610.main := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro n A B X hA hB hX hS
  rw [one_mul, ← sub_mul, ← mul_sub]
  exact (hS.symm ▸ quadratic_bound hA hB).trans
    (sandwich_bound hA.isHermitian hB.isHermitian hX.isHermitian hS)
