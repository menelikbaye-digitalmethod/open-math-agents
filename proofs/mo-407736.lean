import OMAStatements.S_mo_407736

/-!
# Proof of mo-407736

We prove well-posedness and coercivity of the control-theory integral operator from
MathOverflow 407736:

1. Working in the coordinate space `MatPi m n := Fin m → Fin n → ℝ` (bridged to
   `Matrix (Fin m) (Fin n) ℝ` via the continuous linear equivalence `toMatCLE`), given
   `A ∈ C([0, 1]; ℝ^{d × n})` and `K ∈ ℝ^{n × d}`, let `M t := A t * K`. We construct the
   fundamental matrix solution `Φ : ℝ → MatPi d d` to `Φ' = M * Φ`, `Φ 0 = 1` on `[0, 1]` via
   its Picard series `Φ t = ∑' k, picardIter M k t`, which converges uniformly on `[0, 1]` by the
   exponential bound `‖picardIter M k t‖ ≤ ‖1‖ * (B * t)^k / k!`.
2. Setting `Ψ t := Φ t * (Φ t)ᵀ` solves `SolvesLyapunov A K Ψ`, and by `ODE_solution_unique`
   any `Sigma K` satisfying `SolvesLyapunov A K (Sigma K)` agrees with `Φ * Φᵀ` on `[0, 1]`.
3. Hence `tr(Kᵀ K Σ^K_t) = tr((K Φ_t)ᵀ (K Φ_t)) = frobSq (K Φ_t) ≥ 0` on all of `[0, 1]`.
4. Applying Grönwall's inequality to `Σ^K_t - 1` yields `frobNorm (Σ^K_t - 1) ≤ 1 / 2` on
   `[0, δ]` for `δ = min 1 (1 / (4 * (2 * d * B + 1) * (d + 1)))`, so
   `tr(Kᵀ K Σ^K_t) ≥ (1 / 2) * frobSq K` on `[0, δ]` and `T(K) ≥ (1 / 2) * δ * frobSq K → ∞` as
   `‖K‖ → ∞`.
-/

namespace OMA.P_mo_407736

open MeasureTheory Set Filter Real
open scoped Matrix Topology

private abbrev MatPi (m n : ℕ) := Fin m → Fin n → ℝ

private def piMul {l m n : ℕ} (X : MatPi l m) (Y : MatPi m n) : MatPi l n :=
  fun i k => ∑ j : Fin m, X i j * Y j k

private def piTr {m n : ℕ} (X : MatPi m n) : MatPi n m :=
  fun i j => X j i

private def piOne (d : ℕ) : MatPi d d :=
  fun i j => if i = j then 1 else 0

private def piTrace {d : ℕ} (X : MatPi d d) : ℝ :=
  ∑ i : Fin d, X i i

private noncomputable def toMatCLE (m n : ℕ) : MatPi m n ≃L[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := Matrix.of
  invFun M := fun i j => M i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  continuous_invFun :=
    continuous_pi fun i => continuous_pi fun j => continuous_id.matrix_elem i j

private lemma toMatCLE_symm_mul {l m n : ℕ}
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    (toMatCLE l n).symm (X * Y) = piMul ((toMatCLE l m).symm X) ((toMatCLE m n).symm Y) := by
  ext i k
  rfl

private lemma toMatCLE_symm_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (toMatCLE n m).symm Xᵀ = piTr ((toMatCLE m n).symm X) := rfl

private lemma toMatCLE_symm_one (d : ℕ) :
    (toMatCLE d d).symm (1 : Matrix (Fin d) (Fin d) ℝ) = piOne d := by
  ext i j
  change (1 : Matrix (Fin d) (Fin d) ℝ) i j = piOne d i j
  rw [Matrix.one_apply]
  rfl

private lemma toMatCLE_one (d : ℕ) :
    toMatCLE d d (piOne d) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  change piOne d i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j
  rw [Matrix.one_apply]
  rfl

private lemma toMatCLE_trace {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace X = piTrace ((toMatCLE d d).symm X) := rfl

private lemma trace_eq_piTrace {n d : ℕ} (kPi : MatPi n d) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (((toMatCLE n d) kPi)ᵀ * (toMatCLE n d) kPi * S) =
      piTrace (piMul (piMul (piTr kPi) kPi) ((toMatCLE d d).symm S)) := by
  rw [toMatCLE_trace, toMatCLE_symm_mul, toMatCLE_symm_mul, toMatCLE_symm_transpose,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma pi_norm_one_le (d : ℕ) : ‖piOne d‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  dsimp [piOne]
  split_ifs <;> norm_num

private lemma piMul_norm_le {l m n : ℕ} (X : MatPi l m) (Y : MatPi m n) :
    ‖piMul X Y‖ ≤ (m : ℝ) * ‖X‖ * ‖Y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  dsimp [piMul]
  calc
    |∑ j : Fin m, X i j * Y j k| ≤ ∑ j : Fin m, |X i j * Y j k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |X i j| * |Y j k| := by simp_rw [abs_mul]
    _ ≤ ∑ _j : Fin m, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul ((norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i))
          ((norm_le_pi_norm (Y j) k).trans (norm_le_pi_norm Y j)) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * ‖X‖ * ‖Y‖ := by simp [mul_assoc]

private lemma piTr_norm {m n : ℕ} (X : MatPi m n) : ‖piTr X‖ = ‖X‖ := by
  refine le_antisymm ?_ ?_ <;>
    (rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i;
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro j)
  · exact (norm_le_pi_norm (X j) i).trans (norm_le_pi_norm X j)
  · exact (norm_le_pi_norm ((piTr X) j) i).trans (norm_le_pi_norm (piTr X) j)

private lemma piMul_add_left {l m n : ℕ} (X Y : MatPi l m) (Z : MatPi m n) :
    piMul (X + Y) Z = piMul X Z + piMul Y Z := by
  ext i k
  simp [piMul, add_mul, Finset.sum_add_distrib]

private lemma piMul_sub_left {l m n : ℕ} (X Y : MatPi l m) (Z : MatPi m n) :
    piMul (X - Y) Z = piMul X Z - piMul Y Z := by
  ext i k
  simp [piMul, sub_mul, Finset.sum_sub_distrib]

private lemma piMul_add_right {l m n : ℕ} (X : MatPi l m) (Y Z : MatPi m n) :
    piMul X (Y + Z) = piMul X Y + piMul X Z := by
  ext i k
  simp [piMul, mul_add, Finset.sum_add_distrib]

private lemma piMul_sub_right {l m n : ℕ} (X : MatPi l m) (Y Z : MatPi m n) :
    piMul X (Y - Z) = piMul X Y - piMul X Z := by
  ext i k
  simp [piMul, mul_sub, Finset.sum_sub_distrib]

private lemma piMul_one_right {m n : ℕ} (X : MatPi m n) : piMul X (piOne n) = X := by
  ext i k
  simp [piMul, piOne]

private lemma piMul_one_left {m n : ℕ} (X : MatPi m n) : piMul (piOne m) X = X := by
  ext i k
  simp [piMul, piOne]

private lemma piMul_assoc {k l m n : ℕ} (X : MatPi k l) (Y : MatPi l m) (Z : MatPi m n) :
    piMul (piMul X Y) Z = piMul X (piMul Y Z) := by
  ext i r
  simp only [piMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma piTr_mul {l m n : ℕ} (X : MatPi l m) (Y : MatPi m n) :
    piTr (piMul X Y) = piMul (piTr Y) (piTr X) := by
  ext i k
  simp [piTr, piMul, mul_comm]

private lemma piTr_one (d : ℕ) : piTr (piOne d) = piOne d := by
  ext i j
  simp [piTr, piOne, eq_comm]

private lemma piTrace_add {d : ℕ} (X Y : MatPi d d) :
    piTrace (X + Y) = piTrace X + piTrace Y := by
  simp [piTrace, Finset.sum_add_distrib]

private lemma piTrace_mul_cycle {l m n : ℕ}
    (X : MatPi l m) (Y : MatPi m n) (Z : MatPi n l) :
    piTrace (piMul (piMul X Y) Z) = piTrace (piMul (piMul Z X) Y) := by
  simp only [piTrace, piMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private def frobSq {m n : ℕ} (X : MatPi m n) : ℝ :=
  ∑ i, ∑ j, (X i j) ^ 2

private lemma frobSq_nonneg {m n : ℕ} (X : MatPi m n) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def frobNorm {m n : ℕ} (X : MatPi m n) : ℝ :=
  Real.sqrt (frobSq X)

private lemma elem_norm_sq_le_frobSq {m n : ℕ} (X : MatPi m n) : ‖X‖ ^ 2 ≤ frobSq X := by
  have hle : ‖X‖ ≤ Real.sqrt (frobSq X) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    rw [Real.norm_eq_abs]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    calc
      (X i j) ^ 2 ≤ ∑ j', (X i j') ^ 2 :=
          Finset.single_le_sum (fun j' _ => sq_nonneg (X i j')) (Finset.mem_univ j)
      _ ≤ frobSq X :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (X i' j'))
            (Finset.mem_univ i)
  calc
    ‖X‖ ^ 2 ≤ (Real.sqrt (frobSq X)) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg X) hle 2
    _ = frobSq X := Real.sq_sqrt (frobSq_nonneg X)

private lemma frobSq_le_card_mul_norm_sq {d : ℕ} (X : MatPi d d) :
    frobSq X ≤ (d : ℝ) ^ 2 * ‖X‖ ^ 2 := by
  dsimp [frobSq]
  calc
    ∑ i : Fin d, ∑ j : Fin d, (X i j) ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖X‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h := (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (X i j), sq_abs (X i j)]
    _ = (d : ℝ) ^ 2 * ‖X‖ ^ 2 := by
          simp [sq]
          ring

private lemma frobNorm_le_card_mul_norm {d : ℕ} (X : MatPi d d) :
    frobNorm X ≤ (d : ℝ) * ‖X‖ := by
  dsimp [frobNorm]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow]
  exact frobSq_le_card_mul_norm_sq X

private lemma piTrace_tr_mul_self {n d : ℕ} (X : MatPi n d) :
    piTrace (piMul (piTr X) X) = frobSq X := by
  dsimp [frobSq, piTrace, piMul, piTr]
  simp_rw [← sq]
  exact Finset.sum_comm

private lemma frobSq_tr {m n : ℕ} (X : MatPi m n) : frobSq (piTr X) = frobSq X := by
  dsimp [frobSq, piTr]
  exact Finset.sum_comm

private lemma frobSq_mul_le {l m n : ℕ} (X : MatPi l m) (Y : MatPi m n) :
    frobSq (piMul X Y) ≤ frobSq X * frobSq Y := by
  dsimp [frobSq, piMul]
  calc
    ∑ i : Fin l, ∑ k : Fin n, (∑ j : Fin m, X i j * Y j k) ^ 2
        ≤ ∑ i : Fin l, ∑ k : Fin n, (∑ j : Fin m, (X i j) ^ 2) * ∑ j : Fin m, (Y j k) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X i j) (fun j => Y j k)
    _ = (∑ i : Fin l, ∑ j : Fin m, (X i j) ^ 2) *
          ∑ k : Fin n, ∑ j : Fin m, (Y j k) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin l, ∑ j : Fin m, (X i j) ^ 2) *
          ∑ j : Fin m, ∑ k : Fin n, (Y j k) ^ 2 := by
          congr 1
          exact Finset.sum_comm

private lemma frobNorm_tr_mul_self_le {n d : ℕ} (X : MatPi n d) :
    frobNorm (piMul (piTr X) X) ≤ frobSq X := by
  dsimp [frobNorm]
  rw [Real.sqrt_le_iff]
  refine ⟨frobSq_nonneg X, ?_⟩
  calc
    frobSq (piMul (piTr X) X) ≤ frobSq (piTr X) * frobSq X := frobSq_mul_le (piTr X) X
    _ = (frobSq X) ^ 2 := by rw [frobSq_tr, sq]

private lemma abs_piTrace_mul_le {d : ℕ} (X Y : MatPi d d) :
    |piTrace (piMul X Y)| ≤ frobNorm X * frobNorm Y := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have htr : piTrace (piMul X Y) = ∑ p : Fin d × Fin d, X p.1 p.2 * Y p.2 p.1 := by
    dsimp [piTrace, piMul]
    rw [Fintype.sum_prod_type]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => X p.1 p.2) (fun p => Y p.2 p.1)
  have hX : ∑ p : Fin d × Fin d, (X p.1 p.2) ^ 2 = frobSq X := by
    rw [Fintype.sum_prod_type]; rfl
  have hY : ∑ p : Fin d × Fin d, (Y p.2 p.1) ^ 2 = frobSq Y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have hsq : (frobNorm X * frobNorm Y) ^ 2 = frobSq X * frobSq Y := by
    dsimp [frobNorm]
    rw [mul_pow, Real.sq_sqrt (frobSq_nonneg X), Real.sq_sqrt (frobSq_nonneg Y)]
  rw [← htr, hX, hY, ← hsq] at hcs
  exact hcs

private lemma continuousOn_piMul {l m n : ℕ}
    {f : ℝ → MatPi l m} {g : ℝ → MatPi m n} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => piMul (f t) (g t)) s := by
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  simp_rw [piMul]
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hfi : ContinuousOn (fun t => f t i k) s :=
    (continuous_apply k).continuousOn.comp
      ((continuous_apply i).continuousOn.comp hf (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hgj : ContinuousOn (fun t => g t k j) s :=
    (continuous_apply j).continuousOn.comp
      ((continuous_apply k).continuousOn.comp hg (mapsTo_univ _ _)) (mapsTo_univ _ _)
  exact hfi.mul hgj

private lemma hasDerivWithinAt_piTr {d : ℕ}
    {f : ℝ → MatPi d d} {f' : MatPi d d} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u => piTr (f u)) (piTr f') s t := by
  rw [hasDerivWithinAt_pi]
  intro j
  rw [hasDerivWithinAt_pi]
  intro i
  exact (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp h) i)) j

private lemma cle_comp_hasDerivWithinAt
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (e : E ≃L[ℝ] F) {f : ℝ → E} {f' : E} {g' : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : e f' = g') :
    HasDerivWithinAt (fun u => e (f u)) g' s t := by
  subst hg
  have h1 :
      (fun u => f u - f t - (ContinuousLinearMap.toSpanSingleton ℝ f') (u - t)) =o[ℝ; 𝓝[s] t]
        (fun u => u - t) :=
    hasFDerivWithinAt_iff_isLittleOTVS.mp hf
  have h2 :
      (fun u =>
        (e : E →L[ℝ] F) (f u - f t - (ContinuousLinearMap.toSpanSingleton ℝ f') (u - t)))
        =o[ℝ; 𝓝[s] t] (fun u => u - t) :=
    (e : E →L[ℝ] F).isBigOTVS_comp.trans_isLittleOTVS h1
  refine hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_isLittleOTVS ?_)
  refine h2.congr_left fun u => ?_
  simp only [ContinuousLinearEquiv.coe_coe, map_sub, map_smul,
    ContinuousLinearMap.toSpanSingleton_apply]

private lemma hasDerivWithinAt_piMul {d : ℕ}
    {f g : ℝ → MatPi d d} {f' g' : MatPi d d} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u => piMul (f u) (g u)) (piMul f' (g t) + piMul (f t) g') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  rw [hasDerivWithinAt_pi]
  intro j
  simp only [piMul, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun k _ => ?_
  exact ((hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hf) i)) k).mul
    ((hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hg) k)) j)

private noncomputable def picardIter {d : ℕ} (M : ℝ → MatPi d d) : ℕ → ℝ → MatPi d d
  | 0 => fun _ => piOne d
  | k + 1 => fun t => ∫ s in (0 : ℝ)..t, piMul (M s) (picardIter M k s)

private lemma picardIter_continuousOn_and_norm_le {d : ℕ}
    (M : ℝ → MatPi d d) (hM : ContinuousOn M (Icc 0 1))
    (B : ℝ) (hB0 : 0 ≤ B) (hMB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X : MatPi d d, ‖piMul (M t) X‖ ≤ B * ‖X‖) :
    ∀ k : ℕ, ContinuousOn (picardIter M k) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖picardIter M k t‖ ≤ ‖piOne d‖ * (B * t) ^ k / (k.factorial : ℝ)
  | 0 => by
      refine ⟨continuousOn_const, fun t _ => ?_⟩
      simp [picardIter]
  | k + 1 => by
      obtain ⟨ih_cont, ih_norm⟩ := picardIter_continuousOn_and_norm_le M hM B hB0 hMB k
      have hprod : ContinuousOn (fun s => piMul (M s) (picardIter M k s)) (Icc 0 1) :=
        continuousOn_piMul hM ih_cont
      have hprim :
          ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, piMul (M s) (picardIter M k s)) (uIcc 0 1) :=
        intervalIntegral.continuousOn_primitive_interval
          (hprod.integrableOn_Icc.mono_set (by rw [uIcc_of_le zero_le_one]))
      rw [uIcc_of_le zero_le_one] at hprim
      refine ⟨hprim, fun t ht => ?_⟩
      have hnorm_int : IntervalIntegrable
          (fun s => ‖piOne d‖ * B ^ (k + 1) / (k.factorial : ℝ) * s ^ k) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) 0 t
      have hle :
          ‖∫ s in (0 : ℝ)..t, piMul (M s) (picardIter M k s)‖ ≤
            ∫ s in (0 : ℝ)..t, ‖piOne d‖ * B ^ (k + 1) / (k.factorial : ℝ) * s ^ k := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_) hnorm_int
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
        calc
          ‖piMul (M s) (picardIter M k s)‖ ≤ B * ‖picardIter M k s‖ := hMB s hs' _
          _ ≤ B * (‖piOne d‖ * (B * s) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih_norm s hs') hB0
          _ = ‖piOne d‖ * B ^ (k + 1) / (k.factorial : ℝ) * s ^ k := by
              rw [mul_pow, pow_succ]
              ring
      calc
        ‖picardIter M (k + 1) t‖ ≤
            ∫ s in (0 : ℝ)..t, ‖piOne d‖ * B ^ (k + 1) / (k.factorial : ℝ) * s ^ k := hle
        _ = ‖piOne d‖ * B ^ (k + 1) / (k.factorial : ℝ) * (t ^ (k + 1) / ((k : ℝ) + 1)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
              sub_zero]
        _ = ‖piOne d‖ * (B * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, mul_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp

private lemma exists_fundamental_matrix_pi {d : ℕ}
    (M : ℝ → MatPi d d) (hM : ContinuousOn M (Icc 0 1)) :
    ∃ Φ : ℝ → MatPi d d,
      Φ 0 = piOne d ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (piMul (M t) (Φ t)) (Icc 0 1) t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hM.norm
  set B : ℝ := max ((d : ℝ) * ‖M t₀‖) 1
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
  have hMB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X : MatPi d d, ‖piMul (M t) X‖ ≤ B * ‖X‖ := by
    intro t ht X
    have hMt : ‖M t‖ ≤ ‖M t₀‖ := ht₀ ht
    calc
      ‖piMul (M t) X‖ ≤ (d : ℝ) * ‖M t‖ * ‖X‖ := piMul_norm_le (M t) X
      _ ≤ ((d : ℝ) * ‖M t₀‖) * ‖X‖ := by gcongr
      _ ≤ B * ‖X‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg X)
  have hpic := picardIter_continuousOn_and_norm_le M hM B hB0 hMB
  let u : ℕ → ℝ := fun k => ‖piOne d‖ * (B ^ k / (k.factorial : ℝ))
  have hu_sum : Summable u := (Real.summable_pow_div_factorial B).mul_left _
  have hbound : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖picardIter M k t‖ ≤ u k := by
    intro k t ht
    have htk : (B * t) ^ k ≤ B ^ k := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg hB0 k) (pow_le_one₀ ht.1 ht.2)
    have h1 : 0 ≤ ‖piOne d‖ := norm_nonneg _
    calc
      ‖picardIter M k t‖ ≤ ‖piOne d‖ * (B * t) ^ k / (k.factorial : ℝ) := (hpic k).2 t ht
      _ ≤ u k := by
          dsimp [u]
          rw [← mul_div_assoc]
          gcongr
  let Φ : ℝ → MatPi d d := fun t => ∑' k, picardIter M k t
  have hPhi_sum : ∀ t ∈ Icc (0 : ℝ) 1, Summable (fun k => picardIter M k t) := fun t ht =>
    Summable.of_norm_bounded hu_sum (fun k => hbound k t ht)
  have hPhi_cont : ContinuousOn Φ (Icc 0 1) :=
    continuousOn_tsum (fun k => (hpic k).1) hu_sum hbound
  have hPhi_zero : Φ 0 = piOne d := by
    dsimp [Φ]
    rw [tsum_eq_single 0]
    · rfl
    · intro k hk
      cases k with
      | zero => contradiction
      | succ k' => simp [picardIter]
  have hPhi_int_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φ t = piOne d + ∫ s in (0 : ℝ)..t, piMul (M s) (Φ s) := by
    intro t ht
    let S : ℕ → ℝ → MatPi d d := fun N s => ∑ k ∈ Finset.range N, picardIter M k s
    have hS_lim : Tendsto (fun N => S (N + 1) t) atTop (𝓝 (Φ t)) := by
      have htend := (hPhi_sum t ht).hasSum.tendsto_sum_nat
      exact htend.comp (tendsto_add_atTop_nat 1)
    have hS_int : ∀ N, S (N + 1) t = piOne d + ∫ s in (0 : ℝ)..t, piMul (M s) (S N s) := by
      intro N
      dsimp [S]
      rw [Finset.sum_range_succ']
      simp only [picardIter, add_comm (piOne d)]
      congr 1
      have hint : ∀ k ∈ Finset.range N,
          IntervalIntegrable (fun s => piMul (M s) (picardIter M k s)) volume 0 t := by
        intro k _
        exact ((continuousOn_piMul hM (hpic k).1).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_finsetSum hint]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ext i j
      simp [piMul, Finset.mul_sum]
      exact Finset.sum_comm
    have htail_lim : Tendsto (fun N => ∑' k, u (k + N)) atTop (𝓝 0) := by
      have htail : ∀ N, (∑' k, u (k + N)) = (∑' k, u k) - ∑ k ∈ Finset.range N, u k := fun N =>
        eq_sub_of_add_eq' (hu_sum.sum_add_tsum_nat_add N)
      simp_rw [htail]
      simpa using (tendsto_const_nhds (x := ∑' k, u k)).sub hu_sum.hasSum.tendsto_sum_nat
    have hrhs_lim :
        Tendsto (fun N => piOne d + ∫ s in (0 : ℝ)..t, piMul (M s) (S N s)) atTop
          (𝓝 (piOne d + ∫ s in (0 : ℝ)..t, piMul (M s) (Φ s))) := by
      refine tendsto_const_nhds.add ?_
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [sub_zero] using ((htail_lim.const_mul B).mul_const |t - 0|))
      intro N
      have hS_cont : ContinuousOn (S N) (Icc 0 1) :=
        continuousOn_finsetSum _ fun k _ => (hpic k).1
      have hI1 : IntervalIntegrable (fun s => piMul (M s) (S N s)) volume 0 t :=
        ((continuousOn_piMul hM hS_cont).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hI2 : IntervalIntegrable (fun s => piMul (M s) (Φ s)) volume 0 t :=
        ((continuousOn_piMul hM hPhi_cont).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_sub hI1 hI2]
      calc
        ‖∫ s in (0 : ℝ)..t, (piMul (M s) (S N s) - piMul (M s) (Φ s))‖
            ≤ (B * ∑' k, u (k + N)) * |t - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
              rw [uIoc_of_le ht.1] at hs
              have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
              have hdiff : S N s - Φ s = - ∑' k, picardIter M (k + N) s := by
                have hsplit := (hPhi_sum s hs').sum_add_tsum_nat_add N
                dsimp [S, Φ]
                rw [← hsplit]
                abel
              have hdiff_norm : ‖S N s - Φ s‖ ≤ ∑' k, u (k + N) := by
                rw [hdiff, norm_neg]
                have hsum_shift : Summable (fun k => ‖picardIter M (k + N) s‖) :=
                  Summable.of_norm_bounded ((summable_nat_add_iff N).2 hu_sum)
                    (fun k => by simpa using hbound (k + N) s hs')
                calc
                  ‖∑' k, picardIter M (k + N) s‖ ≤ ∑' k, ‖picardIter M (k + N) s‖ :=
                    norm_tsum_le_tsum_norm hsum_shift
                  _ ≤ ∑' k, u (k + N) :=
                    Summable.tsum_le_tsum (fun k => hbound (k + N) s hs') hsum_shift
                      ((summable_nat_add_iff N).2 hu_sum)
              calc
                ‖piMul (M s) (S N s) - piMul (M s) (Φ s)‖ = ‖piMul (M s) (S N s - Φ s)‖ := by
                    rw [← piMul_sub_right]
                _ ≤ B * ‖S N s - Φ s‖ := hMB s hs' _
                _ ≤ B * ∑' k, u (k + N) := mul_le_mul_of_nonneg_left hdiff_norm hB0
        _ = (B * ∑' k, u (k + N)) * |t| := by simp
    exact tendsto_nhds_unique hS_lim (hrhs_lim.congr (fun N => (hS_int N).symm))
  refine ⟨Φ, hPhi_zero, fun t ht => ?_⟩
  have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
  have hMF : ContinuousOn (fun s => piMul (M s) (Φ s)) (Icc 0 1) :=
    continuousOn_piMul hM hPhi_cont
  have hint_t : IntervalIntegrable (fun s => piMul (M s) (Φ s)) volume 0 t :=
    (hMF.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hderiv :
      HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, piMul (M s) (Φ s))
        (piMul (M t) (Φ t)) (Icc 0 1) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 1) (t := Icc 0 1) hint_t
      (hMF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hMF t ht)
  have hderiv1 := hderiv.const_add (piOne d)
  exact hderiv1.congr hPhi_int_eq (hPhi_int_eq t ht)

private lemma lyapunov_sol_of_fundamental_pi {d : ℕ}
    (M : ℝ → MatPi d d) (Φ : ℝ → MatPi d d) (hΦ0 : Φ 0 = piOne d)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (piMul (M t) (Φ t)) (Icc 0 1) t) :
    (fun t => piMul (Φ t) (piTr (Φ t))) 0 = piOne d ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u => piMul (Φ u) (piTr (Φ u)))
          (piMul (M t) (piMul (Φ t) (piTr (Φ t))) +
            piMul (piMul (Φ t) (piTr (Φ t))) (piTr (M t)))
          (Icc 0 1) t := by
  refine ⟨by simp [hΦ0, piTr_one, piMul_one_right], fun t ht => ?_⟩
  have h1 := hΦ t ht
  have h2 := hasDerivWithinAt_piTr h1
  convert hasDerivWithinAt_piMul h1 h2 using 1
  rw [piTr_mul, piMul_assoc, piMul_assoc]

private lemma lyapunov_eq_on_Icc_pi {d : ℕ}
    (M : ℝ → MatPi d d) (hM : ContinuousOn M (Icc 0 1))
    {S₁ S₂ : ℝ → MatPi d d}
    (h₁0 : S₁ 0 = piOne d)
    (h₁d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt S₁ (piMul (M t) (S₁ t) + piMul (S₁ t) (piTr (M t))) (Icc 0 1) t)
    (h₂0 : S₂ 0 = piOne d)
    (h₂d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt S₂ (piMul (M t) (S₂ t) + piMul (S₂ t) (piTr (M t))) (Icc 0 1) t) :
    EqOn S₁ S₂ (Icc 0 1) := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hM.norm
  let L : NNReal := ⟨2 * (d : ℝ) * ‖M t₀‖, by positivity⟩
  let v : ℝ → MatPi d d → MatPi d d :=
    fun t X => if t ∈ Icc (0 : ℝ) 1 then piMul (M t) X + piMul X (piTr (M t)) else 0
  have hv : ∀ t, LipschitzWith L (v t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun X Y => ?_
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [v, ht, ↓reduceIte, dist_eq_norm]
      have hsub : piMul (M t) X + piMul X (piTr (M t)) -
            (piMul (M t) Y + piMul Y (piTr (M t))) =
          piMul (M t) (X - Y) + piMul (X - Y) (piTr (M t)) := by
        rw [piMul_sub_right, piMul_sub_left]
        abel
      rw [hsub]
      have hMt : ‖M t‖ ≤ ‖M t₀‖ := ht₀ ht
      calc
        ‖piMul (M t) (X - Y) + piMul (X - Y) (piTr (M t))‖
            ≤ ‖piMul (M t) (X - Y)‖ + ‖piMul (X - Y) (piTr (M t))‖ := norm_add_le _ _
        _ ≤ (d : ℝ) * ‖M t‖ * ‖X - Y‖ + (d : ℝ) * ‖X - Y‖ * ‖piTr (M t)‖ :=
            add_le_add (piMul_norm_le _ _) (piMul_norm_le _ _)
        _ ≤ (d : ℝ) * ‖M t₀‖ * ‖X - Y‖ + (d : ℝ) * ‖X - Y‖ * ‖M t₀‖ := by
            rw [piTr_norm]
            gcongr
        _ = (L : ℝ) * ‖X - Y‖ := by
            change _ = (2 * (d : ℝ) * ‖M t₀‖) * ‖X - Y‖
            ring
    · simp only [v, if_neg ht, dist_self]
      positivity
  have hIcc_mem : ∀ t ∈ Ico (0 : ℝ) 1, Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := fun t ht =>
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun y hy => ⟨ht.1.trans hy.2, hy.1.le⟩⟩
  have h₁_cont : ContinuousOn S₁ (Icc 0 1) := fun t ht => (h₁d t ht).continuousWithinAt
  have h₂_cont : ContinuousOn S₂ (Icc 0 1) := fun t ht => (h₂d t ht).continuousWithinAt
  have h₁_r : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt S₁ (v t (S₁ t)) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    simp only [v, ht', ↓reduceIte]
    exact (h₁d t ht').mono_of_mem_nhdsWithin (hIcc_mem t ht)
  have h₂_r : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt S₂ (v t (S₂ t)) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    simp only [v, ht', ↓reduceIte]
    exact (h₂d t ht').mono_of_mem_nhdsWithin (hIcc_mem t ht)
  exact ODE_solution_unique hv h₁_cont h₁_r h₂_cont h₂_r (h₁0.trans h₂0.symm)

private lemma lyapunov_integral_lower_bound_pi {n d : ℕ}
    (aPi : ℝ → MatPi d n) (M_A : ℝ) (hMA_pos : 0 < M_A)
    (hA_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖aPi t‖ ≤ M_A)
    (kPi : MatPi n d) (sPi : ℝ → MatPi d d)
    (hs0 : sPi 0 = piOne d)
    (hsd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt sPi
        (piMul (piMul (aPi t) kPi) (sPi t) + piMul (sPi t) (piTr (piMul (aPi t) kPi)))
        (Icc 0 1) t)
    (Φ : ℝ → MatPi d d) (hΦ0 : Φ 0 = piOne d)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (piMul (piMul (aPi t) kPi) (Φ t)) (Icc 0 1) t)
    (hMcont : ContinuousOn (fun t => piMul (aPi t) kPi) (Icc 0 1)) :
    (1 / 2 : ℝ) *
        min 1 (1 / (4 * (2 * ((d : ℝ) * (n : ℝ) * M_A * ‖kPi‖) + 1) * ((d : ℝ) + 1))) *
        frobSq kPi ≤
      ∫ t in (0 : ℝ)..1, piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) := by
  have hPsi := lyapunov_sol_of_fundamental_pi (fun t => piMul (aPi t) kPi) Φ hΦ0 hΦ
  have heq : EqOn sPi (fun t => piMul (Φ t) (piTr (Φ t))) (Icc 0 1) :=
    lyapunov_eq_on_Icc_pi (fun t => piMul (aPi t) kPi) hMcont hs0 hsd hPsi.1 hPsi.2
  have htr_nonneg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) := by
    intro t ht
    rw [heq ht]
    have hcyc : piTrace (piMul (piMul (piTr kPi) kPi) (piMul (Φ t) (piTr (Φ t)))) =
        piTrace (piMul (piTr (piMul kPi (Φ t))) (piMul kPi (Φ t))) := by
      rw [← piMul_assoc (piMul (piTr kPi) kPi) (Φ t) (piTr (Φ t)), piTrace_mul_cycle,
        ← piMul_assoc (piTr (Φ t)) (piTr kPi) kPi,
        piMul_assoc (piMul (piTr (Φ t)) (piTr kPi)) kPi (Φ t), ← piTr_mul]
    rw [hcyc, piTrace_tr_mul_self]
    exact frobSq_nonneg _
  set B : ℝ := (d : ℝ) * (n : ℝ) * M_A * ‖kPi‖
  have hB_nonneg : 0 ≤ B := by positivity
  have hsCont : ContinuousOn sPi (Icc 0 1) := fun t ht => (hsd t ht).continuousWithinAt
  have hIcc_mem : ∀ t ∈ Ico (0 : ℝ) 1, Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := fun t ht =>
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun y hy => ⟨ht.1.trans hy.2, hy.1.le⟩⟩
  have hgron : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖sPi t - piOne d‖ ≤ gronwallBound 0 (2 * B + 1) (2 * B) t := by
    have hf_cont : ContinuousOn (fun t => sPi t - piOne d) (Icc 0 1) :=
      hsCont.sub continuousOn_const
    have hf_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun t => sPi t - piOne d)
          (piMul (piMul (aPi t) kPi) (sPi t) + piMul (sPi t) (piTr (piMul (aPi t) kPi)))
          (Ici t) t := by
      intro t ht
      exact ((hsd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (hIcc_mem t ht)).sub_const (piOne d)
    have hf0 : ‖sPi 0 - piOne d‖ ≤ 0 := by simp [hs0]
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖piMul (piMul (aPi t) kPi) (sPi t) + piMul (sPi t) (piTr (piMul (aPi t) kPi))‖ ≤
          (2 * B + 1) * ‖sPi t - piOne d‖ + 2 * B := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      have hMt : ‖piMul (aPi t) kPi‖ ≤ (n : ℝ) * M_A * ‖kPi‖ :=
        (piMul_norm_le _ _).trans (by
          have := hA_bound t ht'
          gcongr)
      have hSig : ‖sPi t‖ ≤ ‖sPi t - piOne d‖ + 1 := by
        calc
          ‖sPi t‖ = ‖(sPi t - piOne d) + piOne d‖ := by rw [sub_add_cancel]
          _ ≤ ‖sPi t - piOne d‖ + ‖piOne d‖ := norm_add_le _ _
          _ ≤ ‖sPi t - piOne d‖ + 1 := by linarith [pi_norm_one_le d]
      have hdn : (d : ℝ) * ‖piMul (aPi t) kPi‖ ≤ B := by
        calc
          (d : ℝ) * ‖piMul (aPi t) kPi‖ ≤ (d : ℝ) * ((n : ℝ) * M_A * ‖kPi‖) := by gcongr
          _ = B := by dsimp [B]; ring
      calc
        ‖piMul (piMul (aPi t) kPi) (sPi t) + piMul (sPi t) (piTr (piMul (aPi t) kPi))‖
            ≤ ‖piMul (piMul (aPi t) kPi) (sPi t)‖ +
                ‖piMul (sPi t) (piTr (piMul (aPi t) kPi))‖ := norm_add_le _ _
        _ ≤ (d : ℝ) * ‖piMul (aPi t) kPi‖ * ‖sPi t‖ +
                (d : ℝ) * ‖sPi t‖ * ‖piTr (piMul (aPi t) kPi)‖ :=
            add_le_add (piMul_norm_le _ _) (piMul_norm_le _ _)
        _ = ((d : ℝ) * ‖piMul (aPi t) kPi‖) * ‖sPi t‖ +
                ‖sPi t‖ * ((d : ℝ) * ‖piMul (aPi t) kPi‖) := by
            rw [piTr_norm]
            ring
        _ ≤ B * ‖sPi t‖ + ‖sPi t‖ * B :=
            add_le_add (mul_le_mul_of_nonneg_right hdn (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hdn (norm_nonneg _))
        _ = 2 * B * ‖sPi t‖ := by ring
        _ ≤ 2 * B * (‖sPi t - piOne d‖ + 1) := mul_le_mul_of_nonneg_left hSig (by positivity)
        _ ≤ (2 * B + 1) * ‖sPi t - piOne d‖ + 2 * B := by
            have : 0 ≤ ‖sPi t - piOne d‖ := norm_nonneg _
            linarith
    intro t ht
    simpa only [sub_zero] using
      norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hbound t ht
  let δ : ℝ := min 1 (1 / (4 * (2 * B + 1) * ((d : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (4 * (2 * B + 1) * ((d : ℝ) + 1)) := min_le_right _ _
  have hsmall : ∀ t ∈ Icc (0 : ℝ) δ, frobNorm (sPi t - piOne d) ≤ 1 / 2 := by
    intro t ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ_le1⟩
    have hK0 : (2 * B + 1) ≠ 0 := by positivity
    have hu_le : (2 * B + 1) * t ≤ 1 / (4 * ((d : ℝ) + 1)) := by
      calc
        (2 * B + 1) * t ≤ (2 * B + 1) * δ :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ ≤ (2 * B + 1) * (1 / (4 * (2 * B + 1) * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le_inv (by positivity)
        _ = 1 / (4 * ((d : ℝ) + 1)) := by field_simp [hK0]
    have hu_le1 : |(2 * B + 1) * t| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
      exact hu_le.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity))
    have hexp : Real.exp ((2 * B + 1) * t) - 1 ≤ 2 * ((2 * B + 1) * t) := by
      calc
        Real.exp ((2 * B + 1) * t) - 1 ≤ |Real.exp ((2 * B + 1) * t) - 1| := le_abs_self _
        _ ≤ 2 * |(2 * B + 1) * t| := Real.abs_exp_sub_one_le hu_le1
        _ = 2 * ((2 * B + 1) * t) := by rw [abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
    have hcoeff : 2 * B / (2 * B + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hexp_nn : 0 ≤ Real.exp ((2 * B + 1) * t) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ 2 * B + 1) ht.1)]
    have hnorm_elem : ‖sPi t - piOne d‖ ≤ 1 / (2 * ((d : ℝ) + 1)) := by
      calc
        ‖sPi t - piOne d‖ ≤ gronwallBound 0 (2 * B + 1) (2 * B) t := hgron t ht1
        _ = 2 * B / (2 * B + 1) * (Real.exp ((2 * B + 1) * t) - 1) := by
            rw [gronwallBound_of_K_ne_0 hK0]
            simp
        _ ≤ 1 * (2 * ((2 * B + 1) * t)) := mul_le_mul hcoeff hexp hexp_nn zero_le_one
        _ ≤ 2 * (1 / (4 * ((d : ℝ) + 1))) := by linarith
        _ = 1 / (2 * ((d : ℝ) + 1)) := by
            field_simp
            ring
    calc
      frobNorm (sPi t - piOne d) ≤ (d : ℝ) * ‖sPi t - piOne d‖ := frobNorm_le_card_mul_norm _
      _ ≤ (d : ℝ) * (1 / (2 * ((d : ℝ) + 1))) := by gcongr
      _ ≤ 1 / 2 := by
          rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
  have htr_low : ∀ t ∈ Icc (0 : ℝ) δ,
      (1 / 2 : ℝ) * frobSq kPi ≤ piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) := by
    intro t ht
    have hmat : piMul (piMul (piTr kPi) kPi) (sPi t) =
        piMul (piTr kPi) kPi + piMul (piMul (piTr kPi) kPi) (sPi t - piOne d) := by
      rw [piMul_sub_right, piMul_one_right, add_sub_cancel]
    have hsplit : piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) =
        piTrace (piMul (piTr kPi) kPi) +
          piTrace (piMul (piMul (piTr kPi) kPi) (sPi t - piOne d)) := by
      rw [hmat, piTrace_add]
    have herr : |piTrace (piMul (piMul (piTr kPi) kPi) (sPi t - piOne d))| ≤
        (1 / 2 : ℝ) * frobSq kPi := by
      calc
        |piTrace (piMul (piMul (piTr kPi) kPi) (sPi t - piOne d))|
            ≤ frobNorm (piMul (piTr kPi) kPi) * frobNorm (sPi t - piOne d) :=
              abs_piTrace_mul_le _ _
        _ ≤ frobSq kPi * (1 / 2) :=
              mul_le_mul (frobNorm_tr_mul_self_le kPi) (hsmall t ht) (Real.sqrt_nonneg _)
                (frobSq_nonneg kPi)
        _ = (1 / 2 : ℝ) * frobSq kPi := by ring
    rw [hsplit, piTrace_tr_mul_self]
    linarith [(abs_le.mp herr).1]
  have hcont_tr : ContinuousOn (fun t => piTrace (piMul (piMul (piTr kPi) kPi) (sPi t))) (Icc 0 1) := by
    have hmul_cont : ContinuousOn (fun t => piMul (piMul (piTr kPi) kPi) (sPi t)) (Icc 0 1) :=
      continuousOn_piMul continuousOn_const hsCont
    simp_rw [piTrace]
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).continuousOn.comp
      ((continuous_apply i).continuousOn.comp hmul_cont (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hint0d : IntervalIntegrable
      (fun t => piTrace (piMul (piMul (piTr kPi) kPi) (sPi t))) volume 0 δ :=
    (hcont_tr.mono (Icc_subset_Icc_right hδ_le1)).intervalIntegrable_of_Icc hδ_pos.le
  have hintd1 : IntervalIntegrable
      (fun t => piTrace (piMul (piMul (piTr kPi) kPi) (sPi t))) volume δ 1 :=
    (hcont_tr.mono (Icc_subset_Icc_left hδ_pos.le)).intervalIntegrable_of_Icc hδ_le1
  have hint_low : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ) * frobSq kPi) volume 0 δ :=
    intervalIntegrable_const
  have hlow1 : (1 / 2 : ℝ) * δ * frobSq kPi ≤
      ∫ t in (0 : ℝ)..δ, piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) := by
    calc
      (1 / 2 : ℝ) * δ * frobSq kPi = ∫ _ in (0 : ℝ)..δ, ((1 / 2 : ℝ) * frobSq kPi) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ ∫ t in (0 : ℝ)..δ, piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) :=
          intervalIntegral.integral_mono_on hδ_pos.le hint_low hint0d htr_low
  have hlow2 : 0 ≤ ∫ t in δ..1, piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) := by
    calc
      (0 : ℝ) = ∫ _ in δ..(1 : ℝ), (0 : ℝ) := by simp
      _ ≤ ∫ t in δ..1, piTrace (piMul (piMul (piTr kPi) kPi) (sPi t)) :=
          intervalIntegral.integral_mono_on hδ_le1 intervalIntegrable_const hintd1
            fun t ht => htr_nonneg t ⟨hδ_pos.le.trans ht.1, ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0d hintd1]
  linarith

theorem main_proof :
    ∀ (n d : ℕ) (A : ℝ → Matrix (Fin d) (Fin n) ℝ),
      ContinuousOn A (Set.Icc 0 1) →
      (∀ K : Matrix (Fin n) (Fin d) ℝ, ∃ Sigma, OMA.S_mo_407736.SolvesLyapunov A K Sigma) ∧
      (∀ Sigma : Matrix (Fin n) (Fin d) ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ,
        (∀ K, OMA.S_mo_407736.SolvesLyapunov A K (Sigma K)) →
        Filter.Tendsto
          (fun K => ∫ t in (0 : ℝ)..1, Matrix.trace (Kᵀ * K * Sigma K t))
          (Filter.cocompact (Matrix (Fin n) (Fin d) ℝ)) Filter.atTop) := by
  intro n d A hA
  let aPi : ℝ → MatPi d n := fun t => (toMatCLE d n).symm (A t)
  have haPi : ContinuousOn aPi (Icc 0 1) :=
    (toMatCLE d n).symm.continuous.comp_continuousOn hA
  have hMcont : ∀ kPi : MatPi n d, ContinuousOn (fun t => piMul (aPi t) kPi) (Icc 0 1) :=
    fun kPi => continuousOn_piMul haPi continuousOn_const
  have hex : ∀ kPi : MatPi n d,
      ∃ Φ : ℝ → MatPi d d,
        Φ 0 = piOne d ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (piMul (piMul (aPi t) kPi) (Φ t)) (Icc 0 1) t :=
    fun kPi => exists_fundamental_matrix_pi (fun t => piMul (aPi t) kPi) (hMcont kPi)
  refine ⟨fun K => ?_, fun Sigma hSigma => ?_⟩
  · let kPi := (toMatCLE n d).symm K
    obtain ⟨Φ, hΦ0, hΦ⟩ := hex kPi
    have hPsi := lyapunov_sol_of_fundamental_pi (fun t => piMul (aPi t) kPi) Φ hΦ0 hΦ
    refine ⟨fun t => (toMatCLE d d) (piMul (Φ t) (piTr (Φ t))), ?_, fun t ht => ?_⟩
    · have h0 : piMul (Φ 0) (piTr (Φ 0)) = piOne d := hPsi.1
      dsimp
      rw [h0, toMatCLE_one]
    · refine cle_comp_hasDerivWithinAt (toMatCLE d d) (hPsi.2 t ht) ?_
      apply (toMatCLE d d).symm.injective
      simp only [ContinuousLinearEquiv.symm_apply_apply, map_add, toMatCLE_symm_mul,
        toMatCLE_symm_transpose]
      rfl
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) haPi.norm
    set M_A : ℝ := max ‖aPi t₀‖ 1
    have hMA_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hA_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖aPi t‖ ≤ M_A := fun t ht =>
      le_trans (ht₀ ht) (le_max_left _ _)
    have hlower : ∀ kPi : MatPi n d,
        (1 / 2 : ℝ) *
            min 1 (1 / (4 * (2 * ((d : ℝ) * (n : ℝ) * M_A * ‖kPi‖) + 1) * ((d : ℝ) + 1))) *
            frobSq kPi ≤
          ∫ t in (0 : ℝ)..1,
            Matrix.trace (((toMatCLE n d) kPi)ᵀ * (toMatCLE n d) kPi *
              Sigma ((toMatCLE n d) kPi) t) := by
      intro kPi
      let K : Matrix (Fin n) (Fin d) ℝ := (toMatCLE n d) kPi
      let sPi : ℝ → MatPi d d := fun t => (toMatCLE d d).symm (Sigma K t)
      have hs0 : sPi 0 = piOne d := by
        dsimp [sPi]
        rw [(hSigma K).1, toMatCLE_symm_one]
      have hsd : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt sPi
            (piMul (piMul (aPi t) kPi) (sPi t) + piMul (sPi t) (piTr (piMul (aPi t) kPi)))
            (Icc 0 1) t := by
        intro t ht
        refine cle_comp_hasDerivWithinAt (toMatCLE d d).symm ((hSigma K).2 t ht) ?_
        simp only [map_add, toMatCLE_symm_mul, toMatCLE_symm_transpose]
        dsimp [K, sPi, aPi]
        rw [ContinuousLinearEquiv.symm_apply_apply]
      obtain ⟨Φ, hΦ0, hΦ⟩ := hex kPi
      have hint_eq :
          (∫ t in (0 : ℝ)..1, piTrace (piMul (piMul (piTr kPi) kPi) (sPi t))) =
            ∫ t in (0 : ℝ)..1, Matrix.trace (Kᵀ * K * Sigma K t) :=
        intervalIntegral.integral_congr fun t _ => (trace_eq_piTrace kPi (Sigma K t)).symm
      rw [← hint_eq]
      exact lyapunov_integral_lower_bound_pi aPi M_A hMA_pos hA_bound kPi sPi hs0 hsd Φ hΦ0 hΦ
        (hMcont kPi)
    have hcoc : Tendsto (fun K : Matrix (Fin n) (Fin d) ℝ => (toMatCLE n d).symm K)
        (cocompact (Matrix (Fin n) (Fin d) ℝ)) (cocompact (MatPi n d)) :=
      (toMatCLE n d).symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    have hnorm_coc : Tendsto (fun K : Matrix (Fin n) (Fin d) ℝ => ‖(toMatCLE n d).symm K‖)
        (cocompact (Matrix (Fin n) (Fin d) ℝ)) atTop :=
      tendsto_norm_cocompact_atTop.comp hcoc
    refine tendsto_atTop.mpr fun R => ?_
    set M_dn : ℝ := (d : ℝ) * (n : ℝ) * M_A
    set R₀ : ℝ := max 1 (max (2 * |R| + 1) (8 * (2 * M_dn + 1) * ((d : ℝ) + 1) * (|R| + 1)))
    filter_upwards [hnorm_coc.eventually_ge_atTop R₀] with K hK
    let kPi : MatPi n d := (toMatCLE n d).symm K
    have hK1 : 1 ≤ ‖kPi‖ := le_trans (le_max_left _ _) hK
    have hK2 : 2 * |R| + 1 ≤ ‖kPi‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK3 : 8 * (2 * M_dn + 1) * ((d : ℝ) + 1) * (|R| + 1) ≤ ‖kPi‖ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    have hfrob : ‖kPi‖ ^ 2 ≤ frobSq kPi := elem_norm_sq_le_frobSq kPi
    have h1 : R ≤ (1 / 2 : ℝ) * 1 * frobSq kPi := by
      have hsq : ‖kPi‖ ≤ ‖kPi‖ ^ 2 := by nlinarith
      linarith [le_abs_self R]
    have h2 : R ≤ (1 / 2 : ℝ) * (1 / (4 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1))) * frobSq kPi := by
      have hden_pos : 0 < 8 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1) := by positivity
      have hden_le : 8 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1) ≤
          8 * (2 * M_dn + 1) * ((d : ℝ) + 1) * ‖kPi‖ := by
        have hlin : 2 * (M_dn * ‖kPi‖) + 1 ≤ (2 * M_dn + 1) * ‖kPi‖ := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hnum : R * (8 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1)) ≤ frobSq kPi := by
        calc
          R * (8 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1))
              ≤ (|R| + 1) * (8 * (2 * M_dn + 1) * ((d : ℝ) + 1) * ‖kPi‖) := by
                have hRle : R ≤ |R| + 1 := by linarith [le_abs_self R]
                have hRpos : 0 ≤ |R| + 1 := by positivity
                exact mul_le_mul hRle hden_le (by positivity) hRpos
          _ = (8 * (2 * M_dn + 1) * ((d : ℝ) + 1) * (|R| + 1)) * ‖kPi‖ := by ring
          _ ≤ ‖kPi‖ * ‖kPi‖ := mul_le_mul_of_nonneg_right hK3 (norm_nonneg kPi)
          _ = ‖kPi‖ ^ 2 := (sq ‖kPi‖).symm
          _ ≤ frobSq kPi := hfrob
      have hdiv_eq :
          (1 / 2 : ℝ) * (1 / (4 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1))) * frobSq kPi =
            frobSq kPi / (8 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiv_eq]
      exact (le_div_iff₀ hden_pos).mpr hnum
    have hmin : R ≤ (1 / 2 : ℝ) * min 1 (1 / (4 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1))) * frobSq kPi := by
      rcases le_total 1 (1 / (4 * (2 * (M_dn * ‖kPi‖) + 1) * ((d : ℝ) + 1))) with hm | hm
      · rwa [min_eq_left hm]
      · rwa [min_eq_right hm]
    have hlower' := hlower kPi
    have hmeq : (d : ℝ) * (n : ℝ) * M_A * ‖kPi‖ = M_dn * ‖kPi‖ := rfl
    rw [hmeq, ContinuousLinearEquiv.apply_symm_apply] at hlower'
    exact hmin.trans hlower'

end OMA.P_mo_407736

theorem OMA.solution : type_of% @OMA.S_mo_407736.main :=
  OMA.P_mo_407736.main_proof
