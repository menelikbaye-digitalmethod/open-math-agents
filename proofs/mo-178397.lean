import OMAStatements.S_mo_178397
/- References:
314159., connections and curvature, MathOverflow, 2014, https://mathoverflow.net/questions/178397
antigravity, Euclidean plane constructions in the staged statement, 2026, https://github.com/lefttosolve2/open-math-agents/pull/158831
Schwarz theorem on symmetry of second derivatives, Mathlib, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/FDeriv/Symmetric.html
-/

open OMA.S_mo_178397

namespace OMAMo178397

noncomputable section

abbrev Bilinear := E →L[ℝ] E →L[ℝ] E

lemma smoothFDeriv (Y : VF) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ Y.1) :=
  Y.2.fderiv_right (by simp)

def cov (A : Bilinear) (X Y : VF) : VF :=
  ⟨fun p => fderiv ℝ Y.1 p (X.1 p) + A (X.1 p) (Y.1 p),
    ((smoothFDeriv Y).clm_apply X.2).add ((A.contDiff.comp X.2).clm_apply Y.2)⟩

lemma cov_apply (A : Bilinear) (X Y : VF) (p : E) :
    (cov A X Y).1 p = fderiv ℝ Y.1 p (X.1 p) + A (X.1 p) (Y.1 p) := rfl

lemma differentiableVF (X : VF) (p : E) : DifferentiableAt ℝ X.1 p :=
  X.2.differentiable (by simp) p

def conn (A : Bilinear) : AffineConnection where
  cov := cov A
  add_left := by
    intro X₁ X₂ Y
    apply Subtype.ext
    funext p
    change _ = (cov A X₁ Y).1 p + (cov A X₂ Y).1 p
    rw [cov_apply, cov_apply, cov_apply]
    change fderiv ℝ Y.1 p (X₁.1 p + X₂.1 p) + A (X₁.1 p + X₂.1 p) (Y.1 p) = _
    simp only [map_add, add_apply]
    abel
  fSmul_left := by
    intro f X Y
    apply Subtype.ext
    funext p
    simp only [cov_apply, fSmul, map_smul, smul_apply, smul_add]
  add_right := by
    intro X Y₁ Y₂
    apply Subtype.ext
    funext p
    change _ = (cov A X Y₁).1 p + (cov A X Y₂).1 p
    rw [cov_apply, cov_apply, cov_apply]
    change fderiv ℝ (Y₁.1 + Y₂.1) p (X.1 p) + A (X.1 p) (Y₁.1 p + Y₂.1 p) = _
    rw [fderiv_add (differentiableVF Y₁ p) (differentiableVF Y₂ p)]
    simp only [add_apply, map_add]
    abel
  smul_right := by
    intro c X Y
    apply Subtype.ext
    funext p
    change _ = c • (cov A X Y).1 p
    rw [cov_apply, cov_apply]
    change fderiv ℝ (c • Y.1) p (X.1 p) + A (X.1 p) (c • Y.1 p) = _
    rw [fderiv_const_smul (differentiableVF Y p) c]
    simp only [smul_apply, map_smul, smul_add]
  leibniz := by
    intro f X Y p
    rw [cov_apply]
    change fderiv ℝ (f.1 • Y.1) p (X.1 p) + A (X.1 p) (f.1 p • Y.1 p) = _
    rw [fderiv_smul (f.2.differentiable (by simp) p) (differentiableVF Y p)]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_smul]
    change _ = fderiv ℝ f.1 p (X.1 p) • Y.1 p +
      f.1 p • (fderiv ℝ Y.1 p (X.1 p) + A (X.1 p) (Y.1 p))
    rw [smul_add]
    abel

lemma metric (A : Bilinear)
    (h : ∀ x y z, inner ℝ (A x y) z + inner ℝ y (A x z) = 0) :
    IsMetricCompatible (conn A) := by
  intro X Y Z p
  change _ = inner ℝ ((cov A X Y).1 p) (Z.1 p) + inner ℝ (Y.1 p) ((cov A X Z).1 p)
  rw [cov_apply, cov_apply,
    ((differentiableVF Y p).hasFDerivAt.inner ℝ (differentiableVF Z p).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    inner_add_left, inner_add_right]
  linarith only [h (X.1 p) (Y.1 p) (Z.1 p)]

lemma torsionFree (A : Bilinear) (h : ∀ x y, A x y = A y x) :
    IsTorsionFree (conn A) := by
  intro X Y
  apply Subtype.ext
  funext p
  change (cov A X Y).1 p - (cov A Y X).1 p = _
  rw [cov_apply, cov_apply, h (X.1 p) (Y.1 p)]
  change _ = fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p)
  abel


lemma diffCov (A : Bilinear) (Y Z : VF) (p v : E) :
    fderiv ℝ (cov A Y Z).1 p v =
      (fderiv ℝ (fderiv ℝ Z.1) p v) (Y.1 p) +
      fderiv ℝ Z.1 p (fderiv ℝ Y.1 p v) +
      A (fderiv ℝ Y.1 p v) (Z.1 p) + A (Y.1 p) (fderiv ℝ Z.1 p v) := by
  have hY := (differentiableVF Y p).hasFDerivAt
  have hZ := (differentiableVF Z p).hasFDerivAt
  have hD := ((smoothFDeriv Z).differentiable (by simp) p).hasFDerivAt
  have hA := A.hasFDerivAt.comp p hY
  have h := ((hD.clm_apply hY).add (hA.clm_apply hZ)).fderiv
  change fderiv ℝ (cov A Y Z).1 p = _ at h
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply]
  abel

-- The first derivative terms cancel against the Lie bracket, leaving just the commutator.
lemma flat (A : Bilinear) (comm : ∀ x y z, A x (A y z) = A y (A x z))
    (X Y Z : VF) : (conn A).cov X ((conn A).cov Y Z) -
      (conn A).cov Y ((conn A).cov X Z) - (conn A).cov (lieBracket X Y) Z = 0 := by
  apply Subtype.ext
  funext p
  change (cov A X (cov A Y Z)).1 p - (cov A Y (cov A X Z)).1 p -
    (cov A (lieBracket X Y) Z).1 p = (0 : E)
  have hessian : IsSymmSndFDerivAt ℝ Z.1 p :=
    Z.2.contDiffAt.isSymmSndFDerivAt (by
      simp
      exact WithTop.coe_le_coe.2 le_top)
  have bracket : (lieBracket X Y).1 p =
      fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p) := rfl
  simp only [cov_apply, diffCov, bracket, map_add, map_sub, sub_apply]
  rw [hessian (X.1 p) (Y.1 p), comm (X.1 p) (Y.1 p) (Z.1 p)]
  abel

def rankOne (a : E →L[ℝ] ℝ) (J : E →L[ℝ] E) : Bilinear :=
  a.smulRight J

lemma rankOne_apply (a : E →L[ℝ] ℝ) (J : E →L[ℝ] E) (x y : E) :
    rankOne a J x y = a x • J y := rfl

lemma same (a : E →L[ℝ] ℝ) (J : E →L[ℝ] E) :
    SameCurvature (conn 0) (conn (rankOne a J)) := by
  intro X Y Z
  rw [flat 0 (by simp), flat (rankOne a J)]
  intro x y z
  simp only [rankOne_apply, map_smul, smul_smul, mul_comm (a x) (a y)]

def basisVec (i : Fin 2) : E := EuclideanSpace.single i 1

def coord (i : Fin 2) : E →L[ℝ] ℝ := innerSL ℝ (basisVec i)

lemma coord_basis (i j : Fin 2) :
    coord i (basisVec j) = if i = j then 1 else 0 := by
  change inner ℝ (basisVec i) (basisVec j) = _
  simp [basisVec, EuclideanSpace.inner_single_left]

lemma basis_ne_zero (i : Fin 2) : basisVec i ≠ 0 := by
  intro h
  simpa [h] using coord_basis i i

def rotate : E →L[ℝ] E :=
  (coord 0).smulRight (basisVec 1) - (coord 1).smulRight (basisVec 0)

def project : E →L[ℝ] E := (coord 0).smulRight (basisVec 0)

lemma skew (x y z : E) :
    inner ℝ (rankOne (coord 0) rotate x y) z +
      inner ℝ y (rankOne (coord 0) rotate x z) = 0 := by
  simp only [rankOne_apply, rotate, sub_apply, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm (basisVec 1) y, real_inner_comm (basisVec 0) y]
  change coord 0 x * (coord 0 y * coord 1 z - coord 1 y * coord 0 z) +
    coord 0 x * (coord 0 z * coord 1 y - coord 1 z * coord 0 y) = 0
  ring

lemma symmetric (x y : E) :
    rankOne (coord 0) project x y = rankOne (coord 0) project y x := by
  simp only [rankOne_apply, project, ContinuousLinearMap.smulRight_apply, smul_smul,
    mul_comm (coord 0 x) (coord 0 y)]

lemma diffConn (A : Bilinear) (x y : E) (h : A x y ≠ 0) : conn 0 ≠ conn A := by
  intro heq
  let X : VF := ⟨fun _ => x, contDiff_const⟩
  let Y : VF := ⟨fun _ => y, contDiff_const⟩
  have he := congrArg (fun c : AffineConnection => (c.cov X Y).1 (0 : E)) heq
  change (cov 0 X Y).1 0 = (cov A X Y).1 0 at he
  apply h
  simpa [cov_apply, X, Y] using he.symm

lemma rotate_witness :
    rankOne (coord 0) rotate (basisVec 0) (basisVec 0) ≠ 0 := by
  simpa [rankOne_apply, rotate, coord_basis] using basis_ne_zero 1

lemma project_witness :
    rankOne (coord 0) project (basisVec 0) (basisVec 0) ≠ 0 := by
  simpa [rankOne_apply, project, coord_basis] using basis_ne_zero 0

end
end OMAMo178397

open OMAMo178397

theorem OMA.solution : type_of% @OMA.S_mo_178397.main := by
  have hm : IsMetricCompatible (conn 0) := metric 0 (by simp)
  have ht : IsTorsionFree (conn 0) := torsionFree 0 (by simp)
  exact ⟨⟨conn 0, conn (rankOne (coord 0) rotate), hm, ht, metric _ skew,
      diffConn _ _ _ rotate_witness, same _ _⟩,
    ⟨conn 0, conn (rankOne (coord 0) project), hm, ht, torsionFree _ symmetric,
      diffConn _ _ _ project_witness, same _ _⟩⟩
