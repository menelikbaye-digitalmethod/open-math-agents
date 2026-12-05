import OMAStatements.S_mo_288915

/-! Let A be the square-zero extension of B by B × B and let A act on B by projection.
A functional on this cyclic quotient is determined by its value at 1, which can be
any element of the square-zero ideal. The same computation on the right identifies
the bidual with four copies of B and evaluation with the scalar diagonal.
For B the endomorphism ring of the group of integer sequences, splitting a sequence
into even and odd coordinates gives a left module isomorphism from B to B × B. -/

namespace OMA.Helpers_mo_288915

open OMA.S_mo_288915 TrivSqZeroExt MulOpposite

universe u

variable (B : Type u) [Ring B]

abbrev Extension := TrivSqZeroExt B (B × B)

def projection : Extension B →+* B where
  toFun := fst
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

local instance leftModule : Module (Extension B) B := Module.compHom B (projection B)
local instance rightModule : Module (Extension B)ᵐᵒᵖ B := Module.compHom B (projection B).op

local instance : Module (Extension B)ᵐᵒᵖ (Extension B) := Semiring.toOppositeModule
local instance : Module (Extension B) (Extension B) := Semiring.toModule

local instance finiteQuotient : Module.Finite (Extension B) B :=
  Module.Finite.of_surjective (Module.compHom.toLinearMap (projection B))
    (fun b => ⟨inl b, rfl⟩)

variable {B}

private lemma mul_inr (a : Extension B) (p : B × B) :
    a * inr p = inr (a.fst * p.1, a.fst * p.2) := by
  apply TrivSqZeroExt.ext
  · simp
  · simp [snd_mul]; rfl

private lemma inr_mul (p : B × B) (a : Extension B) :
    inr p * a = inr (p.1 * a.fst, p.2 * a.fst) := by
  apply TrivSqZeroExt.ext
  · simp
  · simp [snd_mul]; rfl

private lemma dual_fst (f : B →ₗ[Extension B] Extension B) (b : B) : (f b).fst = 0 := by
  let t : Extension B := inr (1, 0)
  have h := f.map_smul t b
  change f (0 * b) = t * f b at h
  rw [zero_mul, map_zero, inr_mul] at h
  simpa using (congrArg (fun x : Extension B => x.snd.1) h).symm

private lemma rightDual_fst (f : B →ₗ[(Extension B)ᵐᵒᵖ] Extension B) (b : B) :
    (f b).fst = 0 := by
  let t : Extension B := inr (1, 0)
  have h := f.map_smul (op t) b
  change f (b * 0) = f b * t at h
  rw [mul_zero, map_zero, mul_inr] at h
  simpa using (congrArg (fun x : Extension B => x.snd.1) h).symm

private lemma inr_dual (f : B →ₗ[Extension B] Extension B) (b : B) :
    inr (f b).snd = f b :=
  TrivSqZeroExt.ext (dual_fst f b).symm rfl

private lemma inr_rightDual (f : B →ₗ[(Extension B)ᵐᵒᵖ] Extension B) (b : B) :
    inr (f b).snd = f b :=
  TrivSqZeroExt.ext (rightDual_fst f b).symm rfl

private def leftForm (p : B × B) : B →ₗ[Extension B] Extension B where
  toFun b := inr (b * p.1, b * p.2)
  map_add' b c := by simp [add_mul, ← inr_add]
  map_smul' a b := by
    change inr ((a.fst * b) * _, (a.fst * b) * _) = a * inr _
    rw [mul_inr]; simp [mul_assoc]

private def rightForm (p : B × B) : B →ₗ[(Extension B)ᵐᵒᵖ] Extension B where
  toFun b := inr (p.1 * b, p.2 * b)
  map_add' b c := by simp [mul_add, ← inr_add]
  map_smul' a b := by
    change inr (_ * (b * a.unop.fst), _ * (b * a.unop.fst)) = inr _ * a.unop
    rw [inr_mul]; simp [mul_assoc]

private def dualCoordinates : (B →ₗ[Extension B] Extension B) ≃ₗ[(Extension B)ᵐᵒᵖ] B × B where
  toFun f := (f 1).snd
  invFun := leftForm
  left_inv f := by
    ext b : 1
    have h := f.map_smul (inl b : Extension B) 1
    change f (b * 1) = inl b * f 1 at h
    rw [mul_one, ← inr_dual f 1, mul_inr] at h
    exact h.symm
  right_inv p := by simp [leftForm]
  map_add' _ _ := rfl
  map_smul' a f := by
    change (f 1 * a.unop).snd = _
    rw [← inr_dual f 1, inr_mul]
    rfl

private def rightDualCoordinates :
    (B →ₗ[(Extension B)ᵐᵒᵖ] Extension B) ≃ₗ[Extension B] B × B where
  toFun f := (f 1).snd
  invFun := rightForm
  left_inv f := by
    ext b : 1
    have h := f.map_smul (op (inl b : Extension B)) 1
    change f (1 * b) = f 1 * inl b at h
    rw [one_mul, ← inr_rightDual f 1, inr_mul] at h
    exact h.symm
  right_inv p := by simp [rightForm]
  map_add' _ _ := rfl
  map_smul' a f := by
    change (a * f 1).snd = _
    rw [← inr_rightDual f 1, mul_inr]
    rfl

private def bidualCoordinates :
    Bidual (Extension B) B ≃ₗ[Extension B] (B × B) × (B × B) :=
  (LinearEquiv.congrLeft (Extension B) (Extension B) dualCoordinates).trans
    ((LinearMap.coprodEquiv (Extension B)).symm.trans
      (rightDualCoordinates.prodCongr rightDualCoordinates))

/-- Evaluating a vector gives a diagonal matrix in the four coordinates. -/
private lemma evaluationCoordinates (b : B) :
    bidualCoordinates (evaluation (Extension B) B b) = ((b, 0), (0, b)) := by
  change ((b * 1, b * 0), (b * 0, b * 1)) = _
  simp

private lemma not_surjective [Nontrivial B] :
    ¬ Function.Surjective (evaluation (Extension B) B) := by
  intro h
  obtain ⟨b, hb⟩ := h (bidualCoordinates.symm ((0, 1), (0, 0)))
  have hc := congrArg bidualCoordinates hb
  rw [evaluationCoordinates, LinearEquiv.apply_symm_apply] at hc
  exact zero_ne_one (congrArg (fun q : (B × B) × (B × B) => q.1.2) hc)

private abbrev Sequences := ℕ → ULift.{u} ℤ
private abbrev EndRing := Module.End ℤ Sequences.{u}

private def splitSequences : Sequences.{u} ≃ₗ[ℤ] Sequences × Sequences :=
  (LinearEquiv.funCongrLeft ℤ _ Equiv.natSumNatEquivNat).trans
    (LinearEquiv.sumArrowLequivProdArrow ℕ ℕ ℤ _)

private def splitEnd : EndRing.{u} ≃ₗ[Extension EndRing] EndRing × EndRing where
  __ := ((LinearEquiv.congrLeft Sequences ℤ splitSequences).trans
    (LinearMap.coprodEquiv ℤ).symm).toAddEquiv
  map_smul' _ _ := rfl

private theorem counterexample :
    ¬ (Function.Bijective (evaluation (Extension EndRing.{u}) EndRing) ↔
      Nonempty (EndRing ≃ₗ[Extension EndRing] Bidual (Extension EndRing) EndRing)) := by
  intro h
  have e := (splitEnd.trans (splitEnd.prodCongr splitEnd)).trans bidualCoordinates.symm
  exact not_surjective (h.mpr ⟨e⟩).2

end OMA.Helpers_mo_288915

open OMA.Helpers_mo_288915 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288915.main) := by
  intro h
  apply counterexample
  exact @h (Extension EndRing) EndRing _ _ (leftModule EndRing) (finiteQuotient EndRing)
